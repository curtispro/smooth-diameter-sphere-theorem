import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

def isLocalProof (n : Name) : Bool :=
  n.getRoot == `Formal || n.toString.startsWith "Referee"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  unless mods.size == 244 && mods.toList.eraseDups.length == 244 && mods.all isLocalProof do
    throw <| IO.userError "Expected the 244 named proof modules"
  let mut inputs : Std.HashMap Name ConstantInfo := {}
  let mut parts : Array (Name × ModuleData) := #[]
  let mut externalImports : Array Import := #[]
  let mut count := 0
  let mut thms := 0
  let mut helpers := 0
  for mod in mods do
    let (md, _) ← readModuleData (← findOLean mod)
    parts := parts.push (mod, md)
    for i in md.imports do
      unless isLocalProof i.module || externalImports.any (fun v => v.module == i.module) do
        externalImports := externalImports.push {module := i.module}
    for ci in md.constants do
      count := count+1
      if ci.isUnsafe || ci.isPartial then
        unless mod == `Formal.PaperPowers && ci.name == `Diameter.MetricPath.power._unsafe_rec do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {ci.name}"
        helpers := helpers + 1
        IO.println s!"Outside logical replay (unsafe or partial): {mod} {ci.name}"
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Uncheckable {ci.name}"
      if let some old := inputs[ci.name]? then
        IO.println s!"Repeat {mod} {ci.name}, type matches {old.type == ci.type}, proof matches {old.value? == ci.value?}"
        unless old.type == ci.type && old.value? == ci.value? && old.levelParams == ci.levelParams do throw <| IO.userError s!"Duplicate type error {ci.name}"
        continue
      if ci matches .thmInfo _ then thms := thms + 1
      inputs := inputs.insert ci.name ci
  IO.println s!"{count} records from {mods.size} modules and {inputs.size} declarations, including {thms} theorem declarations"
  let base ← importModules externalImports {} (trustLevel := 0)
  if base.header.moduleNames.any isLocalProof then
    throw <| IO.userError "Project code leaked into dependency environment"
  for (n, _) in inputs do
    if base.contains n then throw <| IO.userError s!"Already present {n}"
  IO.println "Replaying local declarations with Lean.Environment.replay"
  (← IO.getStdout).flush
  -- A module boundary resets the elaborator's private-name index.
  -- Retain every declaration in the accumulated kernel environment.
  let mut e := base
  let mut finished : NameSet := {}
  let mut completed := 0
  while completed < parts.size do
    let before := completed
    for (mod, md) in parts do
      if finished.contains mod then continue
      if md.imports.any (fun i => isLocalProof i.module && !finished.contains i.module) then continue
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        if !ci.isUnsafe && !ci.isPartial && (e.checked.get.find? ci.name).isNone then
          batch := batch.insert ci.name ci
      let next ← Lean.Environment.replay batch e
      e := Lean.Environment.ofKernelEnv next.toKernelEnv
      finished := finished.insert mod
      completed := completed + 1
      IO.println s!"Checked module {completed}: {mod}, {batch.size} new declarations"
      (← IO.getStdout).flush
    if completed == before then throw <| IO.userError "Missing local module or dependency cycle"
  let mut names := #[]
  for (n, ci) in inputs do
    let some result := e.checked.get.find? n | throw <| IO.userError s!"Missing {n}"
    unless result.type == ci.type do throw <| IO.userError s!"Type mismatch {n}"
    names := names.push n
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run e).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for ax in s.axioms do
    unless allowed.contains ax do throw <| IO.userError s!"Unapproved axiom: {ax}"
  IO.println s!"Axioms in dependency closure: {s.axioms}"
  unless count == 6239 && helpers == 1 && inputs.size == 6223 && thms == 4623 &&
      inputs.contains `Diameter.Paper.both_of_exoticDPR &&
      inputs.contains `Diameter.Paper.linkBound_range &&
      inputs.contains `Diameter.BandLimit.referee_band &&
      inputs.contains `Diameter.Paper.referee_same_limit &&
      inputs.contains `Diameter.Paper.simultaneous_small_links &&
      inputs.contains `Diameter.Paper.finite_small_links &&
      inputs.contains `Diameter.Paper.prescription_small_links &&
      inputs.contains `Diameter.Paper.instability_small_links_of_exoticDPR do
    throw <| IO.userError "Unexpected declaration count or missing conclusion"
  IO.println s!"PASS: {names.size} declarations present in the checked environment, all types matched."
