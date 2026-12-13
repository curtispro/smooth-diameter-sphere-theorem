import Lean.Util.CollectAxioms
import RefereeConclusion

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ns := #[]
  let mut modules := 0
  for n in env.header.moduleNames, d in env.header.moduleData do
    if n.toString.startsWith "Referee" then
      modules := modules + 1
      ns := ns ++ d.constNames
      logInfo m!"{n}: {d.constNames.size} compiled declarations"
  unless modules == 6 do
    throwError "wrong module count: {modules}"
  let (_, s) := ((ns.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "unexpected axiom: {ax}"
  logInfo m!"PASS {modules} review modules, {ns.size} declarations. Axioms: {s.axioms}"
