import Formal.SouthCheckPull
import Formal.SouthCheckBracket
import Formal.SouthCheckCoordinate

/-! Smooth moving fields in the actual group chart. -/
noncomputable section
open Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace Diameter.SouthCheck.Bundle
open Lift Round DoubleWarp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical
local notation "H" => E × ℍ

theorem basis_smooth {p : E} (h : 0 < heightSq 1 p) (x : E) :
    ContDiffAt ℝ ∞ (fun z => basis z x) p := by
  have hd : ContDiffAt ℝ ∞ d p := contDiffAt_const.add
    ((contDiffAt_const.sub (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt h.ne')
  exact contDiffAt_const.sub (((contDiffAt_id.inner ℝ contDiffAt_const).div hd
    (pos p).ne').smul contDiffAt_id)

theorem radius_smooth {p : E} (h : 0 < heightSq 1 p) (P : Fields E Vertical) (e A : ℝ) :
    ContDiffAt ℝ ∞ (radius P e A) p := by
  have hd : ContDiffAt ℝ ∞ (height P) p := (((contDiffAt_const.sub
    (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt h.ne').mul contDiffAt_const).add
    (contDiffAt_const.inner ℝ contDiffAt_id)
  unfold radius
  fun_prop

variable {v : E × Vertical → ℍ} {p : E × Vertical}
    {B : E → One E Vertical} {r : E → ℝ}

theorem ambient_smooth {s : H} (h : 0 < heightSq 1 s.1)
    (hb : ContDiffAt ℝ ∞ B s.1) (hd : ContDiffAt ℝ ∞ r s.1) (hr : 0 < r s.1)
    (x : T) : ContDiffAt ℝ ∞ (ambient B r x) s := by
  have hx : ContDiffAt ℝ ∞ (fun z : H => basis z.1 x.1) s :=
    (basis_smooth h x.1).comp s contDiffAt_fst
  have hB : ContDiffAt ℝ ∞ (fun z : H => B z.1) s := hb.comp s contDiffAt_fst
  have hv := Differential.space.subtypeL.contDiff.contDiffAt.comp s (hB.clm_apply hx)
  have hH : ContDiffAt ℝ ∞ (fun z : H => horiz B z.1 z.2 x.1) s :=
    hx.prodMk (hv.neg.mul contDiffAt_snd)
  have hr' : ContDiffAt ℝ ∞ (fun z : H => r z.1) s := hd.comp s contDiffAt_fst
  exact hH.add (contDiffAt_const.prodMk ((hr'.inv hr.ne').smul
    (contDiffAt_snd.mul contDiffAt_const)))

theorem ambient_diff {s : H} (h : 0 < heightSq 1 s.1)
    (hb : ContDiffAt ℝ ∞ B s.1) (hd : ContDiffAt ℝ ∞ r s.1) (hr : 0 < r s.1)
    (x : T) (U : H) :
    fderiv ℝ (ambient B r x) s U = jet B r s.1 s.2 U x := by
  have hh := ((ambient_smooth (s:=s) h hb hd hr x).differentiableAt (by simp)).hasFDerivAt
  have hu := (line_deriv s.1 U.1).prodMk (line_deriv s.2 U.2)
  have he := hh.comp_hasDerivAt_of_eq 0 hu (by simp)
  exact he.unique (jet_deriv B r s.1 s.2 h (hb.differentiableAt (by simp))
    (hd.differentiableAt (by simp)) hr U x)

theorem graph_smooth (hv : Fiber v p) : ContDiffAt ℝ ∞ (graph v) p :=
  contDiffAt_fst.prodMk hv.1

theorem F_smooth (h : 0 < heightSq 1 p.1)
    (hb : ContDiffAt ℝ ∞ B p.1) (hd : ContDiffAt ℝ ∞ r p.1) (hr : 0 < r p.1)
    (hv : Fiber v p) : Coordinate.Regular (F B r v) p := by
  intro x
  exact proj.contDiff.contDiffAt.comp p ((ambient_smooth (s:=graph v p) h hb hd hr x).comp p
    (graph_smooth hv))

theorem F_diff (h : 0 < heightSq 1 p.1)
    (hb : ContDiffAt ℝ ∞ B p.1) (hd : ContDiffAt ℝ ∞ r p.1) (hr : 0 < r p.1)
    (hv : Fiber v p) (x U : T) :
    fderiv ℝ (F B r v x) p U = proj (jet B r p.1 (v p) (Dgraph v p U) x) := by
  have ha := ((ambient_smooth (s:=graph v p) h hb hd hr x).differentiableAt (by simp)).hasFDerivAt
  have hg := hasFDerivAt_fst (𝕜:=ℝ) (p:=p) |>.prodMk
    ((hv.1.differentiableAt (by simp)).hasFDerivAt)
  have hf := proj.hasFDerivAt.comp p (ha.comp p hg)
  change fderiv ℝ (proj ∘ (ambient B r x ∘ graph v)) p U = _
  rw [hf.fderiv]
  exact congrArg proj (ambient_diff (s:=graph v p) h hb hd hr x (Dgraph v p U))

theorem F_lie {P : Fields E Vertical} {e A : ℝ} (h : 0 < heightSq 1 p.1)
    (hb : ContDiffAt ℝ ∞ B p.1) (hr : 0 < radius P e A p.1)
    (hu : (v p).re ≠ 0) (hv : ∀ᶠ q in 𝓝 p, Fiber v q) (x y : T) :
    Coordinate.lie (F B (radius P e A) v) p x y =
    F B (radius P e A) v (coeffs B P e A p.1 (v p) x y) p := by
  have hd := radius_smooth h P e A
  rw [Coordinate.lie,F_diff h hb hd hr hv.self_of_nhds,F_diff h hb hd hr hv.self_of_nhds,
    pushes B _ hu hv,pushes B _ hu hv,← map_sub, Lift.lie B P e A p.1 _ h hr hv.self_of_nhds.2.1]
  rfl

#print axioms F_lie
end Diameter.SouthCheck.Bundle
