import Formal.CoveredPath

/-!
# Smooth dependence of the orthographic chart and its pulled back tensor

Positions and tangent frames vary as unconstrained ambient parameters
when checking smoothness. The unit-sphere condition is needed only at the
reference point for this check.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble SliceChart CoveredPath

variable {E V W U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {m : Mark E} {g : Angular m}

set_option maxHeartbeats 800000 in
theorem smooth_partial {f : W → U → J} {p : W × U}
    (hh : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (fun q : W × U => fderiv ℝ (f q.1) q.2) p := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun q : W × U => f q.1)) (p,p.2) :=
    hh.comp (p,p.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := fun q : W × U => f q.1) (g := Prod.snd) hu
    contDiffAt_snd (by simp)

abbrev Pair (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := E × (V →L[ℝ] E)

def chart (w : Pair E V) := sphere w.1 w.2

theorem smooth_chart (w : Pair E V) :
    ContDiffAt ℝ ∞ (Function.uncurry (chart (E := E) (V := V))) (w,0) := by
  have hi : ContDiffAt ℝ ∞ (fun z : Pair E V × V => z.1.2 z.2) (w,0) :=
    contDiffAt_fst.snd.clm_apply contDiffAt_snd
  exact (((contDiffAt_const.sub (hi.inner ℝ hi)).sqrt (by simp)).smul contDiffAt_fst.fst).add hi

def H (g : Angular m) (w : Pair E V) := angular g w.1 w.2

set_option maxHeartbeats 1600000 in
theorem smooth_H (g : Angular m) (w : Pair E V) (hy : ‖w.1‖ = 1) (u : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (H (V := V) g)) (w,(u,0)) := by
  let pt : Pair E V × (ℝ × V) := (w,(u,0))
  let j := fun q : Pair E V × (ℝ × V) => (q.1,q.2.2)
  have hj : ContDiffAt ℝ ∞ j pt := contDiffAt_fst.prodMk contDiffAt_snd.snd
  have he := (smooth_chart w).comp pt hj
  have he' := (smooth_partial (f := chart) (smooth_chart w)).comp pt hj
  have hk : ‖chart w 0‖ = 1 := by rw [chart,sphere_zero]; exact hy
  have hh := (g.smooth u (chart w 0) hk).comp pt (contDiffAt_snd.fst.prodMk he)
  have hl : ContDiffAt ℝ ∞ (fun q : Pair E V × (ℝ × V) =>
      (ContinuousLinearMap.compL ℝ V E ℝ).flip (fderiv ℝ (chart q.1) q.2.2)) pt :=
    contDiffAt_const.clm_apply he'
  exact hl.clm_comp (hh.clm_comp he')

theorem smooth_H_fixed (g : Angular m) (w : Pair E V) (hy : ‖w.1‖ = 1) (u : ℝ) :
    ContDiffAt ℝ ∞ (H g w) (u,0) :=
  (smooth_H g w hy u).comp (u,0) (contDiffAt_const.prodMk contDiffAt_id)

theorem chart_tangent (w : Pair E V) (hy : ‖w.1‖ = 1) (hi : ∀ X, ⟪w.1,w.2 X⟫ = 0) :
    ∀ᶠ v in 𝓝 (0:V), ‖chart w v‖ = 1 ∧
      ∀ X, ⟪chart w v,fderiv ℝ (chart w) v X⟫ = 0 := by
  have hunit : ∀ᶠ v in 𝓝 (0:V), ‖chart w v‖ = 1 := sphere_unit hy w.2 hi
  have hd := ((sphere_smooth w.1 w.2).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr hunit,hd] with v hv hd'
  refine ⟨hv.self_of_nhds,?_⟩
  intro X
  have hf : HasFDerivAt (chart w) (fderiv ℝ (chart w) v) v :=
    (hd'.differentiableAt le_rfl).hasFDerivAt
  have hc : (fun _ : V => (1:ℝ)) =ᶠ[𝓝 v] (fun y => ⟪chart w y,chart w y⟫) := by
    filter_upwards [hv] with y he
    rw [real_inner_self_eq_norm_sq,he,one_pow]
  have he := DFunLike.congr_fun (((hf.inner ℝ hf).congr_of_eventuallyEq hc).unique
    (hasFDerivAt_const (1:ℝ) v (𝕜 := ℝ))) X
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply] at he
  rw [real_inner_comm (chart w v)] at he
  linarith

theorem symmetric_H (g : Angular m) (w : Pair E V) (hy : ‖w.1‖ = 1)
    (hi : ∀ X, ⟪w.1,w.2 X⟫ = 0) (u : ℝ) :
    ∀ᶠ q in 𝓝 (u,(0:V)), ∀ X Y, H g w q X Y = H g w q Y X := by
  filter_upwards [continuousAt_snd.eventually (chart_tangent w hy hi)] with q hq X Y
  exact g.symmetric q.1 _ _ _ hq.1 (hq.2 X) (hq.2 Y)

theorem normal_H (g : Angular m) (w : Pair E V) (u : ℝ)
    (hn : ∀ X Y, g.h u w.1 (w.2 X) (w.2 Y) = ⟪X,Y⟫) :
    ∀ X Y, H g w (u,0) X Y = ⟪X,Y⟫ := by
  intro X Y
  unfold H angular
  simp only [sphere_zero,(sphere_deriv w.1 w.2).fderiv]
  exact hn X Y

#print axioms smooth_H
#print axioms symmetric_H
end Diameter.AngularProof
