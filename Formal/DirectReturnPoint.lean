import Formal.QuotCheckCurved
import Formal.EndCheckNumerator

/-!
# Local curvature tests on the original tensor

An equality of germs carries the metric and the curvature test to a
sphere parametrization. The lemma applies to the radial chart with the
product norm, as well as to the two ordinary Cartesian charts.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace
namespace Diameter.DirectReturn
open QuotCheck
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

variable {V E W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [Nontrivial V]

section General
variable [NormedAddCommGroup W] [NormedSpace ℝ W] {p : W} {G H : W → SliceChart.Form W}
  {g : MetricPath.Tensor E} {ψ : W → E}

theorem germ_metric (ha : G =ᶠ[𝓝 p] H) (hm : MetricNear H p) : MetricNear G p := by
  filter_upwards [eventually_eventually_nhds.mpr ha,hm] with q hq h
  change G =ᶠ[𝓝 q] H at hq
  refine ⟨h.smooth.congr_of_eventuallyEq hq,?_,?_⟩
  · rw [hq.eq_of_nhds]
    exact h.pos
  · rw [hq.eq_of_nhds]
    exact h.symm

theorem germ_sec (h : G =ᶠ[𝓝 p] H) (X Y : W) : sec G p X Y = sec H p X Y := by
  have he : gamma G =ᶠ[𝓝 p] gamma H := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    change G =ᶠ[𝓝 q] H at hq
    unfold gamma
    rw [hq.eq_of_nhds,hq.fderiv_eq]
  have hD : fderiv ℝ (gamma G) p = fderiv ℝ (gamma H) p := he.fderiv_eq (𝕜 := ℝ)
  simp only [sec,num,gram,curvature,hD,he.eq_of_nhds,h.eq_of_nhds]

theorem test [FiniteDimensional ℝ W] [Nontrivial W]
    (hd : finrank ℝ V = finrank ℝ W) (hd' : finrank ℝ E = finrank ℝ W + 1)
    (hf : ContDiffAt ℝ ∞ ψ p) (hy : ∀ᶠ q in 𝓝 p, ‖ψ q‖ = 1)
    (ha : tensorCoord g ψ =ᶠ[𝓝 p] H) (hm : MetricNear H p)
    (hk : ∀ X Y, 0 < gram H p X Y → 0 < sec H p X Y) : PointTest V g (ψ p) := by
  apply chart_test hd hd' hf hy (germ_metric ha hm)
  intro X Y hg
  rw [germ_sec ha]
  apply hk
  unfold gram at hg ⊢
  rwa [ha.eq_of_nhds] at hg
end General

open EndCheck.Affine
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
    {g : MetricPath.Tensor E} {x : E} {f : ℝ → ℝ} {u b : ℝ}

theorem pole_test (hd : finrank ℝ V = finrank ℝ W) (hd' : finrank ℝ E = finrank ℝ W + 1)
    (hf : ContDiff ℝ ∞ f) (hp : Return.Pole f) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∃ ψ : W → E, ψ 0 = x ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ q in 𝓝 0, ‖ψ q‖ = 1) ∧ tensorCoord g ψ =ᶠ[𝓝 0] fixed f b u) :
    PointTest V g x := by
  obtain ⟨ψ,rfl,ha,hc,hq⟩ := h
  apply test hd hd' ha hc hq (fixed_metric hf hp hb hu)
  intro X Y hg
  exact div_pos (fixed_num_positive hf hp hb hu X Y hg) hg

#print axioms pole_test
end Diameter.DirectReturn
