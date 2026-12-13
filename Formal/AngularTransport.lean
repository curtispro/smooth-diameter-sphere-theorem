import Formal.AngularTransverse
import Formal.QuotCheckMetric

/-!
# Cartesian curvature transport

The positive warped chart numerator is transported to the actual
Cartesian metric coefficients. The metric and connection used below
are determined entirely by those coefficients.
-/

noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

section Pull
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {x : A} {f : A → B}
    {h : B → SliceChart.Form B} {H : A → SliceChart.Form A}

theorem pulled_smooth (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h (f x))
    (he : ∀ᶠ q in 𝓝 x, ∀ U W : A, H q U W = h (f q) (fderiv ℝ f q U) (fderiv ℝ f q W)) :
    ContDiffAt ℝ ∞ H x := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hl : ContDiffAt ℝ ∞ (fun q => (ContinuousLinearMap.compL ℝ A B ℝ).flip
      (fderiv ℝ f q)) x := contDiffAt_const.clm_apply hd
  have hi := hl.clm_comp ((hh.comp x hf).clm_comp hd)
  apply hi.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  ext U W
  exact hq U W

theorem pulled_metric
    (hh : QuotCheck.MetricNear h (f x)) (hf : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ f q)
    (hd : ∀ᶠ q in 𝓝 x, Function.Bijective (fderiv ℝ f q))
    (he : ∀ᶠ q in 𝓝 x, ∀ U W : A, H q U W = h (f q) (fderiv ℝ f q U) (fderiv ℝ f q W)) :
    QuotCheck.MetricNear H x := by
  filter_upwards [hf.self_of_nhds.continuousAt.eventually hh,hf,hd,
    eventually_eventually_nhds.mpr he] with q hq hfq hdq heq
  refine ⟨pulled_smooth hfq hq.smooth heq,?_,?_⟩
  · intro U hU
    rw [heq.self_of_nhds]
    exact hq.pos _ (fun hv => hU (hdq.1 (hv.trans (map_zero _).symm)))
  · intro U W
    rw [heq.self_of_nhds,heq.self_of_nhds,hq.symm]

theorem pulled_sec [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (hh : QuotCheck.MetricNear h (f x)) (hf : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ f q)
    (hd : ∀ᶠ q in 𝓝 x, Function.Bijective (fderiv ℝ f q))
    (he : ∀ᶠ q in 𝓝 x, ∀ U W : A, H q U W = h (f q) (fderiv ℝ f q U) (fderiv ℝ f q W))
    (U W : A) :
    QuotCheck.sec H x U W = QuotCheck.sec h (f x) (fderiv ℝ f x U) (fderiv ℝ f x W) := by
  have hH := pulled_metric hh hf hd he
  unfold QuotCheck.sec QuotCheck.gram
  rw [QuotCheck.pullback_num hH hh hf hd he, he.self_of_nhds,he.self_of_nhds,he.self_of_nhds]
end Pull

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

theorem north_near {z : E} (g : Angular m) (hz : ‖z‖ < b.L) :
    QuotCheck.MetricNear (N g b) z := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with q hq
  exact ⟨north_smooth g b q hq,(northDisk g b).pos q hq,(northDisk g b).symm q hq⟩

theorem south_near {z : E} (g : Angular m) (hz : ‖z‖ < b.L) :
    QuotCheck.MetricNear (S g b) z := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with q hq
  exact ⟨south_smooth g b q hq,(southDisk g b).pos q hq,(southDisk g b).symm q hq⟩

theorem Panel.disk_metric {p : SpherePath E} (t : Panel g V p) {s : ℝ} (hs : s ∈ Ioo 0 b.L) :
    QuotCheck.MetricNear (N g b) (t.disk (s,0)) := by
  apply north_near
  rw [t.disk_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,
    show ‖position p‖ = 1 by simp [position],mul_one]
  exact hs.2

#print axioms pulled_sec
#print axioms Panel.disk_metric
end Diameter.AngularProof
