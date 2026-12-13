import Formal.QuotCheckAtlas
open Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Diameter.QuotCheck
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem cont_coord (g : MetricPath.Tensor E) (φ : V → E)
    (hg : ContDiffAt ℝ ∞ g (φ 0)) (hp : ContDiff ℝ ∞ φ) :
    ContinuousAt (tensorCoord g φ) 0 := by
  have hd : ContDiffAt ℝ ∞ (fun z => g (φ z)) 0 := hg.comp _ hp.contDiffAt
  have hl : ContDiffAt ℝ ∞ (fderiv ℝ φ) 0 :=
    (hp.contDiffAt.fderiv_right (m := ∞) (by simp))
  have hm : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ V E ℝ).flip
    (fderiv ℝ φ y)) 0 := contDiffAt_const.clm_apply hl
  exact (hm.clm_comp (hd.clm_comp hl)).continuousAt
end Diameter.QuotCheck
