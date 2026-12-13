import Formal.TwistMetric
import Formal.MetricRoute
open scoped ContDiff Topology RealInnerProductSpace InnerProduct
noncomputable section
namespace Diameter.TwistMetric
open MarkedDouble

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ J]

def measured (W m : E →L[ℝ] E) : Bilin E :=
  ExplicitDisk.pull ((innerSL ℝ : Bilin E).comp m) W

omit [FiniteDimensional ℝ E] in
theorem smooth_measured {W m : ℝ × E → E →L[ℝ] E} {q : ℝ × E}
    (hw : ContDiffAt ℝ ∞ W q) (hm : ContDiffAt ℝ ∞ m q) :
    ContDiffAt ℝ ∞ (fun p => measured (W p) (m p)) q :=
  MetricPath.pull_smooth (contDiffAt_const.clm_comp hm) hw

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
theorem smooth_k {W : E → E →L[ℝ] E} {K : E → J →L[ℝ] E} {x : E}
    (hw : ContDiffAt ℝ ∞ W x) (hk : ContDiffAt ℝ ∞ K x) :
    ContDiffAt ℝ ∞ (fun y => (W y).comp (K y)) x := hw.clm_comp hk

theorem smooth_metric_family {W : E → E →L[ℝ] E} {K : E → J →L[ℝ] E}
    {A : E → E →L[ℝ] J} {r : E → ℝ} {x : E}
    (hw : ContDiffAt ℝ ∞ W x) (hi : (W x).IsInvertible)
    (hk : ContDiffAt ℝ ∞ K x) (ha : ContDiffAt ℝ ∞ A x)
    (hr : ContDiffAt ℝ ∞ r x) (hp : 0 < r x) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => measured (W p.2)
      (Cometric.metric ((W p.2).comp (K p.2)) (p.1 • (A p.2).comp (W p.2).inverse) (r p.2)))
      (u,x) := by
  have hc : ContDiffAt ℝ ∞ (fun y => (A y).comp (W y).inverse) x :=
    ha.clm_comp (hi.contDiffAt_map_inverse.comp x hw)
  exact smooth_measured (hw.comp _ contDiffAt_snd)
    (Cometric.joint_path_smooth (hw.clm_comp hk) hc hr hp u)

end Diameter.TwistMetric
