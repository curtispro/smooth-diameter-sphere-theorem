import Formal.QuotCheckCurved
import Formal.TwistReturn
import Formal.TwistNorth

/-! Local equality, including all derivatives, around the fixed north pole. -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.QuotCheck
open TwistMark TwistNorth TwistMetric
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g h : MetricPath.Tensor E} {x : E}

theorem PointTest.congr (hg : PointTest V g x) (e : h =ᶠ[𝓝 x] g) : PointTest V h x := by
  intro φ hp hφ t G he
  apply hg φ hp hφ
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := hφ ▸ hp.1.continuousAt
  filter_upwards [ht.eventually e,he] with v hv hv'
  rw [hv',MetricPath.coord,MetricPath.coord,hv]

lemma zero_radius (b : Base) : (b.raiseRadius 0 le_rfl).tensor 0 = b.tensor 0 := by
  ext x X Y
  simp only [Base.tensor_apply,Base.m,Base.k,Base.c,Base.raiseRadius,add_zero]

lemma north_off (b : Base) (u : ℝ) : b.tensor u =ᶠ[𝓝 N] b.tensor 0 := by
  have hc : Continuous (fun x : Space => 1 + ⟪x,N⟫) :=
    continuous_const.add (continuous_id.inner continuous_const)
  have ha : a < 1 + ⟪N,N⟫ := by
    rw [real_inner_self_eq_norm_sq,TwistNorth.unit,one_pow,a,Compression.capHeight,
      Real.cos_pi_div_six]
    linarith [Real.sqrt_nonneg 3]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with x hx
  have ho : a < Compression.height (embed x) := by rw [latitude];exact hx
  have hz : b.c x = 0 := by simp [Base.c,(exterior_data ho).1]
  ext X Y
  have ht : u • b.c x = (0:ℝ) • b.c x := by
    rw [hz]
    have e (v : ℝ) : v • (0 : Space →L[ℝ] Lie) = 0 := by
      apply ContinuousLinearMap.ext
      intro X
      change v • (0 : Lie) = 0
      exact smul_zero v
    exact (e u).trans (e 0).symm
  rw [Base.tensor_apply,Base.tensor_apply,Base.m,Base.m,ht]

theorem north_connection (b : Base) (u : ℝ)
    (hp : PointTest V ((b.raiseRadius 0 le_rfl).tensor 0) N) :
    PointTest V (b.tensor u) N := by
  rw [zero_radius] at hp
  exact hp.congr (north_off b u)

#print axioms north_connection
end Diameter.QuotCheck
