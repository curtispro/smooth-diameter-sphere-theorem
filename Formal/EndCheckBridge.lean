import Formal.EndCheckMatching
import Formal.EndCheckApplied
import Formal.QuotCheckMetric

/-!
# Coordinate curvature at the poles in the common chart formalism

Lowering the final index of the Christoffel symbols agrees with the
first-kind expression. At a normal center its derivative agrees with
the lowered derivative as well. This gives the precise numerator used
by the chart comparison theorems.
-/
set_option maxHeartbeats 800000
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
open Return
open QuotCheck (MetricAt MetricNear num gram sec)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → Form E} {p : E} {f : ℝ → ℝ}

def entries (g : E → Form E) (X Y z : E) := g z X Y

lemma d_entries (a : MetricAt g p) (X Y Z : E) :
    D (entries g Y Z) X p = fderiv ℝ g p X Y Z := by
  have hf := (a.smooth.differentiableAt (by simp)).hasFDerivAt
  have hd := (hf.clm_apply (hasFDerivAt_const Y p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z p (𝕜 := ℝ))
  change fderiv ℝ (fun q => g q Y Z) p X = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]

theorem cart_metric (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    MetricNear (cart f : E → Form E) 0 := by
  filter_upwards [cart_pos_near hf hp] with z hz
  exact ⟨(cart_smooth hf hp).contDiffAt,hz,cart_symm f z⟩

variable [FiniteDimensional ℝ E]

lemma lower (a : MetricAt g p) (X Y Z : E) :
    gamma (entries g) X Y Z p = g p (QuotCheck.gamma g p X Y) Z := by
  rw [QuotCheck.gamma_apply]
  have he (v : E →L[ℝ] ℝ) : g p ((g p).inverse v) = v :=
    (a.invertible.inverse_apply_eq.mp rfl).symm
  rw [he,QuotCheck.first_apply,gamma,d_entries a,d_entries a,d_entries a]

lemma center_zero (a : MetricAt g 0) (n : Normal (entries g)) (X Y : E) :
    QuotCheck.gamma g 0 X Y = 0 := by
  by_contra h
  have h0 := n.gamma_zero X Y (QuotCheck.gamma g 0 X Y)
  rw [lower a] at h0
  exact (a.pos _ h).ne' h0

lemma d_lower (a : MetricNear g 0) (n : Normal (entries g)) (U X Y Z : E) :
    D (gamma (entries g) X Y Z) U 0 =
      g 0 (fderiv ℝ (QuotCheck.gamma g) 0 U X Y) Z := by
  have he : gamma (entries g) X Y Z =ᶠ[𝓝 0] fun q => g q (QuotCheck.gamma g q X Y) Z :=
    a.mono fun _ h => lower h X Y Z
  have h := a.self_of_nhds
  have hd := (h.gamma_smooth.differentiableAt (by simp)).hasFDerivAt
  have hv := (hd.clm_apply (hasFDerivAt_const X (0:E) (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Y (0:E) (𝕜 := ℝ))
  have hg := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hu := (hg.clm_apply hv).clm_apply (hasFDerivAt_const Z (0:E) (𝕜 := ℝ))
  rw [D_congr he,D,hu.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    add_zero, center_zero h n]

theorem normal_num (a : MetricNear g 0) (n : Normal (entries g)) (X Y : E) :
    num g 0 X Y = curvature (entries g) X Y Y X := by
  simp only [num,QuotCheck.curvature,center_zero a.self_of_nhds n,add_zero,
    map_sub,ContinuousLinearMap.sub_apply,curvature,d_lower a n]

theorem cart_num (hf : ContDiff ℝ ∞ f) (hp : Pole f) (X Y : E) :
    num (cart f) 0 X Y = -deriv (deriv (deriv f)) 0 * gram (cart f) 0 X Y := by
  rw [normal_num (cart_metric hf hp) (base_normal hf hp)]
  change curvature (base f) X Y Y X = _
  rw [curvature_base hf hp,gram,cart_origin]
  change _ = _ * (⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫^2)
  rw [real_inner_comm Y X,sq]

theorem cart_positive (hf : ContDiff ℝ ∞ f) (hp : Pole f) (X Y : E)
    (h : 0 < gram (cart f) 0 X Y) : 0 < num (cart f) 0 X Y := by
  rw [cart_num hf hp]
  exact mul_pos (neg_pos.mpr hp.2.2.2) h

theorem cart_sec (hf : ContDiff ℝ ∞ f) (hp : Pole f) (X Y : E)
    (h : 0 < gram (cart f) 0 X Y) : sec (cart f) 0 X Y = -deriv (deriv (deriv f)) 0 := by
  rw [sec,cart_num hf hp,mul_div_cancel_right₀ _ h.ne']

#print axioms normal_num
#print axioms cart_num
#print axioms cart_positive
end Diameter.EndCheck
