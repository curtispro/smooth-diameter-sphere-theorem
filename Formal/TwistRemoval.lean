import Formal.TwistOperator
import Formal.MetricRoute
import Formal.InverseProfile

/-!
# Removing the product quotient in one step

For 0 ≤ t < 1 replace r by r + t / (1 - t). Its spatial derivatives
are unchanged, and the relevant denominators increase. The inverse
squared radius extends smoothly to zero at t = 1. The quotient has
a smooth limit there even though the radii tend to infinity.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace InnerProduct
open Diameter.Compression Diameter.TwistMark
noncomputable section
namespace Diameter.TwistMetric

theorem raise_losses {f r : ℝ → ℝ} {x s : ℝ} (hs : 0 ≤ s) (h : North.LossAt f r x) :
    North.LossAt f (fun y => r y + s) x := by
  obtain ⟨hf,hr,ha,hb,hd⟩ := h
  have he : deriv (fun y => r y + s) = deriv r := by
    funext y
    exact deriv_add_const s
  have hm (w : ℝ) (hw : 0 ≤ w) : w / (r x + s) ^ 3 ≤ w / r x ^ 3 :=
    div_le_div₀ hw le_rfl (by positivity)
      (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hs) 3)
  unfold North.LossAt
  rw [he]
  refine ⟨hf,by positivity,(hm _ ?_).trans_lt ha,(hm _ ?_).trans_lt hb,hd⟩
  · exact mul_nonneg (by positivity) (le_max_right _ _)
  · exact mul_nonneg (by positivity) (le_max_right _ _)


namespace Family
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ J]

structure Data (E J : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] where
  W : E → E →L[ℝ] E
  K : E → J →L[ℝ] E
  r : E → ℝ
  smoothW : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ W x
  smoothK : ContDiff ℝ ∞ K
  smoothR : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ r x
  radius : ∀ x, ‖x‖ = 1 → 0 < r x

namespace Data
variable (b : Data E J)
def k (x : E) := (b.W x).comp (b.K x)
def underlying (x : E) : MarkedDouble.Bilin E := ExplicitDisk.pull (innerSL ℝ) (b.W x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ J] in
theorem underlying_apply (x X Y : E) :
    b.underlying x X Y = ⟪b.W x X,b.W x Y⟫ := rfl

def coefficient (t : ℝ) (x : E) :=
  ((1-t)/((1-t)*b.r x + t))^2

def dual (t : ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + b.coefficient t x • (b.k x).comp ((b.k x)†)

def removal (t : ℝ) (x : E) : MarkedDouble.Bilin E :=
  ExplicitDisk.pull ((innerSL ℝ : MarkedDouble.Bilin E).comp (b.dual t x).inverse) (b.W x)

theorem removal_apply (t : ℝ) (x X Y : E) :
    b.removal t x X Y = ⟪(b.dual t x).inverse (b.W x X),b.W x Y⟫ := rfl

theorem dual_end (x : E) : b.dual 1 x = ContinuousLinearMap.id ℝ E := by
  simp [dual, coefficient]

theorem dual_before {t : ℝ} (ht : t < 1) (x : E) :
    b.dual t x = Cometric.coMetric (b.k x) 0 (b.r x + t/(1-t)) := by
  have ht' := sub_pos.mpr ht
  have h : b.coefficient t x = ((b.r x + t/(1-t)) ^ 2)⁻¹ := by
    rw [coefficient, ← inv_pow]
    have he : b.r x + t/(1-t) = ((1-t)*b.r x+t)/(1-t) := by
      field_simp
    rw [he,inv_div]
  rw [dual, h, Cometric.product_cometric]

theorem removal_end : b.removal 1 = b.underlying := by
  have hi : (ContinuousLinearMap.id ℝ E).inverse = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ E)
  funext x
  ext X Y
  rw [removal_apply,dual_end, hi, ContinuousLinearMap.id_apply, underlying_apply]

theorem smooth_removal (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : E) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry b.removal) (t,x) := by
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × E => b.W p.2) (t,x) :=
    (b.smoothW x hx).comp (t,x) contDiffAt_snd
  have hk : ContDiffAt ℝ ∞ (fun p : ℝ × E => b.k p.2) (t,x) :=
    hw.clm_comp (b.smoothK.contDiffAt.comp (t,x) contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (fun p : ℝ × E => (b.k p.2)†) (t,x) := by
    let a' : (J →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] J) := ContinuousLinearMap.adjoint
    exact a'.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp (t,x) hk
  have hd : 0 < (1-t)*b.r x+t := by
    rcases ht.2.eq_or_lt with he|he
    · rw [he]
      norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) (b.radius x hx)) ht.1
  have hc : ContDiffAt ℝ ∞ (Function.uncurry b.coefficient) (t,x) := by
    have ht' : ContDiffAt ℝ ∞ (fun p : ℝ × E => 1-p.1) (t,x) :=
      contDiffAt_const.sub contDiffAt_fst
    have hr : ContDiffAt ℝ ∞ (fun p : ℝ × E => b.r p.2) (t,x) :=
      (b.smoothR x hx).comp (t,x) contDiffAt_snd
    exact (ht'.div ((ht'.mul hr).add contDiffAt_fst) hd.ne').pow 2
  have hD : ContDiffAt ℝ ∞ (Function.uncurry b.dual) (t,x) :=
    contDiffAt_const.add (hc.smul (hk.clm_comp ha))
  have hI : (b.dual t x).IsInvertible := by
    rcases ht.2.eq_or_lt with he|he
    · rw [he,dual_end]
      exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
    · rw [dual_before _ he]
      exact Cometric.coMetric_invertible _ _ (add_pos_of_pos_of_nonneg (b.radius x hx)
        (div_nonneg ht.1 (sub_pos.mpr he).le))
  have hi := hI.contDiffAt_map_inverse.comp (t,x) hD
  exact MetricPath.pull_smooth (contDiffAt_const.clm_comp hi) hw


end Data
end Family
end Diameter.TwistMetric
