import Formal.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A smooth profile with a prescribed asymptotic slope

The convex combination of the linear radius and the cap profile is smooth
and odd on all of ℝ. For 0 ≤ c < 1 it is strictly concave at every positive
radius. The elasticity t F'(t) / F(t) lies between 1/2 and 1. When c is
positive, the linear term dominates at infinity and the elasticity tends to 1.
-/
noncomputable section
open Filter Topology CapProfile
open scoped ContDiff

namespace Diameter.Blend

variable {c t : ℝ}

def F (c t : ℝ) : ℝ := c * t + (1 - c) * f t

theorem smooth_F (c : ℝ) : ContDiff ℝ ∞ (F c) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul smooth_f)

theorem F_odd (c t : ℝ) : F c (-t) = -F c t := by
  rw [F, F, f_odd]
  ring

@[simp] theorem F_zero (c : ℝ) : F c 0 = 0 := by simp [F]

theorem hasDerivAt_F (c t : ℝ) : HasDerivAt (F c) (c + (1 - c) * slope t) t := by
  simpa only [mul_one] using
    ((hasDerivAt_id' t).const_mul c).fun_add ((hasDerivAt_f t).const_mul (1 - c))

theorem deriv_F (c t : ℝ) : deriv (F c) t = c + (1 - c) * slope t :=
  (hasDerivAt_F c t).deriv

@[simp] theorem deriv_F_zero (c : ℝ) : deriv (F c) 0 = 1 := by
  rw [deriv_F, slope_zero]
  ring

theorem hasDerivAt_deriv_F (c t : ℝ) :
    HasDerivAt (deriv (F c)) ((1 - c) * (-radial t * f t)) t := by
  rw [show deriv (F c) = fun x => c + (1 - c) * slope x from funext (deriv_F c)]
  exact ((hasDerivAt_slope t).const_mul (1 - c)).const_add c

theorem second_F (c t : ℝ) :
    deriv (deriv (F c)) t = (1 - c) * (-radial t * f t) :=
  (hasDerivAt_deriv_F c t).deriv

@[simp] theorem second_F_zero (c : ℝ) : deriv (deriv (F c)) 0 = 0 := by
  simp [second_F]

theorem F_pos (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) : 0 < F c t :=
  add_pos_of_nonneg_of_pos (mul_nonneg hc ht.le) (mul_pos (sub_pos.mpr hc') (f_pos ht))

theorem F_le (hc' : c < 1) (ht : 0 < t) : F c t ≤ t := by
  have h : f t ≤ t := div_le_self ht.le
    (Real.one_le_rpow (by linarith [sq_nonneg t]) (by norm_num))
  unfold F
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc'.le)]

theorem slope_pos (hc : 0 ≤ c) (hc' : c < 1) (t : ℝ) : 0 < deriv (F c) t := by
  rw [deriv_F]
  exact add_pos_of_nonneg_of_pos hc (mul_pos (sub_pos.mpr hc') (CapProfile.slope_pos t))

theorem slope_lt (hc' : c < 1) (ht : 0 < t) : deriv (F c) t < 1 := by
  rw [deriv_F]
  linarith only [mul_lt_mul_of_pos_left (slope_lt_one ht) (sub_pos.mpr hc')]

theorem strictly_concave (hc' : c < 1) (ht : 0 < t) : deriv (deriv (F c)) t < 0 := by
  rw [second_F]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hc')
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (radial_pos t)) (f_pos ht))

private lemma cap_lower (ht : 0 < t) : f t / 2 ≤ t * slope t := by
  have h : 1 / 2 ≤ t * (slope t / f t) := by
    rw [ratio ht, le_div_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (f_pos ht)] at h
  linarith

private lemma cap_upper (ht : 0 < t) : t * slope t ≤ f t := by
  have h := ratio_le_one ht
  rwa [← mul_div_assoc, div_le_iff₀ (f_pos ht), one_mul] at h

theorem elasticity_lower (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) :
    1 / 2 ≤ t * deriv (F c) t / F c t := by
  rw [le_div_iff₀ (F_pos hc hc' ht), deriv_F, F]
  linarith only [mul_nonneg hc ht.le,
    mul_le_mul_of_nonneg_left (cap_lower ht) (sub_nonneg.mpr hc'.le)]

theorem elasticity_le_one (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) :
    t * deriv (F c) t / F c t ≤ 1 := by
  rw [div_le_iff₀ (F_pos hc hc' ht), deriv_F, F]
  linarith only [mul_le_mul_of_nonneg_left (cap_upper ht) (sub_nonneg.mpr hc'.le)]

theorem bounds (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) :
    0 < F c t ∧ F c t ≤ t ∧ 0 < deriv (F c) t ∧ deriv (F c) t ≤ 1 ∧
    deriv (deriv (F c)) t < 0 ∧ 1 / 2 ≤ t * deriv (F c) t / F c t :=
  ⟨F_pos hc hc' ht, F_le hc' ht, slope_pos hc hc' t, (slope_lt hc' ht).le,
    strictly_concave hc' ht, elasticity_lower hc hc' ht⟩

private theorem cap_scale_limit : Tendsto (fun t => f t / t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have hq := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h
  apply hq.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.inv_apply, Function.comp_apply, f]
  field_simp

private theorem cap_slope_limit : Tendsto slope atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap_scale_limit
    (Eventually.of_forall fun t => (CapProfile.slope_pos t).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact cap_upper ht)

theorem scale_limit (c : ℝ) : Tendsto (fun t => F c t / t) atTop (𝓝 c) := by
  have h := (cap_scale_limit.const_mul (1 - c)).const_add c
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold F
  field_simp

theorem deriv_limit (c : ℝ) : Tendsto (deriv (F c)) atTop (𝓝 c) := by
  have h := (cap_slope_limit.const_mul (1 - c)).const_add c
  rw [mul_zero, add_zero] at h
  exact h.congr (fun t => (deriv_F c t).symm)

theorem elasticity (hc : 0 < c) :
    Tendsto (fun t => t * deriv (F c) t / F c t) atTop (𝓝 1) := by
  have h := (deriv_limit c).div (scale_limit c) hc.ne'
  rw [div_self hc.ne'] at h
  exact h.congr fun t => by rw [Pi.div_apply, div_div_eq_mul_div, mul_comm]

/-- The linear term cancels. For the curved summand the difference between
the right and left sides is 5 t² f(t) / (2 (1+t²)²). -/
theorem defect (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) :
    F c t - t * deriv (F c) t ≤ -(2*t^2) * deriv (deriv (F c)) t := by
  have hw : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc'.le, sub_le_self _ hc⟩
  have he : t * slope t = ((1 + t ^ 2 / 2) / (1 + t ^ 2)) * f t := by
    rw [← ratio ht, ← mul_div_assoc, div_mul_cancel₀ _ (f_pos ht).ne']
  have h : f t - t * slope t ≤ 2 * t ^ 2 * radial t * f t := by
    rw [he, radial]
    have hf := f_pos ht
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg t) hf.le]
  rw [F, deriv_F, second_F]
  linarith only [mul_le_mul_of_nonneg_left h hw.1]

/-- The factor F/f extends continuously to one at the pole. -/
private def weight (c t : ℝ) : ℝ := c * (1 + t ^ 2) ^ (1 / 4 : ℝ) + (1 - c)

private theorem F_factor (c t : ℝ) : F c t = f t * weight c t := by
  unfold F f weight
  field_simp

private theorem radial_factor (c t : ℝ) :
    -deriv (deriv (F c)) t / F c t = (1 - c) * (-deriv (deriv f) t / f t) / weight c t := by
  rw [F_factor, div_mul_eq_div_div, second_F, deriv_f, (hasDerivAt_slope t).deriv]
  ring

private theorem angular_factor (c t : ℝ) :
    (1 - (deriv (F c) t) ^ 2) / F c t ^ 2 =
    (1 - c) * ((1 + deriv (F c) t) / (1 + slope t)) *
      ((1 - (deriv f t) ^ 2) / f t ^ 2) / weight c t ^ 2 := by
  have h : 1 - (deriv (F c) t) ^ 2 =
      (1 - c) * ((1 + deriv (F c) t) / (1 + slope t)) * (1 - slope t ^ 2) := by
    have hp := CapProfile.slope_pos t
    rw [deriv_F]
    field_simp
    ring
  rw [F_factor, mul_pow, div_mul_eq_div_div, h, deriv_f, mul_div_assoc]

/-- Both curvature quotients have the same positive pole limit for c < 1. -/
theorem center_limits (c : ℝ) :
    Tendsto (fun t => -deriv (deriv (F c)) t / F c t) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - c) * (3 / 2))) ∧
    Tendsto (fun t => (1 - (deriv (F c) t) ^ 2) / F c t ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - c) * (3 / 2))) := by
  have hw : Tendsto (weight c) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (weight c) := by
      unfold weight
      fun_prop (disch := intros; positivity)
    rw [← show weight c 0 = 1 by simp [weight]]
    exact hc.continuousAt.continuousWithinAt
  have hs : Tendsto slope (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← slope_zero]
    exact (hasDerivAt_slope 0).continuousAt.continuousWithinAt
  have hd : Tendsto (deriv (F c)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← deriv_F_zero c]
    exact (hasDerivAt_deriv_F c 0).continuousAt.continuousWithinAt
  obtain ⟨hr, ha⟩ := CapProfile.center_limits
  constructor
  · have h := (hr.const_mul (1 - c)).div hw one_ne_zero
    rw [div_one] at h
    exact h.congr fun t => (radial_factor c t).symm
  · have hk := (hd.const_add 1).div (hs.const_add 1) (by norm_num)
    rw [div_self (by norm_num : (1 : ℝ) + 1 ≠ 0)] at hk
    have h := ((hk.const_mul (1 - c)).mul ha).div (hw.pow 2) (by norm_num)
    rw [mul_one, one_pow, div_one] at h
    exact h.congr fun t => (angular_factor c t).symm

#print axioms smooth_F
#print axioms bounds
#print axioms scale_limit
#print axioms elasticity
#print axioms defect
#print axioms center_limits

end Diameter.Blend
