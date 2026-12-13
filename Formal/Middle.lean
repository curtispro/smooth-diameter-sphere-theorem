import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The round middle and the scale parameter

This file proves the one-variable assertions of Section 5. The data supplied by
the fixed disks are their radius T, boundary warping value F = f(T), outward
slope p = f'(T), and common positive curvature lower bound μ. We write s for
the scale λ. The function poleDistance is a real expression. Its identification
with Riemannian diameter uses the global meridian argument in the manuscript.
-/

noncomputable section

namespace Diameter.Middle

open Real Filter
open scoped Topology

def angle (k a p : ℝ) : ℝ := arctan (p / (k * a))

def span (k a p : ℝ) : ℝ := (2 / k) * angle k a p

def warp (k a p z : ℝ) : ℝ := a * cos (k * z) + (p / k) * sin (k * z)

def slope (k a p z : ℝ) : ℝ := p * cos (k * z) - k * a * sin (k * z)

def poleDistance (T F p k s : ℝ) : ℝ := 2 * s * T + span k (s * F) p

variable {k a p z T F μ s : ℝ}

theorem warp_derivative (hk : 0 < k) (a p z : ℝ) :
    HasDerivAt (warp k a p) (slope k a p z) z := by
  have hd : HasDerivAt (fun t : ℝ => k * t) k z := by
    simpa using (hasDerivAt_id' z).const_mul k
  unfold warp slope
  convert (hd.cos.const_mul a).add (hd.sin.const_mul (p / k)) using 1
  field_simp
  ring

theorem slope_derivative (hk : 0 < k) (a p z : ℝ) :
    HasDerivAt (slope k a p) (-(k ^ 2) * warp k a p z) z := by
  have hd : HasDerivAt (fun t : ℝ => k * t) k z := by
    simpa using (hasDerivAt_id' z).const_mul k
  unfold slope warp
  convert (hd.cos.const_mul p).sub (hd.sin.const_mul (k * a)) using 1
  field_simp
  ring

theorem energy (hk : 0 < k) (a p z : ℝ) :
    slope k a p z ^ 2 + k ^ 2 * warp k a p z ^ 2 = p ^ 2 + k ^ 2 * a ^ 2 := by
  have hw : k * warp k a p z = k * a * cos (k * z) + p * sin (k * z) := by
    unfold warp
    field_simp
  rw [← mul_pow, hw]
  unfold slope
  linear_combination (p ^ 2 + k ^ 2 * a ^ 2) * sin_sq_add_cos_sq (k * z)

theorem span_pos (hk : 0 < k) (ha : 0 < a) (hp : 0 < p) : 0 < span k a p :=
  mul_pos (div_pos (by norm_num) hk) (arctan_pos.mpr (by positivity))

private theorem full_angle (hk : 0 < k) (a p : ℝ) :
    k * span k a p = 2 * angle k a p := by
  unfold span
  field_simp

private theorem phase_relation (hk : 0 < k) (ha : 0 < a) (p : ℝ) :
    k * a * sin (angle k a p) = p * cos (angle k a p) := by
  have h := tan_arctan (p / (k * a))
  rw [tan_eq_sin_div_cos] at h
  unfold angle
  exact (mul_comm _ _).trans ((div_eq_div_iff (cos_arctan_pos _).ne'
    (mul_pos hk ha).ne').mp h)

theorem warp_phase (hk : 0 < k) (ha : 0 < a) (p z : ℝ) :
    warp k a p z * cos (angle k a p) = a * cos (k * z - angle k a p) := by
  unfold warp
  rw [cos_sub]
  apply mul_left_cancel₀ hk.ne'
  have h : k * (p / k) = p := by field_simp
  linear_combination -sin (k * z) * phase_relation hk ha p +
    sin (k * z) * cos (angle k a p) * h

theorem warp_pos (hk : 0 < k) (ha : 0 < a) (p : ℝ) (hz : 0 ≤ z)
    (hz' : z ≤ span k a p) : 0 < warp k a p z := by
  have h₁ : angle k a p < π / 2 := arctan_lt_pi_div_two _
  have h₂ : k * z ≤ 2 * angle k a p := by
    rw [← full_angle hk]
    exact mul_le_mul_of_nonneg_left hz' hk.le
  have h₃ : 0 < cos (k * z - angle k a p) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hk.le hz], by linarith⟩
  apply (mul_pos_iff_of_pos_right (show 0 < cos (angle k a p) from cos_arctan_pos _)).mp
  rw [warp_phase hk ha]
  exact mul_pos ha h₃

/-- At the second join arclength is directed *towards* the second pole. -/
theorem collar_data (hk : 0 < k) (ha : 0 < a) (p : ℝ) :
    warp k a p 0 = a ∧ slope k a p 0 = p ∧
    warp k a p (span k a p) = a ∧ slope k a p (span k a p) = -p := by
  have hc : 0 < cos (angle k a p) := cos_arctan_pos _
  have he : k * span k a p - angle k a p = angle k a p := by rw [full_angle hk]; ring
  refine ⟨by simp [warp], by simp [slope], ?_, ?_⟩
  · apply mul_right_cancel₀ hc.ne'
    rw [warp_phase hk ha, he]
  · apply mul_right_cancel₀ hc.ne'
    calc
      _ = -(k * a) * sin (k * span k a p - angle k a p) := by
        rw [sin_sub]
        unfold slope
        linear_combination -cos (k * span k a p) * phase_relation hk ha p
      _ = _ := by rw [he, neg_mul, phase_relation hk ha, neg_mul]

private theorem join_derivative {u v : ℝ → ℝ} {c d : ℝ} (he : u c = v c)
    (hl : HasDerivAt u d c) (hr : HasDerivAt v d c) :
    HasDerivAt (fun x => if x ≤ c then u x else v x) d c := by
  let g := fun x => if x ≤ c then u x else v x
  have hl' : HasDerivWithinAt g d (Set.Iic c) c := by
    apply hl.hasDerivWithinAt.congr_of_mem
    · exact fun _ hx => if_pos hx
    · exact Set.mem_Iic.mpr le_rfl
  have hr' : HasDerivWithinAt g d (Set.Ioi c) c := by
    apply hr.hasDerivWithinAt.congr
    · exact fun _ hx => if_neg (not_le.mpr hx)
    · simpa [g] using he
  have h := hl'.union hr'
  rw [Set.Iic_union_Ioi, hasDerivWithinAt_univ] at h
  exact h

/-- The actual piecewise scalar profiles are differentiable at both joins.
The global coordinate z runs from the first join toward the second pole.
This statement precedes, and does not formalize, the mollification step. -/
theorem scaled_joins {f : ℝ → ℝ} (hf : HasDerivAt f p T) (hF : 0 < f T)
    (hk : 0 < k) (hs : 0 < s) :
    let a := s * f T
    let D := span k a p
    HasDerivAt (fun z => if z ≤ 0 then s * f (T + z / s) else warp k a p z) p 0 ∧
    HasDerivAt (fun z => if z ≤ D then warp k a p z else s * f (T + (D - z) / s)) (-p) D := by
  let a := s * f T
  let D := span k a p
  obtain ⟨hw₀, hd₀, hwD, hdD⟩ := collar_data hk (mul_pos hs hF) p
  constructor
  · apply join_derivative
    · simpa [a] using hw₀.symm
    · have h := (((hasDerivAt_id' (0 : ℝ)).div_const s).const_add T)
      exact ((hf.comp_of_eq 0 h (by simp)).const_mul s).congr_deriv (by field_simp)
    · exact (warp_derivative hk a p 0).congr_deriv hd₀
  · apply join_derivative
    · simpa [a, D] using hwD
    · exact (warp_derivative hk a p D).congr_deriv hdD
    · have h := ((((hasDerivAt_id' D).const_sub D).div_const s).const_add T)
      exact ((hf.comp_of_eq D h (by simp)).const_mul s).congr_deriv (by field_simp)

/-- The two scalar warped-product curvature expressions on the closed band. -/
theorem middle_curvature (hk : 1 < k) (ha : 0 < a)
    (hE : p ^ 2 + k ^ 2 * a ^ 2 < 1) (hz : 0 ≤ z) (hz' : z ≤ span k a p) :
    1 < -(deriv (deriv (warp k a p)) z) / warp k a p z ∧
    k ^ 2 < (1 - (deriv (warp k a p) z) ^ 2) / (warp k a p z ^ 2) := by
  have hk₀ : 0 < k := by linarith
  have hw := warp_pos hk₀ ha p hz hz'
  have hd : deriv (warp k a p) = slope k a p :=
    funext fun x => (warp_derivative hk₀ a p x).deriv
  rw [hd, (slope_derivative hk₀ a p z).deriv]
  constructor
  · rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hw.ne']
    nlinarith
  · apply (lt_div_iff₀ (pow_pos hw 2)).mpr
    linarith only [energy hk₀ a p z, hE]

/-- A positive threshold for the explicit choice k = 3/2 in Section 5. -/
def halfScale (μ F p : ℝ) : ℝ :=
  min (√μ) (min (√(1 - p ^ 2) / ((3 / 2) * F))
    (p / ((3 / 2) * F * tan (3 * π / 8))))

private theorem tan_three_eighths_pos : 0 < tan (3 * π / 8) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])

theorem halfScale_pos (hμ : 0 < μ) (hF : 0 < F) (hp : 0 < p) (hp' : p < 1) :
    0 < halfScale μ F p := by
  have h : 0 < 1 - p ^ 2 := by nlinarith
  have ht := tan_three_eighths_pos
  unfold halfScale
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- The three bounds simultaneously control the scaled caps, the energy,
and the middle length. The final inequality concerns the complete radial length. -/
theorem above_half (hF : 0 < F) (hT : 0 < T) (hs : 0 < s)
    (h : s < halfScale μ F p) :
    1 < μ / s ^ 2 ∧ p ^ 2 + (3 / 2 : ℝ) ^ 2 * (s * F) ^ 2 < 1 ∧
    π / 2 < span (3 / 2) (s * F) p ∧
    π / 2 < poleDistance T F p (3 / 2) s := by
  obtain ⟨hcap, hb⟩ := lt_min_iff.mp h
  obtain ⟨hE, hD⟩ := lt_min_iff.mp hb
  have htan := tan_three_eighths_pos
  have hangle : 3 * π / 8 < angle (3 / 2) (s * F) p := by
    have h₁ := (lt_div_iff₀ (by positivity)).mp hD
    have h₂ : tan (3 * π / 8) < p / ((3 / 2) * (s * F)) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      convert h₁ using 1
      ring
    have h₃ := arctan_strictMono h₂
    rw [arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])] at h₃
    exact h₃
  have hspan : π / 2 < span (3 / 2) (s * F) p := by
    unfold span
    linarith
  refine ⟨?_, ?_, hspan, ?_⟩
  · apply (lt_div_iff₀ (by positivity)).mpr
    simpa using (Real.lt_sqrt hs.le).mp hcap
  · have h₁ := (lt_div_iff₀ (by positivity)).mp hE
    have h₂ := (Real.lt_sqrt (by positivity)).mp h₁
    linarith
  · unfold poleDistance
    linarith [mul_pos hs hT]

theorem exists_above_half (hμ : 0 < μ) (hF : 0 < F) (hT : 0 < T)
    (hp : 0 < p) (hp' : p < 1) :
    ∃ s : ℝ, 0 < s ∧ 1 < μ / s ^ 2 ∧
      p ^ 2 + (3 / 2 : ℝ) ^ 2 * (s * F) ^ 2 < 1 ∧
      π / 2 < span (3 / 2) (s * F) p ∧
      π / 2 < poleDistance T F p (3 / 2) s := by
  obtain ⟨s, hs, hs'⟩ := exists_between (halfScale_pos hμ hF hp hp')
  exact ⟨s, hs, above_half hF hT hs hs'⟩

/-- For positive scales the complementary angle removes the singular
denominator. Its continuous extension gives the limit, even for variable k. -/
theorem poleDistance_tendsto {K : ℝ → ℝ} (hK : ContinuousAt K 0) (hk : 0 < K 0)
    (T : ℝ) (hF : 0 < F) (hp : 0 < p) :
    Tendsto (fun s => poleDistance T F p (K s) s) (𝓝[>] 0) (𝓝 (π / K 0)) := by
  let g := fun s : ℝ =>
    2 * s * T + (2 / K s) * (π / 2 - arctan ((K s * (s * F)) / p))
  have hg : ContinuousAt g 0 := by
    unfold g
    have harg : ContinuousAt (fun s => (K s * (s * F)) / p) 0 := by fun_prop
    have hat : ContinuousAt (fun s => arctan ((K s * (s * F)) / p)) 0 :=
      Real.continuous_arctan.continuousAt.comp harg
    fun_prop (disch := positivity)
  have hzero : g 0 = π / K 0 := by
    simp only [g, mul_zero, zero_mul, zero_div, arctan_zero, sub_zero, zero_add]
    ring
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (π / K 0)) := by
    rw [← hzero]
    exact tendsto_nhdsWithin_of_tendsto_nhds hg
  apply hlim.congr'
  have hk' : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < K s :=
    eventually_nhdsWithin_of_eventually_nhds (hK.eventually (eventually_gt_nhds hk))
  filter_upwards [self_mem_nhdsWithin, hk'] with s hs hks
  change 0 < s at hs
  have hangle := arctan_inv_of_pos (show 0 < (K s * (s * F)) / p by positivity)
  rw [inv_div] at hangle
  simp only [poleDistance, span, angle, g, hangle]

theorem fixed_k_limit (hk : 0 < k) (T : ℝ) (hF : 0 < F) (hp : 0 < p) :
    Tendsto (poleDistance T F p k) (𝓝[>] 0) (𝓝 (π / k)) :=
  poleDistance_tendsto (K := fun _ => k) continuousAt_const hk T hF hp

theorem diagonal_limit (T : ℝ) (hF : 0 < F) (hp : 0 < p) :
    Tendsto (fun s => poleDistance T F p (1 + s) s) (𝓝[>] 0) (𝓝 π) := by
  simpa using poleDistance_tendsto (K := fun s => 1 + s) (by fun_prop)
    (by norm_num) T hF hp

/-- On the diagonal k = 1 + s every sufficiently small positive s works.
The strict upper and lower bounds control the error of the real expression. -/
theorem eventually_near_pi (hμ : 0 < μ) (T : ℝ) (hF : 0 < F)
    (hp : 0 < p) (hp' : p < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 1 < 1 + s ∧ 1 + s < 2 ∧
      1 < μ / s ^ 2 ∧ p ^ 2 + (1 + s) ^ 2 * (s * F) ^ 2 < 1 ∧
      π - η < poleDistance T F p (1 + s) s ∧ poleDistance T F p (1 + s) s < π + η := by
  have hlim := diagonal_limit T hF hp
  have hE : ContinuousAt (fun s : ℝ => p ^ 2 + (1 + s) ^ 2 * (s * F) ^ 2) 0 := by
    fun_prop
  have hE₀ : p ^ 2 + (1 + (0 : ℝ)) ^ 2 * (0 * F) ^ 2 < 1 := by
    simp [abs_of_pos hp, hp']
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s < 1 ∧ s < √μ ∧ p ^ 2 + (1 + s) ^ 2 * (s * F) ^ 2 < 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (eventually_lt_nhds zero_lt_one).and
      ((eventually_lt_nhds (Real.sqrt_pos.2 hμ)).and
        (hE.eventually (eventually_lt_nhds hE₀)))
  filter_upwards [self_mem_nhdsWithin, hbound,
    hlim.eventually (eventually_gt_nhds (show π - η < π by linarith)),
    hlim.eventually (eventually_lt_nhds (show π < π + η by linarith))] with s hs hb hl hu
  change 0 < s at hs
  refine ⟨hs, by linarith, by linarith [hb.1], ?_, hb.2.2, hl, hu⟩
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa using (Real.lt_sqrt hs.le).mp hb.2.1

theorem exists_near_pi (hμ : 0 < μ) (T : ℝ) (hF : 0 < F)
    (hp : 0 < p) (hp' : p < 1) {η : ℝ} (hη : 0 < η) :
    ∃ k s : ℝ, 1 < k ∧ k < 2 ∧ 0 < s ∧ 1 < μ / s ^ 2 ∧
      p ^ 2 + k ^ 2 * (s * F) ^ 2 < 1 ∧ π - η < poleDistance T F p k s ∧
      poleDistance T F p k s < π + η := by
  obtain ⟨s, hs, hk, hk', h⟩ := (eventually_near_pi hμ T hF hp hp' hη).exists
  exact ⟨1 + s, s, hk, hk', hs, h⟩

/-- A two-stage choice also puts the expression strictly below π. We can
make the middle alone longer than π - η, and take s smaller than any
prescribed positive bound b. This uses no global curvature comparison. -/
theorem exists_from_below (hμ : 0 < μ) (hT : 0 < T) (hF : 0 < F)
    (hp : 0 < p) (hp' : p < 1) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ k s : ℝ, 1 < k ∧ k < 2 ∧ 0 < s ∧ s < b ∧ 1 < μ / s ^ 2 ∧
      p ^ 2 + k ^ 2 * (s * F) ^ 2 < 1 ∧ π - η < span k (s * F) p ∧
      π - η < poleDistance T F p k s ∧ poleDistance T F p k s < π := by
  have hk_good : ∀ᶠ k in 𝓝[>] (1 : ℝ), 1 < k ∧ k < 2 ∧ π - η < π / k := by
    have hc : ContinuousAt (fun k : ℝ => π / k) 1 := by fun_prop (disch := norm_num)
    have hπ : π - η < π / 1 := by linarith
    exact (show ∀ᶠ k in 𝓝[>] (1 : ℝ), 1 < k from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)).and
          (hc.eventually (eventually_gt_nhds hπ))))
  obtain ⟨k, hk, hk', hl⟩ := hk_good.exists
  have hk₀ : 0 < k := by linarith
  have hu : π / k < π := (div_lt_iff₀ hk₀).mpr (lt_mul_of_one_lt_right pi_pos hk)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s < b ∧ s < √μ ∧ s < √(1 - p ^ 2) / (k * F) := by
    have hpos : 0 < 1 - p ^ 2 := by nlinarith
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (eventually_lt_nhds hb).and ((eventually_lt_nhds (Real.sqrt_pos.mpr hμ)).and
      (eventually_lt_nhds (by positivity)))
  have hs_good : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < b ∧ 1 < μ / s ^ 2 ∧
      p ^ 2 + k ^ 2 * (s * F) ^ 2 < 1 ∧ π - η < span k (s * F) p ∧
      π - η < poleDistance T F p k s ∧ poleDistance T F p k s < π := by
    filter_upwards [self_mem_nhdsWithin, hsmall,
      (fixed_k_limit hk₀ 0 hF hp).eventually (eventually_gt_nhds hl),
      (fixed_k_limit hk₀ T hF hp).eventually (eventually_lt_nhds hu)] with s hs h hL hU
    change 0 < s at hs
    have hmid : π - η < span k (s * F) p := by simpa [poleDistance] using hL
    refine ⟨hs, h.1, ?_, ?_, hmid, ?_, hU⟩
    · apply (lt_div_iff₀ (by positivity)).mpr
      simpa using (Real.lt_sqrt hs.le).mp h.2.1
    · have h₁ := (lt_div_iff₀ (by positivity)).mp h.2.2
      have h₂ := (Real.lt_sqrt (by positivity)).mp h₁
      linarith
    · unfold poleDistance
      linarith [mul_pos hs hT]
  obtain ⟨s, hs⟩ := hs_good.exists
  exact ⟨k, s, hk, hk', hs⟩

#print axioms collar_data
#print axioms scaled_joins
#print axioms middle_curvature
#print axioms exists_above_half
#print axioms fixed_k_limit
#print axioms diagonal_limit
#print axioms exists_near_pi
#print axioms exists_from_below

end Diameter.Middle
