import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Scalar comparison for the northern profile, §§3.3–3.4

Here m = sin R, C bounds the derivative of the cutoff and cos R = 1/2.
We separate the ODE and the pointwise consequences of the cutoff from
the geometric interpretation of the two scalar loss inequalities.
-/
noncomputable section
namespace Diameter.North

variable {A m C δ ℓ ε r d F w : ℝ}

def slope (δ F : ℝ) : ℝ := Real.exp (-(F ^ 2 / (2 * δ ^ 2)))

def radial (δ F : ℝ) : ℝ := Real.exp (-(F ^ 2 / δ ^ 2)) / δ ^ 2

def rim (ε A : ℝ) : ℝ := Real.sqrt ε * Real.exp (ε * A / 4)

def speed (ε A m : ℝ) : ℝ := rim ε A * ε * A * m / 2

/-- A global estimate by the quadratic term of the real exponential. -/
theorem sinh_numerator (z : ℝ) :
    z ^ 3 / 2 ≤ Real.exp (z ^ 2 / 2) - Real.exp (-(z ^ 2 / 2)) := by
  have hx : 0 ≤ z ^ 2 / 2 := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hx
  have hk := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith only [h, hk, sq_nonneg (z * (z - 2))]

/-- The constant c₀ in the text may be taken to be 1/2. -/
theorem uniform_sinh {z : ℝ} (hz : 0 < z) :
    1 / 2 ≤ 2 * Real.sinh (z ^ 2 / 2) / z ^ 3 := by
  rw [Real.sinh_eq, le_div_iff₀ (by positivity : 0 < z ^ 3)]
  linarith only [sinh_numerator z]

theorem slope_pos (δ F : ℝ) : 0 < slope δ F := Real.exp_pos _

theorem slope_lt_one (hδ : 0 < δ) (hF : 0 < F) : slope δ F < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

theorem slope_sq (δ F : ℝ) :
    slope δ F ^ 2 = Real.exp (-(F ^ 2 / δ ^ 2)) := by
  rw [slope, sq, ← Real.exp_add]
  congr 1
  ring

/-- Differentiating the ODE gives F'' = -F times the radial coefficient. -/
theorem ode_derivative {f : ℝ → ℝ} {s : ℝ}
    (h : HasDerivAt f (slope δ (f s)) s) :
    HasDerivAt (fun x => slope δ (f x)) (-(f s) * radial δ (f s)) s := by
  refine ((((h.pow 2).div_const (2 * δ ^ 2)).neg).exp).congr_deriv ?_
  unfold radial
  rw [← slope_sq]
  change slope δ (f s) * _ = _
  ring

theorem angular_ratio (hδ : 0 < δ) (hF : 0 < F) :
    1 / (2 * δ ^ 3) ≤ (1 - slope δ F ^ 2) / (F ^ 3 * slope δ F) := by
  have hp := slope_pos δ F
  have hid : Real.exp ((F / δ) ^ 2 / 2) * slope δ F = 1 := by
    rw [slope, ← Real.exp_add, show (F / δ) ^ 2 / 2 + -(F ^ 2 / (2 * δ ^ 2)) = 0 by ring,
      Real.exp_zero]
  have hz := div_pos hF hδ
  have hbase := uniform_sinh hz
  rw [Real.sinh_eq, le_div_iff₀ (by positivity : 0 < (F / δ) ^ 3)] at hbase
  have h := mul_le_mul_of_nonneg_right hbase hp.le
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [show Real.exp (-((F / δ) ^ 2 / 2)) = slope δ F by unfold slope; congr 1; ring,
    sub_mul, hid, ← sq] at h
  rw [le_div_iff₀ (by positivity : 0 < F ^ 3 * slope δ F)]
  convert h using 1
  ring

/-- The choice of δ precedes the choice of ε and of the northern length. -/
theorem choose_delta (hA : 0 < A) (hm : 0 < m) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < m / 2 ∧ δ ^ 3 ≤ 1 / (128 * A * m * (1 + C)) := by
  obtain ⟨x, hx, h⟩ := exists_between (show (0 : ℝ) <
    min (m / 2) (min 1 (1 / (128 * A * m * (1 + C)))) by positivity)
  obtain ⟨hx1, hx2⟩ := lt_min_iff.mp h
  obtain ⟨hx3, hx4⟩ := lt_min_iff.mp hx2
  exact ⟨x, hx, hx1, (pow_le_of_le_one hx.le hx3.le (by decide)).trans hx4.le⟩

/-- The two numerical margins required on the north. -/
theorem margins (hA : 0 < A) (hm : 0 < m) (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : δ ^ 3 ≤ 1 / (128 * A * m * (1 + C))) :
    32 * A * m < 1 / (2 * δ ^ 3) ∧
    4 * A * m * δ * C < Real.exp (-(1 / 4)) / δ ^ 2 := by
  rw [le_div_iff₀ (by positivity : 0 < 128 * A * m * (1 + C))] at h
  have ha : 0 ≤ δ ^ 3 * A * m := by positivity
  have hb : 0 ≤ δ ^ 3 * A * m * C := by positivity
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * δ ^ 3)]
    linarith only [h, hb]
  · rw [lt_div_iff₀ (by positivity : 0 < δ ^ 2)]
    linarith only [h, ha, Real.add_one_le_exp (-(1 / 4))]

/-- Once the length is fixed we can use an arbitrary positive southern threshold. -/
theorem choose_epsilon {cap : ℝ} (hc : 0 < cap) (hA : 0 < A) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < cap ∧ ε < 1 ∧ ε * A < 1 ∧ ε * A * m * ℓ < 1 := by
  obtain ⟨e, he, h⟩ := exists_between (show (0 : ℝ) <
    min cap (min 1 (min (1 / A) (1 / (A * m * ℓ)))) by positivity)
  obtain ⟨hc', h'⟩ := lt_min_iff.mp h
  obtain ⟨he1, h''⟩ := lt_min_iff.mp h'
  obtain ⟨h1, h2⟩ := lt_min_iff.mp h''
  rw [lt_div_iff₀ (by positivity : 0 < A * m * ℓ)] at h2
  exact ⟨e, he, hc', he1, (lt_div_iff₀ hA).mp h1, by linarith only [h2]⟩

theorem rim_pos (he : 0 < ε) (A : ℝ) : 0 < rim ε A := by unfold rim; positivity

theorem rim_bounds (he : 0 < ε) (h1 : ε < 1) (hA : 0 < A) (heA : ε * A < 1) :
    ε ≤ rim ε A ^ 2 ∧ rim ε A ≤ 4 / 3 := by
  unfold rim
  have he' : 0 ≤ ε * A / 4 := by positivity
  constructor
  · calc
      ε = Real.sqrt ε ^ 2 := (Real.sq_sqrt he.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp_iff.mpr he')) _
  · have hb : Real.exp (ε * A / 4) ≤ 4 / 3 := by
      calc
        Real.exp (ε * A / 4) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / (1 - 1 / 4) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ 1 * (4 / 3 : ℝ) := mul_le_mul (Real.sqrt_le_one.mpr h1.le) hb
        (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _

theorem speed_bounds (he : 0 < ε) (h1 : ε < 1) (hA : 0 < A) (heA : ε * A < 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (hlen : ε * A * m * ℓ < 1) :
    0 < speed ε A m ∧ speed ε A m < 1 ∧ speed ε A m * ℓ < rim ε A / 2 := by
  have hp := rim_pos he A
  have hu := (rim_bounds he h1 hA heA).2
  unfold speed
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ = rim ε A * (ε * A) * m / 2 := by ring
      _ ≤ 4 / 3 * 1 * 1 / 2 := by gcongr
      _ < (1 : ℝ) := by norm_num
  · linarith only [mul_lt_mul_of_pos_left hlen hp]

/-- I is the integral of a cutoff with values in [0,1] over a subinterval. -/
theorem radius_bounds {I : ℝ} (he : 0 < ε) (h1 : ε < 1) (hA : 0 < A) (heA : ε * A < 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (hlen : ε * A * m * ℓ < 1)
    (hI : 0 ≤ I) (hI' : I ≤ ℓ) (hr : r = rim ε A - speed ε A m * I) :
    0 < r ∧ rim ε A / 2 ≤ r ∧ r ≤ rim ε A ∧ speed ε A m / r ^ 3 ≤ 4 * A * m := by
  have hp := rim_pos he A
  have hl := (rim_bounds he h1 hA heA).1
  obtain ⟨hd, _, hlen'⟩ := speed_bounds he h1 hA heA hm hm1 hlen
  have hlower : rim ε A / 2 ≤ r := by
    linarith only [hr, hlen', mul_le_mul_of_nonneg_left hI' hd.le]
  have hpos : 0 < r := by linarith only [hp, hlower]
  refine ⟨hpos, hlower, by linarith only [hr, mul_nonneg hd.le hI], ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < r ^ 3)]
  calc
    speed ε A m = rim ε A * ε * A * m / 2 := rfl
    _ ≤ rim ε A * (rim ε A ^ 2) * A * m / 2 := by gcongr
    _ = 4 * A * m * (rim ε A / 2) ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- The full angular comparison where the slope is positive.
Here w denotes r', and the hypotheses apply also to the northern seam limit. -/
theorem angular_loss (hδ : 0 < δ) (hF : 0 < F) (hr : 0 < r)
    (hw : 0 ≤ w) (hwd : w ≤ d) (hd : d / r ^ 3 ≤ 4 * A * m)
    (hnum : 32 * A * m < 1 / (2 * δ ^ 3)) :
    8 * F * max (slope δ F * w) 0 / r ^ 3 < (1 - slope δ F ^ 2) / F ^ 2 := by
  have hp := slope_pos δ F
  rw [max_eq_left (mul_nonneg hp.le hw)]
  have hcmp : 8 * (w / r ^ 3) < (1 - slope δ F ^ 2) / (F ^ 3 * slope δ F) := by
    have h := (div_le_div_of_nonneg_right hwd (by positivity : 0 ≤ r ^ 3)).trans hd
    exact lt_of_le_of_lt (by linarith only [h] : 8 * (w / r ^ 3) ≤ 32 * A * m)
      (hnum.trans_le (angular_ratio hδ hF))
  convert mul_lt_mul_of_pos_left hcmp (mul_pos hF hp) using 1 <;> field_simp

/-- Inside the support of the second derivative of r, F is at most δ/2. -/
theorem radial_lower (hδ : 0 < δ) (hF : 0 ≤ F) (hs : F ≤ δ / 2) :
    Real.exp (-(1 / 4)) / δ ^ 2 ≤ radial δ F := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
  rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by positivity : 0 < δ ^ 2)]
  linarith only [pow_le_pow_left₀ hF hs 2]

/-- The full radial comparison. q denotes r''. -/
theorem radial_loss {q : ℝ} (hδ : 0 < δ) (hF : 0 < F) (hr : 0 < r)
    (hC : 0 ≤ C) (hd : 0 < d) (hdr : d / r ^ 3 ≤ 4 * A * m)
    (hsupp : q = 0 ∨ (F ≤ δ / 2 ∧ q ≤ d / δ * C))
    (hnum : 4 * A * m * δ * C < Real.exp (-(1 / 4)) / δ ^ 2) :
    4 * F ^ 2 * max q 0 / r ^ 3 < radial δ F := by
  rcases hsupp with hq | ⟨hs, hq⟩
  · have hrad : 0 < radial δ F := by unfold radial; positivity
    simpa [hq] using hrad
  · have hmax : max q 0 ≤ d / δ * C := max_le hq (by positivity)
    calc
      _ ≤ 4 * (δ / 2) ^ 2 * (d / δ * C) / r ^ 3 := by gcongr
      _ = (d / r ^ 3) * δ * C := by field_simp; ring
      _ ≤ 4 * A * m * δ * C := by gcongr
      _ < Real.exp (-(1 / 4)) / δ ^ 2 := hnum
      _ ≤ _ := radial_lower hδ hF.le hs

/-- The comparisons together, using the value, integral and derivative of the cutoff.
The support assumption uses F ≤ s on the transition interval. -/
theorem north_test {I z z' : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hm1 : m ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsmall : δ ^ 3 ≤ 1 / (128 * A * m * (1 + C)))
    (he : 0 < ε) (h1 : ε < 1) (heA : ε * A < 1) (hlen : ε * A * m * ℓ < 1)
    (hF : 0 < F) (hI : 0 ≤ I) (hI' : I ≤ ℓ)
    (hr : r = rim ε A - speed ε A m * I) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hsupp : z' = 0 ∨ (F ≤ δ / 2 ∧ z' ≤ C)) :
    let v := slope δ F
    let w := speed ε A m * z
    let q := speed ε A m / δ * z'
    0 < r ∧ 4 * F ^ 2 * max q 0 / r ^ 3 < radial δ F ∧
      8 * F * max (v * w) 0 / r ^ 3 < (1 - v ^ 2) / F ^ 2 ∧ |w| < 1 := by
  obtain ⟨ha, hb⟩ := margins hA hm hC hδ hsmall
  obtain ⟨hd, hd1, _⟩ := speed_bounds he h1 hA heA hm hm1 hlen
  obtain ⟨hr0, _, _, hdr⟩ := radius_bounds he h1 hA heA hm hm1 hlen hI hI' hr
  have hw := mul_nonneg hd.le hz
  have hwd := mul_le_of_le_one_right hd.le hz'
  refine ⟨hr0, radial_loss hδ hF hr0 hC hd hdr ?_ hb,
    angular_loss hδ hF hr0 hw hwd hdr ha, ?_⟩
  · rcases hsupp with h | ⟨hs, h⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨hs, mul_le_mul_of_nonneg_left h (div_pos hd hδ).le⟩
  · rw [abs_of_nonneg hw]
    exact hwd.trans_lt hd1

/-- At the join, fixed values F, r, r' pass the angular test for *every*
slope between the southern value -1/2 and the northern value p. -/
theorem seam_angular {p v : ℝ} (hF : 0 < F) (hr : 0 < r) (hd : 0 ≤ d)
    (hlo : -(1 / 2) ≤ v) (hhi : v ≤ p)
    (hnorth : 8 * F * max (p * d) 0 / r ^ 3 < (1 - p ^ 2) / F ^ 2) :
    8 * F * max (v * d) 0 / r ^ 3 < (1 - v ^ 2) / F ^ 2 := by
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hv hd), mul_zero, zero_div]
    exact div_pos (by nlinarith) (by positivity)
  · have hs := pow_le_pow_left₀ hv hhi 2
    calc
      _ ≤ 8 * F * max (p * d) 0 / r ^ 3 := by gcongr
      _ < (1 - p ^ 2) / F ^ 2 := hnorth
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left hs 1) (sq_nonneg _)

/-- The southern formula for r''/r is strictly negative on the full cap.
Here c = cos ρ and x = sin ρ. -/
theorem southern_concavity {c x : ℝ} (h : 0 < ε * A) (h' : ε * A ≤ 1)
    (hc : 1 / 2 ≤ c) (hx : x ^ 2 ≤ 3 / 4) :
    -(ε * A) / 2 * c + (ε * A) ^ 2 / 4 * x ^ 2 ≤ -(ε * A) / 16 := by
  have hb := mul_le_mul_of_nonneg_left hc h.le
  have hk := mul_le_mul_of_nonneg_left hx (sq_nonneg (ε * A))
  have hp := pow_le_of_le_one (n := 2) h.le h' (by decide)
  linarith only [hb, hk, hp]

end Diameter.North
