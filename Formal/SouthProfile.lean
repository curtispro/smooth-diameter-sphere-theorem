import Formal.Parameters

/-!
# Southern scalar profiles and the common choice of parameters

Write ρ = L − s, with s increasing toward the southern pole. The radius
is a smooth function of the height cos ρ. Its derivatives along a curve
are computed here by differentiation. On a round geodesic the two inputs
for the height are |h'| ≤ speed and h'' = −h speed².

The product-region comparison uses the same `North.LossAt` predicate and
the same constants as the inverse profile. The final parameter statement
retains the curvature-entry hypotheses on the nonproduct region.
-/
noncomputable section
open Real
open scoped ContDiff RealInnerProductSpace

namespace Diameter.SouthProfile

def R : ℝ := π / 3

def m : ℝ := sin R

def F (L s : ℝ) : ℝ := sin (L - s)

def height (L s : ℝ) : ℝ := cos (L - s)

def radius (ε A : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  √ε * exp (ε * A * h s / 2)

def r (ε A L : ℝ) : ℝ → ℝ := radius ε A (height L)

variable {ε A L s δ v : ℝ} {h : ℝ → ℝ}

theorem R_pos : 0 < R := by unfold R; positivity
theorem R_lt : R < π := by unfold R; linarith [pi_pos]
theorem m_pos : 0 < m := sin_pos_of_pos_of_lt_pi R_pos R_lt
theorem m_le : m ≤ 1 := sin_le_one _
theorem cos_R : cos R = 1 / 2 := cos_pi_div_three

theorem height_bounds (hρ : L - s ∈ Set.Icc 0 R) :
    1 / 2 ≤ height L s ∧ height L s ≤ 1 :=
  ⟨cos_R ▸ cos_le_cos_of_nonneg_of_le_pi hρ.1 R_lt.le hρ.2, cos_le_one _⟩

theorem F_pos (hρ : L - s ∈ Set.Ioc 0 R) : 0 < F L s :=
  sin_pos_of_pos_of_lt_pi hρ.1 (hρ.2.trans_lt R_lt)

theorem radius_pos (he : 0 < ε) (A : ℝ) (h : ℝ → ℝ) (s : ℝ) : 0 < radius ε A h s := by
  unfold radius
  positivity

theorem r_pos (he : 0 < ε) (A L s : ℝ) : 0 < r ε A L s :=
  radius_pos he _ _ _

theorem smooth_F (L : ℝ) : ContDiff ℝ ∞ (F L) := by unfold F; fun_prop

theorem smooth_r (ε A L : ℝ) : ContDiff ℝ ∞ (r ε A L) := by
  unfold r radius height
  fun_prop

/-- All derivatives use the coordinate directed from north to south. -/
theorem hasDerivAt_F (L s : ℝ) : HasDerivAt (F L) (-height L s) s := by
  refine ((hasDerivAt_id' s).const_sub L).sin.congr_deriv ?_
  simp [height]

theorem hasDerivAt_height (L s : ℝ) : HasDerivAt (height L) (F L s) s := by
  refine ((hasDerivAt_id' s).const_sub L).cos.congr_deriv ?_
  simp [F]

theorem deriv_F (L s : ℝ) : deriv (F L) s = -height L s :=
  (hasDerivAt_F L s).deriv

theorem deriv_height (L s : ℝ) : deriv (height L) s = F L s :=
  (hasDerivAt_height L s).deriv

theorem second_F (L s : ℝ) : deriv (deriv (F L)) s = -F L s := by
  rw [show deriv (F L) = fun u => -height L u from funext (deriv_F L)]
  exact (hasDerivAt_height L s).neg.deriv

theorem height_diff (L : ℝ) : Differentiable ℝ (height L) :=
  fun s => (hasDerivAt_height L s).differentiableAt

theorem radius_first (ε A : ℝ) (hh : Differentiable ℝ h) (s : ℝ) :
    HasDerivAt (radius ε A h) (radius ε A h s * (ε*A/2 * deriv h s)) s := by
  refine (((((hh s).hasDerivAt.const_mul (ε*A)).div_const 2).exp).const_mul (√ε)).congr_deriv ?_
  unfold radius
  ring

theorem radius_second (ε A : ℝ) (hh : Differentiable ℝ h)
    (h₂ : DifferentiableAt ℝ (deriv h) s) :
    HasDerivAt (deriv (radius ε A h))
      (radius ε A h s * (ε*A/2 * deriv (deriv h) s + (ε*A/2 * deriv h s)^2)) s := by
  rw [show deriv (radius ε A h) = fun u => radius ε A h u * (ε*A/2 * deriv h u)
    from funext fun u => (radius_first ε A hh u).deriv]
  refine ((radius_first ε A hh s).fun_mul (h₂.hasDerivAt.const_mul (ε*A/2))).congr_deriv ?_
  ring

theorem deriv_r (ε A L s : ℝ) :
    deriv (r ε A L) s = r ε A L s * (ε*A/2 * F L s) := by
  rw [r, (radius_first ε A (height_diff L) s).deriv, deriv_height]

theorem second_r (ε A L s : ℝ) :
    deriv (deriv (r ε A L)) s =
      r ε A L s * (-(ε*A)/2 * height L s + (ε*A)^2/4 * F L s ^ 2) := by
  have hh : DifferentiableAt ℝ (deriv (height L)) s := by
    rw [show deriv (height L) = F L from funext (deriv_height L)]
    exact (hasDerivAt_F L s).differentiableAt
  rw [r, (radius_second ε A (height_diff L) hh).deriv,
    show deriv (height L) = F L from funext (deriv_height L), deriv_F]
  ring

theorem r_sq (he : 0 < ε) (A L s : ℝ) :
    (r ε A L s)^2 = ε * exp (ε*A*height L s) := by
  rw [r, radius, mul_pow, Real.sq_sqrt he.le, sq, ← Real.exp_add, add_halves]

theorem pole (ε A L : ℝ) :
    F L L = 0 ∧ deriv (F L) L = -1 ∧ deriv (r ε A L) L = 0 ∧
    (∀ t : ℝ, F L (L+t) = -F L (L-t)) ∧
    (∀ t : ℝ, r ε A L (L+t) = r ε A L (L-t)) := by
  rw [deriv_F, deriv_r]
  simp [F, r, radius, height]

/-- The seam angular value agrees but the slope has a downward jump.
Both the fiber value and its first derivative agree. -/
theorem seam (ℓ ε A : ℝ) :
    F (ℓ+R) ℓ = m ∧ deriv (F (ℓ+R)) ℓ = -(1/2) ∧
    r ε A (ℓ+R) ℓ = North.rim ε A ∧
    deriv (r ε A (ℓ+R)) ℓ = North.speed ε A m := by
  have hf : F (ℓ+R) ℓ = m := by simp [F, m]
  have hh : height (ℓ+R) ℓ = 1 / 2 := by simp [height, cos_R]
  have hr : r ε A (ℓ+R) ℓ = North.rim ε A := by
    unfold r radius North.rim
    rw [hh, show ε * A * (1 / 2) / 2 = ε * A / 4 by ring]
  refine ⟨hf, by rw [deriv_F, hh], hr, ?_⟩
  rw [deriv_r, hr, hf, North.speed]
  ring

theorem matching (ε A : ℝ) (hd : 0 < δ) (hd' : δ < m/2) :
    let ℓ := North.length δ m
    let L := ℓ + R
    North.profile δ ℓ = F L ℓ ∧
    deriv (F L) ℓ < deriv (North.profile δ) ℓ ∧
    North.fiberRadius δ ε A m ℓ = r ε A L ℓ ∧
    deriv (North.fiberRadius δ ε A m) ℓ = deriv (r ε A L) ℓ := by
  obtain ⟨hf, hf', hr, hr'⟩ := seam (North.length δ m) ε A
  obtain ⟨hn, hn'⟩ := North.seam δ m
  obtain ⟨hb, hb'⟩ := North.fiber_seam (ε := ε) (A := A) hd hd'
  exact ⟨hn.trans hf.symm, by rw [hf', hn']; linarith [North.slope_pos δ m],
    hb.trans hr.symm, hb'.trans hr'.symm⟩

/-! ## Estimates on the closed cap -/

theorem F_nonneg (hρ : L - s ∈ Set.Icc 0 R) : 0 ≤ F L s :=
  sin_nonneg_of_nonneg_of_le_pi hρ.1 (hρ.2.trans R_lt.le)

theorem deriv_F_neg (hρ : L - s ∈ Set.Icc 0 R) : deriv (F L) s < 0 := by
  rw [deriv_F]
  linarith [(height_bounds hρ).1]

theorem deriv_r_nonneg (he : 0 < ε) (hA : 0 < A) (hρ : L - s ∈ Set.Icc 0 R) :
    0 ≤ deriv (r ε A L) s := by
  rw [deriv_r]
  exact mul_nonneg (r_pos he A L s).le (mul_nonneg (by positivity) (F_nonneg hρ))

theorem second_r_neg (he : 0 < ε) (hA : 0 < A) (heA : ε*A < 1/4)
    (hρ : L - s ∈ Set.Icc 0 R) : deriv (deriv (r ε A L)) s < 0 := by
  have hc := (height_bounds hρ).1
  have hsq : F L s ^ 2 ≤ 3 / 4 := by
    have hh : F L s ^ 2 + height L s ^ 2 = 1 := sin_sq_add_cos_sq _
    nlinarith
  rw [second_r]
  exact mul_neg_of_pos_of_neg (r_pos he A L s) <|
    lt_of_le_of_lt (North.southern_concavity (mul_pos he hA) (by linarith) hc hsq)
      (by have := mul_pos he hA; linarith)

theorem radius_bounds (he : 0 < ε) (hA : 0 < A) (heA : ε*A < 1/4)
    (hρ : L - s ∈ Set.Icc 0 R) :
    ε ≤ r ε A L s ^ 2 ∧ r ε A L s ^ 2 ≤ 4/3 * ε ∧ r ε A L s ≤ 4/3 * √ε := by
  obtain ⟨hh, hh'⟩ := height_bounds hρ
  have ha := mul_pos he hA
  have hx : 0 ≤ ε*A*height L s := mul_nonneg ha.le (by linarith)
  have hu : ε*A*height L s ≤ 1/4 := (mul_le_of_le_one_right ha.le hh').trans heA.le
  have heq : exp (ε*A*height L s) ≤ 4/3 := by
    calc
      _ ≤ exp (1/4) := Real.exp_le_exp.mpr hu
      _ ≤ 1 / (1 - 1/4) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hs : r ε A L s ^ 2 ≤ 4/3 * ε := by
    rw [r_sq he, mul_comm (4/3 : ℝ)]
    exact mul_le_mul_of_nonneg_left heq he.le
  refine ⟨?_, hs, ?_⟩
  · rw [r_sq he]
    exact le_mul_of_one_le_right he.le (Real.one_le_exp_iff.mpr hx)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt he.le]
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) he.le)

theorem deriv_r_lt_one (he : 0 < ε) (hA : 0 < A) (he' : ε < 1/4) (heA : ε*A < 1/4)
    (hρ : L - s ∈ Set.Icc 0 R) : deriv (r ε A L) s < 1 := by
  have hs := (radius_bounds he hA heA hρ).2.2
  have hroot : √ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hr : r ε A L s ≤ 4/3 := by linarith
  have hf : ε*A/2 * F L s ≤ 1/8 :=
    (mul_le_of_le_one_right (by positivity) (sin_le_one (L-s))).trans (by linarith)
  have hfp := mul_nonneg (by positivity : 0 ≤ ε*A/2) (F_nonneg hρ)
  rw [deriv_r]
  exact lt_of_le_of_lt (mul_le_mul hr hf hfp (by norm_num)) (by norm_num)

/-- In the product metric both positive-part losses vanish, including at
the seam on the southern side. -/
theorem loss (he : 0 < ε) (hA : 0 < A) (he' : ε < 1/4) (heA : ε*A < 1/4)
    (hρ : L - s ∈ Set.Ioc 0 R) : North.LossAt (F L) (r ε A L) s := by
  have hh : L - s ∈ Set.Icc 0 R := ⟨hρ.1.le,hρ.2⟩
  have hf := F_pos hρ
  have hr := deriv_r_nonneg he hA hh
  have hn := second_r_neg he hA heA hh
  have hm := mul_nonpos_of_nonpos_of_nonneg (deriv_F_neg hh).le hr
  refine ⟨hf, r_pos he A L s, ?_, ?_, ?_⟩
  · rw [max_eq_right hn.le, mul_zero, zero_div, second_F, neg_neg, div_self hf.ne']
    exact zero_lt_one
  · have hu : 1 - (deriv (F L) s)^2 = (F L s)^2 := by
      rw [deriv_F, neg_sq]
      exact sub_eq_of_eq_add (cos_sq_add_sin_sq (L-s) |>.symm.trans (add_comm _ _))
    rw [max_eq_right hm, mul_zero, zero_div, hu, div_self (by positivity)]
    exact zero_lt_one
  · rw [abs_of_nonneg hr]
    exact deriv_r_lt_one he hA he' heA hh

/-- The one-sided fiber speed decreases from its seam value to zero.
This also bounds compositions of the speed with a map into the cap. -/
theorem slope_decreasing (he : 0 < ε) (hA : 0 < A) (heA : ε*A < 1/4) (ℓ : ℝ) :
    StrictAntiOn (deriv (r ε A (ℓ+R))) (Set.Icc ℓ (ℓ+R)) := by
  have hc := (contDiff_infty_iff_deriv.mp (smooth_r ε A (ℓ+R))).2.continuous
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn ?_
  intro x hx
  have hx' := interior_subset hx
  exact second_r_neg he hA heA ⟨sub_nonneg.mpr hx'.2, by linarith only [hx'.1]⟩

theorem southern_speed_bounds (he : 0 < ε) (hA : 0 < A) (heA : ε*A < 1/4)
    {ℓ : ℝ} (hs : s ∈ Set.Icc ℓ (ℓ+R)) :
    0 ≤ deriv (r ε A (ℓ+R)) s ∧ deriv (r ε A (ℓ+R)) s ≤ North.speed ε A m := by
  have hl : ℓ ∈ Set.Icc ℓ (ℓ+R) := ⟨le_rfl, le_add_of_nonneg_right R_pos.le⟩
  rw [← (seam ℓ ε A).2.2.2]
  exact ⟨deriv_r_nonneg he hA ⟨sub_nonneg.mpr hs.2, by linarith only [hs.1]⟩,
    (slope_decreasing he hA heA ℓ).antitoneOn hl hs hs.1⟩

/-! ## Logarithmic derivative and Hessian on the round cap -/

/-- Along a constant-speed geodesic the first ratio is θ evaluated on
the velocity, and the second is minus Hess r/r on that velocity twice.
The Hessian input for the height is just the equation h'' = −h v². -/
theorem geodesic_formula (he : 0 < ε) (A : ℝ) (hh : Differentiable ℝ h)
    (h₂ : DifferentiableAt ℝ (deriv h) 0)
    (hd : deriv (deriv h) 0 = -h 0 * v^2) :
    deriv (radius ε A h) 0 / radius ε A h 0 = ε*A/2 * deriv h 0 ∧
    -deriv (deriv (radius ε A h)) 0 / radius ε A h 0 =
      ε*A/2 * h 0 * v^2 - (ε*A/2 * deriv h 0)^2 := by
  have hr := (radius_pos he A h 0).ne'
  rw [(radius_first ε A hh 0).deriv, (radius_second ε A hh h₂).deriv, hd,
    mul_div_cancel_left₀ _ hr, neg_div, mul_div_cancel_left₀ _ hr]
  exact ⟨rfl, by ring⟩

theorem geodesic_bounds (he : 0 < ε) (hA : 0 < A) (hh : Differentiable ℝ h)
    (h₂ : DifferentiableAt ℝ (deriv h) 0) (hlo : 1/2 ≤ h 0)
    (hv : |deriv h 0| ≤ v) (hd : deriv (deriv h) 0 = -h 0 * v^2) :
    |deriv (radius ε A h) 0 / radius ε A h 0| ≤ ε*A/2 * v ∧
    ε * (A/4 - ε*A^2/4) * v^2 ≤ -deriv (deriv (radius ε A h)) 0 / radius ε A h 0 := by
  obtain ⟨hθ, hH⟩ := geodesic_formula he A hh h₂ hd
  rw [hθ, hH, abs_mul, abs_of_pos (by positivity : 0 < ε*A/2)]
  refine ⟨mul_le_mul_of_nonneg_left hv (by positivity), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ ε*A/2 * v^2)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h₃
  linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (sq_nonneg (ε*A/2))]

/-- The height of a speed-v great circle, with z its initial height and
w the height component of its unit tangent. -/
def circle (z w v t : ℝ) := z * cos (v*t) + w * sin (v*t)

theorem circle_deriv (z w v t : ℝ) :
    HasDerivAt (circle z w v) (circle (v*w) (-v*z) v t) t := by
  have hd : HasDerivAt (fun x => v*x) v t := by simpa using (hasDerivAt_id' t).const_mul v
  refine ((hd.cos.const_mul z).fun_add (hd.sin.const_mul w)).congr_deriv ?_
  unfold circle
  ring

theorem circle_second (z w v t : ℝ) :
    HasDerivAt (deriv (circle z w v)) (-circle z w v t * v^2) t := by
  rw [show deriv (circle z w v) = circle (v*w) (-v*z) v
    from funext fun x => (circle_deriv z w v x).deriv]
  refine (circle_deriv (v*w) (-v*z) v t).congr_deriv ?_
  unfold circle
  ring

/-- For these explicit curves no Hessian hypothesis remains. -/
theorem circle_bounds (he : 0 < ε) (hA : 0 < A) (hρ : L - s ∈ Set.Icc 0 R)
    (hv : 0 ≤ v) {w : ℝ} (hw : |w| ≤ 1) :
    let g := radius ε A (circle (height L s) w v)
    g 0 = r ε A L s ∧
    |deriv g 0 / g 0| ≤ ε*A/2 * v ∧
    ε * (A/4 - ε*A^2/4) * v^2 ≤ -deriv (deriv g) 0 / g 0 := by
  have hz : circle (height L s) w v 0 = height L s := by simp [circle]
  have hh : Differentiable ℝ (circle (height L s) w v) :=
    fun t => (circle_deriv _ _ _ t).differentiableAt
  have h₂ := circle_second (height L s) w v 0
  refine ⟨by simp only [radius, r, hz],
    geodesic_bounds he hA hh h₂.differentiableAt (by rw [hz]; exact (height_bounds hρ).1)
      ?_ h₂.deriv⟩
  rw [(circle_deriv _ _ _ 0).deriv]
  simpa [circle, abs_mul, abs_of_nonneg hv] using mul_le_of_le_one_right hv hw

/-- Norm of θ in the polar direction. The resulting bound also controls
the coefficient of the sphere-fiber term in the Gauss equation. -/
theorem vertical (he : 0 < ε) (hA : 0 < A) (he' : ε < 1/4) (heA : ε*A < 1/4)
    (hρ : L - s ∈ Set.Icc 0 R) :
    let θ := deriv (r ε A L) s / r ε A L s
    |θ| ≤ ε*A/2 ∧ 1/(2*ε) ≤ 1/(r ε A L s)^2 - θ^2 := by
  have hr := r_pos he A L s
  have ht : |deriv (r ε A L) s / r ε A L s| ≤ ε*A/2 := by
    rw [abs_of_nonneg (div_nonneg (deriv_r_nonneg he hA hρ) hr.le),
      deriv_r, mul_div_cancel_left₀ _ hr.ne']
    exact mul_le_of_le_one_right (by positivity) (sin_le_one _)
  refine ⟨ht, ?_⟩
  have hq := (radius_bounds he hA heA hρ).2.1
  have hi : (3/4)/ε ≤ 1/(r ε A L s)^2 := by
    rw [div_le_div_iff₀ he (by positivity)]
    linarith only [hq]
  have hv : 1/(2*ε)+1 ≤ (3/4)/ε := by
    field_simp
    linarith only [he']
  have hu := pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith : ε*A/2 ≤ 1)) 2
  rw [sq_abs] at hu
  linarith only [hi, hv, hu]

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangential projection of the unit height axis at a unit point p. -/
def grad (z p : E) : E := z - ⟪z,p⟫ • p

theorem grad_sq {z p : E} (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) :
    ‖grad z p‖^2 = 1 - ⟪z,p⟫^2 := by
  rw [grad, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    hz, hp, mul_one, sq_abs]
  ring

/-- For any tangent vector x, including zero, the two coefficients used
in the connection formulas are obtained by differentiating along a
great circle. Here z is the height axis and p the initial point. -/
theorem sphere_coefficients (he : 0 < ε) (hA : 0 < A)
    {z p x : E} (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) (hx : ⟪p,x⟫ = 0) :
    let θ := (ε*A/2) • grad z p
    let g := radius ε A (circle ⟪z,p⟫ (⟪z,x⟫ / ‖x‖) ‖x‖)
    ‖grad z p‖ ≤ 1 ∧ ‖θ‖ ≤ ε*A/2 ∧
    deriv g 0 / g 0 = ⟪θ,x⟫ ∧
    -deriv (deriv g) 0 / g 0 = ε*A/2*⟪z,p⟫*⟪x,x⟫ - ⟪θ,x⟫*⟪θ,x⟫ := by
  have hg : ‖grad z p‖ ≤ 1 := by nlinarith [grad_sq hz hp, sq_nonneg ⟪z,p⟫]
  have hθ : ‖(ε*A/2) • grad z p‖ ≤ ε*A/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε*A/2)]
    exact mul_le_of_le_one_right (by positivity) hg
  let H := circle ⟪z,p⟫ (⟪z,x⟫ / ‖x‖) ‖x‖
  have h0 : H 0 = ⟪z,p⟫ := by simp [H, circle]
  have h1 : deriv H 0 = ⟪z,x⟫ := by
    unfold H
    rw [(circle_deriv _ _ _ 0).deriv]
    by_cases hn : x = 0
    · simp [hn, circle]
    · simpa only [circle, mul_zero, cos_zero, sin_zero, mul_one, add_zero] using
        mul_div_cancel₀ ⟪z,x⟫ (norm_ne_zero_iff.mpr hn)
  have dh : Differentiable ℝ H := fun t => (circle_deriv _ _ _ t).differentiableAt
  have d₂ := circle_second ⟪z,p⟫ (⟪z,x⟫ / ‖x‖) ‖x‖ 0
  obtain ⟨h', h''⟩ := geodesic_formula he A dh d₂.differentiableAt d₂.deriv
  have hi : ⟪(ε*A/2) • grad z p,x⟫ = ε*A/2 * ⟪z,x⟫ := by
    rw [real_inner_smul_left, grad, inner_sub_left, real_inner_smul_left, hx, mul_zero, sub_zero]
  refine ⟨hg, hθ, ?_, ?_⟩
  · rw [hi]
    rw [h1] at h'
    exact h'
  · rw [hi, real_inner_self_eq_norm_sq, ← sq]
    rw [h1, h0] at h''
    exact h''

end Sphere

/-! ## Both profile tests at the same scale -/

open FourFrame

/-- One-sided data at the join together with the two product comparisons.
The joined angular radius itself has unequal derivatives at ℓ. -/
def Caps (δ ε A : ℝ) : Prop :=
  let ℓ := North.length δ m
  let L := ℓ + R
  (∀ s ∈ Set.Ioc (0 : ℝ) ℓ, North.LossAt (North.profile δ) (North.fiberRadius δ ε A m) s) ∧
  (∀ s ∈ Set.Ico ℓ L, North.LossAt (F L) (r ε A L) s) ∧
  North.profile δ ℓ = F L ℓ ∧
  deriv (F L) ℓ < deriv (North.profile δ) ℓ ∧
  North.fiberRadius δ ε A m ℓ = r ε A L ℓ ∧
  deriv (North.fiberRadius δ ε A m) ℓ = deriv (r ε A L) ℓ ∧
  ∀ u : ℝ, deriv (F L) ℓ ≤ u → u ≤ deriv (North.profile δ) ℓ →
    8 * F L ℓ * max (u * deriv (r ε A L) ℓ) 0 / r ε A L ℓ ^ 3 <
      (1-u^2) / F L ℓ ^ 2

/-- The same parameters give both comparisons, the full slope interval,
and the implication from the ten curvature entries on the southern cap.
D and the upper threshold b are allowed to depend on A and δ. -/
theorem simultaneous (C : ℝ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < m/2 ∧ 0 < North.length δ m ∧
    ∀ D b : ℝ, 0 < b → ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
      Caps δ ε A ∧
      ∀ {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V],
        ∀ T : Curv (E × V), Symm T → SouthPlane.Entries T C D (A/4-ε*A^2/4) ε →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ T (x,u) (y,v) := by
  obtain ⟨A, δ, hA, hd, hd', hl, h⟩ := Parameters.northern_and_southern C m_pos m_le
  refine ⟨A, δ, hA, hd, hd', hl, ?_⟩
  intro D b hb
  obtain ⟨ε, he, heb, he', heA, hn, hj, hp⟩ := h D b hb
  refine ⟨ε, he, heb, he', heA, ?_, hp⟩
  obtain ⟨hf, hf', hr, hr'⟩ := matching ε A hd hd'
  refine ⟨hn, ?_, hf, hf', hr, hr', ?_⟩
  · intro s hs
    exact loss he hA he' heA ⟨sub_pos.mpr hs.2, by linarith only [hs.1]⟩
  · obtain ⟨hg, hg', hw, hw'⟩ := seam (North.length δ m) ε A
    rw [hg, hg', hw, hw', (North.seam δ m).2]
    exact hj

#print axioms second_r
#print axioms pole
#print axioms matching
#print axioms loss
#print axioms southern_speed_bounds
#print axioms geodesic_bounds
#print axioms circle_bounds
#print axioms sphere_coefficients
#print axioms vertical
#print axioms simultaneous

end Diameter.SouthProfile
