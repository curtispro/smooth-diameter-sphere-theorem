import Formal.Compression
import Mathlib.Topology.Order.IntermediateValue

/-!
# A midpoint with a two-dimensional kernel

For the actual compressed map, the meridian through quaternion i passes
through the Blakers–Massey data with first coordinate i/2. At this point
the average of the identity and conjugation by the inverse gauge is the
projection of the imaginary quaternions onto the i-axis.
-/

open scoped Quaternion
open NormedSpace Diameter.Blakers Diameter.Compression

noncomputable section
namespace Diameter.Midpoint

def i : ℍ := ⟨0, 1, 0, 0⟩
def j : ℍ := ⟨0, 0, 1, 0⟩
def k : ℍ := ⟨0, 0, 0, 1⟩

theorem norm_i : ‖i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num [i]

def radius : ℝ := Real.pi / 6
def threshold : ℝ := capHeight radius

theorem radius_pos : 0 < radius := by
  unfold radius
  linarith [Real.pi_pos]

theorem radius_lt_pi : radius < Real.pi := by
  unfold radius
  linarith [Real.pi_pos]

theorem threshold_pos : 0 < threshold := capHeight_pos radius_pos radius_lt_pi.le

/-- The meridian `(sin ρ • i, -cos ρ)`. -/
def meridian (ρ : ℝ) : Ambient := polar ρ (i, 0)

theorem meridian_mem (ρ : ℝ) : meridian ρ ∈ sphere := by
  apply polar_mem ρ
  · exact ⟨rfl, by simp [norm_i]⟩
  · rfl

theorem time_one (ρ : ℝ) : (1, meridian ρ) ∈ cylinder :=
  ⟨⟨zero_le_one, le_rfl⟩, meridian_mem ρ⟩

def point (ρ : ℝ) := compress threshold (1, meridian ρ)

theorem point_mem (ρ : ℝ) : point ρ ∈ sphere := compress_maps threshold_pos (time_one ρ)

theorem point_continuous : Continuous point := by
  have h : Continuous meridian := by
    unfold meridian polar
    fun_prop
  exact (smooth_compress threshold_pos).continuousOn.comp_continuous
    (continuous_const.prodMk h) time_one

theorem left_end : point 0 = (0, -1) := by
  have h : height (meridian 0) = 0 := by simp [height, meridian, polar]
  have hh : height (meridian 0) ≤ threshold / 2 := by linarith [threshold_pos]
  rw [point, compress_near_south threshold_pos (meridian_mem 0) hh]
  simp [meridian, polar]

theorem right_end : point radius = (0, 1) := by
  have h : threshold ≤ height (meridian radius) := by
    rw [height, meridian, polar_re _ (by rfl), threshold, capHeight, sub_eq_add_neg]
  exact compress_final threshold_pos h

/-- The compressed meridian stays in the same half-circle. -/
theorem half_circle {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 radius) :
    ∃ u v : ℝ, 0 ≤ u ∧ point ρ = (u • i, v • (1 : ℍ)) := by
  let x : Parameter := (1, meridian ρ)
  let s := weight threshold x
  let d := (Real.sqrt (energy (raw threshold x)))⁻¹
  have hs : s ≤ 1 := (weight_bounds (a := threshold) (time_one ρ)).2
  have hd : 0 ≤ d := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi hρ.1 (hρ.2.trans radius_lt_pi.le)
  refine ⟨d * ((1 - s) * Real.sin ρ), d * ((1 - s) * (-Real.cos ρ) + s),
    mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hs) hh), ?_⟩
  change d • chord s (polar ρ (i, 0)) = _
  simp only [chord, polar, smul_zero, zero_add, Prod.smul_mk, smul_smul, ← add_smul]

/-- The real part of the second coordinate runs from -1 to 1. The
intermediate value theorem requires no monotonicity of the compression. -/
theorem hits_half :
    ∃ ρ ∈ Set.Ioo 0 radius,
      point ρ = ((1 / 2 : ℝ) • i, (-Real.sqrt 3 / 2) • (1 : ℍ)) := by
  let f (ρ : ℝ) := (point ρ).2.re
  have hf : Continuous f := Quaternion.continuous_re.comp point_continuous.snd
  have h₀ : f 0 = -1 := by simp [f, left_end]
  have h₁ : f radius = 1 := by simp [f, right_end]
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hl : f 0 < -Real.sqrt 3 / 2 := by nlinarith
  have hu : -Real.sqrt 3 / 2 < f radius := by linarith [Real.sqrt_nonneg 3]
  obtain ⟨ρ, hρ, h⟩ := intermediate_value_Icc radius_pos.le hf.continuousOn
    (show -Real.sqrt 3 / 2 ∈ Set.Icc (f 0) (f radius) from ⟨hl.le, hu.le⟩)
  have hL : 0 < ρ := lt_of_le_of_ne hρ.1 (by intro e; rw [e, h] at hl; exact lt_irrefl _ hl)
  have hR : ρ < radius := lt_of_le_of_ne hρ.2
    (by intro e; rw [← e, h] at hu; exact lt_irrefl _ hu)
  obtain ⟨u, v, hpos, he⟩ := half_circle hρ
  have hv : v = -Real.sqrt 3 / 2 := by
    simpa [f, he, Quaternion.re_smul] using h
  have hs := (point_mem ρ).2
  rw [he] at hs
  simp only [norm_smul, norm_i, norm_one, mul_one, Real.norm_eq_abs, sq_abs] at hs
  rw [hv] at hs
  have hhalf : u = 1 / 2 := by
    apply (sq_eq_sq₀ hpos (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    nlinarith
  exact ⟨ρ, ⟨hL, hR⟩, by rw [he, hv, hhalf]⟩

theorem exp_quarter_turn :
    exp ℝ (Real.pi • ((1 / 2 : ℝ) • i)) = i := by
  have hp : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hnorm : ‖(Real.pi / 2) • i‖ = Real.pi / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, norm_i, mul_one]
  rw [smul_smul, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Quaternion.exp_of_re_eq_zero _ (by simp [Quaternion.re_smul, i]), hnorm,
    Real.cos_pi_div_two, Real.sin_pi_div_two, smul_smul, div_mul_cancel₀ _ hp.ne']
  simp

theorem blakers_half {v : ℝ} (hv : v ≠ 0) :
    blakers ((1 / 2 : ℝ) • i, v • (1 : ℍ)) = i := by
  have hw := smul_ne_zero hv (one_ne_zero : (1 : ℍ) ≠ 0)
  have hc : (v • (1 : ℍ)) * i = i * (v • (1 : ℍ)) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  simp only [blakers, if_neg hw, exp_quarter_turn, hc, mul_inv_cancel_right₀ hw]

theorem hits_i : ∃ ρ ∈ Set.Ioo 0 radius, beta threshold (1, meridian ρ) = i := by
  obtain ⟨ρ, hρ, h⟩ := hits_half
  refine ⟨ρ, hρ, ?_⟩
  change blakers (point ρ) = i
  rw [h, blakers_half (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith)]

/-- Midpoint of the identity and the inverse adjoint action. -/
def average (q u : ℍ) : ℍ := (1 / 2 : ℝ) • (u + q⁻¹ * u * q)

theorem projection (u : ℍ) (hu : u.re = 0) : average i u = u.imI • i := by
  rw [average, inv_unit norm_i]
  apply Quaternion.ext <;> simp [i, hu]
  ring

theorem independent : LinearIndependent ℝ ![j, k] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa [j, k] using congrArg (fun x : ℍ => x.imJ) h,
    by simpa [j, k] using congrArg (fun x : ℍ => x.imK) h⟩

/-- The rank drop occurs strictly inside the cap of the compressed map. -/
theorem rank_drop :
    ∃ ρ ∈ Set.Ioo 0 (Real.pi / 6),
      let q := beta (capHeight (Real.pi / 6)) (1, meridian ρ)
      q = i ∧ LinearIndependent ℝ ![j, k] ∧ average q j = 0 ∧ average q k = 0 ∧
      (∀ u : ℍ, u.re = 0 → average q u = u.imI • i) := by
  obtain ⟨ρ, hρ, h⟩ := hits_i
  refine ⟨ρ, hρ, h, independent, ?_, ?_, ?_⟩
  · change average (beta threshold (1, meridian ρ)) j = 0
    rw [h, projection j rfl]
    exact zero_smul ℝ i
  · change average (beta threshold (1, meridian ρ)) k = 0
    rw [h, projection k rfl]
    exact zero_smul ℝ i
  · intro u hu
    change average (beta threshold (1, meridian ρ)) u = _
    rw [h, projection u hu]

/-! ## The actual connection evaluated along action curves -/

def orbit (z : Ambient) (u : ℍ) (s : ℝ) : Ambient := act (exp ℝ (s • u)) z

theorem orbit_unit {u : ℍ} (hu : u.re = 0) (s : ℝ) : ‖exp ℝ (s • u)‖ = 1 := by
  simp [Quaternion.norm_exp, Quaternion.re_smul, hu]

theorem orbit_mem {z : Ambient} (hz : z ∈ sphere) {u : ℍ} (hu : u.re = 0) (s : ℝ) :
    orbit z u s ∈ sphere := act_preserves (orbit_unit hu s) hz

theorem exp_derivative (u : ℍ) :
    HasDerivAt (fun s : ℝ => exp ℝ (s • u)) u 0 := by
  simpa using hasDerivAt_exp_smul_const u (0 : ℝ)

theorem conjugate_derivative (w u : ℍ) (hu : u.re = 0) :
    HasDerivAt (fun s : ℝ => exp ℝ (s • u) * w * star (exp ℝ (s • u)))
      (u * w - w * u) 0 := by
  have h := ((exp_derivative u).mul_const w).fun_mul (exp_derivative (-u))
  simpa [star_exp, Quaternion.star_smul, Quaternion.star_eq_neg.mpr hu, sub_eq_add_neg] using h

theorem orbit_derivative (z : Ambient) (u : ℍ) (hu : u.re = 0) :
    HasDerivAt (orbit z u) (u * z.1 - z.1 * u, u * z.2 - z.2 * u) 0 :=
  (conjugate_derivative z.1 u hu).prodMk (conjugate_derivative z.2 u hu)

/-- Differentiate the full gauge along the group orbit, using equivariance. -/
theorem gauge_derivative (z : Ambient) (u : ℍ) (hu : u.re = 0) :
    HasDerivAt (fun s => beta threshold (1, orbit z u s))
      (u * beta threshold (1, z) - beta threshold (1, z) * u) 0 := by
  simp only [orbit, beta_act (orbit_unit hu _)]
  exact conjugate_derivative _ u hu

/-- Value of the principal connection at fiber coordinate one, on the
diagonal orbit vector generated by u and at interpolation parameter 1/2. -/
def orbitComponent (z : Ambient) (u : ℍ) : ℍ :=
  (1 / 2 : ℝ) • ((beta threshold (1, z))⁻¹ *
    deriv (fun s => beta threshold (1, orbit z u s)) 0) + u

theorem component_eq_average {z : Ambient} (hz : z ∈ sphere) (u : ℍ) (hu : u.re = 0) :
    orbitComponent z u = average (beta threshold (1, z)) u := by
  have h := beta_unit threshold_pos (x := (1, z)) ⟨⟨zero_le_one, le_rfl⟩, hz⟩
  have hn : beta threshold (1, z) ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [orbitComponent, (gauge_derivative z u hu).deriv, mul_sub, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul, average, smul_sub, smul_add]
  have hd : u = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u := by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  conv_lhs => rhs; rw [hd]
  abel

theorem independent_orbit_tangents {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 radius) :
    LinearIndependent ℝ ![deriv (orbit (meridian ρ) j) 0, deriv (orbit (meridian ρ) k) 0] := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hρ.1 (hρ.2.trans radius_lt_pi)).ne'
  rw [(orbit_derivative _ j rfl).deriv, (orbit_derivative _ k rfl).deriv,
    LinearIndependent.pair_iff]
  intro s t h
  have hK := congrArg (fun z : Ambient => z.1.imK) h
  have hJ := congrArg (fun z : Ambient => z.1.imJ) h
  simp [meridian, polar, i, j, k] at hK hJ
  constructor
  · exact hK.resolve_right (fun h0 => hs (by linarith))
  · exact hJ.resolve_right hs

/-- The two kernel directions have genuinely independent orbit tangents on the base. -/
theorem concrete_rank_drop :
    ∃ ρ ∈ Set.Ioo 0 (Real.pi / 6),
      let z := meridian ρ
      beta threshold (1, z) = i ∧
      LinearIndependent ℝ ![deriv (orbit z j) 0, deriv (orbit z k) 0] ∧
      orbitComponent z j = 0 ∧ orbitComponent z k = 0 := by
  obtain ⟨ρ, hρ, h, _, hj, hk, _⟩ := rank_drop
  refine ⟨ρ, hρ, h, independent_orbit_tangents hρ, ?_, ?_⟩
  · exact (component_eq_average (meridian_mem ρ) j rfl).trans hj
  · exact (component_eq_average (meridian_mem ρ) k rfl).trans hk

open scoped RealInnerProductSpace

/-- On the same meridian there is a point at which the full space of
imaginary orbit generators has connection components perpendicular to
both j and k. This tests the two pure fiber directions simultaneously. -/
theorem vertical_plane :
    ∃ ρ ∈ Set.Ioo 0 (Real.pi / 6),
      let z := meridian ρ
      beta threshold (1, z) = i ∧ LinearIndependent ℝ ![j, k] ∧
      ∀ u : ℍ, u.re = 0 →
        orbitComponent z u = u.imI • i ∧
        ⟪j, orbitComponent z u⟫ = 0 ∧ ⟪k, orbitComponent z u⟫ = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hits_i
  refine ⟨ρ, hρ, h, independent, ?_⟩
  intro u hu
  rw [component_eq_average (meridian_mem ρ) u hu, h, projection u hu]
  simp [Quaternion.inner_def, i, j, k]

#print axioms vertical_plane
#print axioms gauge_derivative
#print axioms component_eq_average
#print axioms concrete_rank_drop

#print axioms hits_half
#print axioms hits_i
#print axioms projection
#print axioms rank_drop

end Diameter.Midpoint
