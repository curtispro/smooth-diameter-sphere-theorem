import Formal.Blakers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth equivariant compression of the Blakers–Massey twist

The fixed ambient sphere has poles `(0, ±1)`. The height above the south
pole is `1 + re w`. We use a cutoff in this smooth coordinate, take a chord
toward the north pole and project radially. Only the associated twists
need to be invertible. The final compression itself is constant off a cap.
-/

open scoped Quaternion ContDiff Topology
open Diameter.Blakers

noncomputable section
namespace Diameter.Compression

abbrev Ambient := ℍ × ℍ
abbrev Parameter := ℝ × Ambient

def cylinder : Set Parameter := Set.Icc (0 : ℝ) 1 ×ˢ sphere

def height (z : Ambient) : ℝ := 1 + z.2.re

/-- The cutoff vanishes on the inner half of the height interval. -/
def cutoff (a : ℝ) (z : Ambient) : ℝ :=
  Real.smoothTransition (2 * height z / a - 1)

def weight (a : ℝ) (x : Parameter) : ℝ := x.1 * cutoff a x.2

def chord (s : ℝ) (z : Ambient) : Ambient :=
  ((1 - s) • z.1, (1 - s) • z.2 + s • (1 : ℍ))

/-- The squared Euclidean length in the sum of the two quaternion spaces. -/
def energy (z : Ambient) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

def raw (a : ℝ) (x : Parameter) : Ambient := chord (weight a x) x.2

def compress (a : ℝ) (x : Parameter) : Ambient :=
  (Real.sqrt (energy (raw a x)))⁻¹ • raw a x

variable {a : ℝ} {x : Parameter} {z : Ambient}

theorem cutoff_low (ha : 0 < a) (hz : height z ≤ a / 2) : cutoff a z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((div_le_one ha).mpr (by linarith))

theorem cutoff_high (ha : 0 < a) (hz : a ≤ height z) : cutoff a z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : 2 ≤ 2 * height z / a := (le_div_iff₀ ha).mpr (by linarith)
  linarith

theorem weight_bounds (hx : x ∈ cylinder) : weight a x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg hx.1.1 (Real.smoothTransition.nonneg _),
    mul_le_one₀ hx.1.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem energy_scale (r : ℝ) (z : Ambient) : energy (r • z) = r ^ 2 * energy z := by
  simp [energy, norm_smul, Real.norm_eq_abs, mul_pow, mul_add]

/-- The extra height term prevents the chord from passing through zero.
The only exceptional chord would start at the south pole, where the cutoff vanishes. -/
theorem energy_chord (s : ℝ) (hz : z ∈ sphere) :
    energy (chord s z) = (1 - 2 * s) ^ 2 + 2 * s * (1 - s) * height z := by
  have hq (w : ℍ) : ‖w‖ ^ 2 = Quaternion.normSq w := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  have he := hz.2
  rw [hq, hq] at he
  simp only [energy, chord, hq, Quaternion.normSq_add, Quaternion.normSq_smul,
    Quaternion.star_smul, star_one, Algebra.mul_smul_comm, mul_one,
    Quaternion.re_smul, smul_eq_mul, map_one, height]
  linear_combination (1 - s) ^ 2 * he

theorem raw_energy_pos (ha : 0 < a) (hx : x ∈ cylinder) : 0 < energy (raw a x) := by
  rw [raw, energy_chord _ hx.2]
  have hw := weight_bounds (a := a) hx
  rcases hw.1.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    norm_num
  rcases hw.2.eq_or_lt with h₁ | h₁
  · rw [h₁]
    norm_num
  have hh : 0 < height x.2 := by
    by_contra! h
    have hl := cutoff_low ha (show height x.2 ≤ a / 2 by linarith)
    simp [weight, hl] at h₀
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) <|
    mul_pos (mul_pos (mul_pos two_pos h₀) (sub_pos.mpr h₁)) hh

/-- The denominator squared stays uniformly away from zero for each fixed cap. -/
theorem raw_energy_lower (ha : 0 < a) (ha' : a ≤ 2) (hx : x ∈ cylinder) :
    a / 4 ≤ energy (raw a x) := by
  rw [raw, energy_chord _ hx.2]
  by_cases hh : height x.2 ≤ a / 2
  · have hw : weight a x = 0 := by simp [weight, cutoff_low ha hh]
    rw [hw]
    linarith
  have hw := weight_bounds (a := a) hx
  have h₀ := mul_nonneg (show 0 ≤ 1 - a / 4 by linarith) (sq_nonneg (1 - 2 * weight a x))
  have h₁ := mul_nonneg
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hw.1) (sub_nonneg.mpr hw.2))
    (show 0 ≤ height x.2 - a / 2 by linarith)
  linarith

theorem compress_maps (ha : 0 < a) : Set.MapsTo (compress a) cylinder sphere := by
  intro y hy
  have hp := raw_energy_pos ha hy
  constructor
  · simp [compress, raw, chord, Quaternion.re_smul, hy.2.1]
  · change energy (compress a y) = 1
    rw [compress, energy_scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem compress_zero_weight (hx : x.2 ∈ sphere) (hw : weight a x = 0) :
    compress a x = x.2 := by
  have he : energy x.2 = 1 := hx.2
  simp [compress, raw, hw, chord, he]

theorem compress_initial (a : ℝ) (hz : z ∈ sphere) : compress a (0, z) = z :=
  compress_zero_weight hz (by simp [weight])

theorem compress_near_south (ha : 0 < a) (hx : x.2 ∈ sphere) (hh : height x.2 ≤ a / 2) :
    compress a x = x.2 :=
  compress_zero_weight hx (by simp [weight, cutoff_low ha hh])

theorem compress_final (ha : 0 < a) (hh : a ≤ height z) : compress a (1, z) = (0, 1) := by
  simp [compress, raw, weight, cutoff_high ha hh, chord, energy]

/-! ## Smoothness in the ambient space, including both poles -/

theorem smooth_re : ContDiff ℝ ∞ (fun q : ℍ => q.re) := by
  let L : ℍ →L[ℝ] ℝ :=
    { (show ℍ →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _) with cont := Quaternion.continuous_re }
  exact L.contDiff

theorem smooth_height : ContDiff ℝ ∞ height :=
  contDiff_const.add (smooth_re.comp contDiff_snd)

theorem smooth_cutoff (a : ℝ) : ContDiff ℝ ∞ (cutoff a) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul smooth_height).div_const a).sub contDiff_const)

theorem smooth_weight (a : ℝ) : ContDiff ℝ ∞ (weight a) :=
  contDiff_fst.mul ((smooth_cutoff a).comp contDiff_snd)

theorem smooth_raw (a : ℝ) : ContDiff ℝ ∞ (raw a) := by
  have hs := smooth_weight a
  have hk : ContDiff ℝ ∞ (fun x => 1 - weight a x) := contDiff_const.sub hs
  exact (hk.smul contDiff_snd.fst).prodMk
    ((hk.smul contDiff_snd.snd).add (hs.smul contDiff_const))

theorem smooth_energy : ContDiff ℝ ∞ energy :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

def region (a : ℝ) : Set Parameter := {u | 0 < energy (raw a u)}

theorem region_open (a : ℝ) : IsOpen (region a) :=
  isOpen_lt continuous_const (smooth_energy.comp (smooth_raw a)).continuous

theorem compress_on_region (hx : x ∈ region a) :
    ContDiffAt ℝ ∞ (compress a) x := by
  have hp : 0 < energy (raw a x) := hx
  have hd := (smooth_energy.comp (smooth_raw a)).contDiffAt (x := x)
  exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul (smooth_raw a).contDiffAt

theorem smooth_compress_at (ha : 0 < a) (hx : x ∈ cylinder) :
    ContDiffAt ℝ ∞ (compress a) x :=
  compress_on_region (raw_energy_pos ha hx)

theorem smooth_compress (ha : 0 < a) : ContDiffOn ℝ ∞ (compress a) cylinder :=
  fun _ hx => (smooth_compress_at ha hx).contDiffWithinAt

/-! ## Intertwining the simultaneous conjugation action -/

theorem height_act {q : ℍ} (hq : ‖q‖ = 1) (z : Ambient) : height (act q z) = height z := by
  have hcomm (u v : ℍ) : (u * v).re = (v * u).re := by
    rw [Quaternion.re_mul, Quaternion.re_mul]
    ring
  change 1 + (q * z.2 * star q).re = 1 + z.2.re
  rw [hcomm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    hq, one_mul, Quaternion.coe_one, one_mul]

theorem energy_act {q : ℍ} (hq : ‖q‖ = 1) (z : Ambient) : energy (act q z) = energy z := by
  simp [energy, act, norm_mul, hq]

theorem act_scale (q : ℍ) (r : ℝ) (z : Ambient) : act q (r • z) = r • act q z := by
  simp only [act, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem chord_act {q : ℍ} (hq : ‖q‖ = 1) (s : ℝ) (z : Ambient) :
    chord s (act q z) = act q (chord s z) := by
  have he : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq,
      one_mul, Quaternion.coe_one]
  simp only [chord, act, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, he]

theorem compress_act {q : ℍ} (hq : ‖q‖ = 1) (a t : ℝ) (z : Ambient) :
    compress a (t, act q z) = act q (compress a (t, z)) := by
  have hr : raw a (t, act q z) = act q (raw a (t, z)) := by
    simp only [raw, weight, cutoff, height_act hq, chord_act hq]
  rw [compress, hr, energy_act hq, compress, act_scale]

/-! ## The family of unit quaternions and its induced isotopy -/

def beta (a : ℝ) (x : Parameter) : ℍ := blakers (compress a x)

def forward (a : ℝ) (x : Parameter) : Ambient := act (star (beta a x)) x.2
def backward (a : ℝ) (x : Parameter) : Ambient := act (beta a x) x.2

theorem beta_unit (ha : 0 < a) (hx : x ∈ cylinder) : ‖beta a x‖ = 1 :=
  norm_blakers (compress_maps ha hx).1

theorem beta_act {q : ℍ} (hq : ‖q‖ = 1) (a t : ℝ) (z : Ambient) :
    beta a (t, act q z) = q * beta a (t, z) * star q := by
  rw [beta, compress_act hq, value_act hq, beta]

theorem act_product (q b : ℍ) (z : Ambient) : act q (act b z) = act (q * b) z := by
  simp only [act, mul_assoc, star_mul]

theorem act_intertwine {q : ℍ} (hq : ‖q‖ = 1) (b : ℍ) (z : Ambient) :
    act (q * b * star q) (act q z) = act q (act b z) := by
  rw [act_product, act_product, mul_assoc (q * b), Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, hq, one_mul, Quaternion.coe_one, mul_one]

theorem twists_act {q : ℍ} (hq : ‖q‖ = 1) (a t : ℝ) (z : Ambient) :
    forward a (t, act q z) = act q (forward a (t, z)) ∧
    backward a (t, act q z) = act q (backward a (t, z)) := by
  simp only [forward, backward, beta_act hq, star_mul, star_star]
  rw [← mul_assoc]
  exact ⟨act_intertwine hq _ z, act_intertwine hq _ z⟩

theorem beta_initial (a : ℝ) (hz : z ∈ sphere) : beta a (0, z) = blakers z := by
  rw [beta, compress_initial a hz]

theorem beta_final (ha : 0 < a) (hz : a ≤ height z) : beta a (1, z) = 1 := by
  rw [beta, compress_final ha hz, at_poles 1 one_ne_zero]

/-- At the final time the ambient differential of the gauge vanishes
on the open set outside the closed cap. -/
theorem beta_flat (ha : 0 < a) (hz : a < height z) :
    HasFDerivAt (fun y => beta a (1, y)) (0 : Ambient →L[ℝ] ℍ) z := by
  have he : (fun y => beta a (1, y)) =ᶠ[𝓝 z] (fun _ => (1 : ℍ)) := by
    have ho : IsOpen {u | a < height u} := isOpen_lt continuous_const smooth_height.continuous
    exact (ho.eventually_mem hz).mono fun _ h => beta_final ha (le_of_lt h)
  exact he.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _)

theorem smooth_beta (ha : 0 < a) : ContDiffOn ℝ ∞ (beta a) cylinder :=
  smooth_blakers.comp (smooth_compress ha) (compress_maps ha)

theorem smooth_twists (ha : 0 < a) :
    ContDiffOn ℝ ∞ (forward a) cylinder ∧ ContDiffOn ℝ ∞ (backward a) cylinder :=
  smooth_compressed_twists (smooth_compress ha) (compress_maps ha) contDiff_snd.contDiffOn

/-- Each of the two exponential formulas is smooth on an open chart. -/
theorem blakers_chart (hz : z ∈ sphere) :
    ∃ U : Set Ambient, IsOpen U ∧ z ∈ U ∧ ∃ F : Ambient → ℍ,
      ContDiffOn ℝ ∞ F U ∧ Set.EqOn blakers F (U ∩ sphere) := by
  by_cases hw : z.2 = 0
  · have hp : z.1 ≠ 0 := by
      intro h
      have := hz.2
      simp [h, hw] at this
    exact ⟨{y | y.1 ≠ 0}, isOpen_ne.preimage continuous_fst, hp, regular,
      fun _ hy => (smooth_regular hy).contDiffWithinAt, fun _ hy => regular_formula hy.2 hy.1⟩
  · refine ⟨{y | y.2 ≠ 0}, isOpen_ne.preimage continuous_snd, hw, ordinary,
      fun _ hy => (smooth_ordinary hy).contDiffWithinAt, ?_⟩
    exact fun _ hy => if_neg hy.1

theorem beta_extension (ha : 0 < a) (hx : x ∈ cylinder) :
    ∃ U : Set Parameter, IsOpen U ∧ x ∈ U ∧ ∃ F : Parameter → ℍ,
      ContDiffOn ℝ ∞ F U ∧ Set.EqOn (beta a) F (U ∩ cylinder) := by
  obtain ⟨V, hV, hxV, F, hF, he⟩ := blakers_chart (compress_maps ha hx)
  have hc : ContDiffOn ℝ ∞ (compress a) (region a) :=
    fun _ hy => (compress_on_region hy).contDiffWithinAt
  refine ⟨region a ∩ compress a ⁻¹' V,
    hc.continuousOn.isOpen_inter_preimage (region_open a) hV, ⟨raw_energy_pos ha hx, hxV⟩,
    F ∘ compress a, hF.comp (hc.mono Set.inter_subset_left) (fun _ h => h.2), ?_⟩
  exact fun _ hy => he ⟨hy.1.2, compress_maps ha hy.2⟩

/-- The forward and inverse twists extend smoothly to a common open ambient
neighborhood of each point, including the time endpoints and both poles. -/
theorem twists_extension (ha : 0 < a) (hx : x ∈ cylinder) :
    ∃ U : Set Parameter, IsOpen U ∧ x ∈ U ∧ ∃ F G : Parameter → Ambient,
      ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ G U ∧
      Set.EqOn (forward a) F (U ∩ cylinder) ∧ Set.EqOn (backward a) G (U ∩ cylinder) := by
  obtain ⟨U, hU, hxU, B, hB, he⟩ := beta_extension ha hx
  refine ⟨U, hU, hxU, _, _, smooth_action contDiff_snd.contDiffOn
    (smooth_star.comp_contDiffOn hB), smooth_action contDiff_snd.contDiffOn hB, ?_, ?_⟩
  · exact fun u hu => congrArg (fun q => act (star q) u.2) (he hu)
  · exact fun u hu => congrArg (fun q => act q u.2) (he hu)

theorem twists_map (ha : 0 < a) (hx : x ∈ cylinder) :
    forward a x ∈ sphere ∧ backward a x ∈ sphere :=
  ⟨act_preserves ((Quaternion.norm_star _).trans (beta_unit ha hx)) hx.2,
    act_preserves (beta_unit ha hx) hx.2⟩

theorem twists_inverse (ha : 0 < a) (hx : x ∈ cylinder) :
    backward a (x.1, forward a x) = x.2 ∧ forward a (x.1, backward a x) = x.2 := by
  have h := beta_unit ha hx
  have hs := (Quaternion.norm_star _).trans h
  have hn : beta a x ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  have hf : beta a (x.1, forward a x) = beta a x := by
    rw [forward, beta_act hs, Prod.mk.eta, star_star, ← inv_unit h, inv_mul_cancel₀ hn, one_mul]
  have hb : beta a (x.1, backward a x) = beta a x := by
    rw [backward, beta_act h, Prod.mk.eta, ← inv_unit h, mul_inv_cancel_right₀ hn]
  constructor
  · rw [backward, hf, forward]
    simpa only [star_star] using act_cancel hs x.2
  · rw [forward, hb, backward]
    exact act_cancel h x.2

theorem twists_initial (a : ℝ) (hz : z ∈ sphere) :
    forward a (0, z) = attach z ∧ backward a (0, z) = reverseAttach z := by
  simp only [forward, backward, beta_initial a hz, attach, reverseAttach, and_self]

theorem twists_final (ha : 0 < a) (hz : a ≤ height z) :
    forward a (1, z) = z ∧ backward a (1, z) = z := by
  simp [forward, backward, beta_final ha hz, act]

/-- The full map of the cylinder is a parameter-preserving homeomorphism.
The preceding extension result gives smoothness in both directions. -/
def isotopy (ha : 0 < a) : cylinder ≃ₜ cylinder where
  toFun u := ⟨(u.1.1, forward a u.1), u.2.1, (twists_map ha u.2).1⟩
  invFun u := ⟨(u.1.1, backward a u.1), u.2.1, (twists_map ha u.2).2⟩
  left_inv u := Subtype.ext (Prod.ext rfl (twists_inverse ha u.2).1)
  right_inv u := Subtype.ext (Prod.ext rfl (twists_inverse ha u.2).2)
  continuous_toFun := by
    have h := continuousOn_iff_continuous_restrict.mp (smooth_twists ha).1.continuousOn
    exact ((continuous_fst.comp continuous_subtype_val).prodMk h).subtype_mk _
  continuous_invFun := by
    have h := continuousOn_iff_continuous_restrict.mp (smooth_twists ha).2.continuousOn
    exact ((continuous_fst.comp continuous_subtype_val).prodMk h).subtype_mk _

theorem isotopy_time (ha : 0 < a) (u : cylinder) : (isotopy ha u).1.1 = u.1.1 := rfl

theorem isotopy_initial (ha : 0 < a) (u : cylinder) (hu : u.1.1 = 0) :
    (isotopy ha u).1.2 = attach u.1.2 := by
  have he : u.1 = (0, u.1.2) := Prod.ext hu rfl
  exact (congrArg (forward a) he).trans (twists_initial a u.2.2).1

theorem isotopy_final (ha : 0 < a) (u : cylinder) (hu : u.1.1 = 1)
    (hh : a ≤ height u.1.2) : isotopy ha u = u := by
  have he : u.1 = (1, u.1.2) := Prod.ext hu rfl
  exact Subtype.ext (Prod.ext rfl ((congrArg (forward a) he).trans (twists_final ha hh).1))

/-! ## An arbitrary prescribed angular cap in the fixed chart -/

def capHeight (r : ℝ) : ℝ := 1 - Real.cos r

theorem capHeight_pos {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) : 0 < capHeight r := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hrπ hr
  rw [Real.cos_zero] at h
  exact sub_pos.mpr h

/-- For angular distance `ρ` from the south pole, `w.re = -cos ρ`. -/
theorem support_in_cap {r ρ : ℝ} (hr : 0 < r) (hρ : r ≤ ρ) (hπ : ρ ≤ Real.pi)
    (hz : z.2.re = -Real.cos ρ) :
    beta (capHeight r) (1, z) = 1 ∧ forward (capHeight r) (1, z) = z ∧
      backward (capHeight r) (1, z) = z := by
  have ha := capHeight_pos hr (hρ.trans hπ)
  have hh : capHeight r ≤ height z := by
    rw [capHeight, height, hz]
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi hr.le hπ hρ]
  exact ⟨beta_final ha hh, twists_final ha hh⟩

theorem support_pi_sixth {ρ : ℝ} (hρ : Real.pi / 6 ≤ ρ) (hπ : ρ ≤ Real.pi)
    (hz : z.2.re = -Real.cos ρ) :
    beta (capHeight (Real.pi / 6)) (1, z) = 1 ∧
    forward (capHeight (Real.pi / 6)) (1, z) = z ∧
    backward (capHeight (Real.pi / 6)) (1, z) = z :=
  support_in_cap (by linarith [Real.pi_pos]) hρ hπ hz

/-- The south-pole angular chart, with the real part of the second
quaternion as polar axis. The angular variable lies in its orthogonal complement. -/
def polar (ρ : ℝ) (y : Ambient) : Ambient :=
  (Real.sin ρ • y.1, Real.sin ρ • y.2 + (-Real.cos ρ) • (1 : ℍ))

theorem polar_re (ρ : ℝ) {y : Ambient} (hy : y.2.re = 0) :
    (polar ρ y).2.re = -Real.cos ρ := by
  simp [polar, Quaternion.re_smul, hy]

theorem polar_mem (ρ : ℝ) {y : Ambient} (hy : y ∈ sphere) (haxis : y.2.re = 0) :
    polar ρ y ∈ sphere := by
  constructor
  · simp [polar, Quaternion.re_smul, hy.1]
  · have hq (w : ℍ) : ‖w‖ ^ 2 = Quaternion.normSq w := by
      rw [Quaternion.normSq_eq_norm_mul_self, sq]
    have he := hy.2
    rw [hq, hq] at he
    simp only [polar, hq, Quaternion.normSq_add, Quaternion.normSq_smul, Quaternion.star_smul,
      star_one, Algebra.mul_smul_comm, mul_one, Quaternion.re_smul, haxis, smul_zero, map_one]
    linear_combination (Real.sin ρ) ^ 2 * he + Real.sin_sq_add_cos_sq ρ

/-- On the whole closed complement of the chosen angular cap the gauge is
one and both twists are the identity. On the open complement its differential is zero. -/
theorem polar_support {ρ : ℝ} (hρ : Real.pi / 6 ≤ ρ) (hπ : ρ ≤ Real.pi)
    {y : Ambient} (hy : y ∈ sphere) (haxis : y.2.re = 0) :
    let z := polar ρ y
    let a := capHeight (Real.pi / 6)
    z ∈ sphere ∧ beta a (1, z) = 1 ∧ forward a (1, z) = z ∧ backward a (1, z) = z ∧
    (Real.pi / 6 < ρ → HasFDerivAt (fun w => beta a (1, w)) (0 : Ambient →L[ℝ] ℍ) z) := by
  obtain ⟨hb, hf, hg⟩ := support_pi_sixth hρ hπ (polar_re ρ haxis)
  refine ⟨polar_mem ρ hy haxis, hb, hf, hg, ?_⟩
  intro hstrict
  have hp : 0 < Real.pi / 6 := by linarith [Real.pi_pos]
  apply beta_flat (capHeight_pos hp (hρ.trans hπ))
  rw [height, polar_re ρ haxis, capHeight]
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hp.le hπ hstrict]

#print axioms raw_energy_pos
#print axioms raw_energy_lower
#print axioms compress_maps
#print axioms smooth_compress_at
#print axioms compress_act
#print axioms beta_act
#print axioms beta_flat
#print axioms twists_act
#print axioms twists_extension
#print axioms isotopy
#print axioms isotopy_initial
#print axioms isotopy_final
#print axioms polar_support

end Diameter.Compression
