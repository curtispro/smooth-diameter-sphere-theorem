import Formal.InverseProfile
import Formal.Compression
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A fixed marking of the southern cap

The total meridian length L can be chosen after the cap data. The angular
marking is the identity on a neighborhood of the entire southern cap and
is affine near the northern pole. A smooth family deforms the scaled linear
angle to this marking, with positive slope throughout. All functions extend
to the full real line, so pole behavior is expressed by affine identities.
-/

noncomputable section
open Real Filter Topology
open scoped ContDiff

namespace Diameter.Marking

variable {x L t : ℝ}

/-- The northern length from the integral construction leaves room to
finish the angular cutoff strictly before the north pole. -/
theorem room (δ : ℝ) :
    π / 2 < π / 3 + North.length δ (sin (π / 3)) := by
  have hp := Real.pi_pos
  have h₁ := Real.lt_tan (show 0 < π / 4 by positivity) (by linarith)
  rw [Real.tan_pi_div_four] at h₁
  have h₂ := Real.lt_sin_mul (show 0 < (2:ℝ) / 3 by norm_num) (by norm_num)
  rw [show π / 2 * (2 / 3) = π / 3 from by ring] at h₂
  linarith [North.le_length δ (show 0 ≤ sin (π / 3) by linarith)]

/-- This function equals one through 5π/12 and vanishes from π/2 on. -/
def ψ (x : ℝ) : ℝ := 1 - North.cutoff ((x - π / 3) / (π / 3))

theorem ψ_smooth : ContDiff ℝ ∞ ψ :=
  contDiff_const.sub (North.cutoff_smooth.comp
    (f := fun x : ℝ => (x - π / 3) / (π / 3)) (by fun_prop))

theorem ψ_range (x : ℝ) : ψ x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ψ
  obtain ⟨h₀, h₁⟩ := North.cutoff_range ((x - π / 3) / (π / 3))
  exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

theorem ψ_one (hx : x ≤ 5 * π / 12) : ψ x = 1 := by
  rw [ψ, North.cutoff_zero, sub_zero]
  rw [div_le_iff₀ (show 0 < π / 3 by positivity)]
  linarith

theorem ψ_zero (hx : π / 2 ≤ x) : ψ x = 0 := by
  rw [ψ, North.cutoff_one, sub_self]
  rw [le_div_iff₀ (show 0 < π / 3 by positivity)]
  linarith

def primitive (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, ψ z

theorem primitive_derivative (x : ℝ) : HasDerivAt primitive (ψ x) x := by
  have h := ψ_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  have hd : deriv primitive = ψ := funext fun x => (primitive_derivative x).deriv
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun x => (primitive_derivative x).differentiableAt, hd.symm ▸ ψ_smooth⟩

theorem primitive_identity (hx : x ≤ 5 * π / 12) : primitive x = x := by
  have he : primitive x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact ψ_one (le_trans hv.2 (max_le (by positivity) hx))
  simpa using he

theorem primitive_const (hx : π / 2 ≤ x) : primitive x = primitive (π / 2) := by
  have he : (∫ z in π / 2..x, ψ z) = ∫ _ in π / 2..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact ψ_zero (le_trans (le_min le_rfl hx) hv.1)
  have hc := ψ_smooth.continuous
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
    (hc.intervalIntegrable (π / 2) x), he, intervalIntegral.integral_zero, add_zero]

theorem primitive_upper : primitive (π / 2) ≤ π / 2 := by
  calc
    _ ≤ ∫ _ in (0 : ℝ)..π / 2, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by positivity)
        (ψ_smooth.continuous.intervalIntegrable _ _) intervalIntegrable_const
        (fun v _ => (ψ_range v).2)
    _ = _ := by simp

/-- For L greater than π/2 both numerator and denominator are positive. -/
def northSpeed (L : ℝ) : ℝ := (π - primitive (π / 2)) / (L - primitive (π / 2))

theorem northSpeed_pos (hL : π / 2 < L) : 0 < northSpeed L :=
  div_pos (by linarith [primitive_upper, Real.pi_pos]) (by linarith [primitive_upper])

def marking (L x : ℝ) : ℝ := primitive x + northSpeed L * (x - primitive x)

theorem marking_derivative (L x : ℝ) :
    HasDerivAt (marking L) (ψ x + northSpeed L * (1 - ψ x)) x :=
  (primitive_derivative x).fun_add
    (((hasDerivAt_id' x).fun_sub (primitive_derivative x)).const_mul (northSpeed L))

theorem marking_smooth (L : ℝ) : ContDiff ℝ ∞ (marking L) :=
  primitive_smooth.add (contDiff_const.mul (contDiff_id.sub primitive_smooth))

theorem marking_deriv_pos (hL : π / 2 < L) (x : ℝ) : 0 < deriv (marking L) x := by
  rw [(marking_derivative L x).deriv]
  rcases (ψ_range x).2.eq_or_lt with h | h
  · simp [h]
  exact add_pos_of_nonneg_of_pos (ψ_range x).1 (mul_pos (northSpeed_pos hL) (sub_pos.mpr h))

theorem marking_identity (L : ℝ) (hx : x ≤ 5 * π / 12) : marking L x = x := by
  simp [marking, primitive_identity hx]

theorem marking_cap (L : ℝ) : Set.EqOn (marking L) id (Set.Icc 0 (π / 3)) :=
  fun _ hx => marking_identity L (by linarith [hx.2, Real.pi_pos])

theorem marking_affine (hL : π / 2 < L) (hx : π / 2 ≤ x) :
    marking L x = π + northSpeed L * (x - L) := by
  have h : northSpeed L * (L - primitive (π / 2)) = π - primitive (π / 2) :=
    div_mul_cancel₀ _ (by linarith [primitive_upper] : L - primitive (π / 2) ≠ 0)
  rw [marking, primitive_const hx]
  linarith

@[simp] theorem marking_zero (L : ℝ) : marking L 0 = 0 :=
  marking_identity L (by positivity)

theorem marking_end (hL : π / 2 < L) : marking L L = π := by
  simp [marking_affine hL hL.le]

/-- The normalization in the integral formula fixes the constant uniquely. -/
theorem speed_unique (hL : π / 2 < L) {b : ℝ}
    (hb : (∫ z in (0 : ℝ)..L, ψ z + b * (1 - ψ z)) = π) :
    b = northSpeed L := by
  have hc := ψ_smooth.continuous
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) L
  have hj := (continuous_const.sub hc : Continuous (fun z => 1 - ψ z)).intervalIntegrable
    (μ := MeasureTheory.volume) (0 : ℝ) L
  rw [intervalIntegral.integral_add hi (hj.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hi]
    at hb
  have he : (∫ z in (0 : ℝ)..L, ψ z) = primitive (π / 2) := primitive_const hL.le
  rw [he] at hb
  simp at hb
  exact (eq_div_iff (by linarith [primitive_upper] : L - primitive (π / 2) ≠ 0)).mpr
    (by linarith)

theorem integral_normalization (hL : π / 2 < L) :
    ∃! b : ℝ, 0 < b ∧ (∫ z in (0 : ℝ)..L, ψ z + b * (1 - ψ z)) = π := by
  refine ⟨northSpeed L, ⟨northSpeed_pos hL, ?_⟩, fun _ h => speed_unique hL h.2⟩
  have hc : Continuous (fun z => ψ z + northSpeed L * (1 - ψ z)) :=
    ψ_smooth.continuous.add (continuous_const.mul (continuous_const.sub ψ_smooth.continuous))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => marking_derivative L z)
    (hc.intervalIntegrable _ _), marking_zero, marking_end hL, sub_zero]

/-! ## Interpolation with the scaled round angle -/

def angle (L t x : ℝ) : ℝ := (1 - t) * (π / L) * x + t * marking L x

@[simp] theorem angle_start (L x : ℝ) : angle L 0 x = π * x / L := by
  simp [angle]
  ring

@[simp] theorem angle_finish (L x : ℝ) : angle L 1 x = marking L x := by
  simp [angle]

theorem angle_joint_smooth (L : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => angle L p.1 p.2) :=
  (((contDiff_const.sub contDiff_fst).mul contDiff_const).mul contDiff_snd).add
    (contDiff_fst.mul ((marking_smooth L).comp contDiff_snd))

theorem angle_smooth (L t : ℝ) : ContDiff ℝ ∞ (angle L t) :=
  (angle_joint_smooth L).comp (f := fun x : ℝ => (t, x)) (contDiff_const.prodMk contDiff_id)

theorem angle_derivative (L t x : ℝ) :
    HasDerivAt (angle L t) ((1 - t) * (π / L) + t * deriv (marking L) x) x := by
  have hm := (marking_derivative L x).differentiableAt.hasDerivAt
  exact (((hasDerivAt_id' x).const_mul ((1 - t) * (π / L))).fun_add
    (hm.const_mul t)).congr_deriv (by ring)

/-- Strict positivity holds also at both parameter endpoints. -/
private theorem blend_pos (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : 0 < (1 - t) * a + t * b := by
  rcases ht.2.eq_or_lt with h | h
  · simpa [h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht.1 hb.le)

private theorem linear_pos (hL : π / 2 < L) : 0 < π / L :=
  div_pos Real.pi_pos (by linarith [Real.pi_pos])

theorem angle_deriv_pos (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 < deriv (angle L t) x := by
  rw [(angle_derivative L t x).deriv]
  exact blend_pos ht (linear_pos hL) (marking_deriv_pos hL x)

theorem angle_mono (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    StrictMono (angle L t) := by
  apply strictMono_of_deriv_pos
  exact angle_deriv_pos hL ht

def leftSlope (L t : ℝ) : ℝ := (1 - t) * (π / L) + t
def rightSlope (L t : ℝ) : ℝ := (1 - t) * (π / L) + t * northSpeed L

theorem leftSlope_pos (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < leftSlope L t := by
  simpa [leftSlope] using (blend_pos ht (linear_pos hL) zero_lt_one)

theorem rightSlope_pos (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < rightSlope L t :=
  blend_pos ht (linear_pos hL) (northSpeed_pos hL)

theorem angle_left (L t : ℝ) (hx : x ≤ 5 * π / 12) :
    angle L t x = leftSlope L t * x := by
  rw [angle, marking_identity L hx, leftSlope, add_mul]

theorem angle_right (hL : π / 2 < L) (t : ℝ) (hx : π / 2 ≤ x) :
    angle L t x = π + rightSlope L t * (x - L) := by
  have he : (π / L) * L = π := div_mul_cancel₀ _ (by linarith [Real.pi_pos])
  rw [angle, marking_affine hL hx, rightSlope]
  linear_combination (1 - t) * he

@[simp] theorem angle_zero (L t : ℝ) : angle L t 0 = 0 := by simp [angle]

theorem angle_end (hL : π / 2 < L) (t : ℝ) : angle L t L = π := by
  simp [angle_right hL t hL.le]

theorem angle_interval (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.BijOn (angle L t) (Set.Icc 0 L) (Set.Icc 0 π) := by
  have hm := angle_mono hL ht
  have he := angle_end hL t
  refine ⟨?_, hm.injective.injOn, ?_⟩
  · intro z hz
    simpa only [angle_zero, he] using
      (show angle L t z ∈ Set.Icc (angle L t 0) (angle L t L) from
        ⟨hm.monotone hz.1, hm.monotone hz.2⟩)
  · have hi := intermediate_value_Icc (show 0 ≤ L by linarith [Real.pi_pos])
      (angle_smooth L t).continuous.continuousOn
    rw [angle_zero, he] at hi
    exact hi

theorem angle_surjective (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Surjective (angle L t) := by
  intro y
  rcases le_or_gt y 0 with h | h
  · have hp := leftSlope_pos hL ht
    refine ⟨y / leftSlope L t, ?_⟩
    rw [angle_left L t ((div_nonpos_of_nonpos_of_nonneg h hp.le).trans (by positivity)),
      mul_div_cancel₀ _ hp.ne']
  rcases le_or_gt y π with h' | h'
  · obtain ⟨x, _, hx⟩ := (angle_interval hL ht).2.2 (show y ∈ Set.Icc 0 π from ⟨h.le, h'⟩)
    exact ⟨x, hx⟩
  · have hp := rightSlope_pos hL ht
    have ha : 0 ≤ (y - π) / rightSlope L t := div_nonneg (sub_nonneg.mpr h'.le) hp.le
    refine ⟨L + (y - π) / rightSlope L t, ?_⟩
    rw [angle_right hL t (by linarith), add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']
    ring

def angleIso (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (angle L t) (angle_mono hL ht) (angle_surjective hL ht)

def backward (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℝ → ℝ :=
  (angleIso hL ht).symm

theorem backward_smooth (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (backward hL ht) :=
  (angleIso hL ht).toHomeomorph.contDiff_symm_deriv
    (fun x => (angle_deriv_pos hL ht x).ne')
    (fun x => (angle_derivative L t x).differentiableAt.hasDerivAt) (angle_smooth L t)

theorem angle_backward (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    angle L t (backward hL ht y) = y := (angleIso hL ht).apply_symm_apply y

theorem backward_angle (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    backward hL ht (angle L t x) = x := (angleIso hL ht).symm_apply_apply x


/-! ## Smoothness of the inverse in both variables, including at t = 0 and t = 1 -/

def chart (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, angle L p.1 p.2)
def unchart (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Function.invFun (angle L p.1) p.2)

theorem chart_smooth (L : ℝ) : ContDiff ℝ ∞ (chart L) :=
  contDiff_fst.prodMk (angle_joint_smooth L)

theorem unchart_fiber (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    unchart L (t, y) = (t, backward hL ht y) := by
  apply Prod.ext rfl
  exact (angle_mono hL ht).injective
    ((Function.rightInverse_invFun (angle_surjective hL ht) y).trans (angle_backward hL ht y).symm)

/-- The two endpoint slopes suffice even for parameters slightly outside [0,1].
The derivative of each profile is their convex combination with weight ψ. -/
private theorem chart_injective_slice (hl : 0 < leftSlope L t) (hr : 0 < rightSlope L t) :
    Function.Injective (angle L t) := by
  have hm : StrictMono (angle L t) := by
    apply strictMono_of_deriv_pos
    intro z
    rw [(angle_derivative L t z).deriv, (marking_derivative L z).deriv]
    have h := blend_pos (ψ_range z) hr hl
    unfold leftSlope rightSlope at h
    convert h using 1
    ring
  exact hm.injective

/-- The differential of (t,x) ↦ (t,angle L t x) is triangular with positive
second diagonal entry. Only the vertical derivative is needed to check the kernel. -/
theorem chart_regular (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ∃ D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt (chart L) (D : _ →L[ℝ] _) (t, x) := by
  let f := fun p : ℝ × ℝ => angle L p.1 p.2
  let d := fderiv ℝ f (t, x)
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod d
  have hd : HasFDerivAt f d (t, x) :=
    ((angle_joint_smooth L).differentiable (by simp) (t, x)).hasFDerivAt
  have he : HasDerivAt (fun z : ℝ => (t, z)) (0, (1:ℝ)) x := by
    have he' := ((hasDerivAt_const x t).hasFDerivAt.prodMk
      (hasDerivAt_id' x).hasFDerivAt).hasDerivAt
    simpa using he'
  have hv : HasDerivAt (angle L t) (d (0, 1)) x :=
    hd.comp_hasDerivAt (f := fun z : ℝ => (t, z)) x he
  have h₀ : d (0, 1) ≠ 0 := hv.deriv ▸ (angle_deriv_pos hL ht x).ne'
  have hk : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, b⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    have hb : d (0, b) = 0 := congrArg Prod.snd h
    rw [show ((0, b) : ℝ × ℝ) = b • ((0, 1) : ℝ × ℝ) by simp, map_smul,
      smul_eq_mul] at hb
    simp [(mul_eq_zero.mp hb).resolve_right h₀]
  have hs : LinearMap.range A = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))
  refine ⟨ContinuousLinearEquiv.ofBijective A hk hs, ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact hasFDerivAt_fst.prodMk hd

/-- This is ambient smoothness at every point of the closed parameter strip.
The inverse function theorem supplies the local inverse. On a neighborhood of
the point both slopes stay positive, so uniqueness identifies that local choice
with the same global inverse on each slice. -/
theorem unchart_smooth_at (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    ContDiffAt ℝ ∞ (unchart L) (t, y) := by
  let a : ℝ × ℝ := (t, backward hL ht y)
  have ha : chart L a = (t, y) := Prod.ext rfl (angle_backward hL ht y)
  have hc : ContDiffAt ℝ ∞ (chart L) a := (chart_smooth L).contDiffAt
  obtain ⟨D, hD⟩ := chart_regular hL ht (backward hL ht y)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let G := hc.localInverse hD hn
  have hg : ContDiffAt ℝ ∞ G (chart L a) := hc.to_localInverse hD hn
  have hi : ∀ᶠ q in 𝓝 (chart L a), chart L (G q) = q :=
    (hc.hasStrictFDerivAt' hD hn).eventually_right_inverse
  rw [ha] at hi hg
  have hl : Continuous (fun q : ℝ × ℝ => leftSlope L q.1) := by unfold leftSlope; fun_prop
  have hr : Continuous (fun q : ℝ × ℝ => rightSlope L q.1) := by unfold rightSlope; fun_prop
  have h₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, y), 0 < leftSlope L q.1 :=
    hl.continuousAt.eventually (lt_mem_nhds (leftSlope_pos hL ht))
  have h₂ : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, y), 0 < rightSlope L q.1 :=
    hr.continuousAt.eventually (lt_mem_nhds (rightSlope_pos hL ht))
  apply hg.congr_of_eventuallyEq
  filter_upwards [hi, h₁, h₂] with q hq h₁q h₂q
  have hf : (G q).1 = q.1 := by simpa only [chart] using congrArg Prod.fst hq
  have hs : angle L (G q).1 (G q).2 = q.2 := congrArg Prod.snd hq
  rw [hf] at hs
  refine Prod.ext hf.symm ?_
  change Function.invFun (angle L q.1) q.2 = (G q).2
  exact (congrArg (Function.invFun (angle L q.1)) hs.symm).trans
    (Function.leftInverse_invFun (chart_injective_slice h₁q h₂q) _)


theorem chart_inverse (hL : π / 2 < L) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    unchart L (chart L (t, x)) = (t, x) ∧ chart L (unchart L (t, x)) = (t, x) := by
  constructor
  · exact Prod.ext rfl (Function.leftInverse_invFun (angle_mono hL ht).injective x)
  · exact Prod.ext rfl (Function.rightInverse_invFun (angle_surjective hL ht) x)

/-! ## The marked cap and the compressed gauge -/

open Diameter.Compression Diameter.Blakers
open scoped Quaternion

/-- On the southern cap all coordinate expressions agree exactly with those
in the fixed angular chart, independently of the later choice of L. -/
theorem fixed_cap (L : ℝ) (hx : x ∈ Set.Icc 0 (π / 3)) (y : Ambient) :
    angle L 1 x = x ∧ polar (angle L 1 x) y = polar x y ∧
    beta (capHeight (π / 6)) (1, polar (angle L 1 x) y) =
      beta (capHeight (π / 6)) (1, polar x y) := by
  rw [angle_finish, marking_cap L hx]
  exact ⟨rfl, rfl, rfl⟩

/-- At the outer edge of the support itself, the derivative vanishes by
the maximum property of the cutoff. We compare to the constant cutoff one
before composing with normalization and the quaternionic formula. -/
theorem beta_flat_closed {a : ℝ} (ha : 0 < a) {z : Ambient} (hz : a ≤ height z) :
    HasFDerivAt (fun w => beta a (1, w)) (0 : Ambient →L[ℝ] ℍ) z := by
  have he := cutoff_high ha hz
  have hm : IsLocalMax (cutoff a) z :=
    Eventually.of_forall fun w => he.symm ▸ Real.smoothTransition.le_one _
  have hd := ((smooth_cutoff a).differentiable (by simp) z).hasFDerivAt
  rw [hm.fderiv_eq_zero] at hd
  let c := fun u : Parameter => chord u.1 u.2
  let H := fun u : Parameter => (Real.sqrt (energy (c u)))⁻¹ • c u
  let F := blakers ∘ H
  have h₁ : ∀ w : Ambient, H (1, w) = (0, 1) := by
    intro w
    simp [H, c, chord, energy]
  have hc : ContDiff ℝ ∞ c := by
    have hs : ContDiff ℝ ∞ (fun u : Parameter => 1 - u.1) := contDiff_const.sub contDiff_fst
    exact (hs.smul contDiff_snd.fst).prodMk
      ((hs.smul contDiff_snd.snd).add (contDiff_fst.smul contDiff_const))
  have hp : 0 < energy (c (1, z)) := by simp [c, chord, energy]
  have hh : ContDiffAt ℝ ∞ H (1, z) :=
    (((smooth_energy.comp hc).contDiffAt.sqrt hp.ne').inv
      (Real.sqrt_pos.mpr hp).ne').smul hc.contDiffAt
  have hb : ContDiffAt ℝ ∞ blakers (H (1, z)) := by
    rw [h₁]
    have hne : ((0, 1) : Ambient).2 ≠ 0 := one_ne_zero
    apply (smooth_ordinary hne).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hne] with w hw
    exact if_neg hw
  have hF : HasFDerivAt F (fderiv ℝ F (1, z)) (1, z) :=
    ((hb.comp _ hh).differentiableAt (by simp)).hasFDerivAt
  have hG := hF.comp (f := fun w : Ambient => (1, w)) z
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  have heq : (F ∘ fun w : Ambient => (1, w)) = fun _ => (1 : ℍ) := by
    funext w
    simp only [F, Function.comp_apply, h₁, at_poles 1 one_ne_zero]
  rw [heq] at hG
  have hG₀ := hG.unique (hasFDerivAt_const (𝕜 := ℝ) (1 : ℍ) z)
  have hF' : HasFDerivAt F (fderiv ℝ F (1, z)) (cutoff a z, z) := by rw [he]; exact hF
  have h := hF'.comp (f := fun w => (cutoff a w, w)) z
    (hd.prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  rw [hG₀] at h
  simpa only [beta, compress, raw, weight, one_mul, F, H, c, Function.comp_def] using h

/-- A uniform statement for every length arising from the northern integral.
The angular support, both twists and the full ambient differential are controlled
throughout the closed exterior in meridian distance. -/
theorem marked_exterior (hL : π / 2 < L) (hx : x ∈ Set.Icc (π / 6) L)
    {y : Ambient} (hy : y ∈ sphere) (haxis : y.2.re = 0) :
    let z := polar (angle L 1 x) y
    let a := capHeight (π / 6)
    z ∈ sphere ∧ beta a (1, z) = 1 ∧ forward a (1, z) = z ∧
    Compression.backward a (1, z) = z ∧
    HasFDerivAt (fun w => beta a (1, w)) (0 : Ambient →L[ℝ] ℍ) z := by
  have ht : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm := (angle_mono hL ht).monotone
  have hlo := hm hx.1
  have hhi := hm hx.2
  rw [show angle L 1 (π / 6) = π / 6 from
    (fixed_cap L ⟨by positivity, by linarith [Real.pi_pos]⟩ y).1] at hlo
  rw [angle_end hL 1] at hhi
  obtain ⟨hs, hb, hf, hg, _⟩ := polar_support hlo hhi hy haxis
  refine ⟨hs, hb, hf, hg, beta_flat_closed (capHeight_pos (by positivity) (hlo.trans hhi)) ?_⟩
  rw [height, polar_re _ haxis, capHeight]
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhi hlo]

#print axioms room
#print axioms integral_normalization
#print axioms marking_cap
#print axioms angle_joint_smooth
#print axioms angle_deriv_pos
#print axioms angle_left
#print axioms angle_right
#print axioms angle_interval
#print axioms backward_smooth
#print axioms chart_regular
#print axioms unchart_smooth_at
#print axioms chart_inverse
#print axioms fixed_cap
#print axioms beta_flat_closed
#print axioms marked_exterior

end Diameter.Marking
