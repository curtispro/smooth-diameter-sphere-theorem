import Formal.North
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverting the integral for the northern profile

The function `length δ` measures arclength as a function of the angular
radius. It is a smooth increasing bijection of the whole real line.
The inverse `profile δ` supplies the solution on the required interval
and an odd smooth extension across zero. The comparison functions
`slope` and `radial` are those used in `Formal.North`.
-/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace Diameter.North

variable {δ s x m : ℝ}

def density (δ x : ℝ) : ℝ := Real.exp (x ^ 2 / (2 * δ ^ 2))

def length (δ x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, density δ z

theorem density_smooth (δ : ℝ) : ContDiff ℝ ∞ (density δ) := by
  unfold density
  fun_prop

theorem density_pos (δ x : ℝ) : 0 < density δ x := Real.exp_pos _

theorem length_derivative (δ x : ℝ) : HasDerivAt (length δ) (density δ x) x := by
  have h := (density_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem length_smooth (δ : ℝ) : ContDiff ℝ ∞ (length δ) := by
  have h : deriv (length δ) = density δ := funext fun x => (length_derivative δ x).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun x => (length_derivative δ x).differentiableAt,
    h.symm ▸ density_smooth δ⟩

theorem length_mono (δ : ℝ) : StrictMono (length δ) :=
  strictMono_of_hasDerivAt_pos (length_derivative δ) (density_pos δ)

@[simp] theorem length_zero (δ : ℝ) : length δ 0 = 0 := by simp [length]

theorem length_odd (δ x : ℝ) : length δ (-x) = -length δ x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (density δ)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at h
  simp only [density, neg_sq] at h
  exact neg_eq_iff_eq_neg.mp h.symm

theorem le_length (δ : ℝ) (hx : 0 ≤ x) : x ≤ length δ x := by
  calc
    x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on hx (intervalIntegrable_const)
      ((density_smooth δ).continuous.intervalIntegrable _ _)
      (fun z _ => Real.one_le_exp_iff.mpr (by positivity))

theorem length_pos (δ : ℝ) (hm : 0 < m) : 0 < length δ m := hm.trans_le (le_length δ hm.le)

/-- On [-|s|,|s|] the endpoint values bracket s. -/
theorem length_surjective (δ : ℝ) : Function.Surjective (length δ) := by
  intro s
  have h := le_length δ (abs_nonneg s)
  have hi : s ∈ Set.Icc (length δ (-|s|)) (length δ |s|) := by
    rw [length_odd]
    exact ⟨(neg_le_neg h).trans (neg_abs_le s), (le_abs_self s).trans h⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg s))
    (length_smooth δ).continuous.continuousOn hi
  exact ⟨x, hx⟩

def lengthIso (δ : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (length δ) (length_mono δ) (length_surjective δ)

def profile (δ : ℝ) : ℝ → ℝ := (lengthIso δ).symm

theorem profile_smooth (δ : ℝ) : ContDiff ℝ ∞ (profile δ) :=
  (lengthIso δ).toHomeomorph.contDiff_symm_deriv
    (fun x => (density_pos δ x).ne') (length_derivative δ) (length_smooth δ)

theorem profile_mono (δ : ℝ) : StrictMono (profile δ) := (lengthIso δ).symm.strictMono

@[simp] theorem length_profile (δ s : ℝ) : length δ (profile δ s) = s :=
  (lengthIso δ).apply_symm_apply s

@[simp] theorem profile_length (δ m : ℝ) : profile δ (length δ m) = m :=
  (lengthIso δ).symm_apply_apply m

@[simp] theorem profile_zero (δ : ℝ) : profile δ 0 = 0 := by
  simpa only [length_zero] using profile_length δ 0

theorem profile_odd (δ s : ℝ) : profile δ (-s) = -profile δ s := by
  apply (length_mono δ).injective
  rw [length_profile, length_odd, length_profile]

theorem profile_pos (δ : ℝ) (hs : 0 < s) : 0 < profile δ s := by
  simpa only [profile_zero] using profile_mono δ hs

theorem profile_le (δ : ℝ) (hs : 0 ≤ s) : profile δ s ≤ s := by
  simpa only [profile_length] using (profile_mono δ).monotone (le_length δ hs)

theorem profile_derivative (δ s : ℝ) :
    HasDerivAt (profile δ) (slope δ (profile δ s)) s := by
  rw [slope, Real.exp_neg]
  exact HasDerivAt.of_local_left_inverse (profile_smooth δ).continuous.continuousAt
    (length_derivative δ _) (density_pos δ _).ne' (Eventually.of_forall (length_profile δ))

theorem deriv_profile (δ s : ℝ) : deriv (profile δ) s = slope δ (profile δ s) :=
  (profile_derivative δ s).deriv

theorem profile_second (δ s : ℝ) :
    HasDerivAt (deriv (profile δ)) (-(profile δ s) * radial δ (profile δ s)) s := by
  rw [show deriv (profile δ) = fun x => slope δ (profile δ x) from funext (deriv_profile δ)]
  exact ode_derivative (profile_derivative δ s)

theorem seam (δ m : ℝ) :
    profile δ (length δ m) = m ∧ deriv (profile δ) (length δ m) = slope δ m := by
  rw [deriv_profile, profile_length]
  exact ⟨rfl, rfl⟩

@[simp] theorem deriv_profile_zero (δ : ℝ) : deriv (profile δ) 0 = 1 := by
  simp [deriv_profile, slope]

theorem radial_identity (δ : ℝ) (hs : s ≠ 0) :
    -deriv (deriv (profile δ)) s / profile δ s = radial δ (profile δ s) := by
  have hn : profile δ s ≠ 0 := by
    simpa only [profile_zero] using (profile_mono δ).injective.ne hs
  rw [(profile_second δ s).deriv, neg_mul, neg_neg, mul_div_cancel_left₀ _ hn]

theorem radial_limit (δ : ℝ) :
    Tendsto (fun s => -deriv (deriv (profile δ)) s / profile δ s)
      (𝓝[≠] 0) (𝓝 (1 / δ ^ 2)) := by
  have hc : Continuous (fun s => radial δ (profile δ s)) := by
    have hp := (profile_smooth δ).continuous
    unfold radial
    fun_prop
  have ht : Tendsto (fun s => radial δ (profile δ s)) (𝓝[≠] 0)
      (𝓝 (radial δ (profile δ 0))) := hc.continuousAt.continuousWithinAt
  simp only [profile_zero, radial, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, Real.exp_zero] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hs => (radial_identity δ hs).symm)


/-! ## Constructing the cutoff and the fiber radius -/

variable {ε A C : ℝ}

/-- A fixed smooth increasing transition on [1/4, 1/2]. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (f := fun x : ℝ => 4 * x - 1) (by fun_prop)

theorem cutoff_mono : Monotone cutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem cutoff_range (x : ℝ) : 0 ≤ cutoff x ∧ cutoff x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_zero (h : x ≤ 1 / 4) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_one (h : 1 / 2 ≤ x) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_deriv_zero (h : 1 / 2 < x) : deriv cutoff x = 0 := by
  have he : cutoff =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (lt_mem_nhds h).mono fun _ hy => cutoff_one (le_of_lt hy)
  rw [he.deriv_eq, deriv_const]

/-- The derivative bound is fixed before δ is chosen. -/
theorem cutoff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), deriv cutoff x ≤ C := by
  have hc := (contDiff_infty_iff_deriv.mp cutoff_smooth).2.continuous
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hc.continuousOn
  exact ⟨deriv cutoff x, cutoff_mono.deriv_nonneg, fun _ h => hx h⟩

def tailIntegral (δ m s : ℝ) : ℝ := ∫ v in s..length δ m, cutoff (v / δ)

def fiberRadius (δ ε A m s : ℝ) : ℝ :=
  rim ε A - speed ε A m * tailIntegral δ m s

private theorem scaled_cutoff (δ : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ => cutoff (v / δ)) :=
  cutoff_smooth.comp (f := fun v : ℝ => v / δ) (by fun_prop)

theorem tail_bounds (hs : 0 ≤ s) (hle : s ≤ length δ m) :
    0 ≤ tailIntegral δ m s ∧ tailIntegral δ m s ≤ length δ m := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hle (fun v => (cutoff_range _).1), ?_⟩
  calc
    _ ≤ ∫ _ in s..length δ m, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hle
        ((scaled_cutoff δ).continuous.intervalIntegrable _ _) intervalIntegrable_const
        (fun _ _ => (cutoff_range _).2)
    _ = length δ m - s := by simp
    _ ≤ _ := sub_le_self _ hs

theorem fiber_derivative (δ ε A m s : ℝ) :
    HasDerivAt (fiberRadius δ ε A m) (speed ε A m * cutoff (s / δ)) s := by
  have h := (scaled_cutoff δ).continuous
  have ht : HasDerivAt (tailIntegral δ m) (-cutoff (s / δ)) s :=
    intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact ((ht.const_mul (speed ε A m)).const_sub (rim ε A)).congr_deriv (by ring)

theorem deriv_fiber (δ ε A m s : ℝ) :
    deriv (fiberRadius δ ε A m) s = speed ε A m * cutoff (s / δ) :=
  (fiber_derivative δ ε A m s).deriv

theorem fiber_smooth (δ ε A m : ℝ) : ContDiff ℝ ∞ (fiberRadius δ ε A m) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (fiber_derivative δ ε A m s).differentiableAt, ?_⟩
  rw [show deriv (fiberRadius δ ε A m) = fun s => speed ε A m * cutoff (s / δ) from
    funext (deriv_fiber δ ε A m)]
  exact contDiff_const.mul (scaled_cutoff δ)

theorem fiber_second (δ ε A m s : ℝ) :
    HasDerivAt (deriv (fiberRadius δ ε A m)) (speed ε A m / δ * deriv cutoff (s / δ)) s := by
  rw [show deriv (fiberRadius δ ε A m) = fun s => speed ε A m * cutoff (s / δ) from
    funext (deriv_fiber δ ε A m)]
  have h := (cutoff_smooth.differentiable (by simp) (s / δ)).hasDerivAt
  refine ((h.comp s ((hasDerivAt_id' s).div_const δ)).const_mul (speed ε A m)).congr_deriv ?_
  ring

/-- The radius is constant on an open neighborhood of the pole. -/
theorem fiber_flat (hδ : 0 < δ) (hs : s ≤ δ / 4) :
    fiberRadius δ ε A m s = fiberRadius δ ε A m 0 := by
  have hc := (scaled_cutoff δ).continuous
  have he : (∫ v in (0 : ℝ)..s, cutoff (v / δ)) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := s) (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    intro v hv
    apply cutoff_zero
    rw [div_le_iff₀ hδ]
    have hl : v ≤ max 0 s := hv.2
    linarith [hl.trans (max_le (by positivity) hs)]
  unfold fiberRadius tailIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (length δ m)), he, zero_add]

/-- The radius is affine on both sides of the northern endpoint when
the northern formula is extended a little past it. -/
theorem fiber_affine (hδ : 0 < δ) (hd : δ < m / 2) (hs : δ / 2 ≤ s) :
    fiberRadius δ ε A m s = rim ε A - speed ε A m * (length δ m - s) := by
  have hl := le_length δ (by linarith : 0 ≤ m)
  have he : tailIntegral δ m s = ∫ _ in s..length δ m, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    apply cutoff_one
    rw [le_div_iff₀ hδ]
    have hl' : min s (length δ m) ≤ v := hv.1
    exact le_trans (le_min (by linarith) (by linarith)) hl'
  simp [fiberRadius, he]

theorem fiber_seam (hδ : 0 < δ) (hd : δ < m / 2) :
    fiberRadius δ ε A m (length δ m) = rim ε A ∧
    deriv (fiberRadius δ ε A m) (length δ m) = speed ε A m := by
  have hl := le_length δ (by linarith : 0 ≤ m)
  have hc : 1 / 2 ≤ length δ m / δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [deriv_fiber, cutoff_one hc, mul_one]
  simp [fiberRadius, tailIntegral]


/-! ## Applying the scalar comparisons to the constructed functions -/

/-- Both strict loss inequalities of Section 3, stated with actual
derivatives at s. No quotient of derivatives at the pole is used. -/
def LossAt (F r : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < F s ∧ 0 < r s ∧
  4 * (F s) ^ 2 * max (deriv (deriv r) s) 0 / (r s) ^ 3 <
    -deriv (deriv F) s / F s ∧
  8 * F s * max (deriv F s * deriv r s) 0 / (r s) ^ 3 <
    (1 - deriv F s ^ 2) / F s ^ 2 ∧ |deriv r s| < 1

theorem actual_north_test
    (hA : 0 < A) (hm : 0 < m) (hm1 : m ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), deriv cutoff x ≤ C)
    (hδ : 0 < δ) (hsmall : δ ^ 3 ≤ 1 / (128 * A * m * (1 + C)))
    (he : 0 < ε) (h1 : ε < 1) (heA : ε * A < 1) (hlen : ε * A * m * length δ m < 1)
    (hs : 0 < s) (hle : s ≤ length δ m) :
    LossAt (profile δ) (fiberRadius δ ε A m) s := by
  have hf := profile_pos δ hs
  have hsupp : deriv cutoff (s / δ) = 0 ∨
      (profile δ s ≤ δ / 2 ∧ deriv cutoff (s / δ) ≤ C) := by
    rcases le_or_gt (s / δ) (1 / 2) with h | h
    · refine Or.inr ⟨(profile_le δ hs.le).trans ?_, hb _ ⟨(div_pos hs hδ).le, h⟩⟩
      rw [div_le_iff₀ hδ] at h
      linarith
    · exact Or.inl (cutoff_deriv_zero h)
  obtain ⟨hi, hi'⟩ := tail_bounds hs.le hle
  obtain ⟨hz, hz'⟩ := cutoff_range (s / δ)
  unfold LossAt
  rw [(fiber_second δ ε A m s).deriv, radial_identity δ hs.ne', deriv_profile, deriv_fiber]
  exact ⟨hf, north_test hA hm hm1 hC hδ hsmall he h1 heA hlen hf hi hi' rfl hz hz' hsupp⟩

theorem profile_concave (hδ : 0 < δ) (hs : 0 < s) :
    deriv (deriv (profile δ)) s < 0 := by
  rw [(profile_second δ s).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (profile_pos δ hs)) (by unfold radial; positivity)

theorem actual_fiber_bounds
    (hA : 0 < A) (hm : 0 < m) (hm1 : m ≤ 1)
    (he : 0 < ε) (h1 : ε < 1) (heA : ε * A < 1) (hlen : ε * A * m * length δ m < 1)
    (hs : 0 ≤ s) (hle : s ≤ length δ m) :
    let r := fiberRadius δ ε A m
    rim ε A / 2 ≤ r s ∧ r s ≤ rim ε A ∧ speed ε A m / (r s) ^ 3 ≤ 4 * A * m ∧
    0 ≤ deriv r s ∧ deriv r s ≤ speed ε A m := by
  obtain ⟨hi, hi'⟩ := tail_bounds hs hle
  obtain ⟨_, hlo, hhi, hd⟩ := radius_bounds (r := fiberRadius δ ε A m s)
    he h1 hA heA hm hm1 hlen hi hi' rfl
  have hp := (speed_bounds he h1 hA heA hm hm1 hlen).1
  obtain ⟨hz, hz'⟩ := cutoff_range (s / δ)
  dsimp only
  rw [deriv_fiber]
  exact ⟨hlo, hhi, hd, mul_nonneg hp.le hz, mul_le_of_le_one_right hp.le hz'⟩

/-- The endpoint test also controls every slope across the jump. -/
theorem actual_seam_angular
    (hδ : 0 < δ) (hd : δ < m / 2) (hp : 0 < speed ε A m)
    (ht : LossAt (profile δ) (fiberRadius δ ε A m) (length δ m)) :
    ∀ v : ℝ, -(1 / 2) ≤ v → v ≤ slope δ m →
      8 * m * max (v * speed ε A m) 0 / rim ε A ^ 3 < (1 - v ^ 2) / m ^ 2 := by
  obtain ⟨hr, hr'⟩ := fiber_seam (ε := ε) (A := A) hδ hd
  unfold LossAt at ht
  rw [hr, hr', deriv_profile, profile_length] at ht
  exact fun _ hlo hhi => seam_angular ht.1 ht.2.1 hp.le hlo hhi ht.2.2.2.1

/-- The construction fixes δ and its length before any prescribed positive
upper threshold on ε. All the derivative estimates hold up to the seam. -/
theorem choose_north (hA : 0 < A) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < m / 2 ∧ 0 < length δ m ∧
    ∀ cap : ℝ, 0 < cap → ∃ ε : ℝ, 0 < ε ∧ ε < cap ∧ ε < 1 ∧ ε * A < 1 ∧
      ε * A * m * length δ m < 1 ∧
      0 < speed ε A m ∧ speed ε A m < 1 ∧ speed ε A m * length δ m < rim ε A / 2 ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) (length δ m), LossAt (profile δ) (fiberRadius δ ε A m) s) ∧
      (∀ v : ℝ, -(1 / 2) ≤ v → v ≤ slope δ m →
        8 * m * max (v * speed ε A m) 0 / rim ε A ^ 3 < (1 - v ^ 2) / m ^ 2) := by
  obtain ⟨C, hC, hb⟩ := cutoff_bound
  obtain ⟨δ, hδ, hd, hsmall⟩ := choose_delta hA hm hC
  have hl := length_pos δ hm
  refine ⟨δ, hδ, hd, hl, ?_⟩
  intro cap hc
  obtain ⟨ε, he, hec, h1, heA, hlen⟩ := choose_epsilon hc hA hm hl
  obtain ⟨hp, hp1, hpl⟩ := speed_bounds he h1 hA heA hm hm1 hlen
  have ht (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) (length δ m)) :=
    actual_north_test hA hm hm1 hC hb hδ hsmall he h1 heA hlen hs.1 hs.2
  exact ⟨ε, he, hec, h1, heA, hlen, hp, hp1, hpl, ht,
    actual_seam_angular hδ hd hp (ht _ ⟨hl, le_rfl⟩)⟩

#print axioms profile_smooth
#print axioms profile_odd
#print axioms profile_derivative
#print axioms profile_second
#print axioms radial_limit
#print axioms fiber_smooth
#print axioms fiber_flat
#print axioms fiber_seam
#print axioms actual_north_test
#print axioms choose_north

end Diameter.North
