import Formal.SouthProfile
import Formal.RoundMax

/-!
# A prescribed derivative for the fiber radius

The southern collar is preserved exactly. We make the argument of the
southern velocity into a smooth maximum with the seam coordinate.
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace Diameter.Splice
open North SouthProfile RoundMax

variable {δ ℓ τ ε A s : ℝ}

def frozen (ℓ τ s : ℝ) := ℓ + H τ (s - ℓ)
def velocity (δ ℓ τ ε A s : ℝ) :=
  deriv (r ε A (ℓ+R)) (frozen ℓ τ s) * cutoff (s/δ)
def fiber (δ ℓ τ ε A s : ℝ) :=
  r ε A (ℓ+R) (ℓ+R) - ∫ v in s..(ℓ+R), velocity δ ℓ τ ε A v

theorem frozen_smooth (ℓ : ℝ) (hτ : 0 < τ) : ContDiff ℝ ∞ (frozen ℓ τ) :=
  contDiff_const.add ((smooth hτ).comp (contDiff_id.sub contDiff_const))

theorem frozen_bounds (hτ : 0 < τ) (hτR : τ ≤ R) (hs : s ≤ ℓ+R) :
    ℓ ≤ frozen ℓ τ s ∧ frozen ℓ τ s ≤ ℓ+R := by
  unfold frozen
  refine ⟨le_add_of_nonneg_right (RoundMax.nonneg hτ _), add_le_add le_rfl ?_⟩
  exact (increasing hτ (show s-ℓ ≤ R by linarith)).trans_eq (high hτ hτR)

theorem frozen_deriv (hτ : 0 < τ) (ℓ s : ℝ) :
    HasDerivAt (frozen ℓ τ) (deriv (H τ) (s-ℓ)) s := by
  have hd := ((smooth hτ).differentiable (by simp) (s-ℓ)).hasDerivAt
  refine ((hd.comp s ((hasDerivAt_id' s).sub_const ℓ)).const_add ℓ).congr_deriv ?_
  simp

theorem smooth_velocity (δ ℓ ε A : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (velocity δ ℓ τ ε A) :=
  (((contDiff_infty_iff_deriv.mp (smooth_r ε A (ℓ+R))).2).comp (frozen_smooth ℓ hτ)).mul
    (cutoff_smooth.comp (contDiff_id.div_const δ))

theorem fiber_hasDeriv (δ ℓ ε A s : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fiber δ ℓ τ ε A) (velocity δ ℓ τ ε A s) s := by
  have h := (smooth_velocity δ ℓ ε A hτ).continuous
  have ht : HasDerivAt (fun x => ∫ v in x..(ℓ+R), velocity δ ℓ τ ε A v)
      (-velocity δ ℓ τ ε A s) s :=
    intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact (ht.const_sub _).congr_deriv (neg_neg _)

theorem fiber_prime (δ ℓ ε A : ℝ) (hτ : 0 < τ) :
    deriv (fiber δ ℓ τ ε A) = velocity δ ℓ τ ε A :=
  funext fun s => (fiber_hasDeriv δ ℓ ε A s hτ).deriv

theorem fiber_regular (δ ℓ ε A : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (fiber δ ℓ τ ε A) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s => (fiber_hasDeriv δ ℓ ε A s hτ).differentiableAt, ?_⟩
  rw [fiber_prime δ ℓ ε A hτ]
  exact smooth_velocity δ ℓ ε A hτ

theorem fiber_north (hτ : 0 < τ) (hδ : 0 < δ) (ℓ ε A : ℝ) (hs : s ≤ δ/4) :
    fiber δ ℓ τ ε A s = fiber δ ℓ τ ε A 0 := by
  have h := (smooth_velocity δ ℓ ε A hτ).continuous
  have hz : (∫ v in s..0, velocity δ ℓ τ ε A v) = ∫ _ in s..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v ≤ δ/4 := hv.2.trans (max_le hs (by positivity))
    have hv'' : v/δ ≤ 1/4 := (div_le_iff₀ hδ).mpr (by linarith)
    simp [velocity, cutoff_zero hv'']
  simp only [intervalIntegral.integral_zero] at hz
  unfold fiber
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable s 0)
      (h.intervalIntegrable 0 (ℓ+R)), hz, zero_add]

theorem fiber_south (hτ : 0 < τ) (hδ : 0 < δ) (hδℓ : δ/2 < ℓ-τ)
    (ε A : ℝ) (hs : ℓ+τ ≤ s) (hs' : s ≤ ℓ+R) :
    fiber δ ℓ τ ε A s = r ε A (ℓ+R) s := by
  have hd : ∀ x ∈ Set.uIcc s (ℓ+R),
      HasDerivAt (r ε A (ℓ+R)) (velocity δ ℓ τ ε A x) x := by
    intro x hx
    rw [Set.uIcc_of_le hs'] at hx
    have hl := hs.trans hx.1
    have hx' : 1/2 ≤ x/δ := (le_div_iff₀ hδ).mpr (by linarith)
    unfold velocity frozen
    rw [cutoff_one hx', mul_one, high hτ (show τ ≤ x-ℓ by linarith),
      show ℓ+(x-ℓ) = x by ring]
    exact ((smooth_r ε A (ℓ+R)).differentiable (by simp) x).hasDerivAt
  unfold fiber
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((smooth_velocity δ ℓ ε A hτ).continuous.intervalIntegrable _ _)]
  ring

theorem velocity_bounds (hτ : 0 < τ) (hτR : τ ≤ R) (he : 0 < ε) (hA : 0 < A)
    (heA : ε*A < 1/4) (hs : s ≤ ℓ+R) (δ : ℝ) :
    0 ≤ velocity δ ℓ τ ε A s ∧ velocity δ ℓ τ ε A s ≤ speed ε A m := by
  obtain ⟨ha, hb⟩ := frozen_bounds hτ hτR hs
  have hq := deriv_r_nonneg he hA (L := ℓ+R) (s := frozen ℓ τ s)
    (show ℓ+R-frozen ℓ τ s ∈ Set.Icc 0 R from ⟨by linarith, by linarith⟩)
  have hd : StrictAntiOn (deriv (r ε A (ℓ+R))) (Set.Icc ℓ (ℓ+R)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (contDiff_infty_iff_deriv.mp (smooth_r ε A (ℓ+R))).2.continuous.continuousOn
    intro x hx
    have hx' : x ∈ Set.Icc ℓ (ℓ+R) := interior_subset hx
    exact second_r_neg he hA heA ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  have hmax := hd.antitoneOn (show ℓ ∈ Set.Icc ℓ (ℓ+R) from
    ⟨le_rfl, ha.trans hb⟩) ⟨ha, hb⟩ ha
  rw [(SouthProfile.seam ℓ ε A).2.2.2] at hmax
  exact ⟨mul_nonneg hq (cutoff_range _).1,
    (mul_le_of_le_one_right hq (cutoff_range _).2).trans hmax⟩

theorem fiber_estimates (δ : ℝ) (hτ : 0 < τ) (hτR : τ ≤ R) (he : 0 < ε)
    (hA : 0 < A) (he1 : ε < 1/4) (heA : ε*A < 1/4) (hlen : ε*A*m*(ℓ+R) < 1)
    (hs : 0 ≤ s) (hs' : s ≤ ℓ+R) :
    let w := fiber δ ℓ τ ε A
    0 < w s ∧ 0 ≤ deriv w s ∧ deriv w s ≤ speed ε A m ∧
    |deriv w s| < 1 ∧ speed ε A m / w s ^ 3 ≤ 4*A*m := by
  have h1 : ε < 1 := by linarith
  have ha : ε*A < 1 := by linarith
  have hv := velocity_bounds hτ hτR he hA heA hs' δ
  obtain ⟨hd, hd', _⟩ := speed_bounds he h1 hA ha m_pos m_le hlen
  have hI : (∫ v in s..(ℓ+R), velocity δ ℓ τ ε A v) ≤ speed ε A m * (ℓ+R) := by
    calc
      _ ≤ ∫ _ in s..(ℓ+R), speed ε A m :=
        intervalIntegral.integral_mono_on hs'
          ((smooth_velocity δ ℓ ε A hτ).continuous.intervalIntegrable _ _)
          intervalIntegrable_const (fun _ hx => (velocity_bounds hτ hτR he hA heA hx.2 δ).2)
      _ = (ℓ+R-s)*speed ε A m := by simp
      _ ≤ _ := by linarith [mul_nonneg hs hd.le]
  have hr : MonotoneOn (r ε A (ℓ+R)) (Set.Icc ℓ (ℓ+R)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (smooth_r _ _ _).continuous.continuousOn
      ((smooth_r _ _ _).differentiable (by simp)).differentiableOn
    intro x hx
    have hx' : x ∈ Set.Icc ℓ (ℓ+R) := interior_subset hx
    exact deriv_r_nonneg he hA ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  have hl : ℓ ≤ ℓ+R := le_add_of_nonneg_right R_pos.le
  have hh := hr (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl) hl
  rw [(SouthProfile.seam ℓ ε A).2.2.1] at hh
  have hlo : rim ε A - speed ε A m * (ℓ+R) ≤ fiber δ ℓ τ ε A s := sub_le_sub hh hI
  obtain ⟨hp, _, _, hq⟩ := North.radius_bounds he h1 hA ha m_pos m_le hlen
    (hs.trans hs') le_rfl rfl
  dsimp only
  rw [fiber_prime δ ℓ ε A hτ, abs_of_nonneg hv.1]
  refine ⟨hp.trans_le hlo, hv.1, hv.2, hv.2.trans_lt hd', le_trans ?_ hq⟩
  exact div_le_div_of_nonneg_left hd.le (by positivity) (pow_le_pow_left₀ hp.le hlo 3)

theorem fiber_early (ε A : ℝ) (hτ : 0 < τ) (hδℓ : δ/2 < ℓ-τ) (hs : s ≤ δ/2) :
    deriv (deriv (fiber δ ℓ τ ε A)) s =
    speed ε A m / δ * deriv cutoff (s / δ) := by
  have he : deriv (fiber δ ℓ τ ε A) =ᶠ[𝓝 s] deriv (fiberRadius δ ε A m) := by
    filter_upwards [gt_mem_nhds (hs.trans_lt hδℓ)] with v hv
    rw [fiber_prime δ ℓ ε A hτ, deriv_fiber]
    unfold velocity frozen
    rw [low hτ (show v-ℓ ≤ -τ by linarith), add_zero, (SouthProfile.seam ℓ ε A).2.2.2]
  exact he.deriv_eq.trans (fiber_second δ ε A m s).deriv

theorem fiber_late (hτ : 0 < τ) (hτR : τ ≤ R) (hδ : 0 < δ)
    (he : 0 < ε) (hA : 0 < A) (heA : ε*A < 1/4)
    (hs : δ/2 < s) (hs' : s ≤ ℓ+R) :
    deriv (deriv (fiber δ ℓ τ ε A)) s ≤ 0 := by
  have hz : deriv (fiber δ ℓ τ ε A) =ᶠ[𝓝 s] deriv (r ε A (ℓ+R)) ∘ frozen ℓ τ := by
    filter_upwards [lt_mem_nhds hs] with v hv
    rw [fiber_prime δ ℓ ε A hτ]
    unfold velocity
    rw [cutoff_one ((le_div_iff₀ hδ).mpr (show 1/2*δ ≤ v by linarith)), mul_one]
    rfl
  have hd := ((contDiff_infty_iff_deriv.mp (smooth_r ε A (ℓ+R))).2.differentiable
    (by simp) (frozen ℓ τ s)).hasDerivAt
  have hb := frozen_bounds hτ hτR hs'
  rw [hz.deriv_eq, (hd.comp s (frozen_deriv hτ ℓ s)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (second_r_neg he hA heA ⟨by linarith [hb.2], by linarith [hb.1]⟩).le (slopes hτ _).1

end Diameter.Splice
