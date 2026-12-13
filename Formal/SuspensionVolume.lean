import Formal.AngularComparison

/-! An explicit lower bound for the polar volume integral in any angular
dimension. The same central band and link scale work for every marking. -/
noncomputable section
open Real Set Filter Topology
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit

def profileVolume (n : ℕ) (b : Schedule) :=
  ∫ θ in π/4..π/2, (radius b.c b.k b.scale θ)^n / b.k

def minDensity (m : ℕ) (c : ℝ) : ℝ := (c * sin (π/4) / 2)^m / 2

theorem minDensity_pos (m : ℕ) {c : ℝ} (hc : 0 < c) : 0 < minDensity m c := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by positivity) (by linarith [pi_pos])
  unfold minDensity
  positivity

theorem profile_bound (b : Schedule) (m : ℕ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hb : b.c = c) (hk : b.k ≤ 2) :
    π / 4 * minDensity m c ≤ profileVolume m b := by
  have h₀ : π / 4 * minDensity m c = ∫ _ in π/4..π/2, minDensity m c := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [h₀,profileVolume,hb]
  apply intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
    ((((radius_cont c b.k b.scale).pow m).div_const b.k).intervalIntegrable _ _)
  intro θ hθ
  have hθ' : θ ∈ Ioo 0 π :=
    ⟨by linarith [hθ.1,pi_pos],by linarith [hθ.2,pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by positivity) (by linarith [pi_pos])
  have hl : c * sin (π/4) / 2 ≤ radius c b.k b.scale θ := by
    apply le_trans _ (radius_lower hc' b.hk b.ha hθ')
    exact div_le_div₀ (mul_nonneg hc.le (sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).le)
      (mul_le_mul_of_nonneg_left
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ.2 hθ.1) hc.le) b.hk hk
  have hr : 0 ≤ radius c b.k b.scale θ := (show 0 ≤ c * sin (π/4)/2 by positivity).trans hl
  exact div_le_div₀ (pow_nonneg hr m) (pow_le_pow_left₀ (by positivity) hl m) b.hk hk

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}
  {seq : ℕ → Schedule} {c T : ℝ}

theorem floor_all (h : Common paths V seq c T) (m : ℕ) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop,
      Icc (π/4) (π/2) ⊆ roundRegion (seq n).k (seq n).scale (seq n).T ∧
      v ≤ profileVolume m (seq n) := by
  refine ⟨π / 4 * minDensity m c,mul_pos (by positivity) (minDensity_pos m h.positive),?_⟩
  filter_upwards [h.fits (show 0 < π/4 by positivity) (by linarith [pi_pos]) zero_lt_one] with n hn
  refine ⟨?_,profile_bound _ m h.positive (by linarith [h.small]) (h.fixed_c n) (h.k_lt n).le⟩
  rw [h.fixed_T n]
  intro θ hθ
  exact (hn.2 θ ⟨hθ.1,by linarith [hθ.2,pi_pos]⟩).1

#print axioms profile_bound
#print axioms floor_all
end Diameter.Suspension
