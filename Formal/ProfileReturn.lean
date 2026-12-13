import Formal.RadiusSplice
import Formal.Return

/-!
# End behavior, flattening the fibers, and rounding the base
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace Diameter.Splice
open North SouthProfile Return

variable {δ ℓ τ ε A s L : ℝ} {f w : ℝ → ℝ}

theorem pole_germ {g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (hg : Pole g) : Pole f := by
  refine ⟨?_, h.self_of_nhds.trans hg.2.1, h.deriv_eq.trans hg.2.2.1,
    h.deriv.deriv.deriv_eq.trans_lt hg.2.2.2⟩
  have hh : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [h, h.comp_tendsto hh, hg.1] with x h₁ h₂ h₃
  change f (-x) = g (-x) at h₂
  rw [h₁, h₂, h₃]

theorem pole_profile (hδ : 0 < δ) : Pole (profile δ) := by
  refine ⟨Eventually.of_forall (profile_odd δ), profile_zero δ, deriv_profile_zero δ, ?_⟩
  have h : deriv (deriv (profile δ)) = fun s => -(profile δ s) * radial δ (profile δ s) :=
    funext fun s => (profile_second δ s).deriv
  have hd : Differentiable ℝ (fun s => radial δ (profile δ s)) := by
    have hf := (profile_smooth δ).differentiable (by simp)
    unfold radial
    fun_prop
  rw [h]
  change deriv (-(profile δ) * (fun s => radial δ (profile δ s))) 0 < 0
  rw [((profile_derivative δ 0).neg.mul (hd 0).hasDerivAt).deriv]
  simp [North.slope, North.radial]
  positivity

theorem pole_sine : Pole Real.sin := by
  refine ⟨Eventually.of_forall Real.sin_neg, Real.sin_zero, by simp, ?_⟩
  rw [Real.deriv_sin, Real.deriv_cos', (Real.hasDerivAt_sin 0).fun_neg.deriv]
  simp

theorem pole_south (h : f =ᶠ[𝓝 L] F L) : Pole (fun x => f (L-x)) := by
  apply pole_germ _ pole_sine
  have hh : Tendsto (fun s : ℝ => L-s) (𝓝 0) (𝓝 L) := by
    simpa using ((continuous_const.sub continuous_id : Continuous (fun s : ℝ => L-s)).tendsto 0)
  filter_upwards [h.comp_tendsto hh] with x hx
  change f (L-x) = F L (L-x) at hx
  simp [hx,F]

theorem fiber_even_north (hτ : 0 < τ) (hδ : 0 < δ) (ℓ ε A : ℝ) :
    ∀ᶠ s in 𝓝 0, fiber δ ℓ τ ε A (-s) = fiber δ ℓ τ ε A s := by
  filter_upwards [gt_mem_nhds (show 0 < δ/4 by positivity),
      lt_mem_nhds (show -(δ/4) < 0 by linarith)] with x hx hx'
  exact (fiber_north hτ hδ ℓ ε A (by linarith : -x ≤ δ/4)).trans
    (fiber_north hτ hδ ℓ ε A hx.le).symm

theorem fiber_even_south (hτ : 0 < τ) (hτR : τ < R) (hδ : 0 < δ)
    (hδℓ : δ/2 < ℓ-τ) (ε A : ℝ) :
    ∀ᶠ x in 𝓝 0, fiber δ ℓ τ ε A (ℓ+R- -x) = fiber δ ℓ τ ε A (ℓ+R-x) := by
  have heq : ∀ s : ℝ, ℓ+τ ≤ s → fiber δ ℓ τ ε A s = r ε A (ℓ+R) s := by
    intro s hs
    have hd : ∀ x ∈ Set.uIcc s (ℓ+R),
        HasDerivAt (r ε A (ℓ+R)) (velocity δ ℓ τ ε A x) x := by
      intro x hx
      have hl : ℓ+τ ≤ x := (le_min hs (by linarith)).trans hx.1
      have hx' : 1/2 ≤ x/δ := (le_div_iff₀ hδ).mpr (by linarith)
      unfold velocity frozen
      rw [cutoff_one hx', mul_one, RoundMax.high hτ (show τ ≤ x-ℓ by linarith),
        show ℓ+(x-ℓ) = x by ring]
      exact ((smooth_r ε A (ℓ+R)).differentiable (by simp) x).hasDerivAt
    unfold fiber
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((smooth_velocity δ ℓ ε A hτ).continuous.intervalIntegrable _ _)]
    ring
  filter_upwards [gt_mem_nhds (show 0 < R-τ by linarith),
      lt_mem_nhds (show τ-R < 0 by linarith)] with x hx hx'
  rw [heq _ (by linarith : ℓ+τ ≤ ℓ+R- -x), heq _ (by linarith : ℓ+τ ≤ ℓ+R-x)]
  simp [r,radius,height]

theorem flatten (hw : ContDiff ℝ ∞ w) (hL : 0 < L)
    (hp : ∀ s ∈ Set.Icc 0 L, 0 < w s)
    (hn : ∀ᶠ x in 𝓝 0, w (-x) = w x)
    (hs : ∀ᶠ x in 𝓝 0, w (L- -x) = w (L-x))
    (h : ∀ s ∈ Set.Ioo 0 L, LossAt f w s) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      let v := path t w (fun _ => b)
      ContDiff ℝ ∞ v ∧ (∀ s ∈ Set.Icc 0 L, 0 < v s) ∧
      (∀ᶠ x in 𝓝 0, v (-x) = v x) ∧ (∀ᶠ x in 𝓝 0, v (L- -x) = v (L-x)) ∧
      ∀ s ∈ Set.Ioo 0 L, LossAt f v s := by
  obtain ⟨a, ha, hmax⟩ := attained_max hw.continuous hL
  refine ⟨w a, hp _ ha, ?_⟩
  intro t ht
  refine ⟨by unfold path blend; fun_prop, ?_, even_radius hn t (w a),
    even_radius (u := fun x => w (L-x)) hs t (w a), ?_⟩
  · intro s hs'
    change 0 < (1-t) * w s + t * w a
    nlinarith [hp s hs', mul_le_mul_of_nonneg_left (hmax s hs') ht.1]
  · intro s hs'
    obtain ⟨hF, hr, h1, h2, h3⟩ := h s hs'
    obtain ⟨hp', h1', h2', h3'⟩ := flatten_profile hw ht.1 ht.2 hF hr
      (hmax s ⟨hs'.1.le, hs'.2.le⟩) h1 (p := deriv f s) h2 h3
    exact ⟨hF, hp', h1', h2', h3'⟩

end Diameter.Splice
