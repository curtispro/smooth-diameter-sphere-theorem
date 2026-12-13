import Formal.TwistGH
import Formal.QuotCheckDistortion
import Formal.SuspensionSeparated
import Formal.SuspensionDensity
import Formal.SuspensionVolume

/-!
# Convergence to a single spherical suspension, with a uniform band-volume floor

The distance is the infimum of the lengths of polar arcs and the two
routes through the tips. No minimizing segment or transfer is assumed.
-/
noncomputable section
open Real Set Filter Topology Module GromovHausdorff
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof.Common
open MarkedDouble BandLimit Suspension
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}
  {b : ℕ → Schedule} {c T : ℝ} (h : Common paths V b c T)

include h in
theorem uniform : UniformLimit paths b (D c) := by
  intro δ hδ
  let ε := δ / 2 / π
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨γ,hγ,hγ'⟩ := exists_between
    (lt_min (show 0 < π / 2 by positivity) (show 0 < δ / 4 / (1 + ε) by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hγ'
  filter_upwards [h.fits hγ h₁ he] with n hn i x y
  rw [← h.fixed_c n,← h.fixed_T n] at hn
  have H := distortion_bound (paths i) (b n) (h.k_gt n) hγ he hn x y
  rw [h.fixed_c n] at H
  have hε : ε*π = δ/2 := div_mul_cancel₀ _ pi_pos.ne'
  have ht := (lt_div_iff₀ (show 0 < 1 + ε by positivity)).mp h₂
  exact H.trans (by linarith only [ht,hε])

include h in
theorem distinct (x y : Double E π) (hz : D c x y = 0) : x = y :=
  separated h.positive hz

/-- A metric instance on precisely the two-point completion of the polar cylinder. -/
abbrev Limit := h.Model (D c) h.uniform h.distinct

variable [Nonempty I]

theorem length_formula (x y : Double E π) :
    dist (h.modelHomeo (D c) h.uniform h.distinct x)
      (h.modelHomeo (D c) h.uniform h.distinct y) = sInf (costs c x y) := rfl

theorem diam : Metric.diam (univ : Set h.Limit) = π :=
  h.model_diameter (D c) h.uniform h.distinct

theorem uniform_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ghDist (Actual (paths i) (b n)) h.Limit < ε :=
  h.uniform_gh (D c) h.uniform h.distinct he

theorem limit_for_any_order (σ : ℕ → I) :
    Tendsto (fun n => toGHSpace (Actual (paths (σ n)) (b n)))
      atTop (𝓝 (toGHSpace h.Limit)) :=
  h.gh_converges (D c) h.uniform h.distinct σ

/- Riemannian band volume per unit of round angular volume, using
the determinant of the actual south-disk tensor, for every angular frame. -/
include h in
omit [Nonempty I] in
theorem band_volumes (r : ℕ) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, ∀ i, ∀ x : E, ‖x‖ = 1 → ∀ e : PolarFrame x r,
      v ≤ ∫ θ in π/4..π/2, Suspension.density (paths i) (b n) e θ := by
  obtain ⟨v,hv,hv'⟩ := floor_all h r
  refine ⟨v,hv,?_⟩
  filter_upwards [hv'] with n hn i x hx e
  refine hn.2.trans_eq ?_
  unfold profileVolume
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by linarith [pi_pos] : π/4 ≤ π/2)] at hθ
  exact (density_eq _ _ _ hx (hn.1 hθ)).symm

#print axioms uniform
#print axioms uniform_limit
#print axioms limit_for_any_order
#print axioms band_volumes
end Diameter.AngularProof.Common
