import Formal.AngularBand
import Formal.AngularSequence

/-!
# Uniform convergence of actual metric speeds on fixed angular bands

Every member of the marked family satisfies the same two speed bounds
for every south-frame velocity. The comparison is with the polar metric
of the spherical suspension over the round link at the common scale.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble ExplicitDisk BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}

def actualSpeed {m : Mark E} (g : Angular m) (b : Schedule) (θ : ℝ)
    (x : E) (a : ℝ) (X : E) : ℝ :=
  let r := southAngle b θ
  let v := (-a / b.k) • x + r • X
  Real.sqrt (S g b (r • x) v v)

def suspensionSpeed (c θ a : ℝ) (X : E) := Real.sqrt (a^2 + ((c*sin θ)*‖X‖)^2)

variable [FiniteDimensional ℝ E] [Nontrivial E]
  {b : ℕ → Schedule} {c T : ℝ} (h : Common paths V b c T)
include h

theorem Common.speeds {γ ε : ℝ} (hγ : 0 < γ) (hγ' : γ < π/2) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ∀ θ ∈ band γ, ∀ x : E, ‖x‖ = 1 → ∀ (a : ℝ) (X : E), ⟪x,X⟫ = 0 →
      let v := actualSpeed (paths i) (b n) θ x a X
      let w := suspensionSpeed c θ a X
      v ≤ (1+ε)*w ∧ w ≤ (1+ε)*v := by
  filter_upwards [h.fits hγ hγ' he] with n hn i θ ht x hx a X hX
  obtain ⟨hu,hl,hr,h₁,h₂⟩ := hn.2 θ ht
  rw [← h.fixed_T n] at hu
  have hs : actualSpeed (paths i) (b n) θ x a X =
      speed (1/(b n).k) (radius c (b n).k (b n).scale θ) a ‖X‖ := by
    rw [← h.fixed_c n]
    exact south_speed _ _ hu hx hX a
  have hw : suspensionSpeed c θ a X = speed 1 (link c θ) a ‖X‖ := by
    simp only [suspensionSpeed,speed,one_mul,link]
  dsimp only
  rw [hs,hw]
  constructor
  · apply speed_compare _ _ (by positivity) (by have hk := (b n).hk; positivity) hr.le _ h₂
    rw [mul_one]
    exact (one_div_le_one_div_of_le one_pos (h.k_gt n).le).trans (by simp [he.le])
  · apply speed_compare _ _ (by positivity) zero_le_one hl.le _ h₁
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (b n).hk,one_mul]
    exact hn.1

/-- The normalized polar integral has a positive floor independent of n.
This is a statement about the explicit volume density on the band. -/
theorem Common.density {A : ℝ} (hA : 0 < A) :
    0 < volumeFloor A c ∧ ∀ᶠ n in atTop,
      (Icc (π/4) (π/2) ⊆ roundRegion (b n).k (b n).scale (b n).T) ∧
      volumeFloor A c ≤ A * (∫ θ in π/4..π/2, (radius (b n).c (b n).k (b n).scale θ)^6 / (b n).k) := by
  refine ⟨volumeFloor_pos hA h.positive,?_⟩
  filter_upwards [h.fits (show 0 < π/4 by positivity) (by linarith [pi_pos]) zero_lt_one] with n hn
  rw [h.fixed_c n,h.fixed_T n]
  refine ⟨?_,volume_lower hA h.positive (by linarith [h.small]) (b n).hk (h.k_lt n).le (b n).ha⟩
  intro θ hθ
  exact (hn.2 θ ⟨hθ.1,by linarith [hθ.2,pi_pos]⟩).1

#print axioms Common.speeds
#print axioms Common.density
end Diameter.AngularProof
