import Formal.FullPrescription
import Formal.CompletePaper
import Formal.SuspensionStatement

/-!
# Conditional smooth instability on the actual alternating doubles

The two atlases on a fixed topological double must be supplied separately.
The only smooth-topology hypothesis of the main implication is that the
unit doubles for powers zero and one are not diffeomorphic. No classification
of a limit space is used.
-/
noncomputable section
open scoped Manifold ContDiff
namespace Diameter.Paper
open TwistMark MarkedDouble MetricPath
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

/-- Specify the two atlases explicitly even when the radii and the carriers coincide. -/
abbrev DoubleDiffeo {D L : ℝ} (hD : 0 < D) (hL : 0 < L) (m n : Mark Space) :=
  @Diffeomorph ℝ _ Space _ _ Space _ _ Space _ Space _
    𝓘(ℝ,Space) 𝓘(ℝ,Space)
    (Double Space D) _ (charts hD m)
    (Double Space L) _ (charts hL n) ∞

/-- The single external classification statement needed by the alternation argument. -/
def DifferentDoubles : Prop :=
  let h₂ : (0:ℝ) < 2 := by norm_num
  IsEmpty (DoubleDiffeo h₂ h₂ (power dpr 0) (power dpr 1))

/-- Identification of the double glued by the identity with the standard sphere. -/
def StandardIdentity : Prop :=
  letI := charts (show (0:ℝ) < 2 by norm_num) (power dpr 0)
  Nonempty (Double Space 2 ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7)

theorem different_of_exotic (h : ExoticDPR) (e : StandardIdentity) : DifferentDoubles := by
  let h₂ : (0:ℝ) < 2 := by norm_num
  have h₁ : power dpr 1 = dpr := by rfl
  change IsEmpty (DoubleDiffeo h₂ h₂ (power dpr 0) (power dpr 1))
  rw [h₁]
  obtain ⟨f⟩ := e
  constructor
  intro g
  let gi : DoubleDiffeo h₂ h₂ dpr (power dpr 0) :=
    @Diffeomorph.symm ℝ _ Space _ _ Space _ _ Space _ Space _
      𝓘(ℝ,Space) 𝓘(ℝ,Space)
      (Double Space 2) _ (charts h₂ (power dpr 0))
      (Double Space 2) _ (charts h₂ dpr) ∞ g
  exact h.false (@Diffeomorph.trans ℝ _ Space _ _ Space _ _
    (EuclideanSpace ℝ (Fin 7)) _ _ Space _ Space _ (EuclideanSpace ℝ (Fin 7)) _
    𝓘(ℝ,Space) 𝓘(ℝ,Space) (𝓡 7)
    (Double Space 2) _ (charts h₂ dpr)
    (Double Space 2) _ (charts h₂ (power dpr 0))
    S7 _ _ ∞ gi f)

/-- Power zero at even indices and power one at odd indices. -/
def alternating (n : ℕ) : Fin 28 := ⟨n % 2, by omega⟩

theorem alternating_even (n : ℕ) : (alternating (2*n)).val = 0 :=
  Nat.mul_mod_right 2 n

theorem alternating_odd (n : ℕ) : (alternating (2*n + 1)).val = 1 :=
  Nat.succ_mod_two_eq_one_iff.mpr (Nat.mul_mod_right 2 n)

/-- All members of some tail of the alternating sequence are pairwise diffeomorphic. -/
def TailDiffeomorphic (b : ℕ → Schedule) : Prop :=
  ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    Nonempty (DoubleDiffeo (b i).length_pos (b j).length_pos
      (power dpr (alternating i).val) (power dpr (alternating j).val))

private def composeDouble {D L K : ℝ} {hD : 0 < D} {hL : 0 < L} {hK : 0 < K}
    {m n p : Mark Space} (f : DoubleDiffeo hD hL m n) (g : DoubleDiffeo hL hK n p) :
    DoubleDiffeo hD hK m p :=
  @Diffeomorph.trans ℝ _ Space _ _ Space _ _ Space _ _ Space _ Space _ Space _
    𝓘(ℝ,Space) 𝓘(ℝ,Space) 𝓘(ℝ,Space)
    (Double Space D) _ (charts hD m) (Double Space L) _ (charts hL n)
    (Double Space K) _ (charts hK p) ∞ f g

theorem distinct_at_lengths (h : DifferentDoubles) {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    IsEmpty (DoubleDiffeo hD hL (power dpr 0) (power dpr 1)) := by
  let h₂ : (0:ℝ) < 2 := by norm_num
  constructor
  intro f
  let e₀ := rescaleDiffeomorph h₂ hD (power dpr 0)
  let e₁ := rescaleDiffeomorph hL h₂ (power dpr 1)
  exact h.false (composeDouble (composeDouble e₀ f) e₁)

theorem alternation_not_stable (h : DifferentDoubles) (b : ℕ → Schedule) :
    ¬ TailDiffeomorphic b := by
  rintro ⟨N,H⟩
  have HN := H (2*N) (2*N+1) (by omega) (by omega)
  rw [alternating_even,alternating_odd] at HN
  obtain ⟨f⟩ := HN
  exact (distinct_at_lengths h _ _).false f

#print axioms different_of_exotic
#print axioms distinct_at_lengths
#print axioms alternation_not_stable
end Diameter.Paper
