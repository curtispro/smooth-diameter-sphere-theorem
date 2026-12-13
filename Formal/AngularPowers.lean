import Formal.AngularComparison
import Formal.PaperFamily

/-!
# The same limiting speed on all twenty-eight marked doubles

The existence of the sequence and its uniform two-sided speed estimates
use neither curve-transfer hypotheses nor a choice of distance on the
limiting suspension.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.MetricPath
open MarkedDouble AngularProof BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [Nontrivial E] {m : Mark E}

theorem Family28.common_speed_limit (H : Family28 m V)
    (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V) :
    ∃ (paths : ∀ i : Fin 28, Angular (power m i.val)) (b : ℕ → Schedule) (c T : ℝ),
      Common (marks := fun i : Fin 28 => power m i.val) paths V b c T ∧
      (∀ n, π/2 < (b n).L ∧ (b n).L < π) ∧
      Tendsto (fun n => (b n).L) atTop (𝓝 π) ∧
      ∀ γ ∈ Ioo 0 (π/2), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        ∀ i, ∀ θ ∈ band γ, ∀ x : E, ‖x‖ = 1 → ∀ (a : ℝ) (X : E), ⟪x,X⟫ = 0 →
          let v := actualSpeed (paths i) (b n) θ x a X
          let w := suspensionSpeed c θ a X
          v ≤ (1+ε)*w ∧ w ≤ (1+ε)*v := by
  obtain ⟨paths,hp,_⟩ := H
  obtain ⟨b,c,T,h⟩ :=
    common_sequence (marks := fun i : Fin 28 => power m i.val) (paths := paths) hd hm hp
  exact ⟨paths,b,c,T,h,h.diameters.1,h.diameters.2,
    fun _ hγ _ he => h.speeds hγ.1 hγ.2 he⟩

#print axioms Family28.common_speed_limit
end Diameter.MetricPath
