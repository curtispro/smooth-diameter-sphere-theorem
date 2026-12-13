import Formal.ExpCartesian
import Formal.AngularPoles

/-! # Both Cartesian charts for the direct interpolation -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Stereo
open TwistMark TwistNorth Marking ExpSphere
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {L ε A u : ℝ} {f w : ℝ → ℝ} (G : Splice.Good L ε A f w) (he : 0 < ε)
local notation "V₆" => EuclideanSpace ℝ (Fin 6)

lemma axis_chart {P : Space} {b : ℝ} {g : ℝ → ℝ} (hP : ‖P‖ = 1)
    (hf : ContDiff ℝ ∞ g) (hp : Return.Pole g) (hb : 0 < b)
    (hs : Scales ((base G he).W) P b g) (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ ψ : V₆ → Space, ψ 0 = P ∧ ContDiffAt ℝ ∞ ψ 0 ∧ (∀ᶠ q in 𝓝 (0:V₆), ‖ψ q‖ = 1) ∧
       QuotCheck.tensorCoord (direct (base G he) u) ψ =ᶠ[𝓝 (0:V₆)] EndCheck.Affine.fixed g b u := by
  have hd : finrank ℝ Space = finrank ℝ V₆ + 1 := by simp [TwistMark.real_dimension]
  obtain ⟨i,hi,hj⟩ := ExpSphere.frame P hP hd
  exact ⟨ExpSphere.chart P i b,origin _ _ _, (ExpSphere.smooth _ _ _).contDiffAt,
    Eventually.of_forall (is_unit hP hi hj b),chart_germ hP hi hj hs hu hf hp hb⟩

theorem pole_north (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ ψ : V₆ → Space, ψ 0 = N ∧ ContDiffAt ℝ ∞ ψ 0 ∧ (∀ᶠ q in 𝓝 (0:V₆), ‖ψ q‖ = 1) ∧
      QuotCheck.tensorCoord (direct (base G he) u) ψ =ᶠ[𝓝 (0:V₆)]
        EndCheck.Affine.fixed f (northSpeed L) u :=
  axis_chart G he TwistNorth.unit G.smoothF G.northPole (northSpeed_pos G.room) (scale_north G) hu

theorem pole_south (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ ψ : V₆ → Space, ψ 0 = -N ∧ ContDiffAt ℝ ∞ ψ 0 ∧ (∀ᶠ q in 𝓝 (0:V₆), ‖ψ q‖ = 1) ∧
      QuotCheck.tensorCoord (direct (base G he) u) ψ =ᶠ[𝓝 (0:V₆)]
        EndCheck.Affine.fixed (fun s => f (L-s)) 1 u :=
  axis_chart G he (by rw [norm_neg,TwistNorth.unit]) (G.smoothF.comp (contDiff_const.sub contDiff_id))
    G.southPole one_pos (scale_south G) hu

#print axioms pole_north
#print axioms pole_south
end Diameter.Stereo
