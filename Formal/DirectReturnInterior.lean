import Formal.DirectReturnSlice
import Formal.DirectReturnPoint
import Formal.AngularLatitude
import Formal.EndCheckInterior
import Formal.LongProfiles

/-!
# Positivity of the direct affine return on the six-sphere

Every nonpole is on a projected equatorial chart. The pullback of the
actual tensor is the polar form with the new arclength and the new radius.
The same all-coordinate test at the poles follows from the two Cartesian
germ identifications.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo
open TwistMark TwistNorth MetricPath DirectReturn QuotCheck
open Interior (ψ ψ_arc ψ_smooth ψ_norm tensorCoord_ψ)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

local notation "V₅" => EuclideanSpace ℝ (Fin 5)
local notation "V₆" => EuclideanSpace ℝ (Fin 6)

variable {L ε A u : ℝ} {f w : ℝ → ℝ}
    (G : Splice.Good L ε A f w) (he : 0 < ε)
    (hL : π ≤ L) (hr : Splice.Returns L f)

include hL hr in
theorem direct_nonpole (hu : u ∈ Icc (0:ℝ) 1) (x : Space) (hx : ‖x‖ = 1)
    (hp : x ≠ N) (hm : x ≠ -N) : PointTest V₆ (direct (base G he) u) x := by
  obtain ⟨ρ,hρ,Z,hZ,hNZ,heq⟩ := AngularPolar.exists_polar G.room x hx hp hm
  have hd : finrank ℝ Space = finrank ℝ V₅ + 2 := by simp [real_dimension]
  obtain ⟨z,hz0,hz,hn⟩ := AngularPolar.exists_chart N Z TwistNorth.unit hZ hNZ hd
  let p : ℝ × V₅ := (arc L u ρ,0)
  have h₀ : x = ψ G.room hu z p := by
    rw [show p = (arc L u ρ,0) from rfl,ψ_arc,hz0]
    exact heq
  rw [h₀]
  have ha : tensorCoord (direct (base G he) u) (ψ G.room hu z) =ᶠ[𝓝 p]
      polar (radius G.room hu f) z := tensorCoord_ψ G he hu hz hρ
  have hq : ∀ᶠ q in 𝓝 p, ‖ψ G.room hu z q‖ = 1 := by
    have hs : Tendsto Prod.snd (𝓝 p) (𝓝 (0:V₅)) := continuousAt_snd
    filter_upwards [hs.eventually hz] with y hy
    exact ψ_norm G.room hu hy.2.1 hy.2.2
  have hw := radius_smooth G.room hu G.smoothF
  have hi := radius_good G.room hu G hL hr hρ
  have hd₁ : finrank ℝ V₆ = finrank ℝ (ℝ × V₅) := by simp [finrank_prod]
  have hd₂ : finrank ℝ Space = finrank ℝ (ℝ × V₅) + 1 := by simp [finrank_prod,real_dimension]
  exact DirectReturn.test hd₁ hd₂ (ψ_smooth G.room hu hz.self_of_nhds.1) hq ha
    (polar_metric (hz.mono fun _ h => h.1) hn hw hi.1)
    (polar_pos hd TwistNorth.unit hz hn hw hi)

include hL hr in
theorem direct_curved_of_poles
    (north : ∀ {u : ℝ}, u ∈ Icc (0:ℝ) 1 → ∃ φ : V₆ → Space, φ 0 = N ∧
      ContDiffAt ℝ ∞ φ 0 ∧ (∀ᶠ q in 𝓝 0, ‖φ q‖ = 1) ∧
      tensorCoord (direct (base G he) u) φ =ᶠ[𝓝 0] EndCheck.Affine.fixed f (Marking.northSpeed L) u)
    (south : ∀ {u : ℝ}, u ∈ Icc (0:ℝ) 1 → ∃ φ : V₆ → Space, φ 0 = -N ∧
      ContDiffAt ℝ ∞ φ 0 ∧ (∀ᶠ q in 𝓝 0, ‖φ q‖ = 1) ∧
      tensorCoord (direct (base G he) u) φ =ᶠ[𝓝 0] EndCheck.Affine.fixed (fun s => f (L-s)) 1 u) :
    ∀ u ∈ Icc (0:ℝ) 1, Curved V₆ (direct (base G he) u) := by
  intro t ht
  have hd : finrank ℝ Space = finrank ℝ V₆ + 1 := by simp [real_dimension]
  apply curved_of_points
  intro x hx
  by_cases hp : x = N
  · rw [hp]
    exact pole_test rfl hd G.smoothF G.northPole (Marking.northSpeed_pos G.room) ht (north ht)
  by_cases hm : x = -N
  · rw [hm]
    exact pole_test rfl hd (G.smoothF.comp (contDiff_const.sub contDiff_id)) G.southPole
      one_pos ht (south ht)
  exact direct_nonpole G he hL hr ht x hx hp hm

#print axioms direct_nonpole
#print axioms direct_curved_of_poles
end Diameter.Stereo
