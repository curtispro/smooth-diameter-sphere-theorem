import Formal.DirectReturnInterior
import Formal.DirectPole

/-! # The full direct interpolation in the fixed sphere marking -/

noncomputable section
open Real Set
namespace Diameter.Stereo
open MetricPath
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

variable {L ε A : ℝ} {f w : ℝ → ℝ}

theorem direct_curved (G : Splice.Good L ε A f w) (he : 0 < ε)
    (hL : π ≤ L) (hr : Splice.Returns L f) :
    ∀ u ∈ Icc (0:ℝ) 1, Curved (EuclideanSpace ℝ (Fin 6)) (direct (base G he) u) :=
  direct_curved_of_poles G he hL hr (fun {_} hu => pole_north G he hu)
    (fun {_} hu => pole_south G he hu)

theorem return_to_round (G : Splice.Good L ε A f w) (he : 0 < ε)
    (hL : π ≤ L) (hr : Splice.Returns L f) :
    Route (EuclideanSpace ℝ (Fin 6)) (base G he).underlying MetricPath.round :=
  direct_route G he (direct_curved G he hL hr)

#print axioms direct_curved
#print axioms return_to_round
end Diameter.Stereo
