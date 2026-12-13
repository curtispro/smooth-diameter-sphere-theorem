import Formal.StereoSmooth
import Formal.TwistBase
/-! # A smooth global base for the explicit compressed quaternionic twist -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Real
namespace Diameter.Stereo
open TwistMark TwistNorth TwistMetric
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {L ε A : ℝ} {f w : ℝ → ℝ}

def base (G : Splice.Good L ε A f w) (he : 0 < ε) : TwistMetric.Base where
  W := W G.room f
  r := rad G.room ε A w
  frame := fun _ hx => invertible G hx
  smoothW := fun _ hx => (smooth G hx).1
  cap := by
    intro x hx hc
    rw [W,dir_eq hx]
    exact (cap_frame G hx (by simpa only [latitude,lat] using hc)).1
  smoothR := fun _ hx => (smooth G hx).2
  radius := fun _ hx => positive G he hx
  same := fun _ hx => invariant G hx

#print axioms base
end Diameter.Stereo
