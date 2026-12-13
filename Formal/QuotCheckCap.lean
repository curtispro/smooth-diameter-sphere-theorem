import Formal.QuotCheckCapChart
import Formal.SouthCheckBridge
import Formal.TwistStereo

/-!
# The closed southern cap in the compressed connection deformation

The actual pulled-back metric is identified with the moving-frame metric.
Positivity upstairs and the submersion theorem imply the normalized-chart
test downstairs, uniformly for the fixed profile choices.
-/
noncomputable section
open Filter Topology Module Real Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric Stereo
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L ε A u : ℝ} {f w : ℝ → ℝ}

theorem connection_cap (G : Splice.Good L ε A f w) (he : 0 < ε) (hd : finrank ℝ V = 6)
    (hp : SouthCheck.PositiveCap V a_pos ε A)
    (hu : u ∈ Icc (0:ℝ) 1) (X : Space) (hX : ‖X‖ = 1)
    (hc : Compression.height (embed X) ≤ a) : PointTest V ((base G he).tensor u) X := by
  obtain ⟨s,hs,x,c,h₀,hm,hg⟩ := cap_chart G he hd hu X hX hc
  rw [← h₀]
  apply c.positive (base_invariant G he) hd
  exact SouthCheck.Bundle.positive (v := fiber) a_pos he hp s hs hm fiber_one fiber_chart
    (Eventually.of_forall fiber_inv) hg

#print axioms connection_cap
end Diameter.QuotCheck
