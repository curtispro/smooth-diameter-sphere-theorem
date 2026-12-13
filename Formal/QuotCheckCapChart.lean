import Formal.QuotCheckSouthBase
import Formal.QuotCheckSouthFiber
import Formal.QuotCheckTwist
import Formal.TwistCap

/-!
# Realization of the cap metric in a nine-dimensional product chart

The parameter in the compact family, the immersed local parametrization
and the germ of the pulled-back metric are produced at each point of the
closed cap, including the pole and the boundary of the support.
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

theorem cap_chart (G : Splice.Good L ε A f w) (he : 0 < ε) (hd : finrank ℝ V = 6)
    (hu : u ∈ Icc (0:ℝ) 1) (X : Space) (hX : ‖X‖ = 1)
    (hc : Compression.height (embed X) ≤ a) :
    ∃ (s : SouthCheck.Params V) (hs : s ∈ SouthCheck.values) (x : V × Lie → Space),
      Source x fiber 0 ∧ x 0 = X ∧ MetricNear ((base G he).total u x fiber) 0 ∧
      ∀ᶠ q in 𝓝 (0 : V × Lie), ∀ U W, (base G he).total u x fiber q U W =
        SouthCheck.Lift.metric (SouthCheck.potential a s)
          (SouthCheck.Round.radius (SouthCheck.capData a_pos s hs) ε A)
          q.1 (fiber q) (U.1, fderiv ℝ fiber q U) (W.1, fderiv ℝ fiber q W) := by
  obtain ⟨s,y,hs,hu',h₀,hy,hz,hg⟩ := south_base hX hc hu hd
  have h := south_source hd hy
  have hc' : Compression.height (embed (y 0)) ≤ a := by rwa [h₀]
  refine ⟨s,hs,y ∘ Prod.fst,h,h₀,?_,TwistCap.coefficients G he s hs hu' hc' hy hz hg fiber⟩
  filter_upwards [h.hx,h.dx,h.dv,h.inj] with q hq ha hb hi
  exact (base G he).total_metric u hq ha hb hi

#print axioms cap_chart
end Diameter.QuotCheck
