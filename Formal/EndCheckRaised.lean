import Formal.EndCheckTransfer
import Formal.ExpRadius

/-!
# The two pole tests for every raised vertical radius

Apply the Cartesian curvature calculation to the actual tensor at
connection parameter zero, for the original and all raised radii.
The two meridian speeds and both inward profiles are retained.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck.Polar
open TwistMark TwistNorth ExpSphere Marking
open TwistMetric (Base infinitesimal)
open QuotCheck (tensorCoord PointTest)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {B : Base} {P : Space} {b L ε A : ℝ} {f g w : ℝ → ℝ}

theorem raised_test (hK : ∀ a, infinitesimal P a = 0) (hP : ‖P‖ = 1)
    (hi : ∀ U, ⟪P,incl U⟫ = 0)
    (hf : ContDiff ℝ ∞ f) (hp : Return.Pole f)
    (hg : ContDiff ℝ ∞ g) (he : EvenGerm g)
    (hr : (fun z => B.r (chart P incl b z)) =ᶠ[𝓝 0] fun z => g ‖z‖)
    (ha : Scales B.W P b f) (hb : 0 < b)
    (s : ℝ) (hs : 0 ≤ s) (hd : finrank ℝ V = 6) :
    PointTest V ((B.raiseRadius s hs).tensor 0) P := by
  have hu : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hj := chart_germ (B := B) (f := f) hP hi incl_inner ha hu hf hp hb
  rw [Stereo.d0] at hj
  have hj' : tensorCoord (B.raiseRadius s hs).underlying (chart P incl b) =ᶠ[𝓝 0] cart f := by
    filter_upwards [hj] with z hz
    exact hz.trans (Affine.fixed_start f b z)
  have he' : EvenGerm (fun r => g r + s) := he.mono fun _ h => congrArg (· + s) h
  have hr' : (fun z => (B.raiseRadius s hs).r (chart P incl b z)) =ᶠ[𝓝 0]
      fun z => g ‖z‖ + s := hr.mono fun _ h => congrArg (· + s) h
  exact local_test (B := B.raiseRadius s hs) (g := fun r => g r + s)
    hK (is_unit hP hi incl_inner b) hf hp (hg.add contDiff_const) he' hr' hj' hd

variable (G : Splice.Good L ε A f w) (hε : 0 < ε)

theorem north_test (s : ℝ) (hs : 0 ≤ s) (hd : finrank ℝ V = 6) :
    PointTest V (((Stereo.base G hε).raiseRadius s hs).tensor 0) N :=
  raised_test (B := Stereo.base G hε) north_K TwistNorth.unit incl_north
    G.smoothF G.northPole G.smoothW G.northEven (Stereo.radius_north G hε incl_north incl_inner)
    (Stereo.scale_north G) (northSpeed_pos G.room) s hs hd

theorem south_test (s : ℝ) (hs : 0 ≤ s) (hd : finrank ℝ V = 6) :
    PointTest V (((Stereo.base G hε).raiseRadius s hs).tensor 0) (-N) := by
  have hf : ContDiff ℝ ∞ (fun r => f (L-r)) := G.smoothF.comp (contDiff_const.sub contDiff_id)
  have hg : ContDiff ℝ ∞ (fun r => w (L-r)) := G.smoothW.comp (contDiff_const.sub contDiff_id)
  exact raised_test (B := Stereo.base G hε) south_K (by rw [norm_neg,TwistNorth.unit]) incl_south
    hf G.southPole hg G.southEven (Stereo.radius_south G hε incl_south incl_inner)
    (Stereo.scale_south G) one_pos s hs hd

#print axioms north_test
#print axioms south_test
end Diameter.EndCheck.Polar
