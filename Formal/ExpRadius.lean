import Formal.ExpCartesian
import Formal.AngularPoles
import Formal.TwistProduct

/-! # Cartesian radius on both ends, including the centers -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Stereo
open TwistMark TwistNorth Marking ExpSphere
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
 {L ε A : ℝ} {f w : ℝ → ℝ} (G : Splice.Good L ε A f w) (he : 0 < ε) {i : V →L[ℝ] Space}

omit [Nontrivial V] in
lemma r_cont {P : Space} (hP : ‖P‖ = 1) (b : ℝ) (i : V →L[ℝ] Space) :
    ContinuousAt (fun z => (base G he).r (ExpSphere.chart P i b z)) 0 := by
  apply ContinuousAt.comp (g := (base G he).r) (f := ExpSphere.chart P i b)
    _ (ExpSphere.smooth _ _ _).continuous.continuousAt
  exact ((base G he).smoothR _ (by rw [origin,hP])).continuousAt

lemma radius_north (hp : ∀ U, ⟪N,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫) :
    (fun z => (base G he).r (ExpSphere.chart N i (northSpeed L) z)) =ᶠ[𝓝 0] fun z => w ‖z‖ := by
  apply ExpSphere.dense (r_cont G he TwistNorth.unit _ _) (G.smoothW.continuous.comp continuous_norm).continuousAt
  have ht : Tendsto (fun z : V => ‖z‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:V)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr G.room))] with z hz hn
  change ‖z‖ < L - π/2 at hz
  have hs : ‖z‖ ∈ Ioo 0 L := ⟨norm_pos_iff.mpr hn,by linarith [pi_pos]⟩
  obtain ⟨y,hy,heq⟩ := ExpSphere.ray hn
  have hx : marking L (L-‖z‖) = π - northSpeed L * ‖z‖ := by
    rw [marking_affine G.room (by linarith)]
    ring
  have hc : ExpSphere.chart N i (northSpeed L) z = Interior.point (marking L (L-‖z‖)) (i y) := by
    conv_lhs => rw [heq,on_ray _ _ _ hy hs.1.le]
    rw [Interior.point,ExpSphere.point,hx,cos_pi_sub,sin_pi_sub,neg_neg]
  rw [hc]
  exact TwistProduct.radius G hs (normi hi hy) (hp _)

lemma radius_south (hp : ∀ U, ⟪-N,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫) :
    (fun z => (base G he).r (ExpSphere.chart (-N) i 1 z)) =ᶠ[𝓝 0] fun z => w (L-‖z‖) := by
  apply ExpSphere.dense (r_cont G he (by rw [norm_neg,TwistNorth.unit]) _ _)
    (G.smoothW.continuous.comp (continuous_const.sub continuous_norm)).continuousAt
  have ht : Tendsto (fun z : V => ‖z‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:V)
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < 5*π/12))] with z hz hn
  change ‖z‖ < 5*π/12 at hz
  have hs : L-‖z‖ ∈ Ioo 0 L := ⟨by linarith [G.room,pi_pos],sub_lt_self _ (norm_pos_iff.mpr hn)⟩
  obtain ⟨y,hy,heq⟩ := ExpSphere.ray hn
  have hc : ExpSphere.chart (-N) i 1 z = Interior.point (marking L (L-(L-‖z‖))) (i y) := by
    conv_lhs => rw [heq,on_ray _ _ _ hy (norm_nonneg _)]
    rw [Interior.point,ExpSphere.point,sub_sub_cancel,marking_identity L hz.le,one_mul,smul_neg,neg_smul]
  rw [hc]
  exact TwistProduct.radius G hs (normi hi hy) (by simpa only [inner_neg_left, neg_eq_zero] using hp y)

#print axioms radius_north
#print axioms radius_south
end Diameter.Stereo
