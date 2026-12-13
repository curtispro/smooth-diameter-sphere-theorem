import Formal.MetricContinuous
import Formal.ExpMetric

/-! Equality at the center is a consequence of continuity of the pullbacks. -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.ExpSphere
open EndCheck Stereo TwistMark TwistMetric
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Space} {b u : ℝ} {f : ℝ → ℝ} {B : Base} {i : V →L[ℝ] Space}

lemma ray {z : V} (hz : z ≠ 0) : ∃ y, ‖y‖ = 1 ∧ z = ‖z‖ • y :=
  ⟨MarkedDouble.dir z,MarkedDouble.norm_dir hz, (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z).symm⟩

lemma is_unit (hP : ‖P‖ = 1) (hp : ∀ U, ⟪P,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫)
    (b : ℝ) (z : V) : ‖chart P i b z‖ = 1 := by
  by_cases hz : z = 0
  · rwa [hz,origin]
  obtain ⟨y,hy,he⟩ := ray hz
  rw [he,on_ray _ _ _ hy (norm_nonneg _)]
  exact unit b hP (normi hi hy) (hp y) _

lemma dense {A : Type} [TopologicalSpace A] [T2Space A] [Nontrivial V]
    {F H : V → A} (hf : ContinuousAt F 0) (hh : ContinuousAt H 0)
    (he : ∀ᶠ z in 𝓝 (0:V), z ≠ 0 → F z = H z) :
    F =ᶠ[𝓝 (0:V)] H := by
  have hh' : F =ᶠ[𝓝[≠] (0:V)] H := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h hz
    exact h hz
  have h0 : F 0 = H 0 := tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds) (hh.tendsto.mono_left nhdsWithin_le_nhds) hh'
  filter_upwards [he] with z hz
  rcases eq_or_ne z 0 with rfl | hn
  · exact h0
  · exact hz hn

lemma continuous_coord (hP : ‖P‖ = 1) (i : V →L[ℝ] Space) (B : Base) (b u : ℝ) :
    ContinuousAt (QuotCheck.tensorCoord (direct B u) (chart P i b)) 0 := by
  apply QuotCheck.cont_coord _ _ _ (smooth P i b)
  have hp : ‖chart P i b 0‖ = 1 := by rw [origin,hP]
  exact (direct_smooth B u hp).comp (chart P i b 0) (contDiffAt_const.prodMk contDiffAt_id)

lemma chart_germ [Nontrivial V] (hP : ‖P‖ = 1) (hp : ∀ U, ⟪P,i U⟫ = 0)
    (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫)
    (hs : Scales B.W P b f) (hu : u ∈ Icc (0:ℝ) 1)
    (hf : ContDiff ℝ ∞ f) (ho : Return.Pole f) (hb : 0 < b) :
    QuotCheck.tensorCoord (direct B u) (chart P i b) =ᶠ[𝓝 (0:V)] Affine.fixed f b u := by
  have hc : ContinuousAt (Affine.fixed f b u) (0:V) :=
    (Affine.fixed_joint hf ho hb hu (0:V)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  apply dense (continuous_coord hP i B b u) hc
  have ht : Tendsto (fun z : V => ‖z‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:V)
  filter_upwards [ht.eventually hs] with z hz hn
  obtain ⟨y,hy,he⟩ := ray hn
  have h := on_ball (B := B) (f := f) hP hp hi hy (norm_pos_iff.mpr hn)
    (hz (norm_pos_iff.mpr hn)) hu hf ho hb
  rwa [← he] at h

end Diameter.ExpSphere
