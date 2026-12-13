import Formal.SouthCheckCap

/-! The potential is smooth on an open neighborhood of the chart center,
even for the larger closed parameter set used in the compactness estimate. -/
noncomputable section
open Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace Diameter.SouthCheck
open Diameter.Blakers Diameter.Compression Diameter.Differential
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} {z : Ambient}

theorem prepared (h : prep 1 z ∈ region a) :
    ContDiffAt ℝ ∞ (gauge a 1) z := by
  have hc := (compress_on_region h).comp z (smooth_prep 1).contDiffAt
  have hu (y) (hy : prep 1 y ∈ region a) : compress a (prep 1 y) ∈ sphere := by
    refine ⟨prep_re a 1 y,?_⟩
    change energy (compress a (prep 1 y)) = 1
    have hp : 0 < energy (raw a (prep 1 y)) := hy
    rw [compress, energy_scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨U,hU,hu',F,hF,he⟩ := blakers_chart (hu z h)
  refine ((hF.contDiffAt (hU.mem_nhds hu')).comp z hc).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually (hU.eventually_mem hu'),
    (smooth_prep 1).continuous.continuousAt.eventually ((region_open a).eventually_mem h)]
    with y hy hyr
  exact he ⟨hy,hu y hyr⟩

theorem prepared_A (h : prep 1 z ∈ region a) : ContDiffAt ℝ ∞ (A a 1) z := by
  have hg := prepared h
  exact ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contDiffAt.comp z
    (smooth_star.contDiffAt.comp z hg)).clm_comp (hg.fderiv_right (by simp))

theorem nearby_potential (ha : 0 < a) (s : Params E) (hs : s ∈ values) :
    ∀ᶠ p in 𝓝 (0:E), ContDiffAt ℝ ∞ (potential a s) p := by
  have h : prep 1 (normal s 0) ∈ region a := by
    rw [normal_zero,prep_eq 1 hs.2.1.1]
    exact raw_energy_pos ha ⟨by norm_num,hs.2.1.1⟩
  have hc := (fixed_index (chart_smooth s)).continuousAt
  have hn : ∀ᶠ p in 𝓝 (0:E), 0 < 1 - ⟪p,p⟫ := by
    have ht : ContinuousAt (fun p : E => 1 - ⟪p,p⟫) 0 := by fun_prop
    exact ht.eventually (lt_mem_nhds (by simp))
  filter_upwards [hc.eventually ((smooth_prep 1).continuous.continuousAt.eventually
    ((region_open a).eventually_mem h)),hn] with p hp hq
  have hs : ContDiffAt ℝ ∞ (normal s) p :=
    (((contDiffAt_const.sub (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt hq.ne').smul
      contDiffAt_const).add s.2.2.1.contDiff.contDiffAt
  have hk := (prepared_A hp).comp p hs
  exact contDiffAt_const.smul (contDiffAt_const.clm_comp
    (hk.clm_comp (hs.fderiv_right (by simp))))

#print axioms nearby_potential
end Diameter.SouthCheck
