import Formal.AngularTangent
import Formal.AngularBasis

/-!
# The sectional bound on every linearly independent pair

The test now quantifies directly over two arbitrary actual tangent vectors
and only assumes their linear independence. This strengthens the existence
of an area-one test pair for every plane in the tangent space.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule} {d : ℝ}

def AllIndependent {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ,E) x)) :
    Prop :=
  ∀ x : M, ∀ U W : TangentSpace 𝓘(ℝ,E) x, LinearIndependent ℝ ![U,W] → 1 < sectionAt A x U W

theorem near_congr {H J : E → SliceChart.Form E} {x : E}
    (h : QuotCheck.MetricNear H x) (e : J =ᶠ[𝓝 x] H) : QuotCheck.MetricNear J x := by
  filter_upwards [h,eventually_eventually_nhds.mpr e] with z hz he
  change J =ᶠ[𝓝 z] H at he
  refine ⟨hz.smooth.congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.eq_of_nhds]
    exact hz.pos
  · rw [he.eq_of_nhds]
    exact hz.symm

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem chart_near (g : Angular m) (b : Schedule) (x : Double E b.L) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    QuotCheck.MetricNear (coeffAt (metric g b) x) (chartAt E x x) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  refine near_congr ?_ (coeffAt_disk g b x)
  by_cases hx : level x < b.L
  · have he : chartAt E x = north E b.length_pos := if_pos hx
    rw [he,if_pos hx]
    exact north_near g ((north E b.length_pos).map_source hx)
  · have he : chartAt E x = south b.length_pos m := if_neg hx
    have hp := (south_mem b.length_pos m x).mpr (b.length_pos.trans_le (le_of_not_gt hx))
    rw [he,if_neg hx]
    exact south_near g ((south b.length_pos m).map_source hp)

omit [Nontrivial E] in
theorem DiskPlanes.independent {H : E → SliceChart.Form E} {z : E}
    (h : DiskPlanes H z) (hm : QuotCheck.MetricNear H z) (X Y : E)
    (hi : LinearIndependent ℝ ![X,Y]) : 1 < QuotCheck.sec H z X Y := by
  let P := Submodule.span ℝ ({X,Y} : Set E)
  have hp : finrank ℝ P = 2 := by
    have hrange : Set.range ![X,Y] = {X,Y} := by
      ext p
      simp [or_comm]
    have hdim := finrank_span_eq_card hi
    rw [hrange] at hdim
    simpa using hdim
  obtain ⟨U,W,hspan,hgram,hsec⟩ := h P hp
  have hu : U ∈ P := by
    rw [← hspan]
    exact Submodule.subset_span (by simp)
  have hw : W ∈ P := by
    rw [← hspan]
    exact Submodule.subset_span (by simp)
  rw [AngularBasis.sec_span hm hu hw (hgram.trans_ne one_ne_zero)]
  exact hsec

variable [FiniteDimensional ℝ V]

theorem all_independent (h : Verified g V b d) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    AllIndependent (metric g b) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  intro x U W hi
  exact (chart_planes h x).independent (chart_near g b x) U W hi

theorem actual_independent (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) {η : ℝ} (he : 0 < η) :
    ∃ b : Schedule, b.scale < η ∧ π/2 < b.L ∧ π - η < b.L ∧ b.L < π ∧
      Intrinsic g b b.L ∧
        (letI := charts b.length_pos m
         letI := manifold b.length_pos m
         AllIndependent (metric g b)) := by
  obtain ⟨b,h,h₁,h₂,h₃,h₄⟩ := almost_maximal g hd hm hp he
  exact ⟨b,h₁,h₂,h₃,h₄,h.distance,all_independent h⟩

#print axioms chart_near
#print axioms all_independent
#print axioms actual_independent
end Diameter.AngularProof
