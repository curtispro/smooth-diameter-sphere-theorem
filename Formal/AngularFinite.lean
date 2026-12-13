import Formal.AngularInverseChart
import Formal.AngularHausdorff
import Formal.AngularBand

noncomputable section
open Module Bundle Set MeasureTheory Manifold Filter Metric
open scoped ENNReal NNReal ContDiff Topology MeasureTheory
namespace Diameter.AngularProof

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4300

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [MetricSpace M] [ChartedSpace H M]

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

variable [FiniteDimensional ℝ E]

include I in
theorem local_finite [MeasurableSpace M] [BorelSpace M] (x : M) :
    ∃ A ∈ 𝓝 x, μH[(finrank ℝ E:ℝ)] A < ⊤ := by
  letI := FiniteDimensional.proper ℝ E
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨K,r,hr,hL⟩ := inverse_ball I x
  let U := ball (extChartAt I x x) r ∩ range I
  have hu : (extChartAt I x) ⁻¹' U ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    unfold U
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  let A := (extChartAt I x) ⁻¹' U ∩ (extChartAt I x).source
  refine ⟨A,inter_mem hu (extChartAt_source_mem_nhds x),?_⟩
  have hA : A ⊆ (extChartAt I x).symm '' U := by
    intro p hp
    exact ⟨_,hp.1,(extChartAt I x).left_inv hp.2⟩
  have hm : μH[(finrank ℝ E:ℝ)] U < ⊤ := by
    have sub : U ⊆ closedBall (extChartAt I x x) r := inter_subset_left.trans ball_subset_closedBall
    exact (measure_mono sub).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hb := hL.hausdorffMeasure_image_le (show 0 ≤ (finrank ℝ E:ℝ) by positivity)
  rw [ENNReal.rpow_natCast] at hb
  exact ((measure_mono hA).trans hb).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hm)

include I in
theorem compact_finite [CompactSpace M] : intrinsicMeasure (finrank ℝ E) M < ⊤ := by
  letI := borel M
  letI : BorelSpace M := ⟨rfl⟩
  choose A ha hb using local_finite I (M := M)
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover A ha
  change μH[(finrank ℝ E:ℝ)] (univ : Set M) < ⊤
  rw [show (univ : Set M) = ⋃ x ∈ s, A x from hs.symm]
  exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun x _ => hb x)

#print axioms compact_finite
end Diameter.AngularProof

namespace Diameter.AngularProof
open MarkedDouble ExplicitDisk
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E}

theorem actual_finite (g : Angular m) (b : Schedule) :
    intrinsicMeasure (finrank ℝ E) (Actual g b) < ⊤ := by
  letI := geometry g b
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := E) b.L
  letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
    ⟨(metric g b).toRiemannianMetric⟩
  letI : IsRiemannianManifold 𝓘(ℝ,E) (Double E b.L) := intrinsic g b
  exact compact_finite 𝓘(ℝ,E) (M := Double E b.L)

#print axioms actual_finite
end Diameter.AngularProof
