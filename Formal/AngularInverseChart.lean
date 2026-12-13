/-
The chart segment argument below adapts the proof of
`eventually_riemannianEDist_le_edist_extChartAt` from
Mathlib.Geometry.Manifold.Riemannian.Basic
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Finite intrinsic Hausdorff measure on a compact Riemannian manifold

We use the segment argument of mathlib's
`eventually_riemannianEDist_le_edist_extChartAt`, with two moving
endpoints in one controlled convex ball. This gives a Lipschitz bound
for the inverse chart on that ball. A finite subcover suffices.
-/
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

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

theorem inverse_ball (x : M) :
    ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧
      LipschitzOnWith K (extChartAt I x).symm (ball (extChartAt I x x) r ∩ range I) := by
  obtain ⟨K,_,hd⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r,hr,hc⟩ :=
    Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x) hd)
  refine ⟨K,r,hr,?_⟩
  intro u hu v hv
  let l := ContinuousAffineMap.lineMap (R := ℝ) u v
  let c := (extChartAt I x).symm ∘ l
  have hs : Icc 0 1 ⊆ ⇑l ⁻¹' (ball (extChartAt I x x) r ∩ range I) := by
    simp only [← image_subset_iff,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap,l]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hu hv
  have h₁ : MapsTo l (Icc 0 1) (extChartAt I x).target := fun _ ht => (hc (hs ht)).1
  have hl : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,E) 1 l (Icc 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact l.contDiff.contDiffOn
  have hm : ContMDiffOn 𝓘(ℝ) I 1 c (Icc 0 1) := (contMDiffOn_extChartAt_symm x).comp hl h₁
  rw [IsRiemannianManifold.out (I := I)]
  apply (riemannianEDist_le_pathELength hm
    (by simp [c,l,ContinuousAffineMap.coe_lineMap_eq])
    (by simp [c,l,ContinuousAffineMap.coe_lineMap_eq]) zero_le_one).trans
  rw [← lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have he : mfderivWithin 𝓘(ℝ) I c (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I) (l t)) ∘L
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) l (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (h₁ ht)
    · exact hl.mdifferentiableOn le_rfl t ht
    · exact h₁.mono_right (extChartAt_target_subset_range x)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have he' : mfderivWithin 𝓘(ℝ) I c (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I) (l t))
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) l (Icc 0 1) t 1) := congr($he 1)
  rw [he']
  apply (ContinuousLinearMap.le_opNorm_enorm _ _).trans
  gcongr
  · exact (hc (hs ht)).2.le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_rfl

#print axioms inverse_ball
end Diameter.AngularProof
