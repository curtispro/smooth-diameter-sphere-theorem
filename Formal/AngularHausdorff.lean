import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# An intrinsic Hausdorff measure lower bound from a Lipschitz chart

Use the canonical Borel measurable structure of each metric space.
In dimension equal to its real vector-space dimension, Hausdorff
measure on the target Euclidean space is Haar, so any nonempty open
set has positive measure. The estimate is uniform over source spaces.
-/
noncomputable section
open Set Module MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal MeasureTheory
namespace Diameter.AngularProof
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200

def intrinsicMeasure (d : ℕ) (X : Type) [MetricSpace X] : ℝ≥0∞ :=
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  μH[(d:ℝ)] (univ : Set X)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def imageFloor (U : Set E) (K : ℝ≥0) : ℝ≥0∞ :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  μH[(finrank ℝ E:ℝ)] (interior U) / (K:ℝ≥0∞)^(finrank ℝ E)

theorem imageFloor_pos {U : Set E} (h : (interior U).Nonempty) (K : ℝ≥0) :
    0 < imageFloor U K := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hu : 0 < μH[(finrank ℝ E:ℝ)] (interior U) :=
    (isOpen_interior (s := U)).measure_pos _ h
  exact ENNReal.div_pos hu.ne' (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne

omit [FiniteDimensional ℝ E] in
theorem imageFloor_le {X : Type} [MetricSpace X] {K : ℝ≥0} {F : X → E} {A : Set X}
    {U : Set E} (hk : 0 < K) (hl : LipschitzOnWith K F A) (hi : U ⊆ F '' A) :
    imageFloor U K ≤ intrinsicMeasure (finrank ℝ E) X := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have hK : 0 < (K:ℝ≥0∞) := ENNReal.coe_pos.mpr hk
  have h := hl.hausdorffMeasure_image_le (show 0 ≤ (finrank ℝ E:ℝ) by positivity)
  rw [ENNReal.rpow_natCast] at h
  apply (ENNReal.div_le_iff' (pow_ne_zero _ hK.ne') (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne).mpr
  exact (measure_mono (interior_subset.trans hi)).trans
    (h.trans (mul_le_mul_of_nonneg_left (measure_mono (subset_univ A)) (zero_le _)))

theorem uniform_image_floor {U : Set E} (h : (interior U).Nonempty) {K : ℝ≥0} (hk : 0 < K) :
    ∃ v : ℝ, 0 < v ∧ ∀ (X : Type) [MetricSpace X] (F : X → E) (A : Set X),
      LipschitzOnWith K F A → U ⊆ F '' A →
      ENNReal.ofReal v ≤ intrinsicMeasure (finrank ℝ E) X := by
  obtain ⟨v,_,hv,hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (imageFloor_pos h K)
  exact ⟨v, ENNReal.ofReal_pos.mp hv, fun _ _ _ _ hl hi =>
    hv'.le.trans (imageFloor_le hk hl hi)⟩

#print axioms uniform_image_floor
end Diameter.AngularProof
