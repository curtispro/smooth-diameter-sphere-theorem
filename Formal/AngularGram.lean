import Formal.AngularBasis

/-! # Positive curvature from the orthonormal frame tests -/
noncomputable section
open Filter Topology Set Module
open scoped ContDiff
namespace Diameter.QuotCheck
open AngularBasis
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → SliceChart.Form E} {p : E}

theorem make_unit {X : E} (h : 0 < G p X X) :
    G p ((Real.sqrt (G p X X))⁻¹ • X) ((Real.sqrt (G p X X))⁻¹ • X) = 1 := by
  rw [map_smul (G p),ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

variable [FiniteDimensional ℝ E]

theorem positive_of_unit (hm : MetricNear G p)
    (h : ∀ X Y, G p X X = 1 → G p Y Y = 1 → G p X Y = 0 → 0 < num G p X Y) :
    ∀ X Y, 0 < gram G p X Y → 0 < num G p X Y := by
  intro X Y hg
  have hx : 0 < G p X X := by
    apply hm.self_of_nhds.pos
    intro he
    simp [gram,he] at hg
  let D := (-G p X Y) • X + (G p X X) • Y
  have ho : G p X D = 0 := by
    simp only [D,map_add,map_smul,smul_eq_mul]
    ring
  have hd : 0 < G p D D := by
    have he : G p D D = G p X X * gram G p X Y := by
      rw [show D = _ from rfl,map_add (G p),ContinuousLinearMap.add_apply,
        map_smul (G p),map_smul (G p),ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
      change _ * G p X D + _ * G p Y D = _
      rw [ho]
      simp only [D,map_add,map_smul,smul_eq_mul,gram,hm.self_of_nhds.symm Y X]
      ring
    rw [he]
    exact mul_pos hx hg
  let a := (Real.sqrt (G p X X))⁻¹
  let b := (Real.sqrt (G p D D))⁻¹
  have hu : 0 < num G p (a • X) (b • D) := h _ _ (make_unit hx) (make_unit hd) (by
    rw [map_smul (G p),ContinuousLinearMap.smul_apply,map_smul,ho,smul_zero,smul_zero])
  have he := change_num hm X D a 0 0 b
  rw [zero_smul,zero_smul,add_zero,zero_add] at he
  rw [he] at hu
  have hv := pos_of_mul_pos_right hu (sq_nonneg _)
  have hf := change_num hm X Y 1 0 (-G p X Y) (G p X X)
  rw [one_smul,zero_smul,add_zero] at hf
  change num G p X D = _ at hf
  rw [hf] at hv
  exact pos_of_mul_pos_right hv (sq_nonneg _)

#print axioms positive_of_unit
end Diameter.QuotCheck
