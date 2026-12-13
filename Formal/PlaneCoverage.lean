import Formal.BandMotion

/-! Every plane in coordinate units admits an adapted pair in angular h units. -/
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace Diameter.Band

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem adapted (hE : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 < r)
    (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) :
    ∃ (X Y : E) (a b : ℝ), Orthonormal ℝ ![X,Y] ∧ a^2+b^2 = 1 ∧
      Submodule.span ℝ {((0:ℝ),r⁻¹ • X),(a,b • r⁻¹ • Y)} = P := by
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.smulOfNeZero ℝ E r⁻¹
    (inv_ne_zero hr.ne'))
  have hrk := (e.symm.submoduleMap P).finrank_eq.symm.trans hP
  obtain ⟨X,Y,a,b,hXY,hab,_,_,hspan⟩ := Planes.plane_basis hE _ hrk
  refine ⟨X,Y,a,b,hXY,hab,?_⟩
  have hs := congrArg (Submodule.map e.toLinearMap) hspan
  rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton] at hs
  have back : (P.map e.symm.toLinearMap).map e.toLinearMap = P := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    simp only [Submodule.mem_comap,Submodule.mem_map]
    exact ⟨fun ⟨y,hy,he⟩ => e.symm.injective he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  have eq : e.toLinearMap (a,b • Y) = (a,b • r⁻¹ • Y) := by
    change (a, r⁻¹ • b • Y) = _
    rw [smul_comm]
  rw [eq] at hs
  exact hs.trans back

/-- Derivative of the shape for a constant angular parameter. -/
theorem frozen_riccati {r : ℝ → ℝ} {s : ℝ} (hr : 0 < r s)
    (h₁ : DifferentiableAt ℝ r s) (h₂ : DifferentiableAt ℝ (deriv r) s) :
    let S := fun t => (deriv r t/r t) • (1 : E →L[ℝ] E);
    -deriv S s - (S s)^2 = (-deriv (deriv r) s/r s) • (1 : E →L[ℝ] E) := by
  have hh := (h₂.hasDerivAt.fun_div h₁.hasDerivAt hr.ne').smul_const (1 : E →L[ℝ] E)
  dsimp only
  rw [hh.deriv,pow_two ((deriv r s / r s) • (1 : E →L[ℝ] E))]
  ext x
  simp only [ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    smul_smul,← neg_smul,← sub_smul]
  congr 1
  field_simp
  ring

theorem round_tilt {r d e a b : ℝ} (hr : 0 < r) (h₁ : 1 < -e/r)
    (h₂ : 1 < (1-d^2)/r^2) (hab : a^2+b^2 = 1) :
    1 < a^2*(-e/r) + b^2*(1/r^2 - d/r*(d/r)) := by
  have he : 1/r^2 - d/r*(d/r) = (1-d^2)/r^2 := by field_simp
  rw [he]
  have hm := lt_min h₁ h₂
  linarith only [hm, mul_le_mul_of_nonneg_left (min_le_left (-e/r) ((1-d^2)/r^2))
    (sq_nonneg a),mul_le_mul_of_nonneg_left (min_le_right (-e/r) ((1-d^2)/r^2))
    (sq_nonneg b),congrArg (fun t => t*min (-e/r) ((1-d^2)/r^2)) hab]

#print axioms adapted
end Diameter.Band
