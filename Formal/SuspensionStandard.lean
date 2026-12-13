import Formal.SuspensionSphere
import Formal.TwistMark
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The standard Euclidean unit sphere as target of the underlying
homeomorphism, including the quaternionic case of dimension seven. -/
noncomputable section
open Real Set WithLp Module
namespace Diameter.MarkedDouble

def restrictSphere {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    UnitSphere E ≃ₜ UnitSphere F where
  toFun x := ⟨e x.val,mem_sphere_zero_iff_norm.mpr ((e.norm_map x.val).trans (unit_norm x))⟩
  invFun x := ⟨e.symm x.val,mem_sphere_zero_iff_norm.mpr ((e.symm.norm_map x.val).trans (unit_norm x))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

def standardSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] {D : ℝ} (hD : 0 < D)
    {n : ℕ} (hd : finrank ℝ E = n) :
    Double E D ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
  have h : finrank ℝ (Extended E) = n+1 := by
    rw [(prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,finrank_prod,
      finrank_self,hd,add_comm]
  let e := (stdOrthonormalBasis ℝ (Extended E)).reindex (finCongr h)
  exact (topologicalSphere hD).trans (restrictSphere e.repr)

def standardSeven {D : ℝ} (hD : 0 < D) :
    Double TwistMark.Space D ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 :=
  standardSphere hD TwistMark.real_dimension

#print axioms standardSphere
#print axioms standardSeven
end Diameter.MarkedDouble
