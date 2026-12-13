import Formal.EndCheckFixed
import Formal.Differential

/-!
# The actual tangent representation at either pole

Use the six-dimensional subspace of two imaginary quaternions. The same
space is the tangent hyperplane at either end. In radial Cartesian charts
the action is simultaneous conjugation. We verify its infinitesimal map,
its adjoint and the associated product projection.
-/
noncomputable section
open Real Set Filter Topology WithLp
open scoped Quaternion ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck.Polar
open Diameter.Compression Diameter.Differential

abbrev axis : Ambient := (0,1)
abbrev Tang := tangent axis
abbrev Lie := Differential.space
abbrev emb := forget axis

theorem tangent_iff (z : Euclidean) : z ∈ Tang ↔ z.1.re = 0 ∧ z.2.re = 0 := by
  change (z.1.re = 0 ∧ ⟪toLp 2 axis,z⟫ = 0) ↔ _
  rw [prod_inner_apply]
  change (z.1.re = 0 ∧ ⟪(0:ℍ),z.1⟫ + ⟪(1:ℍ),z.2⟫ = 0) ↔ _
  simp [Quaternion.inner_def]

theorem opposite : tangent (-axis) = Tang := by
  ext z
  change (z.1.re = 0 ∧ ⟪-(toLp 2 axis),z⟫ = 0) ↔
    (z.1.re = 0 ∧ ⟪toLp 2 axis,z⟫ = 0)
  simp

theorem dim : Module.finrank ℝ Tang = 6 := by
  let F : Euclidean →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := fun z => (z.1.re,z.2.re)
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have he : LinearMap.ker F = Tang := by
    ext z
    rw [LinearMap.mem_ker,tangent_iff]
    exact Prod.mk_eq_zero
  have hr : Function.Surjective F := fun y => ⟨toLp 2 ((y.1 : ℍ),(y.2 : ℍ)),rfl⟩
  have hd : Module.finrank ℝ Euclidean = 8 := by
    rw [(prodContinuousLinearEquiv 2 ℝ ℍ ℍ).toLinearEquiv.finrank_eq, Module.finrank_prod,
      Quaternion.finrank_eq_four]
  have hl := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, he, hd, finrank_top, Module.finrank_prod,
    Module.finrank_self] at hl
  omega

theorem preserves (z : Tang) (u : Lie) : toLp 2 (K (emb z) u.val) ∈ Tang := by
  rw [tangent_iff]
  change (K (emb z) u.val).1.re = 0 ∧ (K (emb z) u.val).2.re = 0
  simp [K_apply]
  constructor <;> ring

def action (z : Tang) : Lie →L[ℝ] Tang :=
  ((prodContinuousLinearEquiv 2 ℝ ℍ ℍ).symm.toContinuousLinearMap.comp
    ((K (emb z)).comp Lie.subtypeL)).codRestrict Tang (preserves z)

theorem coordinates (z : Tang) (u : Lie) : emb (action z u) = K (emb z) u.val := rfl

def K₀ : Tang →L[ℝ] Lie →L[ℝ] Tang :=
  let l : Tang →ₗ[ℝ] Lie →L[ℝ] Tang := {
    toFun := action
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro q
      apply forget_injective axis
      change emb (action (x+y) q) = _
      rw [ContinuousLinearMap.add_apply, map_add, coordinates, coordinates, coordinates, map_add]
      simp [K_apply, mul_add, add_mul]
      constructor <;> abel
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro q
      apply forget_injective axis
      change emb (action (r • x) q) = _
      simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, map_smul, coordinates]
      simp [K_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
  l.toContinuousLinearMap

def L₀ : Action Tang Lie :=
  let a : (Lie →L[ℝ] Tang) ≃ₗᵢ[ℝ] Tang →L[ℝ] Lie := ContinuousLinearMap.adjoint
  a.toContinuousLinearEquiv.toContinuousLinearMap.comp K₀

theorem adj (z : Tang) : L₀ z = (K₀ z)† := rfl

theorem alternating (z : Tang) : L₀ z z = 0 := by
  apply ext_inner_right ℝ
  intro q
  rw [adj,ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
  exact (K_tangent (emb z) q.val).2

open Midpoint in
theorem differential (z : Tang) (u : Lie) :
    HasDerivAt (orbit (emb z) u.val) (emb (K₀ z u)) 0 := K_deriv _ u.property

theorem project_deriv (z X : Tang) (u : Lie) :
    fderiv ℝ P (emb z,1) (emb X,u.val) = emb (X-K₀ z u) := by
  rw [map_sub,dP_one _ _ (show u.val.re = 0 from u.property)]
  rfl

theorem cometric (f : ℝ → ℝ) (μ : Tang → ℝ) (z : Tang) :
    co f μ L₀ z = (op f z).inverse + μ z • (K₀ z).comp ((K₀ z)†) := by
  exact congrArg (fun a : Lie →L[ℝ] Tang => (op f z).inverse + μ z • a.comp ((K₀ z)†))
    (ContinuousLinearMap.adjoint_adjoint (K₀ z))

#print axioms dim
#print axioms project_deriv
#print axioms alternating
end Diameter.EndCheck.Polar
