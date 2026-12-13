import Formal.SuspensionCost
import Formal.ExpSphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Riemannian volume of the common regular band in polar coordinates

The density here is a determinant of the metric of the marked double,
read in its second disk. The angular factor is measured in an arbitrary
round orthonormal frame. The radial coordinate is θ, not arclength.
-/
noncomputable section
open Real Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : Mark E} {n : ℕ} (g : Angular m) (b : Schedule)

structure PolarFrame (x : E) (n : ℕ) where
  e : Fin n → E
  tangent : ∀ j, ⟪x,e j⟫ = 0
  inner : ∀ j l, ⟪e j,e l⟫ = if j = l then 1 else 0

theorem has_frame [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hd : finrank ℝ E = finrank ℝ V + 1) {x : E} (hx : ‖x‖ = 1) :
    Nonempty (PolarFrame x (finrank ℝ V)) := by
  obtain ⟨i,hi,hi'⟩ := ExpSphere.frame x hx hd
  let e := stdOrthonormalBasis ℝ V
  exact ⟨⟨fun j => i (e j),fun j => hi (e j),fun j l =>
    (hi' (e j) (e l)).trans (e.inner_eq_ite j l)⟩⟩

def radial : Option (Fin n) → ℝ
  | none => 1
  | some _ => 0

variable {x : E} (p : PolarFrame x n)

def field : Option (Fin n) → E
  | none => 0
  | some j => p.e j

lemma field_tangent (j : Option (Fin n)) : ⟪x,field p j⟫ = 0 := by
  cases j with
  | none => exact inner_zero_right _
  | some j => exact p.tangent j

def velocity (θ : ℝ) (j : Option (Fin n)) :=
  (-radial j / b.k) • x + southAngle b θ • field p j

def coefficients (θ : ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  Matrix.of fun j l => ExplicitDisk.S g b (southAngle b θ • x)
    (velocity b p θ j) (velocity b p θ l)

def density (θ : ℝ) := √(coefficients g b p θ).det

def diagonal (θ : ℝ) : Option (Fin n) → ℝ
  | none => (1/b.k)^2
  | some _ => (radius b.c b.k b.scale θ)^2

lemma coefficients_eq (hx : ‖x‖ = 1) {θ : ℝ} (ht : θ ∈ roundRegion b.k b.scale b.T) :
    coefficients g b p θ = Matrix.diagonal (diagonal b θ) := by
  ext j l
  unfold coefficients velocity
  rw [Matrix.of_apply,south_band g b ht hx (field_tangent p j) (field_tangent p l)]
  cases j <;> cases l <;>
    simp [Matrix.diagonal_apply,field,radial,diagonal,p.inner,pow_two]

theorem density_eq (hx : ‖x‖ = 1) {θ : ℝ} (ht : θ ∈ roundRegion b.k b.scale b.T) :
    density g b p θ = radius b.c b.k b.scale θ ^ n / b.k := by
  have hr : 0 ≤ radius b.c b.k b.scale θ :=
    (div_nonneg (mul_nonneg b.hc (sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2).le) b.hk.le).trans
      (radius_lower b.hc' b.hk b.ha ht.1)
  rw [density,coefficients_eq _ _ _ hx ht,Matrix.det_diagonal,Fintype.prod_option]
  simp only [diagonal,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  rw [← pow_mul,mul_comm 2 n,pow_mul,← mul_pow,one_div,inv_mul_eq_div]
  exact Real.sqrt_sq (div_nonneg (pow_nonneg hr n) b.hk.le)

#print axioms has_frame
#print axioms density_eq
end Diameter.Suspension
