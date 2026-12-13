import Formal.SouthCheckTangent
import Formal.QuotCheckMetric

/-! An arbitrary local parametrization with imaginary projection the
identity is enough for the coordinate calculation. -/
noncomputable section
open Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
namespace Diameter.SouthCheck.Bundle
open Lift Round DoubleWarp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical
local notation "H" => E × ℍ

def proj : H →L[ℝ] T :=
  (ContinuousLinearMap.fst ℝ E ℍ).prod (project.comp (ContinuousLinearMap.snd ℝ E ℍ))

def graph (v : T → ℍ) (p : T) : H := (p.1,v p)
def Dgraph (v : T → ℍ) (p X : T) : H := (X.1,fderiv ℝ v p X)

theorem inj {q : ℍ} (hq : q.re ≠ 0) {U W : ℍ}
    (hu : ⟪q,U⟫ = 0) (hw : ⟪q,W⟫ = 0) (h : project U = project W) : U = W := by
  have he : U.im = W.im := congrArg Subtype.val h
  have hi := congrArg (fun x : ℍ => x.imI) he
  have hj := congrArg (fun x : ℍ => x.imJ) he
  have hk := congrArg (fun x : ℍ => x.imK) he
  simp at hi hj hk
  refine Quaternion.ext U W ?_ hi hj hk
  apply mul_left_cancel₀ hq
  simp [Quaternion.inner_def,hi,hj,hk] at hu hw
  linarith

theorem tang_equiv (q u : ℍ) : ⟪q,u⟫ = (star q * u).re := by
  simp [Quaternion.inner_def]

def Fiber (v : T → ℍ) (p : T) : Prop :=
  ContDiffAt ℝ ∞ v p ∧ ‖v p‖ = 1 ∧ ∀ X, project (fderiv ℝ v p X) = X.2

variable {v : E × Vertical → ℍ} {p : E × Vertical}
theorem dtangent (hv : ∀ᶠ q in 𝓝 p, Fiber v q) (U : T) :
    ⟪v p, fderiv ℝ v p U⟫ = 0 := by
  have hd := (hv.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.norm_sq
  have he : (fun q => ‖v q‖^2) =ᶠ[𝓝 p] (fun _ => (1:ℝ)^2) := hv.mono fun _ h => by simp only [h.2.1]
  have hx := congrArg (fun f : T →L[ℝ] ℝ => f U) he.fderiv_eq
  rw [hd.fderiv,fderiv_const_apply] at hx
  rw [two_smul] at hx
  change ⟪v p, fderiv ℝ v p U⟫ + ⟪v p, fderiv ℝ v p U⟫ = 0 at hx
  linarith

theorem projected (hr : (v p).re ≠ 0) (hv : ∀ᶠ q in 𝓝 p, Fiber v q)
    (Z : H) (hz : (star (v p)*Z.2).re = 0) : Dgraph v p (proj Z) = Z := by
  apply Prod.ext
  · rfl
  · exact inj hr (dtangent hv _) ((tang_equiv _ _).trans hz) (hv.self_of_nhds.2.2 _)

variable (B : E → One E Vertical) (r : E → ℝ)
def ambient (x : T) (s : H) := moving B r s.1 s.2 x
def F (v : T → ℍ) (x p : T) := proj (ambient B r x (graph v p))

theorem pushes (hr : (v p).re ≠ 0) (hv : ∀ᶠ q in 𝓝 p, Fiber v q) (x : T) :
    Dgraph v p (F B r v x p) = moving B r p.1 (v p) x :=
  projected hr hv _ (tangent B r _ _ hv.self_of_nhds.2.1 x)

theorem spans (v : T → ℍ) (h : v 0 = 1) (hr : 0 < r 0) :
    Function.Surjective (fun x => F B r v x 0) := by
  intro X
  have hi : X.2.val.re = 0 := X.2.property
  obtain ⟨a,ha⟩ := span_at_center B r hr (X.1,X.2.val) hi
  refine ⟨a,?_⟩
  change proj (moving B r 0 (v 0) a) = _
  rw [h,ha]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change X.2.val.im = X.2.val
    apply Quaternion.ext <;> simp [hi]

#print axioms pushes
#print axioms spans
end Diameter.SouthCheck.Bundle
