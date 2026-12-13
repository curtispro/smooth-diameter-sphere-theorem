import Formal.SouthCheckJet
import Formal.SouthCheckQuaternion
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Curvature and covariant derivative from the ordinary coordinate
one-form on the base in normal coordinates at a point, in the section v=1. -/
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
namespace Diameter.SouthCheck
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev One (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] := E →L[ℝ] V
abbrev Two (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] := E →L[ℝ] One E V
abbrev Three (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] := E →L[ℝ] Two E V

class Ops (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  br : V →L[ℝ] V →L[ℝ] V
  anti : ∀ u v, br u v = - br v u
  cyclic : ∀ u v w, ⟪br u v,w⟫ = ⟪br v w,u⟫
  jac : ∀ x y z, br (br x y) z + br (br y z) x + br (br z x) y = 0
  quat : ∀ u v, ⟪u,v⟫ = 0 → ‖br u v‖^2 = 4*(‖u‖*‖v‖)^2

instance : Ops Vertical := ⟨C,C_anti,C_cyclic,C_jac,C_orth⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Ops V]

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

def twist (A : One E V) : V →L[ℝ] One E V :=
  ((compL ℝ E V V).flip A).comp Ops.br
def omega (A : One E V) (P : Two E V) : Two E V :=
  P - P.flip + (twist A).comp A
def alt (F : Three E V) : Three E V :=
  F - ((flipₗᵢ ℝ E E V).toContinuousLinearEquiv.toContinuousLinearMap.comp F)

def ads (A : One E V) (W : Two E V) : Three E V :=
  (((compL ℝ E (One E V) (One E V)).comp (compL ℝ E V V)).comp Ops.br
    |>.flip W).comp A

def Domega (A : One E V) (P : Two E V) (Q : Three E V) : Three E V :=
  alt (Q + (compL ℝ E V (One E V) (twist A)).comp P) + ads A (omega A P)

theorem omega_apply (A : One E V) (P : Two E V) (x y : E) :
    omega A P x y = P x y - P y x + Ops.br (A x) (A y) := rfl

theorem Domega_apply (A : One E V) (P : Two E V) (Q : Three E V) (a x y : E) :
    Domega A P Q a x y =
    Q a x y + Ops.br (P a x) (A y) - (Q a y x + Ops.br (P a y) (A x)) +
      Ops.br (A a) (omega A P x y) := rfl

theorem omega_alt (A : One E V) (P : Two E V) (x y : E) :
    omega A P x y = -omega A P y x := by
  rw [omega_apply,omega_apply,Ops.anti (A x)]
  abel

theorem Domega_alt (A : One E V) (P : Two E V) (Q : Three E V) (a x y : E) :
    Domega A P Q a x y = - Domega A P Q a y x := by
  rw [Domega_apply,Domega_apply,omega_alt A P x y,map_neg]
  abel

theorem Domega_bianchi (A : One E V) (P : Two E V) (Q : Three E V) (hs : ∀ a b, Q a b = Q b a)
    (a x y : E) : Domega A P Q a x y + Domega A P Q x y a + Domega A P Q y a x = 0 := by
  rw [Domega_apply,Domega_apply,Domega_apply,Ops.anti (A a) (omega A P x y),
    Ops.anti (A x) (omega A P y a),Ops.anti (A y) (omega A P a x)]
  simp only [omega_apply,hs y a,hs y x,hs x a,map_add,map_sub,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  rw [show (0 : V) = -(Ops.br (Ops.br (A a) (A x)) (A y) + Ops.br (Ops.br (A x) (A y)) (A a) + Ops.br (Ops.br (A y) (A a)) (A x)) by rw [Ops.jac,neg_zero]]
  abel

def field (z : ℝ) (g : E) (A : One E V) (P : Two E V) (Q : Three E V)
    (hs : ∀ a b, Q a b = Q b a) : Fields E V where
  z := z
  grad := g
  «ω» := omega A P
  D := Domega A P Q
  C := Ops.br
  skew := omega_alt _ _
  dskew := Domega_alt _ _ _
  bianchi := Domega_bianchi _ _ _ hs
  anti := Ops.anti
  cyclic := Ops.cyclic
  jac := Ops.jac
  quat := Ops.quat

variable (B : E → One E V) (hb : ContDiffAt ℝ ∞ B 0)

def curvature (q : E) := omega (B q) (fderiv ℝ B q)

def atCenter (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0) : Fields E V :=
  field z g (B 0) (fderiv ℝ B 0) (fderiv ℝ (fderiv ℝ B) 0)
    (hb.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))

include hb in
theorem covariant (z : ℝ) (g a x y : E) :
    (atCenter B z g hb).D a x y =
      fderiv ℝ (fun q => curvature B q x y) 0 a + Ops.br (B 0 a) (curvature B 0 x y) := by
  have hB := (hb.differentiableAt (by simp)).hasFDerivAt
  have hP := ((hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have X := hasFDerivAt_const x (0:E) (𝕜 := ℝ)
  have Y := hasFDerivAt_const y (0:E) (𝕜 := ℝ)
  have hp := ((hP.clm_apply X).clm_apply Y).fun_sub ((hP.clm_apply Y).clm_apply X)
  have hc := (Ops.br.hasFDerivAt.comp 0 (hB.clm_apply X)).clm_apply (hB.clm_apply Y)
  change Domega (B 0) (fderiv ℝ B 0) (fderiv ℝ (fderiv ℝ B) 0) a x y = fderiv ℝ (fun q => fderiv ℝ B q x y - fderiv ℝ B q y x +
    Ops.br (B q x) (B q y)) 0 a + Ops.br (B 0 a) (omega (B 0) (fderiv ℝ B 0) x y)
  have eq := (hp.fun_add hc).fderiv
  simp only [Function.comp_apply] at eq
  rw [Domega_apply,eq]
  simp
  rw [Ops.anti (B 0 x)]
  abel

#print axioms covariant
#print axioms Domega_bianchi
end Diameter.SouthCheck
