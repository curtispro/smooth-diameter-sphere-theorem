import Formal.CapKoszul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! From a frame bracket and its first jet to a curvature tensor.
No curvature symmetry is assumed. We use Jacobi for the *fields*,
including the derivative of the structure functions. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Diameter.SouthCheck
open CapKoszul FourFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

structure Algebraic (F : T → T → T → T → ℝ) : Prop where
  fst : ∀ a b c d, F a b c d = -F b a c d
  exch : ∀ a b c d, F a b c d = F c d a b
  add : ∀ a b c d e, F (a+b) c d e = F a c d e + F b c d e
  smul : ∀ (r : ℝ) a b c d, F (r • a) b c d = r * F a b c d

variable {F : T → T → T → T → ℝ} (h : Algebraic F)
def Algebraic.left (a b : T) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun c d => F c d a b)
    (fun x y z => h.add x y z a b) (fun r x y => h.smul r x y a b)
    (fun x y z => by dsimp only; rw [h.fst, h.add, h.fst x y, h.fst x z]; ring)
    (fun r x y => by dsimp only; rw [h.fst,h.smul,h.fst x y,smul_eq_mul]; ring)

theorem Algebraic.left_apply (a b c d : T) : h.left a b c d = F a b c d :=
  h.exch c d a b

def Algebraic.tensor : Curv T :=
  LinearMap.mk₂ ℝ h.left
    (fun x y z => by ext a b; simp only [LinearMap.add_apply,h.left_apply,h.add])
    (fun r x y => by ext a b; simp only [LinearMap.smul_apply,smul_eq_mul,h.left_apply,h.smul])
    (fun x y z => by
      ext a b
      simp only [LinearMap.add_apply,h.left_apply]
      rw [h.fst,h.add,h.fst x y,h.fst x z]
      ring)
    (fun r x y => by
      ext a b
      simp only [LinearMap.smul_apply,smul_eq_mul,h.left_apply]
      rw [h.fst,h.smul,h.fst x y]
      ring)

theorem Algebraic.eval (a b c d : T) : h.tensor a b c d = F a b c d := h.left_apply a b c d

theorem Algebraic.sym : Symm h.tensor := by
  constructor
  · intro a b c d
    rw [h.eval,h.eval,h.fst]
  · intro a b c d
    rw [h.eval,h.eval,h.exch]

end

local notation "T" => E × V

theorem comm (a b : T) : pair a b = pair b a := by
  simp only [pair,real_inner_comm a.1,real_inner_comm a.2]
theorem plus (a b c : T) : pair (a+b) c = pair a c + pair b c := by
  simp only [pair, Prod.fst_add,Prod.snd_add,inner_add_left]
  ring
theorem minus (a b c : T) : pair (a-b) c = pair a c - pair b c := by
  simp only [pair,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
  ring
theorem times (r : ℝ) (a b : T) : pair (r • a) b = r * pair a b := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left]
  ring
theorem extp {a b : T} (h : ∀ c, pair a c = pair b c) : a = b := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro x
    simpa [pair] using h (H x)
  · apply ext_inner_right ℝ
    intro x
    simpa [pair] using h (W x)

structure FrameJet (f : Frame E V) : Prop where
  anti : ∀ x y, f.b x y = -f.b y x
  antis : ∀ a x y z, f.db a x y z = -f.db a y x z
  ba : ∀ x y z, f.b (x+y) z = f.b x z + f.b y z
  bs : ∀ (r : ℝ) x y, f.b (r • x) y = r • f.b x y
  da : ∀ a b x y z, f.db (a+b) x y z = f.db a x y z + f.db b x y z
  ds : ∀ (r : ℝ) a x y z, f.db (r • a) x y z = r * f.db a x y z
  dxa : ∀ a x y z t, f.db a (x+y) z t = f.db a x z t + f.db a y z t
  dxs : ∀ (r : ℝ) a x y z, f.db a (r • x) y z = r * f.db a x y z
  dza : ∀ a x y z t, f.db a x y (z+t) = f.db a x y z + f.db a x y t
  dzs : ∀ (r : ℝ) a x y z, f.db a x y (r • z) = r * f.db a x y z
  koszul : ∀ x y z, 2*pair (f.G x y) z =
    pair (f.b x y) z - pair (f.b y z) x + pair (f.b z x) y
  jacobi : ∀ x y z t, f.db x y z t + f.db y z x t + f.db z x y t =
    pair (f.b (f.b y z) x) t + pair (f.b (f.b z x) y) t + pair (f.b (f.b x y) z) t

namespace FrameJet
variable {f : Frame E V} (h : FrameJet f)
include h

theorem negp (a b c : T) : pair (f.b a b) c = -pair (f.b b a) c := by
  rw [h.anti]
  simp [pair,add_comm]

theorem torsion (a b : T) : f.G a b - f.G b a = f.b a b := by
  apply extp
  intro z
  rw [minus]
  linarith only [h.koszul a b z,h.koszul b a z,h.negp a b z,h.negp b z a,h.negp z a b]

theorem metric (a b c : T) : pair (f.G a b) c = -pair (f.G a c) b := by
  linarith only [h.koszul a b c,h.koszul a c b,h.negp a b c,h.negp b c a,h.negp c a b]

theorem deriv_metric (a b c d : T) : dG f a b c d = - dG f a b d c := by
  unfold dG
  rw [h.antis a b c,h.antis a c d,h.antis a d b]
  ring

theorem deriv_torsion (a b c d : T) : dG f a b c d - dG f a c b d = f.db a b c d := by
  unfold dG
  rw [h.antis a c b,h.antis a d c,h.antis a b d]
  ring

theorem ga (a b c : T) : f.G (a+b) c = f.G a c + f.G b c := by
  apply extp
  intro z
  have hh := h.koszul (a+b) c z
  rw [h.ba,plus,comm (f.b c z),plus,h.negp z,h.ba,plus] at hh
  rw [plus]
  linarith only [hh,h.koszul a c z,h.koszul b c z,h.negp z a c,h.negp z b c,
     comm a (f.b c z),comm b (f.b c z)]

theorem gs (r : ℝ) (a b : T) : f.G (r • a) b = r • f.G a b := by
  apply extp
  intro z
  have hh := h.koszul (r • a) b z
  rw [h.bs,times,comm (f.b b z),times,h.negp z,h.bs,times] at hh
  rw [times]
  linear_combination hh/2 - r * (h.koszul a b z)/2 - r*(h.negp z a b)/2 -
    r*(comm a (f.b b z))/2

theorem negG (a b c : T) : f.G (f.b b a) c = -(f.G (f.b a b) c) := by
  rw [h.anti b a]
  simpa using h.gs (-1) (f.b a b) c

theorem cyclic (a b c d : T) :
    curv f a b d c + curv f b c d a + curv f c a d b = 0 := by
  have t (x y z : T) : pair (f.G y z) (f.G x d) - pair (f.G z y) (f.G x d) =
      pair (f.b (f.b y z) x) d - pair (f.G (f.b y z) x) d := by
    rw [← minus,h.torsion,comm,h.metric,← h.torsion (f.b y z) x, minus]
    ring
  unfold curv
  linarith only [h.jacobi a b c d,h.deriv_torsion a b c d,h.deriv_torsion b c a d,
    h.deriv_torsion c a b d,t a b c,t b c a,t c a b]

theorem first (a b c d : T) : curv f a b c d = - curv f b a c d := by
  unfold curv
  rw [h.negG a b]
  simp only [pair,Prod.fst_neg, Prod.snd_neg,inner_neg_left]
  ring

theorem last (a b c d : T) : curv f a b c d = - curv f a b d c := by
  unfold curv
  rw [h.deriv_metric a b d,h.deriv_metric b a d,h.metric (f.b a b) d]
  rw [comm (f.G b d),comm (f.G a d)]
  ring

theorem exchange (a b c d : T) : curv f a b c d = curv f c d a b := by
  have h1 := h.cyclic a b c d
  have h2 := h.cyclic a b d c
  have h3 := h.cyclic a c d b
  have h4 := h.cyclic b c d a
  rw [h.last a b, h.last b c, h.first c a, h.last a c] at h1
  rw [h.last b d,h.first d a, h.last a d] at h2
  rw [h.first d a] at h3
  rw [h.last c d, h.first d b] at h4
  linarith only [h1,h2,h3,h4,h.last c d a b]

theorem alg : Algebraic (curv f) := by
  refine ⟨h.first,h.exchange,?_,?_⟩
  · intro a b c d e
    unfold curv dG
    rw [h.da,h.da,h.da,h.dxa,h.dza,h.antis c d (a+b),h.dxa,h.antis c d a,h.antis c d b,
      h.ba,h.ga,h.ga,h.ga,plus,plus,comm (f.G c e),plus,comm (f.G a d),comm (f.G b d)]
    ring
  · intro r a b c d
    unfold curv dG
    rw [h.ds,h.ds,h.ds,h.dxs,h.dzs,h.antis b c (r • a),h.dxs,h.antis b c a,h.bs,
      h.gs,h.gs,h.gs,times,times,comm (f.G b d),times,comm (f.G a c)]
    ring

end FrameJet

#print axioms FrameJet.alg
#print axioms Algebraic.sym
end Diameter.SouthCheck
