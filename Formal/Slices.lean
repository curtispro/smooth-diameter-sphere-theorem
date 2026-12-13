import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Slices of a metric dt² + h(t)

T models local smooth fields, P the product neighborhood. Equality of
scalar fields means equality throughout P. This permits differentiation of
identities. The unit field n has closed metric dual (in the model, dt).
The bracket is the torsion-free difference of connection terms. Jacobi
and the commutator law on scalar products are explicit assumptions.
No curvature identity is assumed. The map pr is tangential projection,
specified only through pairings. The slice connection is defined by
projection of the ambient connection.

Scalar differentiation is represented by additive maps on functions.
Only the action on smooth quantities is prescribed. In a smooth model
one can precompose with a linear projection onto the smooth subspace.
-/

noncomputable section
namespace Diameter.Slices

variable {T P : Type*} [AddCommGroup T]

def bracket (D : T → T → T) (X Y : T) : T := D X Y - D Y X

def curvature (D : T → T → T) (X Y Z : T) : T :=
  D X (D Y Z) - D Y (D X Z) - D (bracket D X Y) Z

structure Data (T P : Type*) [AddCommGroup T] where
  n : T
  g : T →+ T →+ (P → ℝ)
  nabla : T →+ T →+ T
  pr : T →+ T
  d : T → (P → ℝ) →+ (P → ℝ)
  symm : ∀ X Y, g X Y = g Y X
  nondeg : ∀ X, (∀ Y, g X Y = 0) → X = 0
  unit : g n n = 1
  constant : ∀ X, d X 1 = 0
  pairing : ∀ X Y, g (pr X) Y = g X Y - g X n * g Y n
  compat : ∀ X Y Z, d X (g Y Z) = g (nabla X Y) Z + g Y (nabla X Z)
  closed : ∀ X Y, d X (g Y n) - d Y (g X n) = g (nabla X Y - nabla Y X) n
  comm : ∀ X Y Z W, d X (d Y (g Z W)) - d Y (d X (g Z W)) =
    d (nabla X Y - nabla Y X) (g Z W)
  jacobi : ∀ X Y Z, let b := bracket (fun U V => nabla U V)
                    b X (b Y Z) + b Y (b Z X) + b Z (b X Y) = 0

namespace Data
variable (s : Data T P)

def ambient (X Y : T) := s.nabla X Y
def slice (X Y : T) := s.pr (s.nabla X Y)
def tangent (X : T) : Prop := s.g X s.n = 0
def S (X : T) := s.nabla X s.n
def R (X Y Z W : T) (p : P) := s.g (curvature s.ambient X Y Z) W p
def sliceR (X Y Z W : T) (p : P) := s.g (curvature s.slice X Y Z) W p

theorem self_adjoint (X Y : T) : s.g (s.S X) Y = s.g (s.S Y) X := by
  have h := s.closed X Y
  rw [s.compat, s.compat, s.symm Y (s.nabla X s.n), s.symm X (s.nabla Y s.n),
    map_sub, AddMonoidHom.sub_apply] at h
  unfold S
  funext p
  have hp := congrFun h p
  simp only [Pi.add_apply, Pi.sub_apply] at hp
  linarith

theorem tangent_S (X : T) : s.tangent (s.S X) := by
  have h := s.compat X s.n s.n
  rw [s.unit, s.constant, s.symm s.n (s.nabla X s.n)] at h
  unfold tangent S
  funext p
  have hp := congrFun h p
  simp only [Pi.add_apply, Pi.zero_apply] at hp ⊢
  linarith

theorem geodesic : s.S s.n = 0 := by
  apply s.nondeg
  intro Y
  rw [s.self_adjoint]
  exact s.tangent_S Y

/-- The Lie derivative of the metric along n is twice the pairing with S.
For product-coordinate extensions both brackets vanish. -/
theorem shape (X Y : T) (p : P) :
    s.d s.n (s.g X Y) p - s.g (bracket s.ambient s.n X) Y p -
      s.g X (bracket s.ambient s.n Y) p = 2 * s.g (s.S X) Y p := by
  rw [s.compat]
  simp only [bracket, ambient, S, map_sub, AddMonoidHom.sub_apply,
    Pi.add_apply, Pi.sub_apply]
  rw [s.symm X (s.nabla Y s.n)]
  have h := congrFun (s.self_adjoint X Y) p
  unfold S at h
  linarith

theorem slice_bracket {X Y : T} (hx : s.tangent X) (hy : s.tangent Y) :
    bracket s.slice X Y = bracket s.ambient X Y := by
  unfold tangent at hx hy
  have ht := s.closed X Y
  rw [hy, hx, map_zero, map_zero, sub_zero] at ht
  unfold bracket slice ambient
  rw [← map_sub, ← sub_eq_zero]
  apply s.nondeg
  intro Z
  rw [map_sub, AddMonoidHom.sub_apply, s.pairing, ← ht, zero_mul, sub_zero, sub_self]

private theorem proj_pair {W : T} (hw : s.tangent W) (U : T) :
    s.g (s.pr U) W = s.g U W := by
  unfold tangent at hw
  rw [s.pairing, hw, mul_zero, sub_zero]

theorem tangent_slice (X Y : T) : s.tangent (s.slice X Y) := by
  unfold tangent slice
  rw [s.pairing, s.unit, mul_one, sub_self]

/-- Together with slice_bracket, this verifies compatibility and absence
of torsion for the projected connection on the tangent fields. -/
theorem slice_compat {Y Z : T} (hy : s.tangent Y) (hz : s.tangent Z) (X : T) :
    s.d X (s.g Y Z) = s.g (s.slice X Y) Z + s.g Y (s.slice X Z) := by
  unfold slice
  rw [s.compat, s.proj_pair hz, s.symm Y (s.pr (s.nabla X Z)),
    s.proj_pair hy, s.symm (s.nabla X Z) Y]

private theorem normal_pair {Z : T} (hz : s.tangent Z) (Y : T) :
    s.g (s.nabla Y Z) s.n = -s.g (s.S Y) Z := by
  have h := s.compat Y Z s.n
  unfold tangent at hz
  rw [hz, map_zero, s.symm Z (s.nabla Y s.n)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem iterated {Z W : T} (hz : s.tangent Z) (hw : s.tangent W)
    (X Y : T) (p : P) :
    s.g (s.slice X (s.slice Y Z)) W p =
      s.g (s.nabla X (s.nabla Y Z)) W p +
      s.g (s.S Y) Z p * s.g (s.S X) W p := by
  have h := s.compat X (s.pr (s.nabla Y Z)) W
  rw [s.proj_pair hw, s.compat, s.pairing (s.nabla Y Z) (s.nabla X W),
    s.normal_pair hz, s.normal_pair hw] at h
  have hp := congrFun h p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, neg_mul_neg] at hp
  unfold slice
  rw [s.proj_pair hw]
  linarith

theorem gauss {X Y Z W : T} (hx : s.tangent X) (hy : s.tangent Y)
    (hz : s.tangent Z) (hw : s.tangent W) (p : P) :
    s.R X Y Z W p = s.sliceR X Y Z W p -
      s.g (s.S Y) Z p * s.g (s.S X) W p +
      s.g (s.S X) Z p * s.g (s.S Y) W p := by
  simp only [R, sliceR, curvature, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  rw [s.slice_bracket hx hy, s.iterated hz hw X Y, s.iterated hz hw Y X]
  unfold slice
  rw [s.proj_pair hw]
  unfold ambient
  linarith

theorem gauss_plane {X Y : T} (hx : s.tangent X) (hy : s.tangent Y) (p : P) :
    s.R X Y Y X p = s.sliceR X Y Y X p -
      s.g (s.S X) X p * s.g (s.S Y) Y p + s.g (s.S X) Y p ^ 2 := by
  rw [s.gauss hx hy hy hx, s.self_adjoint Y X, sq, mul_comm (s.g (s.S Y) Y p)]

/-- Last-slot skew symmetry from the scalar commutator and compatibility. -/
theorem skew (X Y Z W : T) (p : P) :
    s.R X Y Z W p + s.R X Y W Z p = 0 := by
  have h := congrFun (s.comm X Y Z W) p
  simp only [s.compat, map_add, Pi.add_apply, Pi.sub_apply] at h
  rw [s.symm Z (s.nabla X (s.nabla Y W)), s.symm Z (s.nabla Y (s.nabla X W)),
    s.symm Z (s.nabla (s.nabla X Y - s.nabla Y X) W)] at h
  simp only [R, curvature, bracket, ambient, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  simp only [map_sub, AddMonoidHom.sub_apply, Pi.sub_apply] at h
  linarith

theorem bianchi (X Y Z W : T) (p : P) :
    s.R X Y Z W p + s.R Y Z X W p + s.R Z X Y W p = 0 := by
  have h : curvature s.ambient X Y Z + curvature s.ambient Y Z X +
      curvature s.ambient Z X Y = 0 := by
    calc
      _ = bracket s.ambient X (bracket s.ambient Y Z) +
          bracket s.ambient Y (bracket s.ambient Z X) +
          bracket s.ambient Z (bracket s.ambient X Y) := by
            simp only [curvature, bracket, ambient, map_sub, AddMonoidHom.sub_apply]
            abel
      _ = 0 := s.jacobi X Y Z
  have hh := congrArg (fun U => s.g U W p) h
  simpa only [R, map_add, AddMonoidHom.add_apply, Pi.add_apply, map_zero,
    AddMonoidHom.zero_apply, Pi.zero_apply] using hh

/-- The slice covariant derivative of the endomorphism S. -/
def DS (X Y : T) := s.slice X (s.S Y) - s.S (s.slice X Y)

private lemma derivative_pair {Z : T} (hz : s.tangent Z) (X Y : T) :
    s.g (s.DS X Y) Z =
      s.g (s.nabla X (s.S Y)) Z - s.g (s.S (s.nabla X Y)) Z := by
  unfold DS slice
  rw [map_sub, AddMonoidHom.sub_apply, s.proj_pair hz,
    s.self_adjoint (s.pr (s.nabla X Y)) Z, s.symm (s.S Z) _,
    s.proj_pair (s.tangent_S Z), s.symm (s.nabla X Y) _, s.self_adjoint Z _]

theorem codazzi {Z : T} (hz : s.tangent Z) (X Y : T) (p : P) :
    s.R X Y s.n Z p = s.g (s.DS X Y - s.DS Y X) Z p := by
  rw [map_sub, AddMonoidHom.sub_apply, s.derivative_pair hz, s.derivative_pair hz]
  simp only [R, curvature, bracket, ambient, S, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  linarith

/-- The mixed component with the precise argument order in the cap. -/
theorem codazzi_mixed {X : T} (hx : s.tangent X) (Y : T) (p : P) :
    s.R s.n X X Y p = s.g (s.DS X Y - s.DS Y X) X p := by
  rw [← s.codazzi hx]
  linarith [s.skew s.n X X Y p, s.bianchi s.n X Y X p, s.skew Y s.n X X p]

/-- Lie derivative along n, the t derivative in product coordinates. -/
def dotS (X : T) := bracket s.ambient s.n (s.S X) - s.S (bracket s.ambient s.n X)

theorem covariant_dotS (X : T) :
    s.nabla s.n (s.S X) - s.S (s.nabla s.n X) = s.dotS X := by
  simp only [dotS, bracket, ambient, S, map_sub, AddMonoidHom.sub_apply]
  abel

theorem riccati (X : T) :
    curvature s.ambient X s.n s.n = -s.dotS X - s.S (s.S X) := by
  have h := s.geodesic
  unfold S at h
  rw [← s.covariant_dotS]
  simp only [curvature, bracket, ambient, S, h, map_zero, map_sub, AddMonoidHom.sub_apply]
  abel

theorem radial (X : T) (p : P) :
    s.R X s.n s.n X p = s.g (-s.dotS X - s.S (s.S X)) X p := by
  unfold R
  rw [s.riccati]

end Data
end Diameter.Slices

#print axioms Diameter.Slices.Data.slice_bracket
#print axioms Diameter.Slices.Data.slice_compat
#print axioms Diameter.Slices.Data.shape
#print axioms Diameter.Slices.Data.gauss
#print axioms Diameter.Slices.Data.gauss_plane
#print axioms Diameter.Slices.Data.codazzi
#print axioms Diameter.Slices.Data.codazzi_mixed
#print axioms Diameter.Slices.Data.riccati
#print axioms Diameter.Slices.Data.radial
