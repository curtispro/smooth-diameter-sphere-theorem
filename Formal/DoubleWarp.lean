import Formal.Graph
import Formal.GlobalProfiles
import Formal.ONeill
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# The doubly warped numerator in a pair of hemisphere charts

At the chosen value s of radial arclength we take the chart scales R = F(s)
and S = r(s). In these fixed charts the angular coordinate vectors at their
origins are already orthonormal for the warped metric at s. We use the
orthogonal projection chart of each sphere, compute its induced metric and
check the Levi-Civita identities for the product Christoffel map. The curvature
calculation takes directional derivatives of that map along constant fields.

The convention is R(X,Y)Z = ∇X∇Y Z - ∇Y∇X Z for commuting coordinate
extensions, followed by pairing R(X,Y)Y with X. No orthogonality assumptions
on any of the vector pairs are used in this computation.
-/

noncomputable section
namespace Diameter.DoubleWarp

open scoped RealInnerProductSpace
open Graph

abbrev Triple (E V : Type*) := ℝ × E × V

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S s : ℝ} {F r : ℝ → ℝ}

section Sphere

def line (p x : E) (t : ℝ) := p + t • x

@[simp] theorem line_zero (p x : E) : line p x 0 = p := by simp [line]

theorem line_deriv (p x : E) : HasDerivAt (line p x) x 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add p)

/-- Positive precisely in the open projected ball. -/
def heightSq (R : ℝ) (p : E) := R ^ 2 - ⟪p,p⟫

def chart (R : ℝ) (p : E) := (Real.sqrt (heightSq R p), p)

def dChart (R : ℝ) (p x : E) := (-⟪p,x⟫ / Real.sqrt (heightSq R p), x)

def roundPair (R : ℝ) (p x y : E) :=
  ⟪x,y⟫ + ⟪p,x⟫ * ⟪p,y⟫ / heightSq R p

theorem chart_mem {p : E} (h : 0 < heightSq R p) :
    (chart R p).1 ^ 2 + ‖(chart R p).2‖ ^ 2 = R ^ 2 := by
  unfold chart
  rw [Real.sq_sqrt h.le, heightSq, real_inner_self_eq_norm_sq, sub_add_cancel]

private theorem height_deriv (R : ℝ) (p x : E) :
    HasDerivAt (fun t => heightSq R (line p x t)) (-2 * ⟪p,x⟫) 0 := by
  have h := line_deriv p x
  refine ((h.inner ℝ h).const_sub (R ^ 2)).congr_deriv ?_
  rw [line_zero, real_inner_comm p x]
  ring

theorem chart_deriv {p : E} (h : 0 < heightSq R p) (x : E) :
    HasDerivAt (fun t => chart R (line p x t)) (dChart R p x) 0 := by
  have hh := (height_deriv R p x).sqrt (by simpa only [line_zero] using h.ne')
  apply HasDerivAt.prodMk _ (line_deriv p x)
  refine hh.congr_deriv ?_
  rw [line_zero]
  ring

/-- The pullback of the Euclidean metric on ℝ ⊕ E by the sphere chart. -/
theorem chart_metric {p : E} (h : 0 < heightSq R p) (x y : E) :
    (dChart R p x).1 * (dChart R p y).1 + ⟪(dChart R p x).2,(dChart R p y).2⟫ =
      roundPair R p x y := by
  simp only [dChart, roundPair, div_mul_div_comm, neg_mul_neg,
    Real.mul_self_sqrt h.le, add_comm]

@[simp] theorem round_center (R : ℝ) (x y : E) : roundPair R 0 x y = ⟪x,y⟫ := by
  simp [roundPair]

theorem round_comm (R : ℝ) (p x y : E) : roundPair R p x y = roundPair R p y x := by
  unfold roundPair
  rw [real_inner_comm x y, mul_comm ⟪p,x⟫]

private theorem round_scale (R a : ℝ) (p x y : E) :
    roundPair R p (a • x) y = a * roundPair R p x y := by
  simp only [roundPair, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem round_add (R : ℝ) (p x y z : E) :
    roundPair R p (x + y) z = roundPair R p x z + roundPair R p y z := by
  simp only [roundPair, inner_add_left, inner_add_right]
  ring

def roundGamma (R : ℝ) (p x y : E) := (roundPair R p x y / R ^ 2) • p

private theorem roundGamma_pair {p : E} (hR : 0 < R) (hp : 0 < heightSq R p)
    (x y z : E) :
    roundPair R p (roundGamma R p x y) z =
      roundPair R p x y * ⟪p,z⟫ / heightSq R p := by
  rw [roundGamma, round_scale]
  have hh : roundPair R p p z = R ^ 2 * ⟪p,z⟫ / heightSq R p := by
    unfold roundPair
    field_simp
    unfold heightSq
    ring
  rw [hh]
  field_simp

/-- Metric compatibility on the round factor, obtained by differentiation. -/
theorem round_deriv {p : E} (hR : 0 < R) (hp : 0 < heightSq R p) (x y z : E) :
    HasDerivAt (fun t => roundPair R (line p x t) y z)
      (roundPair R p (roundGamma R p x y) z + roundPair R p (roundGamma R p x z) y) 0 := by
  have h (w : E) : HasDerivAt (fun t => ⟪line p x t,w⟫) ⟪x,w⟫ 0 := by
    simpa using (line_deriv p x).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  refine ((((h y).fun_mul (h z)).fun_div (height_deriv R p x)
    (by simpa only [line_zero] using hp.ne')).const_add ⟪y,z⟫).congr_deriv ?_
  rw [line_zero, roundGamma_pair hR hp, roundGamma_pair hR hp]
  unfold roundPair
  field_simp
  ring

theorem round_deriv_center (hR : 0 < R) (x y z : E) :
    HasDerivAt (fun t => roundPair R (line 0 x t) y z) 0 0 := by
  have hp : 0 < heightSq R (0 : E) := by simpa [heightSq] using sq_pos_of_pos hR
  simpa [roundGamma] using round_deriv hR hp x y z

end Sphere

section LocalConnection

def warpPair (F : ℝ → ℝ) (R s : ℝ) (p x y : E) :=
  F s ^ 2 / R ^ 2 * roundPair R p x y

def metric (F r : ℝ → ℝ) (R S : ℝ) (p X Y : Triple E V) :=
  X.1 * Y.1 + warpPair F R p.1 p.2.1 X.2.1 Y.2.1 +
    warpPair r S p.1 p.2.2 X.2.2 Y.2.2

def normal (F : ℝ → ℝ) (R s : ℝ) (p x y : E) :=
  -(F s * deriv F s / R ^ 2) * roundPair R p x y

def angular (F : ℝ → ℝ) (R s a b : ℝ) (p x y : E) :=
  roundGamma R p x y + (deriv F s / F s) • (a • y + b • x)

def gamma (F r : ℝ → ℝ) (R S : ℝ) (p X Y : Triple E V) : Triple E V :=
  (normal F R p.1 p.2.1 X.2.1 Y.2.1 + normal r S p.1 p.2.2 X.2.2 Y.2.2,
   angular F R p.1 X.1 Y.1 p.2.1 X.2.1 Y.2.1,
   angular r S p.1 X.1 Y.1 p.2.2 X.2.2 Y.2.2)

theorem gamma_symmetric (F r : ℝ → ℝ) (R S : ℝ) (p X Y : Triple E V) :
    gamma F r R S p X Y = gamma F r R S p Y X := by
  simp only [gamma, normal, angular, roundGamma, round_comm R p.2.1 X.2.1 Y.2.1,
    round_comm S p.2.2 X.2.2 Y.2.2, add_comm (X.1 • Y.2.1), add_comm (X.1 • Y.2.2)]

private theorem time_deriv (h : DifferentiableAt ℝ F s) (a : ℝ) :
    HasDerivAt (fun t => F (s + t * a)) (deriv F s * a) 0 := by
  have ht : HasDerivAt (fun t => s + t * a) a 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add s)
  exact h.hasDerivAt.comp_of_eq 0 ht (by simp)

private theorem warp_deriv {p : E} (hR : 0 < R) (hp : 0 < heightSq R p)
    (hF : 0 < F s) (hf : DifferentiableAt ℝ F s) (a b c : ℝ) (x y z : E) :
    HasDerivAt (fun t => warpPair F R (s + t * a) (line p x t) y z)
      (normal F R s p x y * c + b * normal F R s p x z +
       warpPair F R s p (angular F R s a b p x y) z +
       warpPair F R s p y (angular F R s a c p x z)) 0 := by
  refine ((((time_deriv hf a).pow 2).div_const (R ^ 2)).fun_mul
    (round_deriv hR hp x y z)).congr_deriv ?_
  simp only [Pi.pow_apply, line_zero, zero_mul, add_zero, normal, warpPair, angular]
  rw [round_comm R p y (_ + _)]
  simp only [round_add, round_scale, round_comm R p z y]
  field_simp
  ring

def affine (p X : Triple E V) (t : ℝ) : Triple E V :=
  (p.1 + t * X.1, line p.2.1 X.2.1 t, line p.2.2 X.2.2 t)

/-- For constant coordinate fields, the Christoffel map satisfies the
metric compatibility identity throughout the product chart. -/
theorem metric_compatibility {p : Triple E V} (hR : 0 < R) (hS : 0 < S)
    (hp : 0 < heightSq R p.2.1) (hq : 0 < heightSq S p.2.2)
    (hF : 0 < F p.1) (hr : 0 < r p.1)
    (hf : DifferentiableAt ℝ F p.1) (hg : DifferentiableAt ℝ r p.1) (X Y Z : Triple E V) :
    HasDerivAt (fun t => metric F r R S (affine p X t) Y Z)
      (metric F r R S p (gamma F r R S p X Y) Z +
       metric F r R S p Y (gamma F r R S p X Z)) 0 := by
  have h := warp_deriv hR hp hF hf X.1 Y.1 Z.1 X.2.1 Y.2.1 Z.2.1
  have k := warp_deriv hS hq hr hg X.1 Y.1 Z.1 X.2.2 Y.2.2 Z.2.2
  refine ((h.const_add (Y.1 * Z.1)).fun_add k).congr_deriv ?_
  simp only [metric, gamma]
  ring

end LocalConnection

section Center

def pair (X Y : Triple E V) : ℝ :=
  X.1 * Y.1 + ⟪X.2.1,Y.2.1⟫ + ⟪X.2.2,Y.2.2⟫

theorem metric_center (hF : 0 < F s) (hr : 0 < r s) (X Y : Triple E V) :
    metric F r (F s) (r s) (s,0,0) X Y = pair X Y := by
  simp only [metric, warpPair, round_center, div_self (sq_pos_of_pos hF).ne',
    div_self (sq_pos_of_pos hr).ne', one_mul, pair]

/-- The connection at the chart center written using the logarithmic slopes. -/
def centerGamma (h k : ℝ) (X Y : Triple E V) : Triple E V :=
  (-h * ⟪X.2.1,Y.2.1⟫ + -k * ⟪X.2.2,Y.2.2⟫,
   h • (X.1 • Y.2.1 + Y.1 • X.2.1),
   k • (X.1 • Y.2.2 + Y.1 • X.2.2))

theorem gamma_center (hF : 0 < F s) (hr : 0 < r s) (X Y : Triple E V) :
    gamma F r (F s) (r s) (s,0,0) X Y =
      centerGamma (deriv F s / F s) (deriv r s / r s) X Y := by
  have h₁ : F s * deriv F s / F s ^ 2 = deriv F s / F s := by field_simp
  have h₂ : r s * deriv r s / r s ^ 2 = deriv r s / r s := by field_simp
  simp only [gamma, centerGamma, angular, normal, round_center, roundGamma,
    smul_zero, zero_add, h₁, h₂]

private theorem normal_deriv (hF : 0 < F s) (hf : DifferentiableAt ℝ F s)
    (hf' : DifferentiableAt ℝ (deriv F) s) (a : ℝ) (x y z : E) :
    HasDerivAt (fun t => normal F (F s) (s + t * a) (line 0 x t) y z)
      (-a * ((deriv F s / F s) ^ 2 + deriv (deriv F) s / F s) * ⟪y,z⟫) 0 := by
  have h := ((time_deriv hf a).fun_mul (time_deriv hf' a)).div_const (F s ^ 2)
  refine (h.fun_neg.fun_mul (round_deriv_center hF x y z)).congr_deriv ?_
  simp only [line_zero, round_center, zero_mul, add_zero, mul_zero]
  field_simp

private theorem angular_deriv (hF : 0 < F s) (hf : DifferentiableAt ℝ F s)
    (hf' : DifferentiableAt ℝ (deriv F) s) (a b c : ℝ) (x y z : E) :
    HasDerivAt (fun t => angular F (F s) (s + t * a) b c (line 0 x t) y z)
      ((⟪y,z⟫ / F s ^ 2) • x +
        (a * (deriv (deriv F) s / F s - (deriv F s / F s) ^ 2)) • (b • z + c • y)) 0 := by
  have h := ((round_deriv_center hF x y z).div_const (F s ^ 2)).fun_smul (line_deriv 0 x)
  have hk := (time_deriv hf' a).fun_div (time_deriv hf a)
    (by simpa only [zero_mul, add_zero] using hF.ne')
  have hk' := hk.congr_deriv
    (show _ = a * (deriv (deriv F) s / F s - (deriv F s / F s) ^ 2) by
      simp only [zero_mul, add_zero]
      field_simp)
  refine (h.fun_add (hk'.smul_const (b • z + c • y))).congr_deriv ?_
  simp only [line_zero, round_center, smul_zero, add_zero]

/-- Center derivative of the connection. The constants h,k are the two
logarithmic slopes and i,j the two ratios of second derivative to value. -/
def centerDerivative (R S h k i j : ℝ) (X Y Z : Triple E V) : Triple E V :=
  (-X.1 * (h ^ 2 + i) * ⟪Y.2.1,Z.2.1⟫ + -X.1 * (k ^ 2 + j) * ⟪Y.2.2,Z.2.2⟫,
   (⟪Y.2.1,Z.2.1⟫ / R ^ 2) • X.2.1 +
     (X.1 * (i - h ^ 2)) • (Y.1 • Z.2.1 + Z.1 • Y.2.1),
   (⟪Y.2.2,Z.2.2⟫ / S ^ 2) • X.2.2 +
     (X.1 * (j - k ^ 2)) • (Y.1 • Z.2.2 + Z.1 • Y.2.2))

theorem gamma_derivative (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)
    (X Y Z : Triple E V) :
    HasDerivAt (fun t => gamma F r (F s) (r s) (affine (s,0,0) X t) Y Z)
      (centerDerivative (F s) (r s) (deriv F s / F s) (deriv r s / r s)
        (deriv (deriv F) s / F s) (deriv (deriv r) s / r s) X Y Z) 0 := by
  have h₁ := normal_deriv hF hf hf' X.1 X.2.1 Y.2.1 Z.2.1
  have h₂ := normal_deriv hr hg hg' X.1 X.2.2 Y.2.2 Z.2.2
  have h₃ := angular_deriv hF hf hf' X.1 Y.1 Z.1 X.2.1 Y.2.1 Z.2.1
  have h₄ := angular_deriv hr hg hg' X.1 Y.1 Z.1 X.2.2 Y.2.2 Z.2.2
  exact (h₁.fun_add h₂).prodMk (h₃.prodMk h₄)

end Center

section Curvature

/-- Covariant derivative in direction X of the field Γ(Y,Z) when
X,Y,Z are extended constantly in this product chart. -/
def iterated (F r : ℝ → ℝ) (s : ℝ) (X Y Z : Triple E V) : Triple E V :=
  deriv (fun t => gamma F r (F s) (r s) (affine (s,0,0) X t) Y Z) 0 +
    gamma F r (F s) (r s) (s,0,0) X (gamma F r (F s) (r s) (s,0,0) Y Z)

def curvature (F r : ℝ → ℝ) (s : ℝ) (X Y Z : Triple E V) :=
  iterated F r s X Y Z - iterated F r s Y X Z

def numerator (F r : ℝ → ℝ) (s : ℝ) (X Y : Triple E V) :=
  metric F r (F s) (r s) (s,0,0) (curvature F r s X Y Y) X

set_option maxHeartbeats 1200000 in
/-- The product of the two logarithmic slopes occurs only in the mixed
area. This is an identity for arbitrary a,b,x,y,u,v. -/
private theorem expand_center (R S h k i j a b : ℝ) (x y : E) (u v : V) :
    let X : Triple E V := (a,x,u)
    let Y : Triple E V := (b,y,v)
    pair ((centerDerivative R S h k i j X Y Y + centerGamma h k X (centerGamma h k Y Y)) -
          (centerDerivative R S h k i j Y X Y + centerGamma h k Y (centerGamma h k X Y))) X =
      -i * ‖a • y - b • x‖ ^ 2 - j * ‖a • v - b • u‖ ^ 2 +
        (1 / R ^ 2 - h ^ 2) * area x y + (1 / S ^ 2 - k ^ 2) * area u v -
        h * k * mixed x y u v := by
  simp only [pair, centerDerivative, centerGamma, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, area, mixed, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x y, real_inner_comm u v]
  ring

/-- Full doubly warped numerator derived from the coordinate connection. -/
theorem numerator_formula (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)
    (a b : ℝ) (x y : E) (u v : V) :
    numerator F r s (a,x,u) (b,y,v) =
      -deriv (deriv F) s / F s * ‖a • y - b • x‖ ^ 2 -
      deriv (deriv r) s / r s * ‖a • v - b • u‖ ^ 2 +
      (1 - (deriv F s) ^ 2) / F s ^ 2 * area x y +
      (1 - (deriv r s) ^ 2) / r s ^ 2 * area u v -
      deriv F s * deriv r s / (F s * r s) * mixed x y u v := by
  unfold numerator curvature iterated
  rw [metric_center hF hr, (gamma_derivative hF hr hf hf' hg hg' (a,x,u) (b,y,v) (b,y,v)).deriv,
    (gamma_derivative hF hr hf hf' hg hg' (b,y,v) (a,x,u) (b,y,v)).deriv]
  simp only [gamma_center hF hr]
  rw [expand_center, div_pow, div_pow, ← sub_div, ← sub_div, div_mul_div_comm, neg_div]

/-- The curvature estimate on a graph, now applied to the computed
numerator rather than taking a formula for that numerator as input. -/
theorem positive_on_graph (T : E →ₗ[ℝ] V)
    (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)
    (hb : ∀ x, ‖T x‖ ≤ (2 * F s / r s) * ‖x‖)
    (rad : 4 * F s ^ 2 * max (deriv (deriv r) s) 0 / r s ^ 3 < -deriv (deriv F) s / F s)
    (ang : 8 * F s * max (deriv F s * deriv r s) 0 / r s ^ 3 <
      (1 - (deriv F s) ^ 2) / F s ^ 2)
    (hs : |deriv r s| < 1) {a b : ℝ} {x y : E}
    (h₁ : a ≠ 0 ∨ x ≠ 0) (h₂ : ∀ c : ℝ, b ≠ c * a ∨ y ≠ c • x) :
    0 < numerator F r s (a,x,T x) (b,y,T y) := by
  rw [numerator_formula hF hr hf hf' hg hg']
  exact Graph.numerator T hF hr hb rad ang hs h₁ h₂

end Curvature

section Fields
attribute [local fun_prop] DifferentiableAt.inner

open scoped Topology

/-- Actual coordinate fields represented by functions on the chart.
Only germs at the chosen point enter the calculation. -/
abbrev Field (E V : Type*) := Triple E V → Triple E V

def coeff (F r : ℝ → ℝ) (s : ℝ) (q : Triple E V × Triple E V × Triple E V) :=
  gamma F r (F s) (r s) q.1 q.2.1 q.2.2

def covD (F r : ℝ → ℝ) (s : ℝ) (X Y : Field E V) : Field E V :=
  fun p => fderiv ℝ Y p (X p) + gamma F r (F s) (r s) p (X p) (Y p)

local notation "D" => Triple E V
local notation "O" => ((s, 0, 0) : D)
local notation "G" => gamma F r (F s) (r s)

variable (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)

include hF hr hf hf' hg hg' in
set_option maxHeartbeats 1000000 in
private theorem coeff_diff (X Y : D) :
    DifferentiableAt ℝ (coeff F r s) (O,X,Y) := by
  have h₁ : heightSq (F s) (0 : E) ≠ 0 := by simp [heightSq, hF.ne']
  have h₂ : heightSq (r s) (0 : V) ≠ 0 := by simp [heightSq, hr.ne']
  unfold coeff gamma normal angular roundGamma roundPair heightSq
  fun_prop (disch := first | assumption | exact hF.ne' | exact hr.ne' | exact h₁ | exact h₂ | positivity)

private theorem gamma_add_left (X Y Z : D) :
    G O (X + Y) Z = G O X Z + G O Y Z := by
  simp only [gamma, normal, angular, roundGamma, smul_zero, zero_add, round_center,
    Prod.fst_add, Prod.snd_add, inner_add_left, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · ring
  · module
  · module

private theorem gamma_scale_left (X Y : D) (t : ℝ) :
    G O (t • X) Y = t • G O X Y := by
  simp only [gamma, normal, angular, roundGamma, smul_zero, zero_add, round_center,
    Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · ring
  · module
  · module

private theorem gamma_add_right (X Y Z : D) :
    G O X (Y + Z) = G O X Y + G O X Z := by
  rw [gamma_symmetric, gamma_add_left, gamma_symmetric _ _ _ _ _ Y X,
    gamma_symmetric _ _ _ _ _ Z X]

private theorem gamma_sub_left (X Y Z : D) :
    G O (X - Y) Z = G O X Z - G O Y Z := by
  rw [sub_eq_add_neg, gamma_add_left, ← neg_one_smul ℝ Y, gamma_scale_left,
    neg_one_smul, sub_eq_add_neg]

private theorem vline (X Y : D) : HasDerivAt (fun t : ℝ => X + t • Y) Y 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add X)

include hF hr hf hf' hg hg' in
/-- Separate the derivative in the point variable from the changes
of the two input vector fields. -/
private theorem coeff_derivative (X Y Z Y' Z' : D) :
    fderiv ℝ (coeff F r s) (O,Y,Z) (X,Y',Z') =
    deriv (fun t => G (affine O X t) Y Z) 0 + G O Y' Z + G O Y Z' := by
  have h := (coeff_diff hF hr hf hf' hg hg' Y Z).hasFDerivAt
  have d₀ := h.comp_hasDerivAt_of_eq 0
    ((vline O X).prodMk (hasDerivAt_const (0 : ℝ) (Y,Z))) (by simp)
  have d₁ := h.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) O).prodMk
      ((vline Y Y').prodMk (hasDerivAt_const (0 : ℝ) Z))) (by simp)
  have d₂ := h.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) O).prodMk
      ((hasDerivAt_const (0 : ℝ) Y).prodMk (vline Z Z'))) (by simp)
  have e₀ : deriv (fun t => G (affine O X t) Y Z) 0 =
      fderiv ℝ (coeff F r s) (O,Y,Z) (X,0,0) := d₀.deriv
  have e₁ : fderiv ℝ (coeff F r s) (O,Y,Z) (0,Y',0) = G O Y' Z := by
    apply d₁.unique
    change HasDerivAt (fun t : ℝ => G O (Y + t • Y') Z) _ 0
    simp only [gamma_add_left, gamma_scale_left]
    exact vline _ _
  have e₂ : fderiv ℝ (coeff F r s) (O,Y,Z) (0,0,Z') = G O Y Z' := by
    apply d₂.unique
    change HasDerivAt (fun t : ℝ => G O Y (Z + t • Z')) _ 0
    simp only [gamma_add_right]
    simp_rw [gamma_symmetric F r (F s) (r s) O Y, gamma_scale_left]
    exact vline _ _
  rw [show (X,Y',Z') = (X,0,0) + (0,Y',0) + (0,0,Z') by simp,
    map_add, map_add, e₁, e₂, e₀]

include hF hr hf hf' hg hg' in
private theorem covD_differential {X Y : Field E V} (hX : ContDiffAt ℝ 2 X O)
    (hY : ContDiffAt ℝ 2 Y O) (U : D) :
    fderiv ℝ (covD F r s X Y) O U =
      fderiv ℝ Y O (fderiv ℝ X O U) + fderiv ℝ (fderiv ℝ Y) O U (X O) +
      (deriv (fun t => G (affine O U t) (X O) (Y O)) 0 +
        G O (fderiv ℝ X O U) (Y O) + G O (X O) (fderiv ℝ Y O U)) := by
  have hdx := (hX.differentiableAt one_le_two).hasFDerivAt
  have hdy := (hY.differentiableAt one_le_two).hasFDerivAt
  have hd₂ := ((hY.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl).hasFDerivAt
  have hdg := (coeff_diff hF hr hf hf' hg hg' (X O) (Y O)).hasFDerivAt
  have hcurve := (hasFDerivAt_id (𝕜 := ℝ) O).prodMk (hdx.prodMk hdy)
  have h := (hd₂.clm_apply hdx).add (hdg.comp O hcurve)
  rw [show fderiv ℝ (covD F r s X Y) O = _ from h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  rw [coeff_derivative hF hr hf hf' hg hg']

include hF hr hf hf' hg hg' in
set_option maxHeartbeats 1000000 in
/-- Tensoriality in this chart, derived on arbitrary C² coordinate fields.
The ordinary derivatives of X,Y,Z cancel, with the second derivatives of
Z cancelling by symmetry. -/
theorem curvature_fields {X Y Z : Field E V}
    (hX : ContDiffAt ℝ 2 X O) (hY : ContDiffAt ℝ 2 Y O) (hZ : ContDiffAt ℝ 2 Z O) :
    covD F r s X (covD F r s Y Z) O - covD F r s Y (covD F r s X Z) O -
    covD F r s (covD F r s X Y - covD F r s Y X) Z O =
      curvature F r s (X O) (Y O) (Z O) := by
  have hsym := (hZ.isSymmSndFDerivAt (by simp)).eq (X O) (Y O)
  have hbr : (covD F r s X Y - covD F r s Y X) O =
      fderiv ℝ Y O (X O) - fderiv ℝ X O (Y O) := by
    simp only [Pi.sub_apply, covD]
    rw [gamma_symmetric _ _ _ _ _ (X O) (Y O)]
    abel
  change (fderiv ℝ (covD F r s Y Z) O (X O) + G O (X O) (covD F r s Y Z O)) -
      (fderiv ℝ (covD F r s X Z) O (Y O) + G O (Y O) (covD F r s X Z O)) -
      (fderiv ℝ Z O ((covD F r s X Y - covD F r s Y X) O) +
        G O ((covD F r s X Y - covD F r s Y X) O) (Z O)) = _
  rw [covD_differential hF hr hf hf' hg hg' hY hZ, covD_differential hF hr hf hf' hg hg' hX hZ,
    hsym, hbr, map_sub, gamma_sub_left]
  simp only [covD, gamma_add_right, curvature, iterated]
  abel

end Fields

section Submersion

open scoped Topology

variable {B T P : Type*} [AddCommGroup B] [AddCommGroup T]
local notation "O" => ((s, 0, 0) : Triple E V)

/-- Local realization of total-space vector fields and their connection.
No identity involving curvature, derivatives of Christoffel symbols, or
sectional numerators is a field of this structure. -/
structure InChart (g : ONeill.BasicLifts B T P) (p : P) (F r : ℝ → ℝ) (s : ℝ)
    (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  repr : T →+ Field E V
  smooth : ∀ X, ContDiffAt ℝ 2 (repr X) (s,0,0)
  conn : ∀ X Y, repr (g.total X Y) =ᶠ[𝓝 (s,0,0)] covD F r s (repr X) (repr Y)
  pairing : ∀ X Y, g.metric X Y p = metric F r (F s) (r s) (s,0,0)
    (repr X (s,0,0)) (repr Y (s,0,0))

namespace InChart

variable {g : ONeill.BasicLifts B T P} {p : P} (c : InChart g p F r s E V)

def atCenter (X : T) := c.repr X O

private theorem nested (X Y Z : T) :
    c.atCenter (g.total X (g.total Y Z)) =
      covD F r s (c.repr X) (covD F r s (c.repr Y) (c.repr Z)) O := by
  unfold atCenter
  rw [(c.conn X (g.total Y Z)).eq_of_nhds]
  conv_lhs => unfold covD
  rw [(c.conn Y Z).fderiv_eq, (c.conn Y Z).eq_of_nhds]
  rfl

private theorem on_bracket (X Y Z : T) :
    c.atCenter (g.total (ONeill.bracket g.total X Y) Z) =
      covD F r s (covD F r s (c.repr X) (c.repr Y) - covD F r s (c.repr Y) (c.repr X))
        (c.repr Z) O := by
  unfold atCenter
  rw [(c.conn (ONeill.bracket g.total X Y) Z).eq_of_nhds, ONeill.bracket, map_sub]
  simp only [covD, Pi.sub_apply, (c.conn X Y).eq_of_nhds, (c.conn Y X).eq_of_nhds]

variable (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)

include hF hr hf hf' hg hg' in
theorem curvature_at (X Y Z : T) :
    c.atCenter (ONeill.curvature g.total X Y Z) =
      curvature F r s (c.atCenter X) (c.atCenter Y) (c.atCenter Z) := by
  have ha (U W : T) : c.atCenter (U - W) = c.atCenter U - c.atCenter W := by
    simp only [atCenter, map_sub, Pi.sub_apply]
  rw [ONeill.curvature, ha, ha, c.nested, c.nested, c.on_bracket]
  exact curvature_fields hF hr hf hf' hg hg' (c.smooth X) (c.smooth Y) (c.smooth Z)

include hF hr hf hf' hg hg' in
theorem total_numerator (X Y : B) :
    g.totalNumerator X Y p =
      numerator F r s (c.atCenter (g.lift X)) (c.atCenter (g.lift Y)) := by
  rw [ONeill.BasicLifts.totalNumerator, c.pairing]
  change metric F r (F s) (r s) O (c.atCenter _) (c.atCenter _) = _
  rw [c.curvature_at hF hr hf hf' hg hg']
  rfl

end InChart
end Submersion

section Horizontal

/-- Orthogonality to the infinitesimal diagonal orbit in the orthonormal
coordinates at the center. The action fixes the radial coordinate. -/
def NormalToOrbit (K : V →L[ℝ] E) (R S : ℝ) (X : Triple E V) : Prop :=
  ∀ w : V, pair X (0, R • K w, S • w) = 0

variable [CompleteSpace E] [CompleteSpace V]
open scoped InnerProduct

def graph (K : V →L[ℝ] E) (R S : ℝ) : E →ₗ[ℝ] V :=
  (-R / S) • (K†).toLinearMap

theorem graph_orth (K : V →L[ℝ] E) (R : ℝ) (hS : 0 < S) (x : E) (w : V) :
    R * ⟪x,K w⟫ + S * ⟪graph K R S x,w⟫ = 0 := by
  change R * ⟪x,K w⟫ + S * ⟪(-R / S) • ((K†) x), w⟫ = 0
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  field_simp
  ring

theorem is_graph {K : V →L[ℝ] E} (hS : 0 < S) {a : ℝ} {x : E} {u : V}
    (hx : NormalToOrbit K R S (a,x,u)) : u = graph K R S x := by
  apply ext_inner_right ℝ
  intro w
  have h := hx w
  simp only [pair, mul_zero, zero_add, real_inner_smul_right] at h
  apply mul_left_cancel₀ hS.ne'
  linarith only [h, graph_orth K R hS x w]

/-- With a positive Gram determinant no projected independence data have
to be supplied. The infinitesimal action may have a nontrivial kernel. -/
theorem positive_horizontal (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)
    (rad : 4 * F s ^ 2 * max (deriv (deriv r) s) 0 / r s ^ 3 < -deriv (deriv F) s / F s)
    (ang : 8 * F s * max (deriv F s * deriv r s) 0 / r s ^ 3 <
      (1 - (deriv F s) ^ 2) / F s ^ 2)
    (hs : |deriv r s| < 1) (K : V →L[ℝ] E) (hK : ∀ w, ‖K w‖ ≤ 2 * ‖w‖)
    (X Y : Triple E V) (hx : NormalToOrbit K (F s) (r s) X)
    (hy : NormalToOrbit K (F s) (r s) Y)
    (hgram : 0 < pair X X * pair Y Y - pair X Y ^ 2) :
    0 < numerator F r s X Y := by
  obtain ⟨a,x,u⟩ := X
  obtain ⟨b,y,v⟩ := Y
  have hu := is_graph hr hx
  have hv := is_graph hr hy
  subst u
  subst v
  have hbound := Graph.graph_bound (graph K (F s) (r s)) K.toLinearMap hF hr hK
    (graph_orth K (F s) hr)
  refine positive_on_graph _ hF hr hf hf' hg hg' hbound rad ang hs ?_ ?_
  · by_contra! hh
    simp [pair, hh.1, hh.2] at hgram
  · intro c
    by_contra! hh
    simp only [pair, hh.1, hh.2, map_smul, real_inner_smul_left,
      real_inner_smul_right] at hgram
    ring_nf at hgram
    exact (lt_irrefl _) hgram

variable {B T P : Type*} [AddCommGroup B] [AddCommGroup T]

/-- End-to-end use of the computed curvature for a basic lift. The
O'Neill data provide the submersion identities. The chart data specify
the local field representation. Neither requires a curvature formula. -/
theorem quotient_positive {g : ONeill.BasicLifts B T P} {p : P}
    (c : InChart g p F r s E V)
    (hF : 0 < F s) (hr : 0 < r s)
    (hf : DifferentiableAt ℝ F s) (hf' : DifferentiableAt ℝ (deriv F) s)
    (hg : DifferentiableAt ℝ r s) (hg' : DifferentiableAt ℝ (deriv r) s)
    (rad : 4 * F s ^ 2 * max (deriv (deriv r) s) 0 / r s ^ 3 < -deriv (deriv F) s / F s)
    (ang : 8 * F s * max (deriv F s * deriv r s) 0 / r s ^ 3 <
      (1 - (deriv F s) ^ 2) / F s ^ 2)
    (hs : |deriv r s| < 1) (K : V →L[ℝ] E) (hK : ∀ w, ‖K w‖ ≤ 2 * ‖w‖)
    (X Y : B) (hx : NormalToOrbit K (F s) (r s) (c.atCenter (g.lift X)))
    (hy : NormalToOrbit K (F s) (r s) (c.atCenter (g.lift Y)))
    (hgram : 0 < g.gram X Y p) : 0 < g.baseSectional X Y p := by
  apply div_pos _ hgram
  apply g.positive
  rw [c.total_numerator hF hr hf hf' hg hg']
  apply positive_horizontal hF hr hf hf' hg hg' rad ang hs K hK _ _ hx hy
  simp only [ONeill.BasicLifts.gram, c.pairing, metric_center hF hr] at hgram
  exact hgram

end Horizontal

section Uniqueness

private theorem warp_lower {p : E} (hp : 0 < heightSq R p) (F : ℝ → ℝ) (s : ℝ) (x : E) :
    F s ^ 2 / R ^ 2 * ‖x‖ ^ 2 ≤ warpPair F R s p x x := by
  unfold warpPair roundPair
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (div_nonneg (mul_self_nonneg _) hp.le)) (by positivity)

theorem metric_positive {p : Triple E V} (hR : 0 < R) (hS : 0 < S)
    (hp : 0 < heightSq R p.2.1) (hq : 0 < heightSq S p.2.2)
    (hF : 0 < F p.1) (hr : 0 < r p.1) {X : Triple E V} (hx : X ≠ 0) :
    0 < metric F r R S p X X := by
  have h₁ := warp_lower hp F p.1 X.2.1
  have h₂ := warp_lower hq r p.1 X.2.2
  have h : 0 < X.1 ^ 2 + F p.1 ^ 2 / R ^ 2 * ‖X.2.1‖ ^ 2 +
      r p.1 ^ 2 / S ^ 2 * ‖X.2.2‖ ^ 2 := by
    by_cases ha : X.1 = 0
    · by_cases hb : X.2.1 = 0
      · have hc : X.2.2 ≠ 0 := fun h => hx (Prod.ext ha (Prod.ext hb h))
        have hn := norm_pos_iff.mpr hc
        positivity
      · have hn := norm_pos_iff.mpr hb
        positivity
    · positivity
  unfold metric
  linarith only [h, h₁, h₂]

theorem metric_comm (F r : ℝ → ℝ) (R S : ℝ) (p X Y : Triple E V) :
    metric F r R S p X Y = metric F r R S p Y X := by
  unfold metric warpPair
  rw [mul_comm X.1, round_comm R p.2.1 X.2.1, round_comm S p.2.2 X.2.2]

private theorem metric_sub (F r : ℝ → ℝ) (R S : ℝ) (p X Y Z : Triple E V) :
    metric F r R S p (X - Y) Z = metric F r R S p X Z - metric F r R S p Y Z := by
  simp only [metric, warpPair, roundPair, Prod.fst_sub, Prod.snd_sub, inner_sub_left,
    inner_sub_right]
  ring

/-- The constant-field torsion and metric identities uniquely determine
the displayed connection at every point where both charts are valid. -/
theorem gamma_unique {p : Triple E V} (hR : 0 < R) (hS : 0 < S)
    (hp : 0 < heightSq R p.2.1) (hq : 0 < heightSq S p.2.2)
    (hF : 0 < F p.1) (hr : 0 < r p.1)
    (hf : DifferentiableAt ℝ F p.1) (hg : DifferentiableAt ℝ r p.1)
    (C : Triple E V → Triple E V → Triple E V) (symm : ∀ X Y, C X Y = C Y X)
    (compat : ∀ X Y Z, HasDerivAt (fun t => metric F r R S (affine p X t) Y Z)
      (metric F r R S p (C X Y) Z + metric F r R S p Y (C X Z)) 0) :
    C = gamma F r R S p := by
  let D := fun X Y => C X Y - gamma F r R S p X Y
  have hsym (X Y) : D X Y = D Y X := by
    unfold D
    rw [symm X Y, gamma_symmetric _ _ _ _ _ X Y]
  have hsk (X Y Z) : metric F r R S p (D X Y) Z + metric F r R S p (D X Z) Y = 0 := by
    have h := (compat X Y Z).unique (metric_compatibility hR hS hp hq hF hr hf hg X Y Z)
    rw [metric_comm _ _ _ _ _ Y (C X Z), metric_comm _ _ _ _ _ Y (gamma _ _ _ _ _ X Z)] at h
    unfold D
    rw [metric_sub, metric_sub]
    linarith only [h]
  have hz (X Y Z) : metric F r R S p (D X Y) Z = 0 := by
    have h₁ := hsk X Y Z
    have h₂ := hsk Y Z X
    have h₃ := hsk Z X Y
    rw [hsym Y X] at h₂
    rw [hsym Z Y, hsym Z X] at h₃
    linarith only [h₁, h₂, h₃]
  funext X Y
  by_contra hn
  have hd : D X Y ≠ 0 := sub_ne_zero.mpr hn
  exact (metric_positive hR hS hp hq hF hr hd).ne' (hz X Y (D X Y))

end Uniqueness

section GlobalApplication

open scoped ContDiff
open North Return

/-- The conclusion at a given radius for all geometric realizations of
the indicated product connection. This applies only where one has the
doubly warped model and the orbit orthogonality relations. -/
def PositiveAt (F r : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ {B T P E V : Type} [AddCommGroup B] [AddCommGroup T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
    ∀ (g : ONeill.BasicLifts B T P) (p : P) (c : InChart g p F r s E V)
      (K : V →L[ℝ] E), (∀ w, ‖K w‖ ≤ 2 * ‖w‖) →
    ∀ X Y : B,
    NormalToOrbit K (F s) (r s) (c.atCenter (g.lift X)) →
    NormalToOrbit K (F s) (r s) (c.atCenter (g.lift Y)) →
    0 < g.gram X Y p → 0 < g.baseSectional X Y p

theorem positive_of_loss (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ r)
    (loss : LossAt F r s) : PositiveAt F r s := by
  intro B T P E V _ _ _ _ _ _ _ _ g p c K hK X Y hx hy hgram
  obtain ⟨hF, hr, rad, ang, hs⟩ := loss
  obtain ⟨dF, dF'⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨dr, dr'⟩ := contDiff_infty_iff_deriv.mp hg
  exact quotient_positive c hF hr (dF s) ((contDiff_infty_iff_deriv.mp dF').1 s)
    (dr s) ((contDiff_infty_iff_deriv.mp dr').1 s) rad ang hs K hK X Y hx hy hgram

theorem positive_constant_fiber (hf : ContDiff ℝ ∞ F) (hi : Interior F s) {b : ℝ}
    (hb : 0 < b) : PositiveAt F (fun _ => b) s := by
  apply positive_of_loss hf contDiff_const
  obtain ⟨hp, hd, hs⟩ := hi
  have hs' : 0 < 1 - (deriv F s) ^ 2 := by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  refine ⟨hp, hb, ?_, ?_, ?_⟩
  · simpa using div_pos (neg_pos.mpr hd) hp
  · simpa using div_pos hs' (sq_pos_of_pos hp)
  · simp

/-- All product-connection stages work with the same pair produced by
Splice.construct. The three conclusions cover the initial pair, the path
to a constant fiber, and all positive constant fiber radii. -/
def ProductStages (L : ℝ) (F r : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ioo 0 L, PositiveAt F r s) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo 0 L,
    PositiveAt F (path t r (fun _ => b)) s) ∧
  (∀ b : ℝ, 0 < b → ∀ s ∈ Set.Ioo 0 L, PositiveAt F (fun _ => b) s)

theorem global_stages {L ε A : ℝ} (h : Splice.Good L ε A F r) : ProductStages L F r := by
  obtain ⟨b, hb, hb'⟩ := h.deform.1
  refine ⟨fun _ hs => positive_of_loss h.smoothF h.smoothW (h.loss _ hs), ⟨b, hb, ?_⟩, ?_⟩
  · intro t ht u hu
    obtain ⟨hsmooth, _, _, _, hloss⟩ := hb' t ht
    exact positive_of_loss h.smoothF hsmooth (hloss u hu)
  · intro d hd u hu
    exact positive_constant_fiber h.smoothF (h.interior u hu) hd

/-- The positive threshold c may be chosen by the southern estimate.
There is no input hypothesis about a curvature numerator or a scalar loss. -/
theorem choose_global {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ ε L : ℝ, ∃ F r : ℝ → ℝ, 0 < ε ∧ ε < c ∧ ε < 1 / 4 ∧ ε * A < 1 / 4 ∧
      Splice.Good L ε A F r ∧ ProductStages L F r := by
  obtain ⟨ε, L, f, w, he, hec, he1, heA, h⟩ := Splice.construct hA hc
  exact ⟨ε, L, f, w, he, hec, he1, heA, h, global_stages h⟩

end GlobalApplication

#print axioms chart_deriv
#print axioms chart_metric
#print axioms metric_positive
#print axioms gamma_symmetric
#print axioms metric_compatibility
#print axioms gamma_unique
#print axioms gamma_derivative
#print axioms numerator_formula
#print axioms curvature_fields
#print axioms InChart.total_numerator
#print axioms positive_horizontal
#print axioms quotient_positive
#print axioms global_stages
#print axioms choose_global

end Diameter.DoubleWarp
