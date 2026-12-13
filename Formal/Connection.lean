import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate reductions for the connection metric

At the chosen point use normal base coordinates, the quaternion chart at 1
and a gauge in which the connection potential vanishes at the point.
P i j a represents ∂ᵢ Aⱼᵃ, V i j k a represents ∂ᵢ∂ⱼ Aₖᵃ, g i represents ∂ᵢr
and h i j represents the Hessian of r. Bracket constants c a b t are skew in
a,b. The algebra below starts after substituting the metric jets into the
lowered-index coordinate curvature formula. All inputs are real and both
index types are arbitrary finite types. No geometric realizability assumption
is needed for the algebra. The final theorem controls the Ω² term in
R(i,a,b,j) by Cauchy–Schwarz, without assuming simplicity of the bivector.
-/

noncomputable section

namespace Diameter.Connection

set_option autoImplicit false

variable {H W : Type*}

def omega (P : H → H → W → ℝ) (i j : H) (a : W) : ℝ :=
  P i j a - P j i a

def dOmega (V : H → H → H → W → ℝ) (i j k : H) (a : W) : ℝ :=
  V i j k a - V i k j a

/-- One vertical index. The numerator has a second-metric-derivative term
and a product-of-first-kind-Christoffels term. The final division by r
normalizes the vertical vector. -/
theorem three_horizontal
    (P : H → H → W → ℝ) (V : H → H → H → W → ℝ)
    (symm : ∀ i j k a, V i j k a = V j i k a)
    (r : ℝ) (hr : r ≠ 0) (g : H → ℝ) (i j k : H) (a : W) :
    ((r^2 / 2 * (V i k j a - V j k i a) +
       r * (g i * P k j a - g j * P k i a + g k * (P i j a - P j i a))) +
       r / 2 * (g j * (P i k a + P k i a) - g i * (P j k a + P k j a))) / r =
    -r / 2 * (dOmega V i j k a - dOmega V j i k a +
      (g i / r) * omega P j k a - (g j / r) * omega P i k a) +
      r * (g k / r) * omega P i j a := by
  unfold dOmega omega
  rw [symm i j k a]
  field_simp
  ring

variable [Fintype H] [Fintype W]

def omegaProduct (P : H → H → W → ℝ) (i : H) (a b : W) (j : H) : ℝ :=
  ∑ k, omega P i k b * omega P j k a

def bracketPair (c : W → W → W → ℝ) (P : H → H → W → ℝ)
    (i j : H) (a b : W) : ℝ :=
  ∑ t, c a b t * omega P i j t

def mixed (P : H → H → W → ℝ) (c : W → W → W → ℝ)
    (r : ℝ) (h : H → H → ℝ) (δ : ℝ) (i : H) (a b : W) (j : H) : ℝ :=
  -δ * (h i j / r) + r^2 / 4 * omegaProduct P i a b j -
    1 / 4 * bracketPair c P i j a b

/-- Mixed block R(i,a,b,j). δ is the Kronecker coefficient δ_ab.
The two gradient products cancel independently of δ. -/
theorem two_horizontal_mixed
    (P : H → H → W → ℝ) (c : W → W → W → ℝ)
    (skew : ∀ a b t, c a b t = -c b a t)
    (r : ℝ) (hr : r ≠ 0) (g : H → ℝ) (h : H → H → ℝ)
    (δ : ℝ) (i : H) (a b : W) (j : H) :
    ((r^2 / 4 * (∑ t, (P i j t * c b a t + P j i t * c a b t)) -
       (g i * g j + r * h i j) * δ) +
       (r^4 / 4 * (∑ k, (P i k b - P k i b) * (P j k a - P k j a)) +
        g i * g j * δ)) / r^2 = mixed P c r h δ i a b j := by
  have hb : (∑ t, (P i j t * c b a t + P j i t * c a b t)) =
      -bracketPair c P i j a b := by
    unfold bracketPair omega
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [skew b a t]
    ring
  rw [hb]
  unfold mixed omegaProduct omega
  field_simp
  ring

/-- The first Bianchi combination R(j,a,b,i) - R(i,a,b,j).
In particular the Hessian terms cancel and the bracket sign is positive. -/
theorem two_horizontal_cross
    (P : H → H → W → ℝ) (c : W → W → W → ℝ)
    (r : ℝ) (h : H → H → ℝ) (hs : ∀ i j, h i j = h j i)
    (δ : ℝ) (i j : H) (a b : W) :
    mixed P c r h δ j a b i - mixed P c r h δ i a b j =
    r^2 / 4 * (∑ k, (omega P i k a * omega P j k b -
                          omega P j k a * omega P i k b)) +
      1 / 2 * bracketPair c P i j a b := by
  have hb : bracketPair c P j i a b = -bracketPair c P i j a b := by
    unfold bracketPair omega
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hp : (∑ k, (omega P i k a * omega P j k b -
                     omega P j k a * omega P i k b)) =
      omegaProduct P j a b i - omegaProduct P i a b j := by
    unfold omegaProduct
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold mixed
  rw [hb, hp, hs j i]
  ring

omit [Fintype W] in
/-- Three vertical indices. The common normalization uses r cubed.
The two scalars d₁,d₂ represent the coefficients δ_ab and δ_ac. -/
theorem three_vertical
    (P : H → H → W → ℝ) (r : ℝ) (hr : r ≠ 0)
    (g : H → ℝ) (i : H) (b c : W) (d₁ d₂ : ℝ) :
    (∑ k, (((r^2 / 2) * omega P i k b) * (-r * g k * d₂) -
           ((r^2 / 2) * omega P i k c) * (-r * g k * d₁))) / r^3 =
    r / 2 * (∑ k, (g k / r) * (d₁ * omega P i k c - d₂ * omega P i k b)) := by
  rw [div_eq_mul_inv _ (r^3), Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp
  ring

/-- Tracing a matrix square can produce a negative number.
The bound uses the ordered-index sum of squared entries. -/
theorem trace_square_abs (C : W → W → ℝ) :
    |∑ a, ∑ b, C a b * C b a| ≤ ∑ a, ∑ b, C a b ^ 2 := by
  have aux : ∀ a b, |C a b * C b a| ≤ (C a b ^ 2 + C b a ^ 2) / 2 := by
    intro a b
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (C a b + C b a)]
    · nlinarith [sq_nonneg (C a b - C b a)]
  calc
    _ ≤ ∑ a, |∑ b, C a b * C b a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |C a b * C b a| := by
      exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, (C a b ^ 2 + C b a ^ 2) / 2 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => aux a b
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b => C b a ^ 2)]
      ring

/-- The signed part of the mixed block involving two curvature factors.
The premise of this estimate includes no symmetry of U or of B.
Put U=Ω and B equal to the mixed coefficients of the bivector. -/
theorem omega_quadratic_bound (U : H → H → W → ℝ) (B : H → W → ℝ) :
    |∑ k, ∑ a, ∑ b, (∑ i, U i k b * B i a) * (∑ j, U j k a * B j b)| ≤
      (∑ k, ∑ b, ∑ i, U i k b ^ 2) * ∑ a, ∑ i, B i a ^ 2 := by
  calc
    _ ≤ ∑ k, |∑ a, ∑ b, (∑ i, U i k b * B i a) * (∑ j, U j k a * B j b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ∑ a, ∑ b, (∑ i, U i k b * B i a) ^ 2 := by
      exact Finset.sum_le_sum fun k _ => trace_square_abs (fun a b => ∑ i, U i k b * B i a)
    _ ≤ ∑ k, ∑ a, ∑ b, (∑ i, U i k b ^ 2) * ∑ i, B i a ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => U i k b) (fun i => B i a)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- Separate the ordered-index contraction into a sum of matrix traces.
The two factors may have either sign. -/
theorem omega_contraction (U : H → H → W → ℝ) (B : H → W → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, (∑ k, U i k b * U j k a) * (B i a * B j b)) =
      ∑ k, ∑ a, ∑ b, (∑ i, U i k b * B i a) * (∑ j, U j k a * B j b) := by
  have h (a b : W) :
      (∑ i, ∑ j, (∑ k, U i k b * U j k a) * (B i a * B j b)) =
        ∑ k, (∑ i, U i k b * B i a) * (∑ j, U j k a * B j b) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k j => ∑ i, U i k b * B i a * (U j k a * B j b))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [h]
  rw [Finset.sum_comm (f := fun k a => ∑ b, (∑ i, U i k b * B i a) * (∑ j, U j k a * B j b))]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

/-- The Ω² part of the mixed block is at most r²/2 |Ω|² |B|²
in absolute value, with |Ω|² half the ordered sum of squares. -/
theorem mixed_quadratic_bound (U : H → H → W → ℝ) (B : H → W → ℝ) (r : ℝ) :
    |r^2 / 4 * ∑ a, ∑ b, ∑ i, ∑ j, (∑ k, U i k b * U j k a) * (B i a * B j b)| ≤
      r^2 / 2 * ((∑ k, ∑ b, ∑ i, U i k b ^ 2) / 2) * ∑ a, ∑ i, B i a ^ 2 := by
  have hr : 0 ≤ r ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [omega_contraction, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (omega_quadratic_bound U B) hr).trans_eq (by ring)

end Diameter.Connection
