import Formal.Connection
import Formal.Southern

/-!
# The two signed bracket contributions on a simple bivector

All pairs below are ordered. Thus the horizontal-vertical cross block
uses -2 times 1/2 (Bianchi) times 1/4 (two alternating pairs).
The mixed-mixed contraction has coefficient -1/4 and no area factors.
Neither contribution needs to be charged to the mixed norm squared.
-/
namespace Diameter.Bracket
noncomputable section
open Diameter.Connection
variable {H W : Type*} [Fintype H] [Fintype W]

def wedge {A : Type*} (x y : A → ℝ) (i j : A) := x i*y j - x j*y i
def mixedCoeff (x y : H → ℝ) (u v : W → ℝ) (i : H) (a : W) :=
  x i * v a - y i * u a

def cross (C : H → H → W → W → ℝ) (x y : H → ℝ) (u v : W → ℝ) :=
  ∑ i, ∑ j, ∑ a, ∑ b, C i j a b * wedge x y i j * wedge u v a b
def mm (C : H → H → W → W → ℝ) (x y : H → ℝ) (u v : W → ℝ) :=
  ∑ i, ∑ j, ∑ a, ∑ b, C i j a b * mixedCoeff x y u v i a * mixedCoeff x y u v j b

def total (C : H → H → W → W → ℝ) (x y : H → ℝ) (u v : W → ℝ) :=
  -(1/4:ℝ)*mm C x y u v - 2*(1/2:ℝ)*(1/4:ℝ)*cross C x y u v

/-- J, the original contraction in the four vector components. -/
def pair (C : H → H → W → W → ℝ) (x y : H → ℝ) (u v : W → ℝ) :=
  ∑ i, ∑ j, ∑ a, ∑ b, C i j a b * x i * y j * u a * v b

theorem minor_sum (C : H → H → W → W → ℝ)
    (hw : ∀ i j a b, C i j b a = -C i j a b)
    (x y : H → ℝ) (u v : W → ℝ) :
    2*mm C x y u v = cross C x y u v := by
  unfold mm cross
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Southern.skew_contract (C i j) (hw i j) u v (x i) (y i) (x j) (y j)

theorem alt {A : Type*} [Fintype A] (D : A → A → ℝ)
    (hs : ∀ i j, D j i = -D i j) (x y : A → ℝ) :
    (∑ i, ∑ j, D i j * wedge x y i j) = 2*∑ i, ∑ j, D i j * x i * y j := by
  rw [two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  unfold wedge
  ring

theorem four_pair (C : H → H → W → W → ℝ)
    (hh : ∀ i j a b, C j i a b = -C i j a b)
    (hw : ∀ i j a b, C i j b a = -C i j a b)
    (x y : H → ℝ) (u v : W → ℝ) :
    cross C x y u v = 4*pair C x y u v := by
  let D := fun i j => ∑ a, ∑ b, C i j a b * u a * v b
  have hs : ∀ i j, D j i = -D i j := by
    intros i j
    simp only [D,hh i j,neg_mul,Finset.sum_neg_distrib]
  have aux (i j : H) :
      (∑ a, ∑ b, C i j a b * wedge x y i j * wedge u v a b) =
      2*(D i j * wedge x y i j) := by
    rw [alt (fun a b => C i j a b * wedge x y i j) (by
      intro a b
      dsimp only
      rw [hw i j a b,neg_mul])]
    unfold D
    simp only [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold cross
  simp_rw [aux, ← Finset.mul_sum]
  rw [alt D hs x y, ← mul_assoc, show (2:ℝ)*2 = 4 by norm_num]
  unfold pair D
  simp only [Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem signed (c : W → W → W → ℝ) (P : H → H → W → ℝ)
    (hc : ∀ a b t, c b a t = -c a b t)
    (x y : H → ℝ) (u v : W → ℝ) :
    total (bracketPair c P) x y u v = -(3/2:ℝ)*pair (bracketPair c P) x y u v := by
  have hh : ∀ i j a b, bracketPair c P j i a b = -bracketPair c P i j a b := by
    intro i j a b
    unfold bracketPair omega
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hw : ∀ i j a b, bracketPair c P i j b a = -bracketPair c P i j a b := by
    intro i j a b
    simp only [bracketPair,hc a b,neg_mul,Finset.sum_neg_distrib]
  unfold total
  linarith only [minor_sum _ hw x y u v,four_pair _ hh hw x y u v]

/-- Cauchy-Schwarz on the full four-index tensor. No divisions by
either projected area, even in the rank-deficient cases. -/
theorem bound (C : H → H → W → W → ℝ)
    (hw : ∀ i j a b, C i j b a = -C i j a b)
    (x y : H → ℝ) (u v : W → ℝ) (M h w : ℝ)
    (hm : 0 ≤ M) (hp : 0 ≤ h) (hq : 0 ≤ w)
    (hc : (∑ i, ∑ j, ∑ a, ∑ b, C i j a b ^ 2) ≤ 16*M^2)
    (hx : (∑ i, ∑ j, wedge x y i j ^ 2) = 2*h^2)
    (hu : (∑ a, ∑ b, wedge u v a b ^ 2) = 2*w^2) :
    |total C x y u v| ≤ 3*M*h*w := by
  have aux := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (H × H × W × W))
    (fun t => C t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => wedge x y t.1 t.2.1 * wedge u v t.2.2.1 t.2.2.2)
  simp only [Fintype.sum_prod_type, mul_pow, ← mul_assoc] at aux
  have hj : (∑ i, ∑ j, ∑ a, ∑ b, wedge x y i j ^ 2 * wedge u v a b ^ 2) = 2*h^2*(2*w^2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hx, hu]
  rw [hj] at aux
  have hit : (cross C x y u v)^2 ≤ 16*M^2*(2*h^2*(2*w^2)) :=
    aux.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hc' : total C x y u v = -(3/8:ℝ)*cross C x y u v := by
    unfold total
    linarith only [minor_sum C hw x y u v]
  rw [hc']
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [hit]

/-- Quaternion bracket in the oriented basis i,j,k. In this basis the
structure constants are twice the alternating symbol. -/
def su (a b t : Fin 3) : ℝ :=
  ((b.val : ℝ) - a.val) * ((t.val : ℝ) - a.val) * ((t.val : ℝ) - b.val)

theorem su_skew (a b t : Fin 3) : su b a t = -su a b t := by
  unfold su
  ring

theorem su_squares (z : Fin 3 → ℝ) :
    (∑ a, ∑ b, (∑ t, su a b t * z t)^2) = 8 * ∑ t, z t ^ 2 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num [su,Fin.val_succ]
  ring

theorem su_bound (P : H → H → Fin 3 → ℝ)
    (x y : H → ℝ) (u v : Fin 3 → ℝ) (M h w : ℝ)
    (hm : 0 ≤ M) (hp : 0 ≤ h) (hq : 0 ≤ w)
    (ho : (∑ i, ∑ j, ∑ a, omega P i j a ^ 2) ≤ 2*M^2)
    (hx : (∑ i, ∑ j, wedge x y i j ^ 2) = 2*h^2)
    (hu : (∑ a, ∑ b, wedge u v a b ^ 2) = 2*w^2) :
    |total (bracketPair su P) x y u v| ≤ 3*M*h*w := by
  refine bound _ ?_ x y u v M h w hm hp hq ?_ hx hu
  · intro i j a b
    simp only [bracketPair,su_skew a b,neg_mul,Finset.sum_neg_distrib]
  · have hs (i j : H) :
        (∑ a, ∑ b, bracketPair su P i j a b ^ 2) = 8 * ∑ t, omega P i j t ^ 2 :=
      su_squares (omega P i j)
    simp_rw [hs, ← Finset.mul_sum]
    linarith only [ho]

#print axioms su_bound
#print axioms signed
#print axioms bound
end
end Diameter.Bracket
