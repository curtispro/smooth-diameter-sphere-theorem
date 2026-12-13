import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Section 3.1 of the draft. These are algebraic / asymptotic estimates. In particular
the lower bound on the sectional numerator is an input to the positivity test.
No curvature or principal bundle identity is postulated as a Lean axiom.
-/
open Filter Topology
namespace Diameter.Southern

/-- The mixed coordinate minor of a decomposable bivector. -/
theorem minor (x y x' y' u v u' v' : ℝ) :
    (x*v-y*u)*(x'*v'-y'*u') - (x*v'-y*u')*(x'*v-y'*u)
    = (x*y'-x'*y)*(u*v'-u'*v) := by ring

/-- A skew coefficient sees only the minors, including the factor two.
The horizontal indices i,j are fixed. This also applies to their sum. -/
theorem skew_contract {ι : Type*} [Fintype ι] (C : ι → ι → ℝ)
    (hC : ∀ a b, C b a = -C a b) (u v : ι → ℝ) (x y x' y' : ℝ) :
    2 * (∑ a, ∑ b, C a b * (x*v a-y*u a)*(x'*v b-y'*u b))
    = ∑ a, ∑ b, C a b * (x*y'-x'*y)*(u a*v b-u b*v a) := by
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hC a b]
  ring

/-- With e = ε this is the lower bound after collecting absolute constants.
L is A cos(R)/2, and ρ is the uniform error at fixed A. -/
noncomputable def estimate (C D L ρ e H M W : ℝ) : ℝ :=
  (1-C*e)*H^2 + e*(L-C-ρ)*M^2 + 1/(2*e)*W^2 -
  C*Real.sqrt e*H*M - C*H*W - D*e*Real.sqrt e*M*W

/-- Concrete absorption with a positive residual in all three components.
No relative size of H, M, W is assumed. -/
theorem absorb {C D L ρ e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hc : C*e ≤ 1/4) (hd : 4*e*(C^2+D^2) ≤ 1)
    (hL : C^2+C+2 ≤ L) (hr : ρ ≤ 1) (H M W : ℝ) :
    H^2/4 + (3/4)*e*M^2 + W^2/(4*e) ≤ estimate C D L ρ e H M W := by
  have h1 : C*Real.sqrt e*H*M ≤ H^2/4 + C^2*e*M^2 := by
    have h := sq_nonneg (H/2 - C * Real.sqrt e * M)
    nlinarith only [h, congrArg (fun t => C^2 * t * M^2) (Real.sq_sqrt he.le)]
  have h2 : C*H*W ≤ H^2/4 + C^2*W^2 := by
    nlinarith only [sq_nonneg (H/2-C*W)]
  have h3 : D*e*Real.sqrt e*M*W ≤ e*M^2/4 + D^2*e^2*W^2 := by
    have h := sq_nonneg (Real.sqrt e*M/2 - D*e*W)
    nlinarith only [h, congrArg (fun t => t * M^2) (Real.sq_sqrt he.le)]
  have hw : C^2 + D^2*e^2 ≤ 1/(4*e) := by
    have h : D^2*e^2 ≤ D^2 := by
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    calc
      _ ≤ C^2 + D^2 := by linarith only [h]
      _ ≤ 1/(4*e) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ) < 4 * e)).mpr
        rw [mul_comm]
        exact hd
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg H)
  have hm := mul_le_mul_of_nonneg_right
    (show C^2+1 ≤ L-C-ρ by linarith only [hL,hr])
    (show 0 ≤ e*M^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hw (sq_nonneg W)
  have hsplit : 1/(2*e)*W^2 = W^2/(4*e) + 1/(4*e)*W^2 := by field_simp; ring
  unfold estimate
  rw [hsplit]
  linarith only [h1,h2,h3,hh,hm,ht]

/-- For any fixed A above the stated threshold and any finite D depending on
A, the same small-ε choice works for all normalized simple bivectors. -/
theorem uniform {C D L : ℝ} (hL : C^2+C+2 ≤ L)
    {ρ : ℝ → ℝ} (hr : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ H M W K : ℝ, H^2+M^2+W^2 = 1 →
      estimate C D L (ρ e) e H M W ≤ K → 0 < K := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := he.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have hc := (he.const_mul C).eventually_lt_const (by norm_num : C*(0:ℝ) < 1/4)
  have hd := ((he.const_mul 4).mul_const (C^2+D^2)).eventually_lt_const
    (by norm_num : 4*(0:ℝ)*(C^2+D^2)<1)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  filter_upwards [hp, h1, hc, hd, hr.eventually_lt_const zero_lt_one]
    with e he0 he1 hc' hd' hr' H M W K hnorm hK
  refine lt_of_lt_of_le ?_ ((absorb he0 he1.le hc'.le hd'.le hL hr'.le H M W).trans hK)
  by_cases h : H = 0
  · by_cases m : M = 0
    · have hw : W ≠ 0 := by intro hw; simp [h,m,hw] at hnorm
      positivity
    · positivity
  · positivity

/-- The constant multiplying cos R may be chosen before the small scale. -/
theorem choose_amplitude (C : ℝ) {c : ℝ} (h : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ C^2+C+2 ≤ A*c/2 := by
  have hpos : 0 < C^2+C+2 := by nlinarith [sq_nonneg (C+1/2)]
  refine ⟨2*(C^2+C+2)/c, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ h.ne']
  linarith

#print axioms skew_contract
#print axioms absorb
#print axioms uniform
#print axioms choose_amplitude
end Diameter.Southern
