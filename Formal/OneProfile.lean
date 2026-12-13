import Formal.Sine
import Formal.Blend

/-! One radius on the whole open cylinder. The round slice formulas apply
off the compact angular transition on the first half. No smoothing joins. -/
open Real Filter Topology
open scoped ContDiff
noncomputable section
namespace Diameter.OneProfile
open Blend Sine
variable {c k a s : ℝ}

theorem pd (c : ℝ) : Differentiable ℝ (F c) :=
  fun t => (hasDerivAt_F c t).differentiableAt
theorem pd' (c : ℝ) : Differentiable ℝ (deriv (F c)) :=
  fun t => (hasDerivAt_deriv_F c t).differentiableAt

theorem ends (c : ℝ) (hk : 0 < k) (ha : 0 < a) :
    ContDiff ℝ ∞ (w (F c) k a) ∧
    w (F c) k a 0 = 0 ∧ deriv (w (F c) k a) 0 = 1 ∧
    w (F c) k a (π/k) = 0 ∧ deriv (w (F c) k a) (π/k) = -1 ∧
    (∀ z, w (F c) k a (-z) = -w (F c) k a z) ∧
    (∀ z, w (F c) k a (π/k-z) = w (F c) k a z) := by
  refine ⟨smooth (smooth_F c) k a,?_,?_,?_,?_,?_,reverse _ hk a⟩
  · simp [w,q]
  · simp [first (pd c) hk ha,q]
  · simp [w,q,mul_div_cancel₀ _ hk.ne']
  · simp [first (pd c) hk ha,q,mul_div_cancel₀ _ hk.ne']
  · intro z
    simp only [w,q,mul_neg,sin_neg,neg_div,F_odd]

theorem fixed (hc : 0 ≤ c) (hc' : c < 1) (ha : 0 < a)
    (hs : 0 < s) (hs' : s < π/(3/2)) :
    test (F c) (3/2) a s := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := bounds hc hc' (q_pos (by norm_num) ha hs hs')
  exact round_test (pd c) (pd' c) (by norm_num) ha h1 h2 h3 h4 h5
    (Or.inl (by linarith only [h6]))

/-- One scale threshold works simultaneously at every s, including
sequences of points converging to either pole or the equator. -/
theorem small (hc : 0 < c) (hc' : c < 1) (hk : 1 < k) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → a < d →
      ∀ s : ℝ, 0 < s → s < π/k → test (F c) k a s := by
  have hk0 : 0 < k := by linarith
  have hlim := (elasticity hc).const_mul (k^2)
  have he : 1 < k^2*1 := by nlinarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually_const_lt he)
  let B := max 1 M
  have hb : 0 < B := lt_max_of_lt_left zero_lt_one
  refine ⟨1/(2*k*B),by positivity,?_⟩
  intro a ha had s hs hs'
  have ht := q_pos hk0 ha hs hs'
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := bounds hc.le hc' ht
  apply round_test (pd c) (pd' c) hk ha h1 h2 h3 h4 h5
  rcases le_total B (q k a s) with h|h
  · exact Or.inl (hM _ ((le_max_right 1 M).trans h))
  · refine Or.inr ⟨?_,defect hc.le hc' ht⟩
    have hsB := (lt_div_iff₀ (show 0 < 2*k*B by positivity)).mp had
    have hs1 : k*a*q k a s ≤ 1/2 := by
      nlinarith only [hsB,mul_le_mul_of_nonneg_left h (mul_pos hk0 ha).le]
    have hs2 := pow_le_pow_left₀ (mul_pos (mul_pos hk0 ha) ht).le hs1 2
    linarith only [hs2]

theorem scaled_radius (c : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hs : 0 < s) (hs' : s < π/k) :
    w (F c) k a s = sin (k*s)/k * (F c (q k a s)/q k a s) := by
  have ht := q_pos hk ha hs hs'
  have hh : sin (k*s)/k = a*q k a s := by unfold q; field_simp
  rw [hh,w,mul_assoc,mul_div_cancel₀ _ ht.ne']

theorem angle_limit (c θ : ℝ) (h : 0 < θ) (h' : θ < π)
    {I : Type*} {l : Filter I} {k a : I → ℝ}
    (hk : Tendsto k l (𝓝 1)) (ha : Tendsto a l (𝓝 0))
    (hk' : ∀ i, 0 < k i) (ha' : ∀ i, 0 < a i) :
    Tendsto (fun i => w (F c) (k i) (a i) (θ/k i)) l (𝓝 (c*sin θ)) := by
  have hk0 : Tendsto (fun i => k i * a i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hk.mul ha,?_⟩
    exact Filter.Eventually.of_forall (fun i => mul_pos (hk' i) (ha' i))
  have hθ := sin_pos_of_pos_of_lt_pi h h'
  have hq : Tendsto (fun i => q (k i) (a i) (θ/k i)) l atTop := by
    have hb := (tendsto_inv_nhdsGT_zero.comp hk0).const_mul_atTop hθ
    have he (i : I) : q (k i) (a i) (θ/k i) = sin θ * (k i * a i)⁻¹ := by
      rw [q,mul_div_cancel₀ _ (hk' i).ne',div_eq_mul_inv]
    simp_rw [he]
    exact hb
  have hs := ((tendsto_const_nhds (x:=sin θ)).div hk one_ne_zero).mul ((scale_limit c).comp hq)
  rw [show c*sin θ = sin θ/1 * c by ring]
  refine hs.congr' (Filter.Eventually.of_forall (fun i => ?_))
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [scaled_radius c (hk' i) (ha' i) (div_pos h (hk' i))
    ((div_lt_div_iff_of_pos_right (hk' i)).mpr h'),mul_div_cancel₀ _ (hk' i).ne']

#print axioms ends
#print axioms fixed
#print axioms small
#print axioms angle_limit
end Diameter.OneProfile
