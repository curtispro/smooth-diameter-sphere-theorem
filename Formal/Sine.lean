import Formal.Middle
import Formal.Profile

/-!
# One smooth symmetric profile instead of attaching a separate middle

Here a is the positive scale λ. In the first, monotone half, q is the
old cap radius t. The angular deformation is used on that half only.
The estimates below apply at every round slice, including the equator.
They use no inverse coordinate at the equator.
-/
open Real Filter Topology
open scoped ContDiff
noncomputable section
namespace Diameter.Sine

def q (k a s : ℝ) := sin (k*s)/(k*a)
def w (F : ℝ → ℝ) (k a s : ℝ) := a * F (q k a s)
def test (F : ℝ → ℝ) (k a s : ℝ) : Prop :=
  0 < w F k a s ∧
  1 < -deriv (deriv (w F k a)) s / w F k a s ∧
  1 < (1 - (deriv (w F k a) s)^2) / (w F k a s)^2

variable {k a s : ℝ} {F : ℝ → ℝ}

theorem q_pos (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) (hs' : s < π/k) :
    0 < q k a s := by
  rw [lt_div_iff₀ hk,mul_comm s] at hs'
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hk hs) hs') (mul_pos hk ha)

theorem q_deriv (hk : 0 < k) (ha : 0 < a) (s : ℝ) :
    HasDerivAt (q k a) (cos (k*s)/a) s := by
  have hd : HasDerivAt (fun t : ℝ => k*t) k s := by simpa using (hasDerivAt_id' s).const_mul k
  unfold q
  convert hd.sin.div_const (k*a) using 1
  field_simp

theorem trig (hk : 0 < k) (ha : 0 < a) (s : ℝ) :
    cos (k*s)^2 + (k*a*q k a s)^2 = 1 := by
  rw [q,mul_div_cancel₀ _ (mul_pos hk ha).ne',cos_sq_add_sin_sq]

theorem smooth (hF : ContDiff ℝ ∞ F) (k a : ℝ) : ContDiff ℝ ∞ (w F k a) := by
  unfold w q
  exact contDiff_const.mul (hF.comp ((contDiff_const.mul contDiff_id).sin.div_const _))

theorem reverse (F : ℝ → ℝ) (hk : 0 < k) (a s : ℝ) :
    w F k a (π/k-s) = w F k a s := by
  rw [w,w,q,q,mul_sub,mul_div_cancel₀ _ hk.ne',sin_pi_sub]

theorem first (hF : Differentiable ℝ F) (hk : 0 < k) (ha : 0 < a) (s : ℝ) :
    deriv (w F k a) s = deriv F (q k a s)*cos (k*s) := by
  have hh := ((hF _).hasDerivAt.comp s (q_deriv hk ha s)).const_mul a
  change deriv (fun t => a * (F ∘ (q k a)) t) s = _
  rw [hh.deriv]
  field_simp

theorem second (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (deriv F))
    (hk : 0 < k) (ha : 0 < a) (s : ℝ) :
    deriv (deriv (w F k a)) s =
    deriv (deriv F) (q k a s) * cos (k*s)^2/a -
    k^2*a*q k a s*deriv F (q k a s) := by
  have hd : HasDerivAt (fun t : ℝ => k*t) k s := by simpa using (hasDerivAt_id' s).const_mul k
  have hh := ((hF' _).hasDerivAt.comp s (q_deriv hk ha s)).mul hd.cos
  rw [show deriv (w F k a) = (deriv F ∘ q k a) * (fun t => cos (k*t)) from
    funext (first hF hk ha)]
  rw [hh.deriv]
  simp only [Function.comp_apply,q]
  field_simp
  ring

theorem energy (hF : Differentiable ℝ F) (hk : 0 < k) (ha : 0 < a)
    (h₁ : 0 < F (q k a s)) (h₂ : F (q k a s) ≤ q k a s)
    (h₃ : 0 < deriv F (q k a s)) (h₄ : deriv F (q k a s) ≤ 1) :
    (deriv (w F k a) s)^2+k^2*(w F k a s)^2 ≤ 1 := by
  rw [first hF hk ha,w]
  have hn := mul_le_of_le_one_left (sq_nonneg (cos (k*s)))
    (show (deriv F (q k a s))^2 ≤ 1 by nlinarith)
  have hr := pow_le_pow_left₀ (mul_pos (mul_pos hk ha) h₁).le
    (mul_le_mul_of_nonneg_left h₂ (mul_pos hk ha).le) 2
  nlinarith only [hn,hr,trig hk ha s]

theorem radial (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (deriv F))
    (hk : 0 < k) (ha : 0 < a) (h : 0 < F (q k a s)) :
    -deriv (deriv (w F k a)) s / w F k a s =
    -deriv (deriv F) (q k a s)*cos (k*s)^2/(a^2*F (q k a s)) +
      k^2*(q k a s*deriv F (q k a s)/F (q k a s)) := by
  rw [second hF hF' hk ha,w]
  field_simp
  ring

/-- Below sin²(ks)=1/3, concavity compensates for the entire slope defect. -/
theorem poleward (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (deriv F))
    (hk : 0 < k) (ha : 0 < a) (h : 0 < F (q k a s))
    (hg : deriv (deriv F) (q k a s) < 0)
    (hdef : F (q k a s)-q k a s*deriv F (q k a s) ≤
      -(2*(q k a s)^2)*deriv (deriv F) (q k a s))
    (hsmall : (k*a*q k a s)^2 ≤ 1/3) :
    k^2 ≤ -deriv (deriv (w F k a)) s/w F k a s := by
  rw [radial hF hF' hk ha h]
  have hv : 2*(k*a*q k a s)^2 ≤ cos (k*s)^2 := by linarith [trig hk ha s]
  have hc := mul_le_mul_of_nonneg_left hv (neg_nonneg.mpr hg.le)
  have hd := mul_le_mul_of_nonneg_left hdef (sq_nonneg (k*a))
  field_simp
  nlinarith only [hc,hd]

theorem round_test (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (deriv F))
    (hk : 1 < k) (ha : 0 < a) (h₁ : 0 < F (q k a s))
    (h₂ : F (q k a s) ≤ q k a s) (h₃ : 0 < deriv F (q k a s))
    (h₄ : deriv F (q k a s) ≤ 1) (h₅ : deriv (deriv F) (q k a s) < 0)
    (hor : 1 < k^2*(q k a s*deriv F (q k a s)/F (q k a s)) ∨
      ((k*a*q k a s)^2 ≤ 1/3 ∧ F (q k a s)-q k a s*deriv F (q k a s) ≤
      -(2*(q k a s)^2)*deriv (deriv F) (q k a s))) :
    test F k a s := by
  have hk0 : 0 < k := by linarith
  have hw : 0 < w F k a s := mul_pos ha h₁
  have hs : 1 < k^2 := by nlinarith
  refine ⟨hw,?_,?_⟩
  · rcases hor with hb|⟨hb,hd⟩
    · rw [radial hF hF' hk0 ha h₁]
      exact hb.trans_le (le_add_of_nonneg_left (div_nonneg
        (mul_nonneg (neg_nonneg.mpr h₅.le) (sq_nonneg _)) (by positivity)))
    · exact hs.trans_le (poleward hF hF' hk0 ha h₁ h₅ hd hb)
  · apply lt_of_lt_of_le hs
    apply (le_div_iff₀ (pow_pos hw 2)).mpr
    linarith only [energy hF hk0 ha h₁ h₂ h₃ h₄]

theorem choose_k {η : ℝ} (he : 0 < η) :
    ∃ k : ℝ, 1 < k ∧ k < 2 ∧ π-η < π/k ∧ π/k < π := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min zero_lt_one (div_pos he pi_pos))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hd'
  have he' := (lt_div_iff₀ pi_pos).mp h2
  have hk : 0 < 1+d := by linarith
  refine ⟨1+d,by linarith,by linarith,(lt_div_iff₀ hk).mpr ?_,(div_lt_iff₀ hk).mpr ?_⟩
  · nlinarith [mul_pos hd he]
  · nlinarith [mul_pos hd pi_pos]

#print axioms poleward
#print axioms round_test
#print axioms choose_k
end Diameter.Sine
