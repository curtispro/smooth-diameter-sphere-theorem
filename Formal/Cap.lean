import Formal.Profile
import Mathlib.Tactic.LinearCombination
/-! A pointwise proof of positivity for the actual operator expressions from
Gauss, Codazzi and Riccati, uniform in the path data. The identities of those
expressions with the curvature of a Riemannian metric are geometric inputs. -/
noncomputable section
open Filter Topology CapProfile
open scoped RealInnerProductSpace
namespace Diameter.Cap

theorem choices (K : ℝ) {κ : ℝ} (hk : 0 < κ) :
    ∃ t₀ α : ℝ, 1 ≤ t₀ ∧ 8/κ ≤ t₀ ∧ 0 < α ∧ small α K ∧ (2*K*α)^2 < κ/16 := by
  have h : Continuous (fun a : ℝ => (2*K*a)^2) := by fun_prop
  have hc : ∀ᶠ a in 𝓝[>] (0:ℝ), (2*K*a)^2 < κ/16 :=
    tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := 0)).tendsto
      |>.eventually_lt_const (by simp; positivity)
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨α, ha, hs, hα⟩ := (hp.and ((eventually_small K).and hc)).exists
  exact ⟨max 1 (8/κ), α, le_max_left _ _, le_max_right _ _, ha, hs, hα⟩

/-- A two-by-two positivity test, written with the signed mixed entry. -/
theorem determinant {r s m a b : ℝ} (hr : 0 < r) (hd : m^2 < r*s)
    (hn : a^2+b^2 = 1) : 0 < a^2*r + 2*a*b*m + b^2*s := by
  by_cases hb : b = 0
  · simpa [hb, show a^2 = 1 by simpa [hb] using hn] using hr
  apply pos_of_mul_pos_right _ hr.le
  have hp := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hb)
  nlinarith only [hp, sq_nonneg (r*a + m*b)]

theorem oblique {r s m a b κ C t F : ℝ}
    (ht : 0 < t) (hf : 0 < F) (hk : 0 < κ)
    (hr : 1/(8*t^2) ≤ r) (hs : κ/(2*F^2) ≤ s)
    (hm : |m| ≤ C/(t*F)) (hc : C^2 < κ/16)
    (hn : a^2+b^2 = 1) : 0 < a^2*r + 2*a*b*m + b^2*s := by
  have hpos := lt_of_lt_of_le (by positivity) hr
  apply determinant hpos _ hn
  calc
    m^2 = |m|^2 := (sq_abs _).symm
    _ ≤ (C/(t*F))^2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
    _ = C^2/(t*F)^2 := div_pow _ _ _
    _ < (κ/16)/(t*F)^2 := div_lt_div_of_pos_right hc (by positivity)
    _ = 1/(8*t^2) * (κ/(2*F^2)) := by field_simp; norm_num
    _ ≤ r*s := mul_le_mul hr hs (by positivity) hpos.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gauss expression for two orthonormal directions, with shape S.
The estimate holds on all unit pairs irrespective of orthogonality. -/
def tang (Q F : ℝ) (S : E →L[ℝ] E) (X Y : E) :=
  Q/F^2 - ⟪S X,X⟫ * ⟪S Y,Y⟫ + ⟪S X,Y⟫^2

theorem gauss {t κ Q : ℝ} (ht : 0 < t) (hk : 0 < κ) (hk' : 8/κ ≤ t)
    (hQ : κ ≤ Q) {S : E →L[ℝ] E} (hs : ‖S‖ ≤ 2/t) {X Y : E}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) :
    κ/(2*f t^2) ≤ tang Q (f t) S X Y := by
  have hf := f_pos ht
  have h1 (Z : E) (hz : ‖Z‖ = 1) : |⟪S Z,Z⟫| ≤ 2/t := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hz, mul_one]
    exact (S.le_opNorm Z).trans (by rw [hz, mul_one]; exact hs)
  have h2 : ⟪S X,X⟫ * ⟪S Y,Y⟫ ≤ (2/t)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sq]
    exact mul_le_mul (h1 X hx) (h1 Y hy) (abs_nonneg _) (by positivity)
  have h3 : (2/t)^2 ≤ κ/(2*f t^2) := by
    have ha := (div_le_iff₀ hk).mp hk'
    have hb : 1/t ≤ κ/8 := by
      rw [div_le_div_iff₀ ht (by norm_num)]
      linarith only [ha]
    have hc := (f_sq_div_sq_bound ht).trans hb
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hc
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hc]
  have h4 := div_le_div_of_nonneg_right hQ (sq_nonneg (f t))
  have h5 : κ/f t^2 = 2*(κ/(2*f t^2)) := by ring
  unfold tang
  linarith only [h2,h3,h4,h5,sq_nonneg ⟪S X,Y⟫]

/-- All-plane estimate, with B = h⁻¹ ḣ/2 in a product identification.
Q is the intrinsic sectional curvature of h. D is the parameter derivative
of B and L its spatial covariant derivative. The proof accepts any bounded
operator data satisfying these analytic hypotheses. -/
theorem all_planes [Nontrivial E] {K κ t₀ α t a b Q : ℝ}
    (hk : 0 < κ) (ht₁ : 1 ≤ t₀) (ht₂ : 8/κ ≤ t₀) (ht : t₀ ≤ t)
    (ha : 0 < α) (hs : small α K) (hc : (2*K*α)^2 < κ/16)
    (hQ : κ ≤ Q) {B : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
    (hd : HasDerivAt B D (clock α t₀ t)) (hB : ‖B (clock α t₀ t)‖ ≤ K)
    (hD : ‖D‖ ≤ K) (hL : ‖L‖ ≤ K) {X Y : E}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hn : a^2+b^2 = 1) :
    0 < a^2*⟪riccati α t₀ B t X,X⟫ + 2*a*b*codazzi α t L X Y +
      b^2*tang Q (f t) (shape α t₀ B t) X Y := by
  have ht₀ : 0 < t₀ := by linarith
  have htp := ht₀.trans_le ht
  apply oblique htp (f_pos htp) hk _ _ _ hc hn
  · exact riccati_lower ha.le ht₀ (ht₁.trans ht) hd hB hD hs hx
  · exact gauss htp hk (ht₂.trans ht) hQ (shape_bound ha.le htp hB hs) hx hy
  · exact codazzi_bound ha.le htp hL hx hy

#print axioms choices
#print axioms all_planes
end Diameter.Cap
