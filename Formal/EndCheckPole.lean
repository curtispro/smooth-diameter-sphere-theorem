import Formal.EndCheckRadial
/-!
# Smooth pole metric for all the return profiles

The scalar hypotheses are exactly those given by Return.Pole. Use
the divided differences from EndCheckRadial to pass to actual
Cartesian forms, including the polar isometry and second derivatives.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck
open Return
variable {f g : ℝ → ℝ}

private theorem smoothD (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem hd (hf : ContDiff ℝ ∞ f) (s : ℝ) : HasDerivAt f (deriv f s) s :=
  (hf.differentiable (by simp) s).hasDerivAt

private theorem first_times (hf : ContDiff ℝ ∞ f) :
    deriv f = fun x => quotient f x + x * deriv (quotient f) x := by
  have h : f = (fun x => x * quotient f x + f 0) := by
    funext x
    rw [cancel,sub_add_cancel]
  conv => lhs; arg 1; rw [h]
  funext x
  have ht := ((hasDerivAt_id' x).fun_mul (hd (quotient_smooth hf) x)).add_const (f 0)
  simpa only [one_mul] using ht.deriv

private theorem second_times (hf : ContDiff ℝ ∞ f) :
    deriv (deriv f) = fun x =>
      deriv (quotient f) x +
        (deriv (quotient f) x + x * deriv (deriv (quotient f)) x) := by
  rw [first_times hf]
  funext x
  have hq := quotient_smooth hf
  have ht := (hd hq x).fun_add
    ((hasDerivAt_id' x).fun_mul (hd (smoothD hq) x))
  simpa only [one_mul] using ht.deriv

theorem third_at_zero (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (deriv f)) 0 = 6 * quotient (quotient (quotient f)) 0 := by
  rw [second_times hf]
  have hq := smoothD (quotient_smooth hf)
  have ht := (hd hq 0).fun_add ((hd hq 0).fun_add
    ((hasDerivAt_id' 0).fun_mul (hd (smoothD hq) 0)))
  rw [ht.deriv]
  simp only [zero_mul, one_mul, add_zero]
  rw [second_times (quotient_smooth hf), quotient_zero]
  ring

/-- The smooth extension of (1 − (f(s)/s)²)/s² for unit-slope odd f. -/
def correction (f : ℝ → ℝ) (s : ℝ) :=
  -(1 + quotient f s) * quotient (quotient (quotient f)) s

theorem correction_identity (hf : ContDiff ℝ ∞ f) (hp : Pole f) (s : ℝ) :
    1 - correction f s * s^2 = (quotient f s)^2 := by
  have ha := (OddGerm.quot hp.1).at_zero (quotient_smooth hf)
  have h : s^2 * quotient (quotient (quotient f)) s = quotient f s - 1 := by
    rw [sq, mul_assoc, cancel, quotient_zero, ha, sub_zero, cancel, quotient_zero, hp.2.2.1]
  unfold correction
  rw [show -(1 + quotient f s) * quotient (quotient (quotient f)) s * s ^ 2 =
    -(1 + quotient f s) * (s ^ 2 * quotient (quotient (quotient f)) s) by ring,h]
  ring

theorem correction_zero (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    3 * correction f 0 = -deriv (deriv (deriv f)) 0 := by
  rw [third_at_zero hf,correction,quotient_zero,hp.2.2.1]
  ring

theorem correction_regular (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    ContDiff ℝ ∞ (correction f) ∧ EvenGerm (correction f) := by
  have h := OddGerm.quot hp.1
  have hs := quotient_smooth hf
  refine ⟨(contDiff_const.add hs).neg.mul (quotient_smooth (quotient_smooth hs)), ?_⟩
  have h' := (h.quot hs).quot
  unfold EvenGerm at h h' ⊢
  filter_upwards [h,h'] with x hx hx'
  simp only [correction,hx,hx']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def make (z : E) (η : ℝ) : Form E :=
  let I : Form E := innerSL ℝ
  I + η • ((innerSL ℝ z).smulRight (innerSL ℝ z)) - (η * ⟪z,z⟫) • I

def cart (f : ℝ → ℝ) (z : E) := make z (correction f ‖z‖)

theorem cart_apply (f : ℝ → ℝ) (z X Y : E) :
    cart f z X Y = ⟪X,Y⟫ + correction f ‖z‖ * (⟪z,X⟫ * ⟪z,Y⟫) -
      correction f ‖z‖ * (⟪z,z⟫ * ⟪X,Y⟫) := by
  simp only [cart, make, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_eq_mul]
  ring

theorem cart_origin (f : ℝ → ℝ) : cart f (0:E) = innerSL ℝ := by
  ext X Y
  change cart f (0:E) X Y = ⟪X,Y⟫
  simp [cart_apply]

theorem cart_symm (f : ℝ → ℝ) (z X Y : E) :
    cart f z X Y = cart f z Y X := by
  rw [cart_apply, cart_apply, real_inner_comm X Y]
  ring

theorem cart_polar (hf : ContDiff ℝ ∞ f) (hp : Pole f) {s : ℝ} (hs : 0 ≤ s)
    {y X Y : E} (hy : ‖y‖ = 1) (hx : ⟪y,X⟫ = 0) (hz : ⟪y,Y⟫ = 0) (a b : ℝ) :
    cart f (s • y) (a • y + s • X) (b • y + s • Y) =
      a*b + (f s)^2 * ⟪X,Y⟫ := by
  have hn : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hx' : ⟪X,y⟫ = 0 := (real_inner_comm _ _).trans hx
  have he : ‖s • y‖ = s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,hy,mul_one]
  have hw : s * quotient f s = f s := by rw [cancel, hp.2.1, sub_zero]
  rw [cart_apply,he,← hw,mul_pow,← correction_identity hf hp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hn, hx, hz, hx', mul_one, mul_zero, zero_add, add_zero]
  ring

theorem smooth_make : ContDiff ℝ ∞ (fun z : E × ℝ => make z.1 z.2) := by
  have hi : ContDiff ℝ ∞ (fun z : E × ℝ => innerSL ℝ z.1) :=
    (innerSL ℝ).contDiff.comp contDiff_fst
  have hh : ContDiff ℝ ∞ (fun _ : E × ℝ => (innerSL ℝ : Form E)) := contDiff_const
  have hn : ContDiff ℝ ∞ (fun z : E × ℝ => ⟪z.1,z.1⟫) := contDiff_fst.inner ℝ contDiff_fst
  exact (hh.add (contDiff_snd.smul (hi.smulRight hi))).sub ((contDiff_snd.mul hn).smul hh)

set_option maxHeartbeats 700000 in
theorem cart_smooth (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    ContDiff ℝ ∞ (cart f : E → Form E) := by
  have h := correction_regular hf hp
  have hh : ContDiff ℝ ∞ (fun z : E => correction f ‖z‖) := h.2.radial h.1
  have hi : ContDiff ℝ ∞ (fun z : E => innerSL ℝ z) := (innerSL ℝ).contDiff
  have h0 : ContDiff ℝ ∞ (fun _ : E => (innerSL ℝ : Form E)) := contDiff_const
  have hn : ContDiff ℝ ∞ (fun z : E => ⟪z,z⟫) := contDiff_id.inner ℝ contDiff_id
  unfold cart make
  exact (h0.add (hh.smul (hi.smulRight hi))).sub ((hh.mul hn).smul h0)

theorem cart_pos_near (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    ∀ᶠ z : E in 𝓝 0, ∀ X : E, X ≠ 0 → 0 < cart f z X X := by
  have h := correction_regular hf hp
  have hh : Continuous (fun z : E => correction f ‖z‖) := (h.2.radial h.1).continuous
  have h0 : 0 < correction f 0 := by linarith [correction_zero hf hp,hp.2.2.2]
  have hc : Continuous (fun z : E => quotient f ‖z‖) :=
    (quotient_smooth hf).continuous.comp continuous_norm
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds
    (show 0 < correction f ‖(0:E)‖ by simpa using h0)),
    hc.continuousAt.eventually (lt_mem_nhds
    (show 0 < quotient f ‖(0:E)‖ by simp [hp.2.2.1]))] with z hz hz' X hX
  have hx : 0 < ⟪X,X⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have ht := mul_pos (sq_pos_of_pos hz') hx
  rw [← correction_identity hf hp] at ht
  rw [cart_apply,real_inner_self_eq_norm_sq (x := z)]
  linarith only [ht,mul_nonneg hz.le (sq_nonneg ⟪z,X⟫)]

#print axioms cart_polar
#print axioms cart_smooth
#print axioms correction_zero
end Diameter.EndCheck
