import Formal.EndCheckRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-!
# Meridian scales in northern stereographic coordinates
The omitted point is the south pole. The scalar t is the stereographic
distance to the north pole. No polar chart on the angular S⁵ is used.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo
open Marking EndCheck
variable {L ε A t : ℝ} {f w : ℝ → ℝ}

def theta (t : ℝ) := π - 2 * arctan t

lemma theta_smooth : ContDiff ℝ ∞ theta :=
  contDiff_const.sub (contDiff_const.mul contDiff_arctan)

lemma sin_theta (t : ℝ) : sin (theta t) = 2*t/(1+t^2) := by
  rw [theta, sin_pi_sub, sin_two_mul, sin_arctan, cos_arctan]
  have he : 0 < 1+t^2 := by positivity
  have hr := Real.sq_sqrt he.le
  have hh := Real.sqrt_pos.mpr he
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*t) hr]

lemma height_theta (t : ℝ) : 1 - cos (theta t) = 2/(1+t^2) := by
  rw [theta,cos_pi_sub,cos_two_mul,cos_arctan,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  field_simp
  ring

lemma theta_pos (t : ℝ) : 0 < theta t := by unfold theta; linarith [arctan_lt_pi_div_two t]
lemma theta_le (ht : 0 ≤ t) : theta t ≤ π := by unfold theta; linarith [arctan_nonneg.mpr ht]
lemma theta_lt (ht : 0 < t) : theta t < π := by unfold theta; linarith [arctan_pos.mpr ht]
lemma one_mem : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp

variable (hL : π/2 < L)
def rho (hL : π/2 < L) (t : ℝ) := backward hL one_mem (theta t)
def s (hL : π/2 < L) (t : ℝ) := L - rho hL t
def slope (hL : π/2 < L) (t : ℝ) := (deriv (marking L) (rho hL t))⁻¹
def num (hL : π/2 < L) (f : ℝ → ℝ) (t : ℝ) := f (s hL t)
def breadth (hL : π/2 < L) (f : ℝ → ℝ) (t : ℝ) :=
  quotient (num hL f) t * ((1+t^2)/2)
def dif (hL : π/2 < L) (f : ℝ → ℝ) (t : ℝ) := slope hL t - breadth hL f t
def adjust (hL : π/2 < L) (f : ℝ → ℝ) (t : ℝ) :=
  quotient (quotient (dif hL f)) t * ((1+t^2)/2)^2

lemma rho_smooth : ContDiff ℝ ∞ (rho hL) := (backward_smooth hL one_mem).comp theta_smooth

lemma s_smooth : ContDiff ℝ ∞ (s hL) := contDiff_const.sub (rho_smooth hL)

lemma rho_spec (t : ℝ) : marking L (rho hL t) = theta t := by
  simpa [angle,rho] using angle_backward hL one_mem (theta t)

include hL in
lemma strict : StrictMono (marking L) := by
  have ha : angle L 1 = marking L := by ext; simp [angle]
  rw [← ha]; exact angle_mono hL one_mem

lemma rho_of_small (ht : theta t ≤ 5*π/12) : rho hL t = theta t :=
  (strict hL).injective ((rho_spec hL t).trans (marking_identity L ht).symm)

lemma rho_pos (t : ℝ) : 0 < rho hL t := by
  apply (strict hL).lt_iff_lt.mp
  rw [rho_spec,marking_identity _ (by linarith [pi_pos])]
  exact theta_pos t

lemma s_zero : s hL 0 = 0 := by
  have hh : rho hL 0 = L := (strict hL).injective (by rw [rho_spec,marking_end hL]; simp [theta])
  rw [s,hh,sub_self]

lemma s_interior (ht : 0 < t) : s hL t ∈ Ioo 0 L := by
  have ha : rho hL t < L := (strict hL).lt_iff_lt.mp (by
    rw [rho_spec,marking_end hL]; exact theta_lt ht)
  exact ⟨sub_pos.mpr ha,sub_lt_self _ (rho_pos hL t)⟩

lemma s_bounds (ht : 0 ≤ t) : s hL t ∈ Icc 0 L := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,s_zero]; exact ⟨le_rfl,by linarith [pi_pos]⟩
  · exact Ioo_subset_Icc_self (s_interior hL he)

lemma north : ∀ᶠ t in 𝓝 (0:ℝ), s hL t = 2*arctan t / northSpeed L ∧
    slope hL t = (northSpeed L)⁻¹ := by
  have he : rho hL 0 = L := sub_eq_zero.mp (s_zero hL) |>.symm
  have hn : π/2 < rho hL 0 := he.symm ▸ hL
  filter_upwards [(rho_smooth hL).continuous.continuousAt.eventually (lt_mem_nhds hn)] with t ht
  have ht' : π/2 < rho hL t := ht
  have hf := marking_affine hL ht'.le
  rw [rho_spec,theta] at hf
  refine ⟨(eq_div_iff (northSpeed_pos hL).ne').mpr ?_,?_⟩
  · unfold s; linarith
  · rw [slope,(marking_derivative _ _).deriv,ψ_zero ht'.le]; simp

lemma s_odd : OddGerm (s hL) := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using continuous_neg.continuousAt (x := (0:ℝ))
  filter_upwards [north hL,hn.eventually (north hL)] with t ht ht'
  rw [ht'.1,ht.1,arctan_neg]; ring

lemma slope_smooth : ContDiff ℝ ∞ (slope hL) := by
  exact ((contDiff_infty_iff_deriv.mp (marking_smooth L)).2.comp (rho_smooth hL)).inv
    (fun _ => (marking_deriv_pos hL _).ne')

lemma slope_pos (t : ℝ) : 0 < slope hL t := inv_pos.mpr (marking_deriv_pos hL _)

lemma slope_even : EvenGerm (slope hL) := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using continuous_neg.continuousAt (x := (0:ℝ))
  filter_upwards [north hL,hn.eventually (north hL)] with t ht ht'
  exact ht'.2.trans ht.2.symm

lemma num_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (num hL f) := hf.comp (s_smooth hL)

lemma num_even (hw : EvenGerm w) : EvenGerm (num hL w) := by
  have hs : Tendsto (s hL) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt,s_zero] using (s_smooth hL).continuous.continuousAt (x := (0:ℝ))
  filter_upwards [hs.eventually hw,s_odd hL] with t ht he
  unfold num
  rw [he,ht]

lemma num_odd (hf : OddGerm f) : OddGerm (num hL f) := by
  have hs : Tendsto (s hL) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt,s_zero] using (s_smooth hL).continuous.continuousAt (x := (0:ℝ))
  filter_upwards [hs.eventually hf,s_odd hL] with t ht he
  unfold num
  rw [he,ht]

lemma breadth_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (breadth hL f) :=
  (quotient_smooth (num_smooth hL hf)).mul (by fun_prop)

lemma breadth_even (hf : OddGerm f) : EvenGerm (breadth hL f) := by
  filter_upwards [(num_odd hL hf).quot] with t ht
  rw [breadth,breadth,ht,neg_sq]

lemma adjust_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (adjust hL f) :=
  (quotient_smooth (quotient_smooth ((slope_smooth hL).sub (breadth_smooth hL hf)))).mul
    (by fun_prop)

lemma dif_even (hf : OddGerm f) : EvenGerm (dif hL f) := by
  filter_upwards [slope_even hL,breadth_even hL hf] with t ht he
  rw [dif,dif,ht,he]

lemma adjust_even (hf : OddGerm f) (hd : ContDiff ℝ ∞ f) : EvenGerm (adjust hL f) := by
  have h : ContDiff ℝ ∞ (dif hL f) := (slope_smooth hL).sub (breadth_smooth hL hd)
  filter_upwards [((dif_even hL hf).quot h).quot] with t ht
  rw [adjust,adjust,ht,neg_sq]

variable (G : Splice.Good L ε A f w)
include G

lemma zero_num : num G.room f 0 = 0 := by rw [num,s_zero,G.northPole.2.1]

lemma breadth_origin : breadth G.room f 0 = slope G.room 0 := by
  have hn : HasDerivAt (s G.room) (2/northSpeed L) 0 := by
    have h := ((hasDerivAt_arctan 0).const_mul (2:ℝ)).div_const (northSpeed L)
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,div_one,mul_one] at h
    exact h.congr_of_eventuallyEq ((north G.room).mono fun _ ht => ht.1)
  have hd := (G.smoothF.differentiable (by simp) (s G.room 0)).hasDerivAt.comp 0 hn
  have h' : deriv (num G.room f) 0 = deriv f (s G.room 0) * (2/northSpeed L) := hd.deriv
  rw [breadth, quotient_zero,h',s_zero,G.northPole.2.2.1,(north G.room).self_of_nhds.2]
  ring

lemma breadth_spec (t : ℝ) : breadth G.room f t * sin (theta t) = f (s G.room t) := by
  have hc := cancel (num G.room f) t
  rw [zero_num G,sub_zero] at hc
  rw [breadth,sin_theta]
  change _ = num G.room f t
  rw [← hc]
  field_simp

lemma breadth_pos {t : ℝ} (ht : 0 ≤ t) : 0 < breadth G.room f t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, breadth_origin G]; exact slope_pos _ _
  have hm := (G.interior _ (s_interior G.room h)).1
  rw [← breadth_spec G] at hm
  exact pos_of_mul_pos_left hm (sin_pos_of_pos_of_lt_pi (theta_pos t) (theta_lt h)).le

lemma adjust_spec (t : ℝ) :
    breadth G.room f t + adjust G.room f t * sin (theta t)^2 = slope G.room t := by
  have hd : ContDiff ℝ ∞ (dif G.room f) :=
    (slope_smooth G.room).sub (breadth_smooth G.room G.smoothF)
  have hz : dif G.room f 0 = 0 := sub_eq_zero.mpr (breadth_origin G).symm
  have hq : quotient (dif G.room f) 0 = 0 := by
    rw [quotient_zero]
    exact (dif_even G.room G.northPole.1).at_zero hd
  have h₁ := cancel (quotient (dif G.room f)) t
  have h₂ := cancel (dif G.room f) t
  rw [hq,sub_zero] at h₁
  rw [hz,sub_zero,← h₁] at h₂
  rw [adjust, sin_theta]
  have he : ((1+t^2)/2)^2 * (2*t/(1+t^2))^2 = t^2 := by
    rw [← mul_pow]; field_simp
  rw [mul_assoc,he]
  unfold dif at *
  linarith

lemma cap (hc : theta t ≤ π/6) :
    breadth G.room f t = 1 ∧ adjust G.room f t = 0 ∧
    num G.room w t = √ε * exp (ε * A * cos (theta t) / 2) := by
  obtain ⟨h,_,hh,H⟩ := G.south
  have hx := rho_of_small G.room (show theta t ≤ 5*π/12 by linarith [pi_pos])
  have hr : L - s G.room t = theta t := by rw [s,hx]; ring
  have hd : s G.room t ∈ Icc (L-SouthProfile.R+h) L := by
    unfold SouthProfile.R at *
    constructor <;> linarith [theta_pos t]
  have hs : 0 < sin (theta t) := sin_pos_of_pos_of_lt_pi (theta_pos _) (by linarith [pi_pos])
  have hb := breadth_spec G t
  rw [(H _ hd).1,SouthProfile.F,hr] at hb
  have hb' := mul_right_cancel₀ hs.ne' (hb.trans (one_mul _).symm)
  have ha := adjust_spec G t
  rw [hb', slope,hx,(marking_derivative _ _).deriv,ψ_one (by linarith [pi_pos])] at ha
  simp only [sub_self,mul_zero,add_zero,inv_one,add_eq_left] at ha
  refine ⟨hb',(mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hs.ne'),?_⟩
  rw [num,(H _ hd).2,SouthProfile.r,SouthProfile.radius,SouthProfile.height,hr]

end Diameter.Stereo
