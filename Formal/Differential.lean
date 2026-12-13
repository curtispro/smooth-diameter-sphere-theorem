import Formal.Midpoint
import Formal.Cometric
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Differential of the compressed gauge, twist and marked projection

The cap parameter a is arbitrary and positive. We keep the full compression
parameter t in [0,1]. To differentiate on the sphere we extend the gauge by
deleting the real component of the first quaternion before compression.
Radial normalization in the compression formula then lands on the sphere
throughout a neighborhood, even when the second quaternion vanishes.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression

noncomputable section
namespace Diameter.Differential

variable {a t : ℝ} {z : Ambient}

def imaginary : ℍ →L[ℝ] ℍ where
  toFun x := x.im
  map_add' := Quaternion.im_add
  map_smul' r x := Quaternion.im_smul x r
  cont := Quaternion.continuous_im

def prep (t : ℝ) (z : Ambient) : Parameter := (t, imaginary z.1, z.2)

theorem prep_eq (t : ℝ) (hz : z ∈ sphere) : prep t z = (t, z) := by
  have hi : imaginary z.1 = z.1 := Quaternion.ext _ _ hz.1.symm rfl rfl rfl
  simp [prep, hi]

theorem smooth_prep (t : ℝ) : ContDiff ℝ ∞ (prep t) :=
  contDiff_const.prodMk ((imaginary.contDiff.comp contDiff_fst).prodMk contDiff_snd)

def gauge (a t : ℝ) (z : Ambient) : ℍ := beta a (prep t z)

theorem gauge_eq (a t : ℝ) (hz : z ∈ sphere) : gauge a t z = beta a (t, z) := by
  rw [gauge, prep_eq t hz]

theorem prep_re (a t : ℝ) (z : Ambient) : (compress a (prep t z)).1.re = 0 := by
  simp [compress, raw, chord, prep, imaginary, Quaternion.re_smul]

theorem gauge_unit (a t : ℝ) (z : Ambient) : ‖gauge a t z‖ = 1 :=
  norm_blakers (prep_re a t z)

theorem smooth_gauge (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    ContDiffAt ℝ ∞ (gauge a t) z := by
  have hx : prep t z ∈ cylinder := by rw [prep_eq t hz]; exact ⟨ht, hz⟩
  have hc := (smooth_compress_at ha hx).comp z (smooth_prep t).contDiffAt
  obtain ⟨U, hU, hu, F, hF, he⟩ := blakers_chart (compress_maps ha hx)
  refine ((hF.contDiffAt (hU.mem_nhds hu)).comp z hc).congr_of_eventuallyEq ?_
  have hr : prep t z ∈ region a := raw_energy_pos ha hx
  filter_upwards [hc.continuousAt.eventually (hU.eventually_mem hu),
    (smooth_prep t).continuous.continuousAt.eventually ((region_open a).eventually_mem hr)]
    with y hy hyr
  refine he ⟨hy, prep_re a t y, ?_⟩
  change energy (compress a (prep t y)) = 1
  have hp : 0 < energy (raw a (prep t y)) := hyr
  rw [compress, energy_scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem gauge_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    HasFDerivAt (gauge a t) (fderiv ℝ (gauge a t) z) z :=
  ((smooth_gauge ha ht hz).differentiableAt (by simp)).hasFDerivAt

theorem beta_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    HasFDerivWithinAt (fun y => beta a (t, y)) (fderiv ℝ (gauge a t) z) sphere z :=
  (gauge_deriv ha ht hz).hasFDerivWithinAt.congr
    (fun _ hy => (gauge_eq a t hy).symm) (gauge_eq a t hz).symm

/-- The endpoint connection potential of the chosen gauge. -/
def A (a t : ℝ) (z : Ambient) : Ambient →L[ℝ] ℍ :=
  ((ContinuousLinearMap.mul ℝ ℍ) (star (gauge a t z))).comp (fderiv ℝ (gauge a t) z)

theorem A_apply (a t : ℝ) (z X : Ambient) :
    A a t z X = star (gauge a t z) * fderiv ℝ (gauge a t) z X := rfl

theorem smooth_A (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    ContDiffAt ℝ ∞ (A a t) z := by
  have hg := smooth_gauge ha ht hz
  exact ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contDiffAt.comp z
    (smooth_star.contDiffAt.comp z hg)).clm_comp (hg.fderiv_right (by simp))

def conjStar : ℍ →L[ℝ] ℍ where
  toFun x := star x
  map_add' := star_add
  map_smul' r x := Quaternion.star_smul r x
  cont := continuous_star

theorem gauge_star_mul (a t : ℝ) (z : Ambient) : star (gauge a t z) * gauge a t z = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, gauge_unit, one_mul,
    Quaternion.coe_one]

theorem gauge_mul_star (a t : ℝ) (z : Ambient) : gauge a t z * star (gauge a t z) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, gauge_unit, one_mul,
    Quaternion.coe_one]

theorem A_imaginary (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (X : Ambient) : (A a t z X).re = 0 := by
  have hd := gauge_deriv ha ht hz
  have hs := (conjStar.hasFDerivAt.comp z hd).fun_mul' hd
  have he : (fun y => conjStar (gauge a t y) * gauge a t y) = fun _ => (1 : ℍ) :=
    funext (gauge_star_mul a t)
  simp only [Function.comp_apply, he] at hs
  have hv := DFunLike.congr_fun (hs.unique (hasFDerivAt_const _ _)) X
  change star (gauge a t z) * fderiv ℝ (gauge a t) z X +
    star (fderiv ℝ (gauge a t) z X) * gauge a t z = 0 at hv
  apply Quaternion.star_eq_neg.mp
  rw [A_apply, star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hv)

/-! ## The principal splitting and the marked quotient -/

def commutator (w : ℍ) : ℍ →L[ℝ] ℍ :=
  (ContinuousLinearMap.mul ℝ ℍ).flip w - ContinuousLinearMap.mul ℝ ℍ w

/-- Infinitesimal simultaneous conjugation, restricted below to imaginary generators. -/
def K (z : Ambient) : ℍ →L[ℝ] Ambient := (commutator z.1).prod (commutator z.2)

theorem K_apply (z : Ambient) (u : ℍ) :
    K z u = (u * z.1 - z.1 * u, u * z.2 - z.2 * u) := rfl

/-- The action by the inverse of a fixed unit quaternion on both coordinates. -/
def H (v : ℍ) : Ambient →L[ℝ] Ambient where
  toFun := act (star v)
  map_add' x y := by simp [act, mul_add, add_mul]
  map_smul' r x := act_scale (star v) r x
  cont := by unfold act; fun_prop

theorem H_apply (v : ℍ) (X : Ambient) :
    H v X = (star v * X.1 * v, star v * X.2 * v) := by
  change act (star v) X = _
  simp [act]

theorem H_energy {v : ℍ} (hv : ‖v‖ = 1) (X : Ambient) : energy (H v X) = energy X :=
  energy_act ((Quaternion.norm_star _).trans hv) X

theorem H_inverse {v : ℍ} (hv : ‖v‖ = 1) (X : Ambient) : H (star v) (H v X) = X :=
  act_cancel ((Quaternion.norm_star _).trans hv) X

/-- The projection agrees with v⁻¹ acting on z for unit v. -/
def P (x : Ambient × ℍ) : Ambient := H x.2 x.1

theorem P_eq (x : Ambient × ℍ) :
    P x = (star x.2 * x.1.1 * x.2, star x.2 * x.1.2 * x.2) := H_apply _ _

theorem smooth_P : ContDiff ℝ ∞ P := by
  rw [show P = _ from funext P_eq]
  have hs : ContDiff ℝ ∞ (fun x : Ambient × ℍ => star x.2) := smooth_star.comp contDiff_snd
  exact ((hs.mul contDiff_fst.fst).mul contDiff_snd).prodMk
    ((hs.mul contDiff_fst.snd).mul contDiff_snd)

theorem dP_raw (z X : Ambient) (v U : ℍ) :
    fderiv ℝ P (z,v) (X,U) =
      (star v * z.1 * U + (star v * X.1 + star U * z.1) * v,
       star v * z.2 * U + (star v * X.2 + star U * z.2) * v) := by
  have hd := hasFDerivAt_id (𝕜 := ℝ) (z,v)
  have hs := conjStar.hasFDerivAt.comp (z,v) hd.snd
  have he := (((hs.fun_mul' hd.fst.fst).fun_mul' hd.snd).prodMk
    ((hs.fun_mul' hd.fst.snd).fun_mul' hd.snd)).fderiv
  rw [show P = _ from funext P_eq]
  exact DFunLike.congr_fun he (X,U)

private theorem dP_factor (w Y : ℍ) {v U : ℍ} (hv : ‖v‖ = 1) (hu : (star v * U).re = 0) :
    star v * w * U + (star v * Y + star U * w) * v =
    star v * Y * v - (star v * U * (star v * w * v) - star v * w * v * (star v * U)) := by
  have h1 : v * star v = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv, one_mul,
      Quaternion.coe_one]
  have hU : star U = -(star v * U) * star v := by
    rw [← Quaternion.star_eq_neg.mpr hu, star_mul, star_star, mul_assoc, h1, mul_one]
  have hW : star v * w * v * (star v * U) = star v * w * U := by
    rw [mul_assoc (star v * w), ← mul_assoc v, h1, one_mul]
  rw [hW, hU, add_mul, neg_mul, neg_mul, neg_mul, mul_assoc (star v * U),
    mul_assoc (star v * U)]
  abel

/-- Differential at any principal coordinate v, for velocity U tangent to S³. -/
theorem dP (z X : Ambient) {v U : ℍ} (hv : ‖v‖ = 1) (hu : (star v * U).re = 0) :
    fderiv ℝ P (z,v) (X,U) = H v X - K (P (z,v)) (star v * U) := by
  rw [dP_raw, H_apply, K_apply, P_eq, dP_factor _ _ hv hu, dP_factor _ _ hv hu]
  rfl

theorem dP_one (z X : Ambient) {U : ℍ} (hu : U.re = 0) :
    fderiv ℝ P (z,1) (X,U) = X - K z U := by
  rw [dP z X norm_one (by simpa using hu)]
  simp [P, H_apply]

/-- The differential in principal splitting coordinates (X, ζ) at v = 1. -/
theorem dP_split (z X : Ambient) (u : ℝ) {U : ℍ} (hu : U.re = 0) (a t : ℝ) :
    let ζ := U + u • A a t z X
    fderiv ℝ P (z,1) (X,U) = X + K z (u • A a t z X) - K z ζ := by
  dsimp only
  rw [dP_one z X hu, map_add]
  abel

/-! ## Differential of the twist on the entire sphere -/

def sigma (a t : ℝ) (z : Ambient) : Ambient := P (z, gauge a t z)

theorem sigma_eq (a t : ℝ) (hz : z ∈ sphere) : sigma a t z = forward a (t, z) := by
  rw [sigma, gauge_eq a t hz]
  rfl

theorem sigma_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    HasFDerivAt (sigma a t)
      (H (gauge a t z) - (K (sigma a t z)).comp (A a t z)) z := by
  have hg := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (gauge_deriv ha ht hz)
  apply (((smooth_P.differentiable (by simp)) _).hasFDerivAt.comp z hg).congr_fderiv
  exact ContinuousLinearMap.ext fun X => dP z X (gauge_unit a t z) (A_imaginary ha ht hz X)

theorem forward_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    HasFDerivWithinAt (fun y => forward a (t, y))
      (H (beta a (t,z)) - (K (forward a (t,z))).comp (A a t z)) sphere z := by
  rw [← gauge_eq a t hz, ← sigma_eq a t hz]
  exact (sigma_deriv ha ht hz).hasFDerivWithinAt.congr
    (fun _ hy => (sigma_eq a t hy).symm) (sigma_eq a t hz).symm

/-! ## Differentiating equivariance -/

private theorem imaginary_conj (q p : ℍ) :
    imaginary (q * p * star q) = q * imaginary p * star q := by
  have hs (b : ℍ) : imaginary b = (1 / 2 : ℝ) • (b - star b) := by
    apply Quaternion.ext <;> simp [imaginary] <;> ring
  rw [hs, hs, star_mul, star_mul, star_star, ← mul_assoc q (star p),
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul]

theorem gauge_act {q : ℍ} (hq : ‖q‖ = 1) (a t : ℝ) (z : Ambient) :
    gauge a t (act q z) = q * gauge a t z * star q := by
  have he : prep t (act q z) = (t, act q (imaginary z.1, z.2)) := by
    simp only [prep, act, imaginary_conj]
  rw [gauge, he, beta_act hq, gauge, prep]

theorem dGauge_act (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {q : ℍ} (hq : ‖q‖ = 1) (X : Ambient) :
    fderiv ℝ (gauge a t) (act q z) (act q X) =
      q * fderiv ℝ (gauge a t) z X * star q := by
  have hl : HasFDerivAt (act q) (H (star q)) z := by
    have he : act q = H (star q) := by
      change act q = act (star (star q))
      rw [star_star]
    rw [he]
    exact (H (star q)).hasFDerivAt
  have hd := (gauge_deriv ha ht (act_preserves hq hz)).comp z hl
  have hb := ((gauge_deriv ha ht hz).const_mul q).mul_const' (star q)
  rw [show gauge a t ∘ act q = _ from funext (gauge_act hq a t)] at hd
  have he := DFunLike.congr_fun (hd.unique hb) X
  change fderiv ℝ (gauge a t) (act q z) (act (star (star q)) X) = _ at he
  rw [star_star] at he
  exact he

theorem A_act (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {q : ℍ} (hq : ‖q‖ = 1) (X : Ambient) :
    A a t (act q z) (act q X) = q * A a t z X * star q := by
  have h1 : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
      Quaternion.coe_one]
  rw [A_apply, gauge_act hq, dGauge_act ha ht hz hq, A_apply, star_mul, star_mul, star_star]
  simp only [mul_assoc, show ∀ w : ℍ, star q * (q * w) = w from
    fun w => by rw [← mul_assoc, h1, one_mul]]

open Midpoint in
theorem K_deriv (z : Ambient) {u : ℍ} (hu : u.re = 0) :
    HasDerivAt (orbit z u) (K z u) 0 := orbit_derivative z u hu

open Midpoint in
theorem dGauge_K (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {u : ℍ} (hu : u.re = 0) :
    fderiv ℝ (gauge a t) z (K z u) = u * gauge a t z - gauge a t z * u := by
  have h₀ : orbit z u 0 = z := by simp [orbit, act]
  have hd := (gauge_deriv ha ht (orbit_mem hz hu 0)).comp_hasDerivAt 0 (K_deriv z hu)
  rw [h₀] at hd
  simp only [Function.comp_def, orbit, gauge_act (orbit_unit hu _)] at hd
  exact hd.unique (conjugate_derivative _ u hu)

theorem A_K (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {u : ℍ} (hu : u.re = 0) :
    u + A a t z (K z u) = star (gauge a t z) * u * gauge a t z := by
  rw [A_apply, dGauge_K ha ht hz hu, mul_sub, ← mul_assoc, ← mul_assoc, gauge_star_mul, one_mul]
  abel

theorem H_K {v : ℍ} (hv : ‖v‖ = 1) (z : Ambient) (u : ℍ) :
    H v (K z u) = K (H v z) (star v * u * v) := by
  have h1 : v * star v = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv, one_mul,
      Quaternion.coe_one]
  simp only [H_apply, K_apply, sub_mul, mul_sub, mul_assoc,
    show ∀ w : ℍ, v * (star v * w) = w from fun w => by rw [← mul_assoc, h1, one_mul]]

/-- The required endpoint compatibility for every infinitesimal generator. -/
theorem HK (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {u : ℍ} (hu : u.re = 0) :
    H (gauge a t z) (K z u) = K (sigma a t z) (u + A a t z (K z u)) := by
  rw [A_K ha ht hz hu]
  exact H_K (gauge_unit a t z) z u

theorem dSigma_K (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {u : ℍ} (hu : u.re = 0) :
    fderiv ℝ (sigma a t) z (K z u) = K (sigma a t z) u := by
  rw [(sigma_deriv ha ht hz).fderiv, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, HK ha ht hz hu, map_add, add_sub_cancel_right]

/-- The differentiated marking identity in principal splitting coordinates. -/
theorem differential_covers (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (X : Ambient) {U : ℍ} (hu : U.re = 0) :
    fderiv ℝ (sigma a t) z (fderiv ℝ P (z,1) (X,U)) =
      fderiv ℝ P (sigma a t z,1) (H (gauge a t z) X, U + A a t z X) := by
  have hζ : (U + A a t z X).re = 0 := by simp [hu, A_imaginary ha ht hz X]
  rw [dP_one z X hu, dP_one _ _ hζ, map_sub, dSigma_K ha ht hz hu, (sigma_deriv ha ht hz).fderiv,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_add]
  abel

/-! ## Passing to the quotient metric in tangent frames -/

section Frames
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι ι' : E →L[ℝ] Ambient} {j : V →L[ℝ] ℍ}
  {k k' : V →L[ℝ] E} {b : E →L[ℝ] V} {h : E ≃ₗᵢ[ℝ] E}

/-- Compatibility of the frame coordinates with the three geometric inputs.
The two base frames need only be specified at z and σ(z). -/
structure Frames (a t : ℝ) (z : Ambient) (ι ι' : E →L[ℝ] Ambient) (j : V →L[ℝ] ℍ)
    (k k' : V →L[ℝ] E) (b : E →L[ℝ] V) (h : E ≃ₗᵢ[ℝ] E) : Prop where
  injective : Function.Injective ι'
  imaginary : ∀ u, (j u).re = 0
  source : ∀ u, ι (k u) = K z (j u)
  target : ∀ u, ι' (k' u) = K (sigma a t z) (j u)
  potential : ∀ X, j (b X) = A a t z (ι X)
  action : ∀ X, ι' (h X) = H (gauge a t z) (ι X)

variable (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (hs : Frames a t z ι ι' j k k' b h)

include ha ht hz hs in
theorem frames_HK (u : V) : h (k u) = k' (u + b (k u)) := by
  apply hs.injective
  rw [hs.action, hs.target, map_add, hs.potential, hs.source, HK ha ht hz (hs.imaginary u)]

include ha ht hz hs in
theorem frames_deriv (X : E) :
    ι' (Cometric.endpoint k' h b X) = fderiv ℝ (sigma a t) z (ι X) := by
  rw [Cometric.endpoint_apply, map_sub, hs.action, hs.target, hs.potential,
    (sigma_deriv ha ht hz).fderiv]
  rfl

include hs in
theorem frames_dP (X : E) (u : V) :
    fderiv ℝ P (z,1) (ι X, j u) = ι (Cometric.projection k b (X, u + b X)) := by
  rw [dP_one _ _ (hs.imaginary u), Cometric.projection_split, map_sub, hs.source]

variable [CompleteSpace E] [CompleteSpace V] [FiniteDimensional ℝ E]

include ha ht hz hs in
/-- The framed operator is simultaneously the true differential on the
sphere and an isometry from the endpoint quotient to the initial one. -/
theorem framed_pullback {r : ℝ} (hr : 0 < r) :
    let D := Cometric.endpoint k' h b
    Function.Bijective D ∧
    HasFDerivWithinAt (fun y => forward a (t,y)) (fderiv ℝ (sigma a t) z) sphere z ∧
    (∀ X, ι' (D X) = fderiv ℝ (sigma a t) z (ι X)) ∧
    (∀ X Y, ⟪Cometric.metric k b r X, Y⟫ = ⟪Cometric.metric k' 0 r (D X), D Y⟫) := by
  have he := frames_HK ha ht hz hs
  refine ⟨Cometric.endpoint_bijective k b k' h he, ?_, frames_deriv ha ht hz hs,
    Cometric.endpoint_pullback k b k' h hr he⟩
  rw [(sigma_deriv ha ht hz).fderiv, gauge_eq a t hz, sigma_eq a t hz]
  exact forward_deriv ha ht hz

end Frames

#print axioms smooth_gauge
#print axioms smooth_A
#print axioms A_imaginary
#print axioms A_act
#print axioms dP
#print axioms forward_deriv
#print axioms HK
#print axioms differential_covers
#print axioms framed_pullback

open WithLp

/-! ## Explicit round tangent spaces and quotient operators -/

abbrev Euclidean := WithLp 2 Ambient

def space : Submodule ℝ ℍ where
  carrier := {u | u.re = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.re = 0 at hx
    change y.re = 0 at hy
    change (x + y).re = 0
    simp [hx, hy]
  smul_mem' := by
    intro r x hx
    change x.re = 0 at hx
    change (r • x).re = 0
    simp [hx]

/-- The two linearized defining equations of the embedded six-sphere. -/
def tangent (z : Ambient) : Submodule ℝ Euclidean where
  carrier := {X | X.1.re = 0 ∧ ⟪toLp 2 z, X⟫ = 0}
  zero_mem' := ⟨rfl, inner_zero_right _⟩
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by simp [hx, hy], by rw [inner_add_right, hx', hy', add_zero]⟩
  smul_mem' := by
    rintro r X ⟨hx,hx'⟩
    exact ⟨by simp [hx], by rw [real_inner_smul_right, hx', mul_zero]⟩

def forget (z : Ambient) : tangent z →L[ℝ] Ambient :=
  (prodContinuousLinearEquiv 2 ℝ ℍ ℍ).toContinuousLinearMap.comp (tangent z).subtypeL

theorem forget_injective (z : Ambient) : Function.Injective (forget z) :=
  (prodContinuousLinearEquiv 2 ℝ ℍ ℍ).injective.comp Subtype.val_injective

theorem forget_length (z : Ambient) (X : tangent z) : ‖X‖ ^ 2 = energy (forget z X) :=
  prod_norm_sq_eq_of_L2 X.val

theorem K_tangent (z : Ambient) (u : ℍ) : toLp 2 (K z u) ∈ tangent z := by
  have h (x : ℍ) : ⟪x, u * x - x * u⟫ = 0 := by
    rw [Quaternion.inner_def]
    simp
    ring
  constructor
  · change (u * z.1 - z.1 * u).re = 0
    simp
    ring
  · rw [prod_inner_apply]
    change ⟪z.1, u * z.1 - z.1 * u⟫ + ⟪z.2, u * z.2 - z.2 * u⟫ = 0
    rw [h, h, add_zero]

def roundK (z : Ambient) : space →L[ℝ] tangent z :=
  ((prodContinuousLinearEquiv 2 ℝ ℍ ℍ).symm.toContinuousLinearMap.comp
    ((K z).comp space.subtypeL)).codRestrict (tangent z) (fun u => K_tangent z u)

def roundA (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    tangent z →L[ℝ] space :=
  ((A a t z).comp (forget z)).codRestrict space (fun X => A_imaginary ha ht hz (forget z X))

def rotate {v : ℍ} (hv : ‖v‖ = 1) : Euclidean →ₗᵢ[ℝ] Euclidean where
  toLinearMap := ((prodContinuousLinearEquiv 2 ℝ ℍ ℍ).symm.toContinuousLinearMap.comp
    ((H v).comp (prodContinuousLinearEquiv 2 ℝ ℍ ℍ).toContinuousLinearMap)).toLinearMap
  norm_map' X := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    exact H_energy hv X.ofLp

theorem H_tangent {v : ℍ} (hv : ‖v‖ = 1) (z : Ambient) (X : tangent z) :
    rotate hv X.val ∈ tangent (H v z) := by
  constructor
  · change (H v (forget z X)).1.re = 0
    have hx : (forget z X).1.re = 0 := X.property.1
    apply Quaternion.star_eq_neg.mp
    rw [H_apply]
    simp [star_mul, Quaternion.star_eq_neg.mpr hx, mul_assoc]
  · change ⟪rotate hv (toLp 2 z), rotate hv X.val⟫ = 0
    rw [LinearIsometry.inner_map_map]
    exact X.property.2

def roundH {v : ℍ} (hv : ‖v‖ = 1) (z : Ambient) :
    tangent z ≃ₗᵢ[ℝ] tangent (H v z) where
  toFun X := ⟨rotate hv X.val, H_tangent hv z X⟩
  invFun Y := ⟨rotate ((Quaternion.norm_star v).trans hv) Y.val, by
    have h := H_tangent ((Quaternion.norm_star v).trans hv) (H v z) Y
    rw [H_inverse hv] at h
    exact h⟩
  map_add' X Y := Subtype.ext (map_add (rotate hv) X.val Y.val)
  map_smul' r X := Subtype.ext (map_smul (rotate hv) r X.val)
  left_inv X := forget_injective z (H_inverse hv (forget z X))
  right_inv Y := by
    apply forget_injective (H v z)
    change H v (H (star v) (forget (H v z) Y)) = _
    have h := H_inverse ((Quaternion.norm_star v).trans hv) (forget (H v z) Y)
    rw [star_star] at h
    exact h
  norm_map' X := (rotate hv).norm_map X.val

/-- Initial quotient action at σ(z), expressed in the frame transported by H. -/
def transportedK (a t : ℝ) (z : Ambient) : space →L[ℝ] tangent z :=
  (roundH (gauge_unit a t z) z).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (roundK (sigma a t z))

def targetFrame (a t : ℝ) (z : Ambient) : tangent z →L[ℝ] Ambient :=
  (forget (sigma a t z)).comp
    (roundH (gauge_unit a t z) z).toContinuousLinearEquiv.toContinuousLinearMap

theorem round_frames (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere) :
    Frames a t z (forget z) (targetFrame a t z) space.subtypeL (roundK z)
      (transportedK a t z) (roundA ha ht hz) (LinearIsometryEquiv.refl ℝ (tangent z)) where
  injective := (forget_injective (sigma a t z)).comp (roundH (gauge_unit a t z) z).injective
  imaginary u := u.property
  source _ := rfl
  target u := by
    let h := roundH (gauge_unit a t z) z
    change forget (sigma a t z) (h (h.symm (roundK (sigma a t z) u))) = _
    rw [h.apply_symm_apply]
    rfl
  potential _ := rfl
  action _ := rfl

theorem round_framed_pullback (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : tangent z →L[ℝ] tangent z, Function.Bijective D ∧
      (∀ X, targetFrame a t z (D X) = fderiv ℝ (sigma a t) z (forget z X)) ∧
      (∀ X Y, ⟪Cometric.metric (roundK z) (roundA ha ht hz) r X, Y⟫ =
        ⟪Cometric.metric (transportedK a t z) 0 r (D X), D Y⟫) := by
  obtain ⟨hb, _, hd, hm⟩ := framed_pullback ha ht hz (round_frames ha ht hz) hr
  exact ⟨_, hb, hd, hm⟩
section Transport
open Cometric

variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : V →L[ℝ] E) (k' : V →L[ℝ] F) (h : E ≃ₗᵢ[ℝ] F) (hk : ∀ u, h (k u) = k' u)

include hk in
theorem transport_projection (w : E × V) :
    projection k' 0 (h w.1, w.2) = h (projection k 0 w) := by
  simp [projection_apply, block, hk]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

include hk in
theorem transport_lift {r : ℝ} (hr : 0 < r) (X : E) :
    lift k' 0 r (h X) = (h (lift k 0 r X).1, (lift k 0 r X).2) := by
  apply lift_unique k' 0 hr
  · rintro ⟨Y, ζ⟩ hu
    have hv : projection k 0 (h.symm Y, ζ) = 0 := by
      apply h.injective
      rw [← transport_projection k k' h hk, map_zero]
      simpa only [h.apply_symm_apply] using hu
    have ho := lift_horizontal k 0 hr X (h.symm Y, ζ) hv
    unfold total at ho ⊢
    dsimp only at ho ⊢
    rw [← h.inner_map_map (lift k 0 r X).1 (h.symm Y), h.apply_symm_apply] at ho
    exact ho
  · rw [transport_projection k k' h hk, projection_lift k 0 hr]

include hk in
theorem transport_metric {r : ℝ} (hr : 0 < r) (X Y : E) :
    ⟪metric k 0 r X, Y⟫ = ⟪metric k' 0 r (h X), h Y⟫ := by
  rw [← lift_isometry k 0 hr, ← lift_isometry k' 0 hr, transport_lift k k' h hk hr,
    transport_lift k k' h hk hr]
  simp only [total, h.inner_map_map]

end Transport

/-- The actual round tangent spaces at z and σ(z), with no unspecified
frame or differential in the hypotheses. The base metrics here are round.
The fiber radius is equal at the two points and can be any positive real. -/
theorem round_pullback (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : tangent z →L[ℝ] tangent (sigma a t z), Function.Bijective D ∧
      (∀ X, forget (sigma a t z) (D X) = fderiv ℝ (sigma a t) z (forget z X)) ∧
      (∀ X Y, ⟪Cometric.metric (roundK z) (roundA ha ht hz) r X, Y⟫ =
        ⟪Cometric.metric (roundK (sigma a t z)) 0 r (D X), D Y⟫) := by
  obtain ⟨L,hb,hd,hm⟩ := round_framed_pullback ha ht hz hr
  let h : tangent z ≃ₗᵢ[ℝ] tangent (sigma a t z) := roundH (gauge_unit a t z) z
  have hk (u : space) : h (transportedK a t z u) = roundK (sigma a t z) u :=
    h.apply_symm_apply _
  refine ⟨h.toContinuousLinearEquiv.toContinuousLinearMap.comp L,
    h.bijective.comp hb, hd, ?_⟩
  intro X Y
  exact (hm X Y).trans (transport_metric _ _ h hk hr (L X) (L Y))

#print axioms round_frames
#print axioms round_framed_pullback
#print axioms round_pullback

/-! ## Gauge transformation of the bundle -/

def psi (a t : ℝ) (x : Ambient × ℍ) : Ambient × ℍ := (x.1, gauge a t x.1 * x.2)

theorem dPsi (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (X : Ambient) (v U : ℍ) :
    fderiv ℝ (psi a t) (z,v) (X,U) =
      (X, fderiv ℝ (gauge a t) z X * v + gauge a t z * U) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (z,v)
  have hd := h.fst.prodMk (((gauge_deriv ha ht hz).comp (z,v) h.fst).fun_mul' h.snd)
  rw [add_comm]
  exact DFunLike.congr_fun hd.fderiv (X,U)

theorem omega_pullback (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (X : Ambient) (v U : ℍ) :
    Twisting.omega 0 (psi a t (z,v)).2 (fderiv ℝ (psi a t) (z,v) (X,U)).2 =
      Twisting.omega (A a t z X) v U := by
  have hn : gauge a t z ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_unit]; exact one_ne_zero)
  rw [dPsi ha ht hz, A_apply, ← inv_unit (gauge_unit a t z)]
  exact Twisting.omega_gauge hn v _ U

/-- Off the closed support the ambient extensions themselves are constant
and identity, so the endpoint relation applies to any metric there. -/
theorem exterior (ha : 0 < a) (hz : a < height z) :
    gauge a 1 z = 1 ∧ A a 1 z = 0 ∧ sigma a 1 z = z ∧
    fderiv ℝ (sigma a 1) z = ContinuousLinearMap.id ℝ Ambient := by
  have hg : gauge a 1 =ᶠ[𝓝 z] (fun _ => (1 : ℍ)) := by
    have ho : IsOpen {x | a < height x} := isOpen_lt continuous_const smooth_height.continuous
    exact (ho.eventually_mem hz).mono fun _ hy => beta_final ha (le_of_lt hy)
  have hs : sigma a 1 =ᶠ[𝓝 z] id := by
    filter_upwards [hg] with y hy
    simp [sigma, P, hy, H_apply]
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℍ) z).congr_of_eventuallyEq hg).fderiv
  refine ⟨hg.eq_of_nhds, ?_, hs.eq_of_nhds, ((hasFDerivAt_id z).congr_of_eventuallyEq hs).fderiv⟩
  simp [A, hd]

#print axioms dPsi
#print axioms omega_pullback
#print axioms exterior

/-- Every fiber radius depending only on latitude has the same value
at the two points used by the pullback formula. -/
theorem radius_invariant (r : ℝ → ℝ) (a t : ℝ) (z : Ambient) :
    r (height (sigma a t z)) = r (height z) :=
  congrArg r (height_act ((Quaternion.norm_star _).trans (gauge_unit a t z)) z)

/-- The differential in the round tangent model, at arbitrary connection
interpolation parameter s, with the actual infinitesimal action. -/
theorem round_projection (ha : 0 < a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ sphere)
    (s : ℝ) (X : tangent z) (u : space) :
    fderiv ℝ P (z,1) (forget z X,u.val) =
      forget z (Cometric.projection (roundK z) (s • roundA ha ht hz)
        (X,u + (s • roundA ha ht hz) X)) := by
  rw [dP_one _ _ (show u.val.re = 0 from u.property), Cometric.projection_split, map_sub]
  rfl

#print axioms radius_invariant
#print axioms round_projection

end Diameter.Differential
