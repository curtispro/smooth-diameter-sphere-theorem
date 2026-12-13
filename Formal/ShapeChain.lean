import Formal.Sine
import Formal.Blend

/-!
# Slice geometry after the sine substitution

Throughout a denotes λ. The variable t is Sine.q k a s. Derivatives of
endomorphisms are taken using fixed product coordinates, without assuming
the endomorphisms at different times commute. The normal is ∂s and the
sign of the shape operator is fixed by G' = 2 G(S·,·).
-/
open Real Filter Topology
open scoped RealInnerProductSpace
open CapProfile
noncomputable section
namespace Diameter.ShapeChain
open Sine Blend

def speed (k a s : ℝ) := cos (k*s)/a
def v (k a s : ℝ) := cos (k*s)/(a*q k a s)
def p (c t : ℝ) := t*deriv (F c) t/F c t
def H (c t : ℝ) := -(t^2)*deriv (deriv (F c)) t/F c t

variable {c k a α t₀ t s : ℝ}

theorem speed_deriv (hk : 0 < k) (ha : 0 < a) (s : ℝ) :
    HasDerivAt (speed k a) (-(k^2)*q k a s) s := by
  have hd : HasDerivAt (fun x : ℝ => k*x) k s := by simpa using (hasDerivAt_id' s).const_mul k
  refine (hd.cos.div_const a).congr_deriv ?_
  unfold q
  field_simp

theorem speed_eq (ht : 0 < q k a s) : speed k a s = v k a s * q k a s := by
  rw [v, ← div_div,div_mul_cancel₀ _ ht.ne']
  rfl

private theorem F_deriv (c t : ℝ) : HasDerivAt (F c) (deriv (F c) t) t :=
  (hasDerivAt_F c t).differentiableAt.hasDerivAt

private theorem ratio_deriv (hc : 0 ≤ c) (hc' : c < 1) (ht : 0 < t) :
    HasDerivAt (fun t => deriv (F c) t/F c t)
      (deriv (deriv (F c)) t/F c t - (deriv (F c) t/F c t)^2) t := by
  have hn := (F_pos hc hc' ht).ne'
  have h₂ := (hasDerivAt_deriv_F c t).differentiableAt.hasDerivAt
  refine (h₂.fun_div (F_deriv c t) hn).congr_deriv ?_
  field_simp

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {B : ℝ → A} {D : A}

def shapeT (c α t₀ : ℝ) (B : ℝ → A) (t : ℝ) :=
  (deriv (F c) t/F c t) • (1 : A) + (α/t) • B (clock α t₀ t)

def S (c k a α t₀ : ℝ) (B : ℝ → A) (s : ℝ) :=
  speed k a s • shapeT c α t₀ B (q k a s)

theorem shapeT_normalized (c α t₀ : ℝ) (B : ℝ → A) (ht : 0 < t) :
    t • shapeT c α t₀ B t = p c t • (1 : A) + α • B (clock α t₀ t) := by
  rw [shapeT,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',p,mul_div_assoc]

theorem S_normalized (c α t₀ : ℝ) (B : ℝ → A) (ht : 0 < q k a s) :
    S c k a α t₀ B s =
      v k a s • (p c (q k a s) • (1 : A) + α • B (clock α t₀ (q k a s))) := by
  rw [S,speed_eq ht,← smul_smul,shapeT_normalized c α t₀ B ht]

theorem shapeT_deriv (hc : 0 ≤ c) (hc' : c < 1) (ht₀ : 0 < t₀) (ht : 0 < t)
    (hB : HasDerivAt B D (clock α t₀ t)) :
    HasDerivAt (shapeT c α t₀ B)
      ((deriv (deriv (F c)) t/F c t - (deriv (F c) t/F c t)^2) • (1 : A) +
        ((α/t) • ((α/t) • D) + (-(α/t^2)) • B (clock α t₀ t))) t :=
  ((ratio_deriv hc hc' ht).smul_const (1 : A)).fun_add
    ((hasDerivAt_speed α ht).fun_smul (hB.scomp t (hasDerivAt_clock α ht₀ ht)))

theorem riccati_t (hc : 0 ≤ c) (hc' : c < 1) (ht₀ : 0 < t₀) (ht : 0 < t)
    (hB : HasDerivAt B D (clock α t₀ t)) :
    -deriv (shapeT c α t₀ B) t - (shapeT c α t₀ B t)^2 =
      (-(deriv (deriv (F c)) t/F c t)) • (1 : A) +
      (α/t^2*(1-2*p c t)) • B (clock α t₀ t) -
      (α^2/t^2) • (D + B (clock α t₀ t)^2) := by
  have hh : α/t^2*(1-2*p c t) = α/t^2 - 2*(α/t)*(deriv (F c) t/F c t) := by
    have hn := (F_pos hc hc' ht).ne'
    unfold p
    field_simp
  rw [(shapeT_deriv hc hc' ht₀ ht hB).deriv,hh,← div_pow (α) t 2]
  simp only [shapeT,pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,smul_smul]
  module

/-- The chain rule includes the acceleration term t'' = -k²t. -/
theorem reparametrize (hk : 0 < k) (ha : 0 < a) (P : ℝ → A)
    (hP : DifferentiableAt ℝ P (q k a s)) :
    -deriv (fun z => speed k a z • P (q k a z)) s - (speed k a s • P (q k a s))^2 =
      (speed k a s)^2 • (-deriv P (q k a s) - P (q k a s)^2) +
        k^2 • (q k a s • P (q k a s)) := by
  have hd := (speed_deriv hk ha s).fun_smul (hP.hasDerivAt.scomp s (q_deriv hk ha s))
  dsimp only [Function.comp_apply] at hd
  rw [hd.deriv]
  simp only [speed,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  module

theorem riccati_formula (hc : 0 ≤ c) (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : 0 < q k a s)
    (hB : HasDerivAt B D (clock α t₀ (q k a s))) :
    -deriv (S c k a α t₀ B) s - (S c k a α t₀ B s)^2 =
      (speed k a s)^2 •
        ((-(deriv (deriv (F c)) (q k a s)/F c (q k a s))) • (1 : A) +
        (α/(q k a s)^2*(1-2*p c (q k a s))) • B (clock α t₀ (q k a s)) -
        (α^2/(q k a s)^2) • (D + B (clock α t₀ (q k a s))^2)) +
      k^2 • (p c (q k a s) • (1 : A) + α • B (clock α t₀ (q k a s))) := by
  have hP := (shapeT_deriv hc hc' ht₀ ht hB).differentiableAt
  unfold S
  rw [reparametrize hk ha _ hP,riccati_t hc hc' ht₀ ht hB,shapeT_normalized c α t₀ B ht]

theorem riccati_normalized (hc : 0 ≤ c) (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : 0 < q k a s)
    (hB : HasDerivAt B D (clock α t₀ (q k a s))) :
    -deriv (S c k a α t₀ B) s - (S c k a α t₀ B s)^2 =
      (v k a s)^2 • (H c (q k a s) • (1 : A) +
        (α*(1-2*p c (q k a s))) • B (clock α t₀ (q k a s)) -
        α^2 • (D + B (clock α t₀ (q k a s))^2)) +
      k^2 • (p c (q k a s) • (1 : A) + α • B (clock α t₀ (q k a s))) := by
  have h₁ : (q k a s)^2 * (-(deriv (deriv (F c)) (q k a s)/F c (q k a s))) =
      H c (q k a s) := by unfold H; ring
  have h₂ : (q k a s)^2 * (α/(q k a s)^2*(1-2*p c (q k a s))) =
      α*(1-2*p c (q k a s)) := by rw [← mul_assoc,mul_div_cancel₀ _ (pow_pos ht 2).ne']
  rw [riccati_formula hc hc' hk ha ht₀ ht hB,speed_eq ht,mul_pow,← smul_smul,
    smul_sub,smul_add,smul_smul,smul_smul,smul_smul,h₁,h₂,mul_div_cancel₀ _ (pow_pos ht 2).ne']

end Algebra

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

abbrev Flat (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E ≃L[ℝ] (E →L[ℝ] ℝ)

/-- The slice metric as a curve of continuous bilinear forms. -/
def G (c k a α t₀ : ℝ) (h : ℝ → Form E) (s : ℝ) : Form E :=
  (w (F c) k a s)^2 • h (clock α t₀ (q k a s))

/-- h⁻¹h'/2, formed by raising a covector using the inverse musical map. -/
def raiseHalf (m : Flat E) (dh : Form E) : E →L[ℝ] E :=
  (1/2 : ℝ) • m.symm.toContinuousLinearMap.comp dh

theorem lower_raise (m : Flat E) (dh : Form E) :
    (2 : ℝ) • m.toContinuousLinearMap.comp (raiseHalf m dh) = dh := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [raiseHalf,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_smul]
  norm_num

def lower (m : ℝ → Flat E) (u : ℝ) : Form E := (m u).toContinuousLinearMap

def deformation (m : ℝ → Flat E) (u : ℝ) : E →L[ℝ] E :=
  raiseHalf (m u) (deriv (lower m) u)

variable {h : ℝ → Form E} {B : ℝ → E →L[ℝ] E}

set_option maxHeartbeats 350000 in
/-- The equation defining the logarithmic variation B at the angular
parameter is transported to the derivative of the full slice metric. -/
theorem metric_deriv (hc : 0 ≤ c) (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : 0 < q k a s)
    (hh : HasDerivAt h ((2 : ℝ) • (h (clock α t₀ (q k a s))).comp
      (B (clock α t₀ (q k a s)))) (clock α t₀ (q k a s))) :
    HasDerivAt (G c k a α t₀ h)
      ((2 : ℝ) • (G c k a α t₀ h s).comp (S c k a α t₀ B s)) s := by
  have hn := (F_pos hc hc' ht).ne'
  have hq := q_deriv hk ha s
  have hw := (((F_deriv c _).comp s hq).const_mul a).pow 2
  have hu := (hasDerivAt_clock α ht₀ ht).comp s hq
  have hv := HasDerivAt.scomp (F := Form E) (g₁ := h) (h := clock α t₀ ∘ q k a) s hh hu
  have hj := HasDerivAt.fun_smul (F := Form E) hw hv
  refine HasDerivAt.congr_deriv (F := Form E) hj ?_
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp only [G,S,shapeT,w,speed,Function.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,map_smul,map_add,smul_eq_mul]
  norm_num
  field_simp
  ring

set_option maxHeartbeats 350000 in
/-- No B is supplied here. The metric's derivative and inverse determine
the operator, including its order of composition. -/
theorem metric_deriv_raised (hc : 0 ≤ c) (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : 0 < q k a s) (m : ℝ → Flat E)
    (hm : DifferentiableAt ℝ (lower m) (clock α t₀ (q k a s))) :
    HasDerivAt (G c k a α t₀ (lower m)) ((2 : ℝ) •
      (G c k a α t₀ (lower m) s).comp (S c k a α t₀ (deformation m) s)) s := by
  refine metric_deriv (B := deformation m) (h := lower m) hc hc' hk ha ht₀ ht ?_
  refine HasDerivAt.congr_deriv (F := Form E) (f := lower m) hm.hasDerivAt ?_
  exact (lower_raise (m (clock α t₀ (q k a s))) (deriv (lower m) (clock α t₀ (q k a s)))).symm

theorem slice_deriv {g : ℝ → Form E} {T : E →L[ℝ] E}
    (hg : HasDerivAt g ((2 : ℝ) • (g s).comp T) s) (x y : E) :
    HasDerivAt (fun z => g z x y) (2*g s (T x) y) s := by
  simpa using ((hg.clm_apply (hasDerivAt_const s x)).clm_apply (hasDerivAt_const s y))

/-- Applying the coordinate Koszul identity against all angular test
vectors uniquely determines the operator using only nondegeneracy. -/
theorem koszul_shape (hc : 0 ≤ c) (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : 0 < q k a s) (m : ℝ → Flat E)
    (hm : DifferentiableAt ℝ (lower m) (clock α t₀ (q k a s)))
    (T : E →L[ℝ] E)
    (hT : ∀ x y, 2*G c k a α t₀ (lower m) s (T x) y =
      deriv (fun z => G c k a α t₀ (lower m) z x y) s) :
    T = S c k a α t₀ (deformation m) s := by
  have hg := metric_deriv_raised hc hc' hk ha ht₀ ht m hm
  have hw : 0 < w (F c) k a s := mul_pos ha (F_pos hc hc' ht)
  apply ContinuousLinearMap.ext
  intro x
  apply (m (clock α t₀ (q k a s))).injective
  apply ContinuousLinearMap.ext
  intro y
  have he := (hT x y).trans (slice_deriv hg x y).deriv
  simp only [G,lower,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearEquiv.coe_coe] at he
  exact mul_left_cancel₀ (pow_pos hw 2).ne' (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
end Metric

section SliceDerivative
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Covariant derivative of an endomorphism in a moving frame with
connection coefficient Γ along a parametrized curve. -/
def covD (Γ : A) (Z : ℝ → A) (z : ℝ) : A :=
  deriv Z z + Γ * Z z - Z z * Γ

theorem radial_commutator (Z : ℝ → A) (z : ℝ) :
    covD (Z z) Z z = deriv Z z := by rw [covD,add_sub_cancel_right]

/-- Only scalar coefficients constant along the angular curve are taken
outside this derivative. Both connection correction terms are retained. -/
theorem covD_affine (b d r : ℝ) (Γ : A) {Z : ℝ → A} {z : ℝ}
    (hZ : DifferentiableAt ℝ Z z) :
    covD Γ (fun x => r • (b • (1 : A) + d • Z x)) z =
      (r*d) • covD Γ Z z := by
  have hd := ((hZ.hasDerivAt.const_smul d).const_add (b • (1 : A))).const_smul r
  change HasDerivAt (fun x => r • (b • (1 : A) + d • Z x)) (r • d • deriv Z z) z at hd
  rw [covD,covD,hd.deriv]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
  module

/-- Here P x u is B at angular position x and path time u. -/
theorem angular_scale (c : ℝ) (ht : 0 < q k a s) (Γ : A)
    (P : ℝ → ℝ → A) (hP : DifferentiableAt ℝ
      (fun x => P x (clock α t₀ (q k a s))) 0) :
    covD Γ (fun x => S c k a α t₀ (P x) s) 0 =
      (v k a s * α) • covD Γ (fun x => P x (clock α t₀ (q k a s))) 0 := by
  simp_rw [S_normalized c α t₀ _ ht]
  exact covD_affine _ _ _ Γ hP

end SliceDerivative

section Codazzi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reference inner product here is h at the chosen path parameter
and angular point. K is the angular Koszul numerator. Spatial constancy
of the homothety scales every term of that numerator by the same w². -/
theorem same_connection {r : ℝ} (hr : 0 < r) (K : E → E → E → ℝ)
    (Γ Γ' : E → E → E)
    (hh : ∀ X Y Z, 2*⟪Γ X Y,Z⟫ = K X Y Z)
    (hg : ∀ X Y Z, 2*(r^2*⟪Γ' X Y,Z⟫) = r^2*K X Y Z) :
    Γ' = Γ := by
  funext X Y
  apply ext_inner_right ℝ
  intro Z
  have h := hg X Y Z
  rw [← hh X Y Z,mul_left_comm] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (mul_left_cancel₀ (pow_pos hr 2).ne' h)

def codazzi (c k a α s : ℝ) (L : E →L[ℝ] E →L[ℝ] E) (X Y : E) : ℝ :=
  let r := w (F c) k a s
  let x := r⁻¹ • X
  let y := r⁻¹ • Y
  r^2 * ⟪(v k a s * α) • (L x y - L y x),x⟫

/-- A family P of angular curves, one for each direction U at the point.
With L the covariant derivative of B, this identifies the Codazzi pairing
of the actual shape operator on the two rescaled directions. -/
theorem codazzi_identification (c : ℝ) (ht : 0 < q k a s)
    (P : E → ℝ → ℝ → E →L[ℝ] E) (Γ : E → E →L[ℝ] E) (L : E →L[ℝ] E →L[ℝ] E)
    (hP : ∀ U, DifferentiableAt ℝ (fun z => P U z (clock α t₀ (q k a s))) 0)
    (hL : ∀ U, covD (Γ U) (fun z => P U z (clock α t₀ (q k a s))) 0 = L U)
    (X Y : E) :
    let r := w (F c) k a s
    let x := r⁻¹ • X
    let y := r⁻¹ • Y
    let DS := fun U => covD (Γ U) (fun z => S c k a α t₀ (P U z) s) 0
    r^2 * ⟪DS x y - DS y x,x⟫ = codazzi c k a α s L X Y := by
  dsimp only [codazzi]
  rw [angular_scale c ht _ _ (hP _),angular_scale c ht _ _ (hP _),hL,hL,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_sub]

theorem codazzi_scale (α : ℝ) (hw : 0 < w (F c) k a s) (L : E →L[ℝ] E →L[ℝ] E)
    (X Y : E) :
    codazzi c k a α s L X Y =
      (v k a s * α / w (F c) k a s) * (⟪L X Y,X⟫ - ⟪L Y X,X⟫) := by
  simp only [codazzi,map_smul,ContinuousLinearMap.smul_apply,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  field_simp

theorem codazzi_bound {K : ℝ} {L : E →L[ℝ] E →L[ℝ] E} {X Y : E}
    (hα : 0 ≤ α) (hw : 0 < w (F c) k a s) (hL : ‖L‖ ≤ K)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    |codazzi c k a α s L X Y| ≤ 2*K*α*|v k a s| / w (F c) k a s := by
  have hh (U V : E) (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) : |⟪L U V,X⟫| ≤ K := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hX,mul_one]
    refine ((L U).le_opNorm V).trans ?_
    rw [hv,mul_one]
    exact (L.le_opNorm U).trans (by rw [hu,mul_one]; exact hL)
  have hb := (abs_sub _ _).trans (add_le_add (hh X Y hX hY) (hh Y X hY hX))
  rw [codazzi_scale α hw,abs_mul,abs_div,abs_mul,abs_of_nonneg hα,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ |v k a s| * α / w (F c) k a s by positivity)).trans_eq (by ring)
end Codazzi
#print axioms metric_deriv_raised
#print axioms koszul_shape
#print axioms S_normalized
#print axioms riccati_formula
#print axioms riccati_normalized
#print axioms angular_scale
#print axioms codazzi_identification
#print axioms codazzi_bound
end Diameter.ShapeChain
