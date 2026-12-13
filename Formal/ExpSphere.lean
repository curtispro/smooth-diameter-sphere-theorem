import Formal.EndCheckRadial
import Formal.AngularFrame

/-! # Local polar parameters at fixed axes in a unit sphere -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.ExpSphere
open EndCheck
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def point (P Y : E) (b s : ℝ) := cos (b*s) • P + sin (b*s) • Y
def rad (P Y : E) (b s : ℝ) := (-sin (b*s)) • P + cos (b*s) • Y

def Scales (W : E → E →L[ℝ] E) (P : E) (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → ∀ Y X : E, ‖Y‖ = 1 → ⟪P,Y⟫ = 0 → ⟪P,X⟫ = 0 → ⟪Y,X⟫ = 0 →
    W (point P Y b s) (b • rad P Y b s) = rad P Y b s ∧
    W (point P Y b s) (sin (b*s) • X) = f s • X

theorem frame [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (P : E)
    (hp : ‖P‖ = 1) (hd : finrank ℝ E = finrank ℝ V + 1) :
    ∃ i : V →L[ℝ] E, (∀ U, ⟪P,i U⟫ = 0) ∧ ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫ := by
  let l := (innerSL ℝ P).toLinearMap
  have hl : l P = 1 := by change ⟪P,P⟫ = 1;rw [real_inner_self_eq_norm_sq,hp,one_pow]
  let J := LinearMap.ker l
  have hs : Function.Surjective l := fun a => ⟨a • P,by rw [map_smul,hl,smul_eq_mul,mul_one]⟩
  have hdim : finrank ℝ V = finrank ℝ J := by
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,hd] at he
    change finrank ℝ V = finrank ℝ (LinearMap.ker l)
    omega
  let e := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ J) (finCongr hdim)
  let i := LinearMap.toContinuousLinearMap (J.subtype.comp e.toLinearEquiv.toLinearMap)
  exact ⟨i,fun u => (e u).property,e.inner_map_map⟩

def co (b s : ℝ) := cos (b*s)
def si (b s : ℝ) := sin (b*s)
lemma cs (b : ℝ) : ContDiff ℝ ∞ (co b) := by unfold co;fun_prop
lemma ss (b : ℝ) : ContDiff ℝ ∞ (si b) := by unfold si;fun_prop
lemma ce (b : ℝ) : EvenGerm (co b) := Eventually.of_forall fun _ => by simp [co]
lemma so (b : ℝ) : OddGerm (si b) := Eventually.of_forall fun _ => by simp [si]

def chart (P : E) (i : V →L[ℝ] E) (b : ℝ) (z : V) :=
  co b ‖z‖ • P + quotient (si b) ‖z‖ • i z

variable (P : E) (i : V →L[ℝ] E) (b : ℝ)
lemma smooth : ContDiff ℝ ∞ (chart P i b) :=
  (((ce b).radial (cs b)).smul contDiff_const).add
    (((so b).quot.radial (quotient_smooth (ss b))).smul i.contDiff)

lemma origin : chart P i b 0 = P := by simp [chart,co]

lemma on_ray {y : V} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    chart P i b (s • y) = point P (i y) b s := by
  rw [chart,norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_nonneg hs,map_smul,smul_smul,
    mul_comm (quotient _ _),cancel]
  simp [point,si,co]

lemma radial {y : V} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 < s) :
    fderiv ℝ (chart P i b) (s • y) y = b • rad P (i y) b s := by
  have hr : HasDerivAt (fun t : ℝ => t • y) y s := by
    simpa using (hasDerivAt_id' s).smul_const y
  have he : point P (i y) b =ᶠ[𝓝 s] fun t : ℝ => chart P i b (t • y) := by
    filter_upwards [lt_mem_nhds hs] with t ht using (on_ray P i b hy ht.le).symm
  have hc := (((smooth P i b).differentiable (by simp)) (s • y)).hasFDerivAt.comp_hasDerivAt s hr
  have h : HasDerivAt (fun t : ℝ => b*t) b s := by simpa using (hasDerivAt_id' s).const_mul b
  have ha := (hc.congr_of_eventuallyEq he).unique
    ((h.cos.smul_const P).add (h.sin.smul_const (i y)))
  rw [ha,rad,smul_add,smul_smul,smul_smul]
  congr 2 <;> ring

lemma angular {y X : V} (hy : ‖y‖ = 1) (hx : ⟪y,X⟫ = 0) {s : ℝ} (hs : 0 < s) :
    fderiv ℝ (chart P i b) (s • y) (s • X) = sin (b*s) • i X := by
  have hc := ((ce b).radial_derivative (cs b) (s • y)).smul_const P
  have hq := ((so b).quot.radial_derivative (quotient_smooth (ss b)) (s • y)).smul
    (i.hasFDerivAt (x := s • y))
  rw [show fderiv ℝ (chart P i b) (s • y) = _ from (hc.add hq).fderiv]
  change (quotient (deriv (co b)) ‖s • y‖ * ⟪s • y,s • X⟫) • P +
    (quotient (si b) ‖s • y‖ • i (s • X) +
     (quotient (deriv (quotient (si b))) ‖s • y‖ * ⟪s • y,s • X⟫) • i (s • y)) = _
  rw [real_inner_smul_left,real_inner_smul_right,hx,mul_zero,mul_zero,mul_zero,mul_zero,
    zero_smul,zero_smul,zero_add,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hs,hy,mul_one,
    map_smul,smul_smul,mul_comm (quotient _ _),cancel]
  simp [si]

lemma unit {P Y : E} (hp : ‖P‖ = 1) (hy : ‖Y‖ = 1) (h : ⟪P,Y⟫ = 0) (s : ℝ) :
    ‖point P Y b s‖ = 1 := by
  have hh : ⟪point P Y b s,point P Y b s⟫ = 1 := by
    have hr : ⟪Y,P⟫ = 0 := (real_inner_comm P Y).trans h
    simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hr,h,real_inner_self_eq_norm_sq P,real_inner_self_eq_norm_sq Y,hp,hy]
    nlinarith [sin_sq_add_cos_sq (b*s)]
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (point P Y b s)]

lemma rad_sq {P Y : E} (hp : ‖P‖ = 1) (hy : ‖Y‖ = 1) (h : ⟪P,Y⟫ = 0) (s : ℝ) :
    ⟪rad P Y b s,rad P Y b s⟫ = 1 := by
  have hr : ⟪Y,P⟫ = 0 := (real_inner_comm P Y).trans h
  simp only [rad,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hr,h,real_inner_self_eq_norm_sq P,real_inner_self_eq_norm_sq Y,hp,hy]
  nlinarith [sin_sq_add_cos_sq (b*s)]

lemma split {y : V} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 < s) (U : V) :
    ∃ a : ℝ, ∃ X : V, ⟪y,X⟫ = 0 ∧ U = a • y + s • X := by
  refine ⟨⟪y,U⟫,s⁻¹ • (U - ⟪y,U⟫ • y),?_,?_⟩
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hy,one_pow,mul_one,sub_self,mul_zero]
  · rw [smul_inv_smul₀ hs.ne',add_sub_cancel]

end Diameter.ExpSphere
