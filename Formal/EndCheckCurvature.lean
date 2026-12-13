import Formal.EndCheckPole

/-!
# Pointwise curvature from the Cartesian metric of an arbitrary pole

The derivative product rules below are shared in substance with PoleChart.
The result here applies to arbitrary smooth profiles rather than a
particular analytic function. The curvature formula only concerns the
center of coordinates with vanishing first derivatives.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck
open Return
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def D (f : E → ℝ) (X p : E) := fderiv ℝ f p X

def DD (f : E → ℝ) (X Y : E) := D (D f Y) X 0

section Derivatives

variable {f g : E → ℝ} {p : E}

lemma D_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q + g q) X p = D f X p + D g X p := by
  unfold D
  rw [fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

lemma D_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q - g q) X p = D f X p - D g X p := by
  unfold D
  rw [fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

lemma D_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q * g q) X p = f p * D g X p + g p * D f X p := by
  unfold D
  rw [fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]

lemma diff (hf : ContDiffAt ℝ ∞ f p) : DifferentiableAt ℝ f p :=
  hf.differentiableAt (by simp)

lemma nearby (hf : ContDiffAt ℝ ∞ f p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
    fun _ h => h.differentiableAt_one

lemma diff_D (hf : ContDiffAt ℝ ∞ f p) (Y : E) : DifferentiableAt ℝ (D f Y) p :=
  diff ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma D_congr (h : f =ᶠ[𝓝 p] g) (X : E) : D f X p = D g X p :=
  DFunLike.congr_fun h.fderiv_eq X

lemma DD_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q + g q) X Y = DD f X Y + DD g X Y := by
  have h : D (fun q => f q + g q) Y =ᶠ[𝓝 0] fun q => D f Y q + D g Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_add h.1 h.2 Y
  exact (D_congr h X).trans (D_add (diff_D hf Y) (diff_D hg Y) X)

lemma DD_sub (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q - g q) X Y = DD f X Y - DD g X Y := by
  have h : D (fun q => f q - g q) Y =ᶠ[𝓝 0] fun q => D f Y q - D g Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_sub h.1 h.2 Y
  exact (D_congr h X).trans (D_sub (diff_D hf Y) (diff_D hg Y) X)

lemma DD_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q * g q) X Y =
      f 0 * DD g X Y + D g Y 0 * D f X 0 + (g 0 * DD f X Y + D f Y 0 * D g X 0) := by
  have h : D (fun q => f q * g q) Y =ᶠ[𝓝 0] fun q => f q * D g Y q + g q * D f Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_mul h.1 h.2 Y
  apply (D_congr h X).trans
  rw [D_add ((diff hf).fun_mul (diff_D hg Y)) ((diff hg).fun_mul (diff_D hf Y)),
    D_mul (diff hf) (diff_D hg Y), D_mul (diff hg) (diff_D hf Y)]
  rfl

@[simp] lemma D_const (t : ℝ) (X p : E) : D (fun _ => t) X p = 0 := by simp [D]
@[simp] lemma DD_const (t : ℝ) (X Y : E) : DD (fun _ => t) X Y = 0 := by
  rw [DD, show D (fun _ => t) Y = fun _ => 0 from funext (D_const t Y), D_const]

def dot (X p : E) := ⟪p,X⟫

def sqNorm (p : E) := ⟪p,p⟫

lemma dot_smooth (X p : E) : ContDiffAt ℝ ∞ (dot X) p :=
  contDiffAt_id.inner ℝ contDiffAt_const

lemma sq_smooth (p : E) : ContDiffAt ℝ ∞ sqNorm p :=
  contDiffAt_id.inner ℝ contDiffAt_id

@[simp] lemma D_dot (X V p : E) : D (dot X) V p = ⟪V,X⟫ := by
  unfold D dot
  rw [fderiv_inner_apply ℝ (differentiableAt_fun_id) (differentiableAt_const _)]
  simp

@[simp] lemma D_sq (V p : E) : D sqNorm V p = 2 * ⟪p,V⟫ := by
  unfold D sqNorm
  rw [fderiv_inner_apply ℝ differentiableAt_fun_id differentiableAt_fun_id]
  simp [real_inner_comm V p, two_mul]

@[simp] lemma DD_sq (U V : E) : DD sqNorm U V = 2 * ⟪U,V⟫ := by
  rw [DD, show D sqNorm V = fun p => 2 * dot V p from funext (D_sq V),
    D_mul (differentiableAt_const _) (diff (dot_smooth _ _))]
  simp

end Derivatives


abbrev Entries (E : Type*) := E → E → E → ℝ

def gamma (G : Entries E) (X Y Z p : E) :=
  (1/2 : ℝ) * (D (G Y Z) X p + D (G X Z) Y p - D (G X Y) Z p)

def curvature (G : Entries E) (X Y Z W : E) :=
  D (gamma G Y Z W) X 0 - D (gamma G X Z W) Y 0

def Normal (G : Entries E) : Prop :=
  (∀ X Y : E, ContDiffAt ℝ ∞ (G X Y) 0) ∧
  (∀ X Y : E, G X Y 0 = ⟪X,Y⟫) ∧ (∀ U X Y : E, D (G X Y) U 0 = 0)

theorem Normal.gamma_zero {G : Entries E} (hg : Normal G) (X Y Z : E) :
    gamma G X Y Z 0 = 0 := by simp [gamma,hg.2.2]

theorem Normal.gamma_deriv {G : Entries E} (hg : Normal G) (U X Y Z : E) :
    D (gamma G X Y Z) U 0 =
      1/2 * (DD (G Y Z) U X + DD (G X Z) U Y - DD (G X Y) U Z) := by
  have hd (I J H : E) : DifferentiableAt ℝ (D (G I J) H) 0 := diff_D (hg.1 _ _) H
  have h := ((hd Y Z X).fun_add (hd X Z Y)).fun_sub (hd X Y Z)
  unfold gamma
  rw [D_mul (differentiableAt_const _) h, D_const, mul_zero, add_zero,
    D_sub ((hd Y Z X).fun_add (hd X Z Y)) (hd X Y Z), D_add (hd Y Z X) (hd X Z Y)]
  rfl

variable {f : ℝ → ℝ}

def base (f : ℝ → ℝ) (X Y z : E) := cart f z X Y

theorem base_normal (hf : ContDiff ℝ ∞ f) (hp : Pole f) : Normal (base f : Entries E) := by
  refine ⟨fun X Y => ?_,fun X Y => ?_, fun U X Y => ?_⟩
  · exact (((cart_smooth (E := E) hf hp).contDiffAt.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  · rw [base,cart_origin]; rfl
  · have hd : ContDiffAt ℝ ∞ (fun z : E => correction f ‖z‖) 0 :=
      ((correction_regular hf hp).2.radial (correction_regular hf hp).1).contDiffAt
    have hx := dot_smooth X 0
    have hy := dot_smooth Y 0
    have hq := sq_smooth (0 : E)
    have h0 : ContDiffAt ℝ ∞ (fun _ : E => ⟪X,Y⟫) 0 := contDiffAt_const
    have he : base f X Y = fun p => ⟪X,Y⟫ + correction f ‖p‖ * (dot X p * dot Y p) -
        correction f ‖p‖ * (sqNorm p * ⟪X,Y⟫) := funext fun _ => cart_apply _ _ _ _
    rw [he,D_sub (diff (h0.add (hd.mul (hx.mul hy)))) (diff (hd.mul (hq.mul h0))),
      D_add (diff h0) (diff (hd.mul (hx.mul hy))), D_mul (diff hd) (diff (hx.mul hy)),
      D_mul (diff hd) (diff (hq.mul h0)), D_mul (diff hx) (diff hy), D_mul (diff hq) (diff h0)]
    simp only [D_const, D_sq, D_dot, dot, sqNorm, inner_zero_left, zero_mul, mul_zero,
      add_zero, sub_zero]

theorem base_second (hf : ContDiff ℝ ∞ f) (hp : Pole f) (U V X Y : E) :
    DD (base f X Y) U V =
      correction f 0 * (⟪U,X⟫*⟪V,Y⟫ + ⟪V,X⟫*⟪U,Y⟫) -
        2*correction f 0*⟪U,V⟫*⟪X,Y⟫ := by
  have hd : ContDiffAt ℝ ∞ (fun z : E => correction f ‖z‖) 0 :=
    ((correction_regular hf hp).2.radial (correction_regular hf hp).1).contDiffAt
  have hx := dot_smooth X 0
  have hy := dot_smooth Y 0
  have hq := sq_smooth (0 : E)
  have h0 : ContDiffAt ℝ ∞ (fun _ : E => ⟪X,Y⟫) 0 := contDiffAt_const
  have he : base f X Y = fun p => ⟪X,Y⟫ + correction f ‖p‖ * (dot X p * dot Y p) -
      correction f ‖p‖ * (sqNorm p * ⟪X,Y⟫) := funext fun _ => cart_apply _ _ _ _
  rw [he,DD_sub (h0.add (hd.mul (hx.mul hy))) (hd.mul (hq.mul h0)),
    DD_add h0 (hd.mul (hx.mul hy)), DD_mul hd (hx.mul hy),
    DD_mul hd (hq.mul h0), DD_mul hx hy, DD_mul hq h0]
  simp only [D_mul (diff hx) (diff hy), D_mul (diff hq) (diff h0)]
  simp only [DD_const, D_const, DD_sq, D_sq, D_dot, dot, sqNorm, inner_zero_left,
    zero_mul, mul_zero, add_zero, zero_add,norm_zero]
  ring

theorem curvature_base (hf : ContDiff ℝ ∞ f) (hp : Pole f) (X Y Z W : E) :
    curvature (base f) X Y Z W = -deriv (deriv (deriv f)) 0 *
      (⟪X,W⟫*⟪Y,Z⟫ - ⟪X,Z⟫*⟪Y,W⟫) := by
  rw [← correction_zero hf hp]
  simp only [curvature, (base_normal hf hp).gamma_deriv, base_second hf hp,
    real_inner_comm Y X, real_inner_comm Z X, real_inner_comm Z Y,
    real_inner_comm W X, real_inner_comm W Y, real_inner_comm W Z]
  ring

#print axioms base_normal
#print axioms curvature_base
end Diameter.EndCheck
