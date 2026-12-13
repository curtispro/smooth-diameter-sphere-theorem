import Formal.OneProfile
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cartesian metric and curvature at the two poles

Use the Euclidean radius x = sin(ks)/k, with s measured inwards from
either pole. Thus x = a q(k,a,s) where a = λ. The angular radius is x b(x²).
An exact fourth-power factorization removes the apparent division by x².
The resulting Cartesian metric has vanishing first derivatives at the
center. The curvature calculation uses Cartesian derivatives of this
metric, with the convention ⟨R(X,Y)Y,X⟩ for the sectional numerator.
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.PoleChart
open Sine Blend

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c k a s z : ℝ}

def x (k s : ℝ) : ℝ := sin (k*s)/k

def u (a z : ℝ) : ℝ := (1 + z / a^2) ^ (1/4 : ℝ)
def b (c a z : ℝ) : ℝ := c + (1-c) / u a z

def j (c a z : ℝ) : ℝ :=
  (1-c) * (1 + b c a z) / (a^2 * u a z * (u a z + 1) * (u a z ^ 2 + 1))

def d (c k a z : ℝ) : ℝ := k^2 / (1-k^2*z) + j c a z

def K (c k a : ℝ) : ℝ := k^2 + 3*(1-c)/(2*a^2)

theorem u_pos (a : ℝ) (hz : 0 ≤ z) : 0 < u a z := by unfold u; positivity

@[simp] theorem u_zero (a : ℝ) : u a 0 = 1 := by simp [u]
@[simp] theorem b_zero (c a : ℝ) : b c a 0 = 1 := by simp [b]
@[simp] theorem j_zero (c a : ℝ) : j c a 0 = (1-c)/(2*a^2) := by
  simp only [j, u_zero, b_zero]
  ring

theorem factor (c : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    1 - j c a z * z = b c a z ^ 2 := by
  have hu := u_pos a hz
  have h4 : u a z ^ 4 = 1 + z/a^2 := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hq : z = a^2 * (u a z - 1) * (u a z + 1) * (u a z ^ 2 + 1) := by
    have hh := (eq_div_iff (by positivity : a^2 ≠ 0)).mp (sub_eq_of_eq_add' h4)
    linarith only [hh]
  have h1 : (1-c) * (u a z - 1) / u a z = 1 - b c a z := by
    unfold b
    field_simp
    ring
  have h2 : j c a z * z = (1+b c a z) * (1-b c a z) := by
    conv_lhs => rhs; rw [hq]
    rw [j, ← h1]
    field_simp
  rw [h2]
  ring

theorem b_pos (hc : 0 ≤ c) (hc' : c < 1) (a : ℝ) (hz : 0 ≤ z) : 0 < b c a z :=
  add_pos_of_nonneg_of_pos hc (div_pos (sub_pos.mpr hc') (u_pos a hz))

theorem j_nonneg (hc : 0 ≤ c) (hc' : c < 1) (a : ℝ) (hz : 0 ≤ z) : 0 ≤ j c a z := by
  have hu := u_pos a hz
  have hb := b_pos hc hc' a hz
  have hp := sub_pos.mpr hc'
  unfold j
  positivity

theorem smooth_j (c : ℝ) (ha : 0 < a) (hz : 0 ≤ z) : ContDiffAt ℝ ∞ (j c a) z := by
  have hu := u_pos a hz
  have hs : ContDiffAt ℝ ∞ (u a) z := by
    unfold u
    exact (contDiffAt_const.add (contDiffAt_id.div_const _)).rpow_const_of_ne
      (by change 1 + z / a^2 ≠ 0; positivity)
  have hb : ContDiffAt ℝ ∞ (b c a) z :=
    contDiffAt_const.add (contDiffAt_const.div hs hu.ne')
  exact (contDiffAt_const.mul (contDiffAt_const.add hb)).div
    (((contDiffAt_const.mul hs).mul (hs.add contDiffAt_const)).mul
      ((hs.pow 2).add contDiffAt_const)) (by dsimp; positivity)

theorem smooth_d (c : ℝ) (ha : 0 < a) (hz : 0 ≤ z) (hr : k^2*z < 1) :
    ContDiffAt ℝ ∞ (d c k a) z :=
  (contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    (sub_pos.mpr hr).ne').add (smooth_j c ha hz)

def metric (c k a : ℝ) (p X Y : E) : ℝ :=
  ⟪X,Y⟫ + d c k a ⟪p,p⟫ * (⟪p,X⟫ * ⟪p,Y⟫) - j c a ⟪p,p⟫ * (⟪p,p⟫ * ⟪X,Y⟫)

@[simp] theorem origin (c k a : ℝ) (X Y : E) : metric c k a 0 X Y = ⟪X,Y⟫ := by simp [metric]

theorem symmetry (c k a : ℝ) (p X Y : E) : metric c k a p X Y = metric c k a p Y X := by
  rw [metric, metric, real_inner_comm X Y, mul_comm ⟪p,X⟫]

theorem smooth (c : ℝ) (ha : 0 < a) {p : E} (hr : k^2 * ⟪p,p⟫ < 1) (X Y : E) :
    ContDiffAt ℝ ∞ (fun z => metric c k a z X Y) p := by
  have hi : ContDiffAt ℝ ∞ (fun z : E => ⟪z,z⟫) p := contDiffAt_id.inner ℝ contDiffAt_id
  have hj := (smooth_j c ha (real_inner_self_nonneg (x := p))).comp (f := fun z => ⟪z,z⟫) p hi
  have hd := (smooth_d c ha real_inner_self_nonneg hr).comp (f := fun z => ⟪z,z⟫) p hi
  have hc (Z : E) : ContDiffAt ℝ ∞ (fun z => ⟪z,Z⟫) p :=
    contDiffAt_id.inner ℝ contDiffAt_const
  exact (contDiffAt_const.add (hd.mul ((hc X).mul (hc Y)))).sub (hj.mul (hi.mul contDiffAt_const))

theorem metric_pos (hc : 0 ≤ c) (hc' : c < 1) (ha : 0 < a) {p X : E}
    (hr : k^2 * ⟪p,p⟫ < 1) (hX : X ≠ 0) : 0 < metric c k a p X X := by
  have hz : 0 ≤ ⟪p,p⟫ := real_inner_self_nonneg
  have hd : 0 ≤ d c k a ⟪p,p⟫ :=
    add_nonneg (div_nonneg (sq_nonneg k) (sub_pos.mpr hr).le) (j_nonneg hc hc' a hz)
  have hX' : 0 < ⟪X,X⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hp := mul_pos (sq_pos_of_pos (b_pos hc hc' a hz)) hX'
  rw [← factor c ha hz] at hp
  unfold metric
  linarith only [hp, mul_nonneg hd (sq_nonneg ⟪p,X⟫)]

theorem x_deriv (hk : 0 < k) (s : ℝ) : HasDerivAt (x k) (cos (k*s)) s := by
  refine (((hasDerivAt_id' s).const_mul k).sin.div_const k).congr_deriv ?_
  field_simp

theorem x_identity (hk : 0 < k) (s : ℝ) :
    1 - k^2 * x k s ^ 2 = cos (k*s)^2 := by
  rw [x, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hk).ne']
  linarith [sin_sq_add_cos_sq (k*s)]

theorem warp (c k : ℝ) (ha : 0 < a) (s : ℝ) :
    w (F c) k a s = x k s * b c a (x k s ^ 2) := by
  have hq : q k a s = x k s / a := by rw [q, x, div_mul_eq_div_div]
  rw [w, F, CapProfile.f, hq, div_pow, b, u]
  ring_nf
  field_simp


/-- Cartesian velocity of an inward polar curve with speed components
m along the radius and X along the unit sphere at e. -/
def vel (k s : ℝ) (e : E) (m : ℝ) (X : E) : E :=
  (cos (k*s) * m) • e + x k s • X

theorem velocity (hk : 0 < k) {m : ℝ} {σ : ℝ → ℝ} {γ : ℝ → E} {X : E}
    (hσ : HasDerivAt σ m 0) (hγ : HasDerivAt γ X 0) :
    HasDerivAt (fun t => x k (σ t) • γ t) (vel k (σ 0) (γ 0) m X) 0 := by
  refine (((x_deriv hk (σ 0)).comp 0 hσ).fun_smul hγ).congr_deriv ?_
  rw [vel, add_comm, Function.comp_apply]

private theorem radial_unit (c : ℝ) (hk : 0 < k) (a : ℝ) (hs : cos (k*s) ≠ 0) :
    (1 + (d c k a (x k s ^ 2) - j c a (x k s ^ 2)) * x k s ^ 2) * cos (k*s)^2 = 1 := by
  rw [d, add_sub_cancel_right, x_identity hk]
  field_simp
  linarith only [x_identity hk s]

theorem polar (c : ℝ) (hk : 0 < k) (ha : 0 < a) (hs : cos (k*s) ≠ 0)
    {e X Y : E} (he : ‖e‖ = 1) (hx : ⟪e,X⟫ = 0) (hy : ⟪e,Y⟫ = 0) (m n : ℝ) :
    metric c k a (x k s • e) (vel k s e m X) (vel k s e n Y) =
      m*n + w (F c) k a s ^ 2 * ⟪X,Y⟫ := by
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hx' : ⟪X,e⟫ = 0 := (real_inner_comm _ _).trans hx
  have h0 : ⟪x k s • e, x k s • e⟫ = x k s ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, he', mul_one, sq]
  rw [metric, h0, warp c k ha]
  simp only [vel, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he', hx, hy, hx', mul_one, mul_zero, zero_add, add_zero]
  have hr := congrArg (fun z => m*n*z) (radial_unit c hk a hs)
  have ht := congrArg (fun z => x k s ^ 2 * ⟪X,Y⟫ * z) (factor c ha (sq_nonneg (x k s)))
  dsimp only at hr ht
  linarith only [hr, ht]

theorem both_poles (c : ℝ) (hk : 0 < k) (ha : 0 < a) (hs : cos (k*s) ≠ 0)
    {e X Y : E} (he : ‖e‖ = 1) (hx : ⟪e,X⟫ = 0) (hy : ⟪e,Y⟫ = 0) (m n : ℝ) :
    let G := metric c k a (x k s • e) (vel k s e m X) (vel k s e n Y)
    G = m*n + w (F c) k a s ^ 2 * ⟪X,Y⟫ ∧
    G = m*n + w (F c) k a (π/k-s) ^ 2 * ⟪X,Y⟫ := by
  rw [Sine.reverse _ hk a s]
  exact ⟨polar c hk ha hs he hx hy m n, polar c hk ha hs he hx hy m n⟩

/-! ## First and second Cartesian derivatives -/

def D (f : E → ℝ) (X p : E) := fderiv ℝ f p X

def DD (f : E → ℝ) (X Y : E) := D (D f Y) X 0

section Derivatives

variable {f g : E → ℝ} {p : E}

private lemma D_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q + g q) X p = D f X p + D g X p := by
  unfold D
  rw [fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

private lemma D_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q - g q) X p = D f X p - D g X p := by
  unfold D
  rw [fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

private lemma D_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (X : E) :
    D (fun q => f q * g q) X p = f p * D g X p + g p * D f X p := by
  unfold D
  rw [fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma diff (hf : ContDiffAt ℝ ∞ f p) : DifferentiableAt ℝ f p :=
  hf.differentiableAt (by simp)

private lemma nearby (hf : ContDiffAt ℝ ∞ f p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
    fun _ h => h.differentiableAt_one

private lemma diff_D (hf : ContDiffAt ℝ ∞ f p) (Y : E) : DifferentiableAt ℝ (D f Y) p :=
  diff ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)

private lemma D_congr (h : f =ᶠ[𝓝 p] g) (X : E) : D f X p = D g X p :=
  DFunLike.congr_fun h.fderiv_eq X

private lemma DD_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q + g q) X Y = DD f X Y + DD g X Y := by
  have h : D (fun q => f q + g q) Y =ᶠ[𝓝 0] fun q => D f Y q + D g Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_add h.1 h.2 Y
  exact (D_congr h X).trans (D_add (diff_D hf Y) (diff_D hg Y) X)

private lemma DD_sub (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q - g q) X Y = DD f X Y - DD g X Y := by
  have h : D (fun q => f q - g q) Y =ᶠ[𝓝 0] fun q => D f Y q - D g Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_sub h.1 h.2 Y
  exact (D_congr h X).trans (D_sub (diff_D hf Y) (diff_D hg Y) X)

private lemma DD_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (X Y : E) :
    DD (fun q => f q * g q) X Y =
      f 0 * DD g X Y + D g Y 0 * D f X 0 + (g 0 * DD f X Y + D f Y 0 * D g X 0) := by
  have h : D (fun q => f q * g q) Y =ᶠ[𝓝 0] fun q => f q * D g Y q + g q * D f Y q :=
    ((nearby hf).and (nearby hg)).mono fun _ h => D_mul h.1 h.2 Y
  apply (D_congr h X).trans
  rw [D_add ((diff hf).fun_mul (diff_D hg Y)) ((diff hg).fun_mul (diff_D hf Y)),
    D_mul (diff hf) (diff_D hg Y), D_mul (diff hg) (diff_D hf Y)]
  rfl

@[simp] private lemma D_const (t : ℝ) (X p : E) : D (fun _ => t) X p = 0 := by simp [D]
@[simp] private lemma DD_const (t : ℝ) (X Y : E) : DD (fun _ => t) X Y = 0 := by
  rw [DD, show D (fun _ => t) Y = fun _ => 0 from funext (D_const t Y), D_const]

def dot (X p : E) := ⟪p,X⟫

def sqNorm (p : E) := ⟪p,p⟫

private lemma dot_smooth (X p : E) : ContDiffAt ℝ ∞ (dot X) p :=
  contDiffAt_id.inner ℝ contDiffAt_const

private lemma sq_smooth (p : E) : ContDiffAt ℝ ∞ sqNorm p :=
  contDiffAt_id.inner ℝ contDiffAt_id

@[simp] private lemma D_dot (X V p : E) : D (dot X) V p = ⟪V,X⟫ := by
  unfold D dot
  rw [fderiv_inner_apply ℝ (differentiableAt_fun_id) (differentiableAt_const _)]
  simp

@[simp] private lemma D_sq (V p : E) : D sqNorm V p = 2 * ⟪p,V⟫ := by
  unfold D sqNorm
  rw [fderiv_inner_apply ℝ differentiableAt_fun_id differentiableAt_fun_id]
  simp [real_inner_comm V p, two_mul]

@[simp] private lemma DD_sq (U V : E) : DD sqNorm U V = 2 * ⟪U,V⟫ := by
  rw [DD, show D sqNorm V = fun p => 2 * dot V p from funext (D_sq V),
    D_mul (differentiableAt_const _) (diff (dot_smooth _ _))]
  simp

end Derivatives

private lemma smooth_d0 (c k : ℝ) (ha : 0 < a) :
    ContDiffAt ℝ ∞ (fun p : E => d c k a (sqNorm p)) 0 :=
  (smooth_d c ha (z := sqNorm (0:E)) (by simp [sqNorm]) (k := k) (by simp [sqNorm])).comp
    (f := sqNorm) 0 (sq_smooth _)

private lemma smooth_j0 (c : ℝ) (ha : 0 < a) :
    ContDiffAt ℝ ∞ (fun p : E => j c a (sqNorm p)) 0 :=
  (smooth_j c ha (z := sqNorm (0:E)) (by simp [sqNorm])).comp (f := sqNorm) 0 (sq_smooth _)

def entry (c k a : ℝ) (X Y p : E) := metric c k a p X Y

theorem normal (c k : ℝ) (ha : 0 < a) (U X Y : E) :
    D (entry c k a X Y) U 0 = 0 := by
  have hd := smooth_d0 (E := E) c k ha
  have hj := smooth_j0 (E := E) c ha
  have hx := dot_smooth X 0
  have hy := dot_smooth Y 0
  have hq := sq_smooth (0 : E)
  have h0 : ContDiffAt ℝ ∞ (fun _ : E => ⟪X,Y⟫) 0 := contDiffAt_const
  change D (fun p => ⟪X,Y⟫ + d c k a (sqNorm p) * (dot X p * dot Y p) -
      j c a (sqNorm p) * (sqNorm p * ⟪X,Y⟫)) U 0 = 0
  rw [D_sub (diff (h0.add (hd.mul (hx.mul hy)))) (diff (hj.mul (hq.mul h0))),
    D_add (diff h0) (diff (hd.mul (hx.mul hy))), D_mul (diff hd) (diff (hx.mul hy)),
    D_mul (diff hj) (diff (hq.mul h0)), D_mul (diff hx) (diff hy), D_mul (diff hq) (diff h0)]
  simp only [D_const, D_sq, D_dot, dot, sqNorm, inner_zero_left, zero_mul, mul_zero,
    add_zero, sub_zero]

theorem second (c k : ℝ) (ha : 0 < a) (U V X Y : E) :
    DD (entry c k a X Y) U V =
      d c k a 0 * (⟪U,X⟫*⟪V,Y⟫ + ⟪V,X⟫*⟪U,Y⟫) -
        2*j c a 0*⟪U,V⟫*⟪X,Y⟫ := by
  have hd := smooth_d0 (E := E) c k ha
  have hj := smooth_j0 (E := E) c ha
  have hx := dot_smooth X 0
  have hy := dot_smooth Y 0
  have hq := sq_smooth (0 : E)
  have h0 : ContDiffAt ℝ ∞ (fun _ : E => ⟪X,Y⟫) 0 := contDiffAt_const
  change DD (fun p => ⟪X,Y⟫ + d c k a (sqNorm p) * (dot X p * dot Y p) -
      j c a (sqNorm p) * (sqNorm p * ⟪X,Y⟫)) U V = _
  rw [DD_sub (h0.add (hd.mul (hx.mul hy))) (hj.mul (hq.mul h0)),
    DD_add h0 (hd.mul (hx.mul hy)), DD_mul hd (hx.mul hy),
    DD_mul hj (hq.mul h0), DD_mul hx hy, DD_mul hq h0]
  simp only [D_mul (diff hx) (diff hy), D_mul (diff hq) (diff h0)]
  simp only [DD_const, D_const, DD_sq, D_sq, D_dot, dot, sqNorm, inner_zero_left, zero_mul, mul_zero,
    add_zero, zero_add]
  ring

/-- First-kind Christoffel symbol for constant coordinate extensions. -/
def gamma (c k a : ℝ) (X Y Z p : E) :=
  (1/2 : ℝ) * (D (entry c k a Y Z) X p + D (entry c k a X Z) Y p -
    D (entry c k a X Y) Z p)

theorem gamma_zero (c k : ℝ) (ha : 0 < a) (X Y Z : E) :
    gamma c k a X Y Z 0 = 0 := by simp [gamma, normal c k ha]

theorem gamma_deriv (c k : ℝ) (ha : 0 < a) (U X Y Z : E) :
    D (gamma c k a X Y Z) U 0 =
      1/2 * (DD (entry c k a Y Z) U X + DD (entry c k a X Z) U Y -
        DD (entry c k a X Y) U Z) := by
  have hd (I J H : E) : DifferentiableAt ℝ (D (entry c k a I J) H) 0 :=
    diff_D (smooth c ha (k := k) (by simp) I J) H
  have h := ((hd Y Z X).fun_add (hd X Z Y)).fun_sub (hd X Y Z)
  unfold gamma
  rw [D_mul (differentiableAt_const _) h, D_const, mul_zero, add_zero,
    D_sub ((hd Y Z X).fun_add (hd X Z Y)) (hd X Y Z), D_add (hd Y Z X) (hd X Z Y)]
  rfl

/-- The coordinate curvature at the center. The quadratic Christoffel
terms vanish by gamma_zero, and differentiating the lowering metric
gives zero by normal. -/
def curvature (c k a : ℝ) (X Y Z W : E) :=
  D (gamma c k a Y Z W) X 0 - D (gamma c k a X Z W) Y 0

theorem curvature_formula (c k : ℝ) (ha : 0 < a) (X Y Z W : E) :
    curvature c k a X Y Z W = K c k a * (⟪X,W⟫*⟪Y,Z⟫ - ⟪X,Z⟫*⟪Y,W⟫) := by
  simp only [curvature, gamma_deriv c k ha, second c k ha, d, mul_zero, sub_zero, div_one,
    j_zero, K, real_inner_comm Y X, real_inner_comm Z X, real_inner_comm Z Y,
    real_inner_comm W X, real_inner_comm W Y, real_inner_comm W Z]
  ring

theorem sectional (c k : ℝ) (ha : 0 < a) {X Y : E}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (ho : ⟪X,Y⟫ = 0) :
    curvature c k a X Y Y X = k^2 + 3*(1-c)/(2*a^2) := by
  rw [curvature_formula c k ha, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, ho]
  simp [K]

theorem sectional_gt_one (hc : c < 1) (hk : 1 < k) (ha : 0 < a) {X Y : E}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (ho : ⟪X,Y⟫ = 0) :
    1 < curvature c k a X Y Y X := by
  rw [sectional c k ha hx hy ho]
  have hp := sub_pos.mpr hc
  exact lt_add_of_lt_of_nonneg (by nlinarith) (by positivity)

/-! ## Chart transitions and bilinearity -/

theorem add_left (c k a : ℝ) (p X Y Z : E) :
    metric c k a p (X+Y) Z = metric c k a p X Z + metric c k a p Y Z := by
  simp only [metric, inner_add_left, inner_add_right]
  ring

theorem smul_left (c k a t : ℝ) (p X Y : E) :
    metric c k a p (t • X) Y = t * metric c k a p X Y := by
  simp only [metric, real_inner_smul_left, real_inner_smul_right]
  ring

def toPolar (k : ℝ) (p : E) : ℝ × E := (arcsin (k * ‖p‖) / k, ‖p‖⁻¹ • p)

def fromPolar (k : ℝ) (y : ℝ × E) : E := x k y.1 • y.2

theorem smooth_fromPolar (k : ℝ) : ContDiff ℝ ∞ (fromPolar k : ℝ × E → E) := by
  unfold fromPolar x
  fun_prop

theorem smooth_toPolar (hk : 0 < k) {p : E} (hp : p ≠ 0) (hr : k * ‖p‖ < 1) :
    ContDiffAt ℝ ∞ (toPolar k) p := by
  have hlo : -1 < k * ‖p‖ := by
    have : 0 ≤ k * ‖p‖ := by positivity
    linarith
  have hn : cos (arcsin (k * ‖p‖)) ≠ 0 := by
    rw [cos_arcsin]
    exact (sqrt_pos.mpr (by nlinarith)).ne'
  have hd : ContDiffAt ℝ ∞ arcsin (k * ‖p‖) :=
    sinPartialHomeomorph.contDiffAt_symm_deriv hn ⟨hlo,hr⟩ (hasDerivAt_sin _)
      contDiff_sin.contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun q : E => ‖q‖) p := contDiffAt_id.norm ℝ hp
  have hc := hd.comp (f := fun q : E => k * ‖q‖) p (contDiffAt_const.mul hnorm)
  exact (hc.div_const k).prodMk ((hnorm.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_id)

theorem punctured_ball (hk : 0 < k) {p : E} (hp : p ≠ 0) (hr : k * ‖p‖ < 1) :
    0 < (toPolar k p).1 ∧ k*(toPolar k p).1 < π/2 ∧ ‖(toPolar k p).2‖ = 1 ∧
    fromPolar k (toPolar k p) = p := by
  have hp' := norm_pos_iff.mpr hp
  have h := mul_pos hk hp'
  simp only [fromPolar, x, toPolar, mul_div_cancel₀ _ hk.ne']
  rw [sin_arcsin (by linarith) hr.le, mul_div_cancel_left₀ _ hk.ne',
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp'),
    inv_mul_cancel₀ hp'.ne', smul_smul, mul_inv_cancel₀ hp'.ne', one_smul]
  exact ⟨div_pos (arcsin_pos.mpr h) hk, arcsin_lt_pi_div_two.mpr hr, rfl, rfl⟩

theorem inward_inverse (hk : 0 < k) (hs : 0 < s) (hs' : k*s < π/2)
    {e : E} (he : ‖e‖ = 1) :
    k * ‖fromPolar k (s,e)‖ < 1 ∧ toPolar k (fromPolar k (s,e)) = (s,e) := by
  have ht := mul_pos hk hs
  have hx := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hb : -(π/2) < k*s := by linarith [pi_pos]
  have hnorm : ‖fromPolar k (s,e)‖ = x k s := by
    change ‖x k s • e‖ = x k s
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, x, abs_of_pos (div_pos hx hk)]
  rw [toPolar, hnorm]
  change k * x k s < 1 ∧ (arcsin (k * x k s) / k, (x k s)⁻¹ • x k s • e) = (s,e)
  rw [x, mul_div_cancel₀ _ hk.ne', arcsin_sin hb.le hs'.le, mul_div_cancel_left₀ _ hk.ne',
    smul_smul, inv_mul_cancel₀ (div_pos hx hk).ne', one_smul]
  exact ⟨(mapsTo_sin_Ioo ⟨hb,hs'⟩).2, rfl⟩

#print axioms factor
#print axioms smooth
#print axioms metric_pos
#print axioms both_poles
#print axioms normal
#print axioms gamma_zero
#print axioms curvature_formula
#print axioms sectional_gt_one
#print axioms smooth_toPolar
#print axioms punctured_ball
#print axioms inward_inverse

end Diameter.PoleChart
