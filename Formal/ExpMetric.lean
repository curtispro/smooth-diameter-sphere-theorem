import Formal.ExpSphere
import Formal.DirectMetric
import Formal.EndCheckMatching
import Formal.QuotCheckAtlas

/-! # Reading an interpolated tensor in smooth normal sphere coordinates -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.ExpSphere
open EndCheck Stereo TwistMark TwistMetric
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Space} {b s u : ℝ} {f : ℝ → ℝ} {B : Base} {i : V →L[ℝ] Space} {y : V}

lemma mixed {R X : Space} {j : ℝ} (M : Space →L[ℝ] Space)
    (h : M (b • R) = R) (k : M (j • X) = s • X) (u c : ℝ) :
    (1-u) • M (c • (b • R) + j • X) + u • (c • (b • R) + j • X) =
    (Affine.speed b u * c) • R + ((1-u)*s+u*j) • X := by
  rw [map_add,map_smul M c,h,k]
  unfold Affine.speed
  module

lemma normi (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫) (hy : ‖y‖ = 1) : ‖i y‖ = 1 := by
  have hh := hi y y
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hy,one_pow] at hh
  nlinarith [norm_nonneg (i y)]

def Local (B : Base) (P : Space) (b : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∀ Y X : Space, ‖Y‖ = 1 → ⟪P,Y⟫ = 0 → ⟪P,X⟫ = 0 → ⟪Y,X⟫ = 0 →
    B.W (point P Y b s) (b • rad P Y b s) = rad P Y b s ∧
    B.W (point P Y b s) (sin (b*s) • X) = f s • X

lemma push (hp : ∀ U, ⟪P,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫)
    (hy : ‖y‖ = 1) (hs : 0 < s) (h : Local B P b f s) (u c : ℝ)
    (X : V) (hx : ⟪y,X⟫ = 0) :
    linearFrame B u (chart P i b (s • y))
      (fderiv ℝ (chart P i b) (s • y) (c • y + s • X)) =
    (Affine.speed b u * c) • rad P (i y) b s + ((1-u)*f s+u*sin (b*s)) • i X := by
  obtain ⟨ha,hb⟩ := h _ _ (normi hi hy) (hp y) (hp X) ((hi y X).trans hx)
  rw [on_ray P i b hy hs.le,map_add,map_smul,radial P i b hy hs,angular P i b hy hx hs]
  exact mixed _ ha hb u c

lemma rad_cross (hp : ∀ U, ⟪P,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫)
    {X : V} (hx : ⟪y,X⟫ = 0) (b s : ℝ) : ⟪rad P (i y) b s,i X⟫ = 0 := by
  rw [rad,inner_add_left,real_inner_smul_left,real_inner_smul_left,hp,hi,hx,mul_zero,mul_zero,add_zero]

lemma dot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R X Y : E}
    (hr : ⟪R,R⟫ = 1) (hx : ⟪R,X⟫ = 0) (hy : ⟪R,Y⟫ = 0) (a c d j : ℝ) :
    ⟪(a*c) • R + j • X,(a*d) • R + j • Y⟫ = a^2*(c*d)+j^2*⟪X,Y⟫ := by
  have hx' : ⟪X,R⟫ = 0 := (real_inner_comm R X).trans hx
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hr,hx',hy]
  ring

lemma on_ball (hP : ‖P‖ = 1) (hp : ∀ U, ⟪P,i U⟫ = 0) (hi : ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫)
    (hy : ‖y‖ = 1) (hs : 0 < s) (h : Local B P b f s) (hu : u ∈ Icc (0:ℝ) 1)
    (hf : ContDiff ℝ ∞ f) (ho : Return.Pole f) (hb : 0 < b) :
    QuotCheck.tensorCoord (direct B u) (chart P i b) (s • y) = Affine.fixed f b u (s • y) := by
  ext U W
  obtain ⟨c,X,hx,rfl⟩ := ExpSphere.split hy hs U
  obtain ⟨d,Y,hy',rfl⟩ := ExpSphere.split hy hs W
  rw [Affine.fixed_polar hf ho hb hu hs.le hy hx hy']
  simp only [QuotCheck.tensorCoord,ContinuousLinearMap.bilinearComp_apply,direct_apply,
    push hp hi hy hs h u c X hx,push hp hi hy hs h u d Y hy']
  rw [dot (rad_sq b hP (normi hi hy) (hp _) s) (rad_cross hp hi hx b s)
    (rad_cross hp hi hy' b s),hi]

end Diameter.ExpSphere
