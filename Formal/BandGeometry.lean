import Formal.PlaneCoverage
import Formal.SliceChart

/-!
# Every plane in the moving and fixed coordinate metrics

Coordinates on the angular chart are chosen to be orthonormal at the
single reference point for the unscaled angular metric. They are kept
fixed while differentiating. No formula for the curvature of the warped
metric is assumed in these statements.
-/
noncomputable section
open Real Filter Topology CapProfile Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Band
open SliceChart

variable {κ K t₀ α c k a s : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : ℝ × E → Form E} {C : ℝ × E → Coeff E} {B : ℝ × E → Endo E}
  {x X Y : E} {w u : ℝ → ℝ}

def OnPlanes (H : ℝ × E → Form E) (C : ℝ × E → Coeff E) (B : ℝ × E → Endo E)
    (s : ℝ) (x : E) (w u : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ P : Submodule ℝ (ℝ × E), finrank ℝ P = 2 →
    ∃ U V : ℝ × E, Submodule.span ℝ {U,V} = P ∧
      (let g := metric (warp w u H) (s,x)
       g U U * g V V - (g U V)^2 = 1) ∧
      d < sectional (warp w u H) (pull u C) (shape w u B) (s,x) U V

/-- All inputs concern only the angular metric family at the point. -/
structure Angular (H : ℝ × E → Form E) (C : ℝ × E → Coeff E)
    (B : ℝ × E → Endo E) (x : E) (z κ K : ℝ) : Prop where
  regular : Regular H C B (z,x)
  normal : ∀ X Y, H (z,x) X Y = ⟪X,Y⟫
  lower : ∀ X Y : E, Orthonormal ℝ ![X,Y] → κ ≤ ⟪sliceCurvature C (z,x) X Y Y,X⟫
  shape : ‖B (z,x)‖ ≤ K
  time : ‖deriv (fun t => B (t,x)) z‖ ≤ K
  space : ∃ L : Coeff E, ‖L‖ ≤ K ∧ ∀ X Y, nabla C B (z,x) X Y = L X Y

theorem Settings.annulus [Nontrivial E] (hE : 1 < Module.rank ℝ E)
    (g : Settings κ K t₀ α c) (hk : 0 < k) (ha : 0 < a)
    (hs : k*a*finish α t₀ < 1/8) (ht : Sine.q k a s ∈ Set.Icc t₀ (finish α t₀))
    (data : Angular H C B x (motion k a α t₀ s) κ K) :
    OnPlanes H C B s x (Sine.w (Blend.F c) k a) (motion k a α t₀) (k^2) := by
  let f := Sine.w (Blend.F c) k a
  let u := motion k a α t₀
  have hw : ContDiffAt ℝ 2 f s := ((Sine.smooth (Blend.smooth_F c) k a).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hu : ContDiffAt ℝ 2 u s :=
    (motion_smooth α g.tpos (g.tpos.trans_le ht.1)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hp : 0 < f s := (g.bounds hk ha hs ht).wpos
  have hd : DifferentiableAt ℝ (fun t => B (t,x)) (u s) :=
    data.regular.dS.comp (u s) (differentiableAt_id.prodMk (differentiableAt_const x))
  obtain ⟨L, hL, hsp⟩ := data.space
  intro P hP
  obtain ⟨X,Y,b,d,hXY,hbd,hspan⟩ := adapted hE hp P hP
  refine ⟨(0,(f s)⁻¹ • X),(b,d • (f s)⁻¹ • Y), hspan,
    adapted_gram hp data.normal hXY hbd, ?_⟩
  rw [show d • (f s)⁻¹ • Y = (d/f s) • Y by rw [div_eq_mul_inv,mul_smul],
    data.regular.warped_sectional (u := u) hw hu hp data.normal hXY hbd,
    hsp,hsp]
  exact g.moving hk ha hs ht hd.hasDerivAt data.shape data.time hL
    (show ‖X‖ = 1 from hXY.1 0) (show ‖Y‖ = 1 from hXY.1 1) (data.lower X Y hXY) hbd

/-- One angular metric of curvature one. It can be a round pullback. -/
structure Round (H : ℝ × E → Form E) (C : ℝ × E → Coeff E)
    (B : ℝ × E → Endo E) (x : E) (z : ℝ) : Prop where
  regular : Regular H C B (z,x)
  normal : ∀ X Y, H (z,x) X Y = ⟪X,Y⟫
  value : ∀ X Y : E, Orthonormal ℝ ![X,Y] → ⟪sliceCurvature C (z,x) X Y Y,X⟫ = 1

theorem round_all (hE : 1 < Module.rank ℝ E) {z : ℝ}
    (data : Round H C B x z) (hw : ContDiff ℝ ∞ w)
    (hp : 0 < w s) (hr : 1 < -deriv (deriv w) s / w s)
    (ha : 1 < (1-(deriv w s)^2)/(w s)^2) :
    OnPlanes H C B s x w (fun _ => z) 1 := by
  have hw' : ContDiffAt ℝ 2 w s := (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hn := frozen_riccati (E := E) hp (hw.differentiable (by simp) s)
    ((contDiff_infty_iff_deriv.mp hw).2.differentiable (by simp) s)
  intro P hP
  obtain ⟨X,Y,b,d,hXY,hbd,hspan⟩ := adapted hE hp P hP
  refine ⟨(0,(w s)⁻¹ • X),(b,d • (w s)⁻¹ • Y), hspan,
    adapted_gram (u := fun _ => z) hp data.normal hXY hbd, ?_⟩
  rw [show d • (w s)⁻¹ • Y = (d/w s) • Y by rw [div_eq_mul_inv,mul_smul],
    data.regular.warped_sectional (u := fun _ => z) hw' contDiffAt_const hp data.normal hXY hbd,
    data.value X Y hXY]
  have hx : ‖X‖ = 1 := hXY.1 0
  have hy : ‖Y‖ = 1 := hXY.1 1
  have ho : ⟪X,Y⟫ = 0 := hXY.2 (show (0:Fin 2) ≠ 1 by decide)
  dsimp only at hn
  simp only [SliceChart.shape,deriv_const',zero_smul,add_zero,zero_div,zero_mul,mul_zero,hn,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx,hy,ho,one_pow,mul_one,show (0:ℝ)^2 = 0 by norm_num]
  exact round_tilt hp hr ha hbd

#print axioms Settings.annulus
#print axioms round_all
end Diameter.Band
