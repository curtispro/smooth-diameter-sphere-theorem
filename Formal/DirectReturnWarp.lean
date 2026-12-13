import Formal.DirectReturnArc
import Formal.QuotCheckSlice
import Formal.RoundCheck
import Formal.AngularKoszul

/-! # Curvature numerator on every plane of a rotationally symmetric metric -/
noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace
namespace Diameter.DirectReturn
open SliceChart
set_option maxHeartbeats 2900000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : ℝ × V → Form V} {C : ℝ × V → Coeff V} {S : ℝ × V → Endo V} {p : ℝ × V}

private theorem gamma_d (h : Regular G C S p) (U X Y : ℝ × V) :
    fderiv ℝ (fun q => gamma G C S q X Y) p U =
    (-(G p (fderiv ℝ S p U X.2) Y.2 + fderiv ℝ G p U (S p X.2) Y.2),
     fderiv ℝ C p U X.2 Y.2 + X.1 • fderiv ℝ S p U Y.2 + Y.1 • fderiv ℝ S p U X.2) := by
  have hG := (h.smooth.differentiableAt one_le_two).hasFDerivAt
  have HX := hasFDerivAt_const X.2 p (𝕜 := ℝ)
  have HY := hasFDerivAt_const Y.2 p (𝕜 := ℝ)
  have hSX := h.dS.hasFDerivAt.clm_apply HX
  have hSY := h.dS.hasFDerivAt.clm_apply HY
  have hfst := ((hG.clm_apply hSX).clm_apply HY).fun_neg
  have hsnd := (((h.dC.hasFDerivAt.clm_apply HX).clm_apply HY).fun_add
    (hSY.fun_const_smul X.1)).fun_add (hSX.fun_const_smul Y.1)
  unfold gamma
  rw [(hfst.prodMk hsnd).fderiv]
  simp

def radialGram (X Y : ℝ × V) := ⟪X.1 • Y.2 - Y.1 • X.2,X.1 • Y.2 - Y.1 • X.2⟫
def angularGram (X Y : ℝ × V) := ⟪X.2,X.2⟫ * ⟪Y.2,Y.2⟫ - ⟪X.2,Y.2⟫^2

private theorem full (hr : Regular G C S p) {r k d : ℝ}
    (hG : ∀ X Y, G p X Y = r^2 * ⟪X,Y⟫)
    (hS : ∀ U, S p U = k • U)
    (dS : ∀ U X, fderiv ℝ S p U X = (U.1*d) • X)
    (dC : ∀ U, fderiv ℝ C p U = fderiv ℝ C p (0,U.2))
    (hR : ∀ X Y, ⟪sliceCurvature C p X Y Y,X⟫ = ⟪X,X⟫*⟪Y,Y⟫-⟪X,Y⟫^2)
    (X Y : ℝ × V) :
    R G C S p X Y Y X = -r^2*(d+k^2)*radialGram X Y +
      r^2*(1-r^2*k^2)*angularGram X Y := by
  have dG (U : ℝ × V) (A B : V) :
      fderiv ℝ G p U A B = U.1 * (2*G p (S p A) B) +
        (G p (C p U.2 A) B + G p A (C p U.2 B)) := by
    have he : fderiv ℝ G p U = U.1 • fderiv ℝ G p (1,0) + fderiv ℝ G p (0,U.2) := by
      rw [← map_smul,← map_add]
      simp
    rw [he]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      hr.spatial.self_of_nhds,hr.normal.self_of_nhds]
  have hc := hR X.2 Y.2
  simp only [sliceCurvature,inner_sub_left,inner_add_left] at hc
  simp only [R,metric,curvature,gamma_d hr,dG]
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,gamma,dS,dC X,dC Y,hG,hS,map_smul,map_add,
    smul_eq_mul,ContinuousLinearMap.smul_apply,radialGram,angularGram,
    inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hr.torsion.self_of_nhds Y.2 X.2,real_inner_comm X.2 Y.2,
    real_inner_comm (C p X.2 Y.2) Y.2,real_inner_comm (C p Y.2 Y.2) X.2]
  linarith only [congrArg (fun t => r^2*t) hc]

variable {w : ℝ → ℝ} {s : ℝ}
private theorem special (h : Regular G C S (0,0)) (hw : ContDiff ℝ ∞ w) (hp : 0 < w s)
    (hn : ∀ X Y, G (0,0) X Y = ⟪X,Y⟫)
    (hR : ∀ X Y, ⟪sliceCurvature C (0,0) X Y Y,X⟫ = ⟪X,X⟫*⟪Y,Y⟫-⟪X,Y⟫^2)
    (X Y : ℝ × V) :
    R (warp w (fun _ => 0) G) (pull (fun _ => 0) C) (shape w (fun _ => 0) S)
      (s,0) X Y Y X = (-deriv (deriv w) s * w s)*radialGram X Y +
      ((1-deriv w s^2)*w s^2)*angularGram X Y := by
  have hu : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) s := contDiffAt_const
  have hw' : ContDiffAt ℝ 2 w s := hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hr := h.warped (u := fun _ => 0) hw' hu hp
  let d := (deriv (deriv w) s*w s - deriv w s * deriv w s)/w s^2
  have hd : HasDerivAt (fun t => deriv w t / w t) d s :=
    ((contDiff_infty_iff_deriv.mp hw).2.differentiable (by simp) s).hasDerivAt.div
      (hw.differentiable (by simp) s).hasDerivAt hp.ne'
  have hsh : shape w (fun _ => 0) S =
      fun p => (deriv w p.1 / w p.1) • (1 : Endo V) := by ext; simp [shape]
  have hDS (U : ℝ × V) (A : V) :
      fderiv ℝ (shape w (fun _ => 0) S) (s,0) U A = (U.1*d) • A := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt (x := (s,0))
    have ha := hd.hasFDerivAt.comp (s,(0:V)) hf
    have he := ha.smul_const (1 : Endo V)
    rw [hsh]
    have e : fderiv ℝ (fun p : ℝ × V => (deriv w p.1 / w p.1) • (1 : Endo V)) (s,0) = _ :=
      he.fderiv
    rw [e]
    simp
  have hDC (U : ℝ × V) : fderiv ℝ (pull (fun _ => 0) C) (s,0) U =
      fderiv ℝ (pull (fun _ => 0) C) (s,0) (0,U.2) := by
    have hf := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt (x := (s,0))
    have hv := (hasFDerivAt_const (0:ℝ) (s,(0:V)) (𝕜 := ℝ)).prodMk hf
    have hc := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := C) (x := ((0:ℝ),(0:V))) h.dC
    have he := hc.comp (s,(0:V)) hv
    rw [show fderiv ℝ (pull (fun _ => 0) C) (s,(0:V)) = _ from he.fderiv]
    simp
  have eh (A B : V) : ⟪sliceCurvature (pull (fun _ => 0) C) (s,0) A B B,A⟫ =
      ⟪A,A⟫*⟪B,B⟫-⟪A,B⟫^2 := by
    rw [h.pull_curvature (u := fun _ => 0) hu]
    exact hR _ _
  rw [full hr (r := w s) (k := deriv w s / w s) (d := d)
    (fun A B => by simp [warp,hn]) (fun A => by simp [shape]) hDS hDC eh]
  unfold d
  field_simp
  ring


open QuotCheck (MetricNear block sec gram)
private theorem angular_nonneg (X Y : ℝ × V) : 0 ≤ angularGram X Y := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm X.2 Y.2) 2
  rw [sq_abs,mul_pow] at hs
  rw [angularGram,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr hs

theorem positive_warp [FiniteDimensional ℝ V]
    (h : Regular G C S (0,0)) (hw : ContDiff ℝ ∞ w) (hi : Return.Interior w s)
    (hn : ∀ X Y, G (0,0) X Y = ⟪X,Y⟫)
    (hR : ∀ X Y, ⟪sliceCurvature C (0,0) X Y Y,X⟫ = ⟪X,X⟫*⟪Y,Y⟫-⟪X,Y⟫^2)
    (hm : MetricNear (block (warp w (fun _ => 0) G)) (s,0))
    (X Y : ℝ × V) (hg : 0 < gram (block (warp w (fun _ => 0) G)) (s,0) X Y) :
    0 < sec (block (warp w (fun _ => 0) G)) (s,0) X Y := by
  have hw' : ContDiffAt ℝ 2 w s :=
    hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hr := h.warped (u := fun _ => 0) hw' contDiffAt_const hi.1
  rw [← QuotCheck.slice_eq hr hm, sectional]
  apply div_pos _ hg
  rw [special h hw hi.1 hn hR]
  have he : gram (block (warp w (fun _ => 0) G)) (s,0) X Y =
      w s ^ 2 * radialGram X Y + w s ^ 4 * angularGram X Y := by
    simp only [gram,QuotCheck.block_apply,metric,warp,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hn,radialGram,angularGram,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm X.2 Y.2]
    ring
  rw [he] at hg
  have hp := hi.1
  have ha : 0 < 1 - deriv w s ^ 2 := by
    nlinarith [(abs_lt.mp hi.2.2).1,(abs_lt.mp hi.2.2).2]
  have hb : 0 < -deriv (deriv w) s := neg_pos.mpr hi.2.1
  have hx : 0 ≤ radialGram X Y := real_inner_self_nonneg
  have hy := angular_nonneg X Y
  rcases hx.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,zero_add] at hg ⊢
    have hv := pos_of_mul_pos_right hg (by positivity)
    positivity
  · positivity

#print axioms special
#print axioms positive_warp
end Diameter.DirectReturn
