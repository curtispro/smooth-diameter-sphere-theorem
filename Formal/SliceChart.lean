import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Formal.Planes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module

/-!
# Curvature in the product chart ds² + G(s,x)

The angular coefficients G can depend on every coordinate. The only
connection data are two solutions of the *first* derivative equations for
G, the slice connection C and the shape endomorphism S. We verify the
Levi-Civita identities, differentiate the resulting Christoffel map, and
compute the curvature on an arbitrary adapted plane. The interchange of
the two mixed terms is a consequence of the symmetry of the second
Fréchet derivative of G.
-/

noncomputable section
open Filter Topology
namespace Diameter.SliceChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ
abbrev Coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E
abbrev Endo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

local notation "N" => ((1,0) : (ℝ × E))
variable {G : (ℝ × E) → Form E} {C : (ℝ × E) → Coeff E} {S : (ℝ × E) → Endo E} {p : (ℝ × E)}

/-- Polar chart equations, in the original radial variable. In finite
dimension the two first derivative equations determine C and S uniquely. -/
structure Regular (G : (ℝ × E) → Form E) (C : (ℝ × E) → Coeff E) (S : (ℝ × E) → Endo E) (p : (ℝ × E)) : Prop where
  smooth : ContDiffAt ℝ 2 G p
  dC : DifferentiableAt ℝ C p
  dS : DifferentiableAt ℝ S p
  pos : ∀ X, X ≠ 0 → 0 < G p X X
  symm : ∀ᶠ q in 𝓝 p, ∀ X Y, G q X Y = G q Y X
  torsion : ∀ᶠ q in 𝓝 p, ∀ X Y, C q X Y = C q Y X
  spatial : ∀ᶠ q in 𝓝 p, ∀ X Y Z, fderiv ℝ G q (0,X) Y Z =
    G q (C q X Y) Z + G q Y (C q X Z)
  normal : ∀ᶠ q in 𝓝 p, ∀ X Y, fderiv ℝ G q N X Y = 2 * G q (S q X) Y

def metric (G : (ℝ × E) → Form E) (p X Y : (ℝ × E)) := X.1 * Y.1 + G p X.2 Y.2

def gamma (G : (ℝ × E) → Form E) (C : (ℝ × E) → Coeff E) (S : (ℝ × E) → Endo E) (p X Y : (ℝ × E)) : (ℝ × E) :=
  (-G p (S p X.2) Y.2, C p X.2 Y.2 + X.1 • S p Y.2 + Y.1 • S p X.2)

/-- Curvature convention on commuting constant coordinate extensions. -/
def curvature (G : (ℝ × E) → Form E) (C : (ℝ × E) → Coeff E) (S : (ℝ × E) → Endo E)
    (p X Y Z : (ℝ × E)) : (ℝ × E) :=
  fderiv ℝ (fun q => gamma G C S q Y Z) p X + gamma G C S p X (gamma G C S p Y Z) -
  (fderiv ℝ (fun q => gamma G C S q X Z) p Y + gamma G C S p Y (gamma G C S p X Z))

def R (G : (ℝ × E) → Form E) (C : (ℝ × E) → Coeff E) (S : (ℝ × E) → Endo E) (p X Y Z W : (ℝ × E)) : ℝ :=
  metric G p (curvature G C S p X Y Z) W

def sliceCurvature (C : (ℝ × E) → Coeff E) (p : (ℝ × E)) (X Y Z : E) : E :=
  fderiv ℝ C p (0,X) Y Z + C p X (C p Y Z) -
  (fderiv ℝ C p (0,Y) X Z + C p Y (C p X Z))

def nabla (C : (ℝ × E) → Coeff E) (S : (ℝ × E) → Endo E) (p : (ℝ × E)) (X Y : E) : E :=
  fderiv ℝ S p (0,X) Y + C p X (S p Y) - S p (C p X Y)

def ric (S : (ℝ × E) → Endo E) (p : (ℝ × E)) (X : E) : E :=
  -fderiv ℝ S p N X - S p (S p X)

namespace Regular
variable (h : Regular G C S p)
include h

theorem self_adjoint (X Y : E) : G p (S p X) Y = G p (S p Y) X := by
  have hG := (h.smooth.differentiableAt one_le_two).hasFDerivAt
  have hd (U V : E) := (hG.clm_apply (hasFDerivAt_const U p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const V p (𝕜 := ℝ))
  have he : (fun q => G q X Y) =ᶠ[𝓝 p] (fun q => G q Y X) :=
    h.symm.mono fun _ hs => hs X Y
  have he' := congrArg (fun T : (ℝ × E) →L[ℝ] ℝ => T N) he.fderiv_eq
  rw [(hd X Y).fderiv, (hd Y X).fderiv] at he'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    h.normal.self_of_nhds] at he'
  linarith

theorem torsion_free (X Y : (ℝ × E)) : gamma G C S p X Y = gamma G C S p Y X := by
  simp only [gamma, h.self_adjoint X.2 Y.2, h.torsion.self_of_nhds X.2 Y.2, add_right_comm]

theorem compatibility (X Y Z : (ℝ × E)) :
    fderiv ℝ (fun q => metric G q Y Z) p X =
      metric G p (gamma G C S p X Y) Z + metric G p Y (gamma G C S p X Z) := by
  have hG := (h.smooth.differentiableAt one_le_two).hasFDerivAt
  have hd := ((hG.clm_apply (hasFDerivAt_const Y.2 p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z.2 p (𝕜 := ℝ))).const_add (Y.1 * Z.1)
  have split : fderiv ℝ G p X = X.1 • fderiv ℝ G p N + fderiv ℝ G p (0,X.2) := by
    rw [← map_smul, ← map_add]
    simp
  unfold metric
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    split, ContinuousLinearMap.smul_apply, smul_eq_mul,
    h.normal.self_of_nhds, h.spatial.self_of_nhds, gamma, map_add, map_smul,
    h.symm.self_of_nhds Y.2 (S p X.2), h.symm.self_of_nhds Y.2 (S p Z.2),
    h.self_adjoint Z.2 Y.2]
  ring

private theorem gamma_deriv (U X Y : ℝ × E) :
    (fderiv ℝ (fun q => gamma G C S q X Y) p U).2 =
      fderiv ℝ C p U X.2 Y.2 + X.1 • fderiv ℝ S p U Y.2 + Y.1 • fderiv ℝ S p U X.2 := by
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

private theorem cross_deriv (X Y : E) :
    G p (fderiv ℝ C p N X Y) X = G p (nabla C S p Y X) X := by
  have hG := (h.smooth.differentiableAt one_le_two).hasFDerivAt
  have hG' := ((h.smooth.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl).hasFDerivAt
  have HX := hasFDerivAt_const X p (𝕜 := ℝ)
  have HY := hasFDerivAt_const Y p (𝕜 := ℝ)
  have hd (T : ℝ × E) := ((hG'.clm_apply (hasFDerivAt_const T p (𝕜 := ℝ))).clm_apply HX).clm_apply HX
  have he : (fun q => fderiv ℝ G q (0,Y) X X) =ᶠ[𝓝 p] (fun q => (2:ℝ) • G q (C q X Y) X) := by
    filter_upwards [h.spatial, h.symm, h.torsion] with q hq hs ht
    rw [hq, hs X _, ht Y X, smul_eq_mul, two_mul]
  have he' : (fun q => fderiv ℝ G q N X X) =ᶠ[𝓝 p] (fun q => (2:ℝ) • G q (S q X) X) := by
    filter_upwards [h.normal] with q hq
    rw [hq, smul_eq_mul]
  have hc := congrArg (fun T : (ℝ × E) →L[ℝ] ℝ => T N) he.fderiv_eq
  have hs := congrArg (fun T : (ℝ × E) →L[ℝ] ℝ => T (0,Y)) he'.fderiv_eq
  rw [(hd (0,Y)).fderiv,
    (((hG.clm_apply ((h.dC.hasFDerivAt.clm_apply HX).clm_apply HY)).clm_apply HX).fun_const_smul
      (2:ℝ)).fderiv] at hc
  rw [(hd N).fderiv, (((hG.clm_apply (h.dS.hasFDerivAt.clm_apply HX)).clm_apply HX).fun_const_smul
      (2:ℝ)).fderiv] at hs
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.smul_apply, smul_eq_mul, h.normal.self_of_nhds,
    h.spatial.self_of_nhds] at hc hs
  have hsym := (h.smooth.isSymmSndFDerivAt (by simp)).eq N (0,Y)
  rw [hsym, h.torsion.self_of_nhds X Y, h.self_adjoint (C p Y X) X] at hc
  simp only [nabla, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, h.self_adjoint (C p Y X) X]
  linarith only [hc, hs]

set_option maxHeartbeats 1000000 in
/-- One computation covers all four components without invoking a
curvature symmetry or a sectional formula. -/
theorem entries (X Y : E) (a b c d : ℝ) :
    R G C S p (0,X) (a,b • Y) (c,d • Y) (0,X) =
      a*c * G p (ric S p X) X +
      (a*d+b*c) * G p (nabla C S p X Y - nabla C S p Y X) X +
      b*d * (G p (sliceCurvature C p X Y Y) X -
        G p (S p X) X * G p (S p Y) Y + (G p (S p X) Y)^2) := by
  have split : (a,b • Y) = a • N + b • ((0,Y) : ℝ × E) := by simp [Prod.smul_mk]
  have hC : fderiv ℝ C p (a,b • Y) = a • fderiv ℝ C p N + b • fderiv ℝ C p (0,Y) := by
    rw [split, map_add, map_smul, map_smul]
  have hS : fderiv ℝ S p (a,b • Y) = a • fderiv ℝ S p N + b • fderiv ℝ S p (0,Y) := by
    rw [split, map_add, map_smul, map_smul]
  simp only [R, metric, curvature, mul_zero, zero_add, Prod.snd_sub, Prod.snd_add,
    h.gamma_deriv]
  simp only [gamma, hC, hS, map_add, map_smul, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul,
    zero_smul, add_zero, h.cross_deriv, nabla, ric, sliceCurvature, map_neg,
    ContinuousLinearMap.neg_apply, h.torsion.self_of_nhds Y X, h.self_adjoint Y X]
  ring

end Regular

/-- Sectional curvature of a spanning pair in the product chart. -/
def sectional (G : ℝ × E → Form E) (C : ℝ × E → Coeff E) (S : ℝ × E → Endo E)
    (p X Y : ℝ × E) : ℝ :=
  R G C S p X Y Y X /
    (metric G p X X * metric G p Y Y - (metric G p X Y)^2)

def pull {F : Type*} (u : ℝ → ℝ) (J : ℝ × E → F) (p : ℝ × E) := J (u p.1,p.2)

def warp (w u : ℝ → ℝ) (H : ℝ × E → Form E) (p : ℝ × E) : Form E :=
  w p.1 ^ 2 • H (u p.1,p.2)

def shape (w u : ℝ → ℝ) (B : ℝ × E → Endo E) (p : ℝ × E) : Endo E :=
  (deriv w p.1 / w p.1) • (1 : Endo E) + deriv u p.1 • B (u p.1,p.2)

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℝ × E → F}
    {s : ℝ} {x : E} {w u : ℝ → ℝ} {H : ℝ × E → Form E} {B : ℝ × E → Endo E}

private theorem directional (hd : DifferentiableAt ℝ J (s,x)) (X : E) :
    fderiv ℝ J (s,x) (0,X) = fderiv ℝ (fun y => J (s,y)) x X := by
  have he := hd.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [show fderiv ℝ (fun y => J (s,y)) x = _ from he.fderiv]
  simp

private theorem radial (hd : DifferentiableAt ℝ J (s,x)) :
    fderiv ℝ J (s,x) N = deriv (fun t => J (t,x)) s := by
  exact (hd.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).deriv.symm

private theorem dderiv (hw : ContDiffAt ℝ 2 w s) : DifferentiableAt ℝ (deriv w) s := by
  have hd := (hw.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  exact hd.clm_apply (differentiableAt_const (1:ℝ))

private theorem pull_smooth (hu : ContDiffAt ℝ 2 u s) :
    ContDiffAt ℝ 2 (fun q : ℝ × E => (u q.1, q.2)) (s,x) :=
  (hu.comp (s,x) contDiffAt_fst).prodMk contDiffAt_snd

private theorem warp_smooth (hw : ContDiffAt ℝ 2 w s) (hu : ContDiffAt ℝ 2 u s)
    (hh : ContDiffAt ℝ 2 H (u s,x)) :
    ContDiffAt ℝ 2 (warp w u H) (s,x) :=
  ((hw.comp (s,x) contDiffAt_fst).pow 2).smul (hh.comp (s,x) (pull_smooth hu))

private theorem shape_diff (hw : ContDiffAt ℝ 2 w s) (hu : ContDiffAt ℝ 2 u s)
    (hp : 0 < w s) (hb : DifferentiableAt ℝ B (u s,x)) :
    DifferentiableAt ℝ (shape w u B) (s,x) := by
  have hd := (dderiv hw).div (hw.differentiableAt one_le_two) hp.ne'
  exact ((hd.comp (s,x) differentiableAt_fst).smul (differentiableAt_const _)).add
    (((dderiv hu).comp (s,x) differentiableAt_fst).smul (hb.comp
      (s,x) ((pull_smooth hu).differentiableAt one_le_two)))

private theorem warp_radial (hw : ContDiffAt ℝ 2 w s) (hu : ContDiffAt ℝ 2 u s)
    (hh : ContDiffAt ℝ 2 H (u s,x)) :
    fderiv ℝ (warp w u H) (s,x) N =
      (2*w s*deriv w s) • H (u s,x) + (w s)^2 •
        (deriv u s • fderiv ℝ H (u s,x) N) := by
  rw [radial ((warp_smooth hw hu hh).differentiableAt one_le_two)]
  have hw' := (hw.differentiableAt one_le_two).hasDerivAt.pow 2
  have hu' := (hu.differentiableAt one_le_two).hasDerivAt.prodMk (hasDerivAt_const s x)
  have hh' := (hh.differentiableAt one_le_two).hasFDerivAt.comp_hasDerivAt s hu'
  rw [show deriv (fun t => warp w u H (t,x)) s = _ from (hw'.smul hh').deriv]
  simp [← map_smul, Prod.smul_mk, add_comm]

private theorem angular_smul (hd : DifferentiableAt ℝ J (s,x)) (r : ℝ) (X : E) :
    fderiv ℝ (fun y => r • J (s,y)) x X = r • fderiv ℝ J (s,x) (0,X) := by
  have h₁ : DifferentiableAt ℝ (fun y => J (s,y)) x := hd.comp x
    ((differentiableAt_const s).prodMk (differentiableAt_id (𝕜 := ℝ)))
  rw [directional hd, fderiv_fun_const_smul h₁ r]
  rfl

private theorem warp_spatial (hw : ContDiffAt ℝ 2 w s) (hu : ContDiffAt ℝ 2 u s)
    (hh : ContDiffAt ℝ 2 H (u s,x)) (X : E) :
    fderiv ℝ (warp w u H) (s,x) (0,X) = (w s)^2 • fderiv ℝ H (u s,x) (0,X) := by
  rw [directional (J := warp w u H) (F := Form E)
    ((warp_smooth hw hu hh).differentiableAt one_le_two)]
  exact angular_smul (J := H) (F := Form E) (hh.differentiableAt one_le_two) (w s ^ 2) X

/-- A family H of slice metrics, its angular connection C, and its
parameter variation B give the required first derivatives for the
arclength metric with arbitrary warping and arbitrary clock. -/
theorem Regular.warped (h : Regular H C B (u s,x)) (hw : ContDiffAt ℝ 2 w s)
    (hu : ContDiffAt ℝ 2 u s) (hp : 0 < w s) :
    Regular (warp w u H) (pull u C) (shape w u B) (s,x) := by
  have hφ : Tendsto (fun q : ℝ × E => (u q.1,q.2)) (𝓝 (s,x)) (𝓝 (u s,x)) :=
    (pull_smooth hu).continuousAt
  have hF : Tendsto Prod.fst (𝓝 (s,x)) (𝓝 s) := continuousAt_fst
  have h₀ := hF.eventually (hw.eventually (by simp))
  have h₁ := hF.eventually (hu.eventually (by simp))
  have h₂ := hφ.eventually (h.smooth.eventually (by simp))
  have h₃ := hF.eventually (hw.continuousAt.eventually (lt_mem_nhds hp))
  refine ⟨warp_smooth hw hu h.smooth, h.dC.comp (g := C) (s,x)
    ((pull_smooth hu).differentiableAt one_le_two), shape_diff hw hu hp h.dS,
    ?_, ?_, hφ.eventually h.torsion, ?_, ?_⟩
  · intro X hx
    exact mul_pos (sq_pos_of_pos hp) (h.pos X hx)
  · filter_upwards [hφ.eventually h.symm] with q hq
    intro X Y
    exact congrArg (fun z : ℝ => w q.1 ^ 2 * z) (hq X Y)
  · filter_upwards [h₀, h₁, h₂, hφ.eventually h.spatial] with q hw' hu' hh' hq
    intro X Y Z
    rw [warp_spatial hw' hu' hh' X]
    simp only [warp, pull, ContinuousLinearMap.smul_apply, smul_eq_mul, hq, mul_add]
  · filter_upwards [h₀, h₁, h₂, h₃, hφ.eventually h.normal] with q hw' hu' hh' hpos hq
    intro X Y
    rw [warp_radial hw' hu' hh']
    have hn : w q.1 ≠ 0 := ne_of_gt hpos
    simp only [shape, warp, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, smul_eq_mul, hq]
    field_simp

set_option maxHeartbeats 600000 in
theorem Regular.pull_curvature (h : Regular H C B (u s,x)) (hu : ContDiffAt ℝ 2 u s)
    (X Y Z : E) : sliceCurvature (pull u C) (s,x) X Y Z = sliceCurvature C (u s,x) X Y Z := by
  have hd : DifferentiableAt ℝ (pull u C) (s,x) :=
    h.dC.comp (g := C) (s,x) ((pull_smooth hu).differentiableAt one_le_two)
  unfold sliceCurvature
  rw [directional (J := pull u C) (F := Coeff E) hd X, directional (J := pull u C) (F := Coeff E) hd Y,
    directional (J := C) (F := Coeff E) h.dC X, directional (J := C) (F := Coeff E) h.dC Y]
  rfl

theorem Regular.nabla_shape (h : Regular H C B (u s,x)) (hw : ContDiffAt ℝ 2 w s)
    (hu : ContDiffAt ℝ 2 u s) (hp : 0 < w s) (X Y : E) :
    nabla (pull u C) (shape w u B) (s,x) X Y = deriv u s • nabla C B (u s,x) X Y := by
  have hd : DifferentiableAt ℝ (fun y => B (u s,y)) x := h.dS.comp x
    ((differentiableAt_const (u s)).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have he := (hd.hasFDerivAt.fun_const_smul (deriv u s)).const_add
    ((deriv w s / w s) • (1 : Endo E))
  unfold nabla
  rw [directional (shape_diff hw hu hp h.dS), directional h.dS,
    show fderiv ℝ (fun y => shape w u B (s,y)) x = _ from he.fderiv]
  simp only [shape, pull, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, map_add, map_smul]
  module

theorem Regular.warped_ric (h : Regular H C B (u s,x)) (hw : ContDiffAt ℝ 2 w s)
    (hu : ContDiffAt ℝ 2 u s) (hp : 0 < w s) (X : E) :
    ric (shape w u B) (s,x) X =
      (-deriv (fun t => shape w u B (t,x)) s - (shape w u B (s,x))^2) X := by
  simp only [ric, radial (shape_diff hw hu hp h.dS), pow_two, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply]

end Coordinates

private theorem nabla_scaled (C : ℝ × E → Coeff E) (B : ℝ × E → Endo E) (p : ℝ × E)
    (r : ℝ) (X Y : E) :
    nabla C B p (r • X) (r • Y) = r • r • nabla C B p X Y := by
  have hs : ((0,r • X) : ℝ × E) = r • ((0,X) : ℝ × E) := by simp [Prod.smul_mk]
  simp only [nabla, hs, map_smul, ContinuousLinearMap.smul_apply, smul_sub, smul_add]

private theorem slice_scaled (C : ℝ × E → Coeff E) (p : ℝ × E) (r : ℝ) (X Y : E) :
    sliceCurvature C p (r • X) (r • Y) (r • Y) =
    r • r • r • sliceCurvature C p X Y Y := by
  have hs (V : E) : ((0,r • V) : ℝ × E) = r • ((0,V) : ℝ × E) := by simp [Prod.smul_mk]
  simp only [sliceCurvature, hs, map_smul, ContinuousLinearMap.smul_apply, smul_sub, smul_add]

section Units

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : ℝ × V → Form V} {C : ℝ × V → Coeff V} {B : ℝ × V → Endo V}
  {s a b : ℝ} {x X Y : V} {w u : ℝ → ℝ}

theorem adapted_gram (hp : 0 < w s) (hH : ∀ X Y, H (u s,x) X Y = ⟪X,Y⟫)
    (hXY : Orthonormal ℝ ![X,Y]) (hab : a^2 + b^2 = 1) :
    let g := metric (warp w u H) (s,x)
    let U : ℝ × V := (0,(w s)⁻¹ • X)
    let Z : ℝ × V := (a,b • (w s)⁻¹ • Y)
    g U U * g Z Z - (g U Z)^2 = 1 := by
  have hx : ‖X‖ = 1 := hXY.1 0
  have hy : ‖Y‖ = 1 := hXY.1 1
  have hxy : ⟪X,Y⟫ = 0 := hXY.2 (show (0:Fin 2) ≠ 1 by decide)
  simp only [metric, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    warp, hH, real_inner_self_eq_norm_sq, hx, hy, hxy]
  field_simp
  nlinarith

set_option maxHeartbeats 1200000 in
/-- Sectional curvature in units of H, including the signed mixed
component and the angular curvature of the unscaled slice. -/
theorem Regular.warped_sectional (h : Regular H C B (u s,x)) (hw : ContDiffAt ℝ 2 w s)
    (hu : ContDiffAt ℝ 2 u s) (hp : 0 < w s) (hH : ∀ X Y, H (u s,x) X Y = ⟪X,Y⟫)
    (hXY : Orthonormal ℝ ![X,Y]) (hab : a^2 + b^2 = 1) :
    sectional (warp w u H) (pull u C) (shape w u B) (s,x)
      (0,(w s)⁻¹ • X) (a,(b/w s) • Y) =
    a^2 * ⟪(-deriv (fun t => shape w u B (t,x)) s - (shape w u B (s,x))^2) X, X⟫ +
    2*a*b * (deriv u s / w s * ⟪nabla C B (u s,x) X Y - nabla C B (u s,x) Y X,X⟫) +
    b^2 * (⟪sliceCurvature C (u s,x) X Y Y,X⟫ / (w s)^2 -
      ⟪shape w u B (s,x) X,X⟫ * ⟪shape w u B (s,x) Y,Y⟫ +
      ⟪shape w u B (s,x) X,Y⟫^2) := by
  have hr := h.warped hw hu hp
  have hgram := adapted_gram hp hH hXY hab
  dsimp only at hgram
  rw [show (b/w s) • Y = b • (w s)⁻¹ • Y by rw [div_eq_mul_inv, mul_smul],
    sectional, hgram, div_one, hr.entries, h.warped_ric hw hu hp,
    h.nabla_shape hw hu hp, h.nabla_shape hw hu hp, h.pull_curvature hu]
  rw [nabla_scaled, nabla_scaled, slice_scaled]
  simp only [map_smul, ContinuousLinearMap.smul_apply, warp, smul_eq_mul, hH,
    real_inner_smul_left, inner_sub_left]
  field_simp
  ring

end Units

#print axioms Regular.torsion_free
#print axioms Regular.compatibility
#print axioms Regular.entries
#print axioms Regular.warped
#print axioms Regular.nabla_shape
#print axioms Regular.warped_sectional

end Diameter.SliceChart
