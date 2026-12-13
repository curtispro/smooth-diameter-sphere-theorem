import Formal.QuotCheckMetric

/-!
# Identification of warped chart curvature with intrinsic chart curvature

Two angular coefficients solving the first derivative equations on a germ
determine the full Christoffel map there. Consequently the curvature computed
from that connection is the curvature of the metric itself, even when only
pointwise differentiability of the two supplied coefficients is known.
-/
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Diameter.QuotCheck
open SliceChart (Form Coeff Endo)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : ℝ × E → Form E} {C : ℝ × E → Coeff E} {S : ℝ × E → Endo E}
  {p : ℝ × E}

open ContinuousLinearMap in
def block (G : ℝ × E → Form E) (p : ℝ × E) : Form (ℝ × E) :=
  (fst ℝ ℝ E).smulRight (fst ℝ ℝ E) + (G p).bilinearComp (snd ℝ ℝ E) (snd ℝ ℝ E)

theorem block_apply (X Y : ℝ × E) : block G p X Y = SliceChart.metric G p X Y := rfl

local notation "N" => ((1,0) : ℝ × E)

private theorem dblock (h : MetricNear (block G) p) (hd : DifferentiableAt ℝ G p)
    (X Y Z : ℝ × E) : fderiv ℝ (block G) p X Y Z = fderiv ℝ G p X Y.2 Z.2 := by
  have hb := (h.self_of_nhds.smooth.differentiableAt (by simp)).hasFDerivAt
  have hd' := DifferentiableAt.hasFDerivAt (f := G) (𝕜 := ℝ) hd
  have hv := (hb.clm_apply (hasFDerivAt_const Y p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z p (𝕜 := ℝ))
  have hu := ((hd'.clm_apply (hasFDerivAt_const Y.2 p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z.2 p (𝕜 := ℝ))).const_add (Y.1 * Z.1)
  have he : (fun q => block G q Y Z) = (fun q => Y.1*Z.1 + G q Y.2 Z.2) := rfl
  have hq := congrArg (fun t : ℝ × E →L[ℝ] ℝ => t X)
    (congrArg (fun f => fderiv ℝ f p) he)
  dsimp only at hq
  rw [hv.fderiv, hu.fderiv] at hq
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using hq

variable [FiniteDimensional ℝ E]

private theorem identify (h : MetricNear (block G) p) (hd : DifferentiableAt ℝ G p)
    (hs : ∀ X Y, G p X Y = G p Y X)
    (ht : ∀ X Y, C p X Y = C p Y X)
    (hx : ∀ X Y Z, fderiv ℝ G p (0,X) Y Z = G p (C p X Y) Z + G p Y (C p X Z))
    (hn : ∀ X Y, fderiv ℝ G p N X Y = 2 * G p (S p X) Y)
    (X Y : ℝ × E) : gamma (block G) p X Y = SliceChart.gamma G C S p X Y := by
  have dh (U : ℝ × E) (A B : E) :
      fderiv ℝ G p U A B = U.1 * (2 * G p (S p A) B) +
        (G p (C p U.2 A) B + G p A (C p U.2 B)) := by
    have split : fderiv ℝ G p U = U.1 • fderiv ℝ G p N + fderiv ℝ G p (0,U.2) := by
      rw [← map_smul,← map_add]
      simp
    rw [split]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hn,hx]
  rw [gamma_apply]
  apply h.self_of_nhds.invertible.inverse_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro Z
  rw [first_apply,dblock h hd,dblock h hd,dblock h hd,dh,dh,dh,block_apply]
  simp only [SliceChart.metric,SliceChart.gamma,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ht Y.2 X.2,ht Z.2 X.2,ht Z.2 Y.2,
    hs Y.2 (C p X.2 Z.2),hs X.2 (C p Y.2 Z.2)]
  ring

theorem slice_gamma (hr : SliceChart.Regular G C S p) (h : MetricNear (block G) p) :
    ∀ᶠ q in 𝓝 p, ∀ X Y, gamma (block G) q X Y = SliceChart.gamma G C S q X Y := by
  filter_upwards [eventually_eventually_nhds.mpr h,
    (hr.smooth.of_le one_le_two).eventually (by simp), hr.symm,hr.torsion,hr.spatial,hr.normal]
    with q hm hd hs ht hx hn
  exact identify hm (hd.differentiableAt le_rfl) hs ht hx hn

private theorem deriv_slice (hr : SliceChart.Regular G C S p) (h : MetricNear (block G) p)
    (X Y Z : ℝ × E) :
    fderiv ℝ (fun q => SliceChart.gamma G C S q Y Z) p X =
    fderiv ℝ (gamma (block G)) p X Y Z := by
  have hh := (h.self_of_nhds.gamma_smooth.differentiableAt (by simp)).hasFDerivAt
  have hd := (hh.clm_apply (hasFDerivAt_const Y p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z p (𝕜 := ℝ))
  have he : (fun q => SliceChart.gamma G C S q Y Z) =ᶠ[𝓝 p]
      (fun q => gamma (block G) q Y Z) :=
    (slice_gamma hr h).mono fun _ hq => (hq Y Z).symm
  rw [he.fderiv_eq,hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add]

theorem slice_curvature (hr : SliceChart.Regular G C S p) (h : MetricNear (block G) p)
    (X Y Z : ℝ × E) :
    SliceChart.curvature G C S p X Y Z = curvature (gamma (block G)) p X Y Z := by
  simp only [SliceChart.curvature,curvature,deriv_slice hr h,(slice_gamma hr h).self_of_nhds]

theorem slice_eq (hr : SliceChart.Regular G C S p) (h : MetricNear (block G) p)
    (X Y : ℝ × E) :
    SliceChart.sectional G C S p X Y = sec (block G) p X Y := by
  unfold SliceChart.sectional SliceChart.R
  rw [slice_curvature hr h]
  rfl

#print axioms slice_eq
end Diameter.QuotCheck
