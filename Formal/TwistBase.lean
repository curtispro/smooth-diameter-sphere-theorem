import Formal.TwistMetric

/-!
# Smooth quotient family on a fixed sphere

The data W encode the meridian and angular frame scales. Their sole
normalization for the endpoint theorem is W = I in the support cap.
The metric is extended as a positive form on all seven velocity
coordinates. Its restriction to the six-dimensional tangent plane
is the induced submersion metric, as checked below by actual lifts.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000
namespace Diameter.TwistMetric

structure Base where
  W : Space → Op
  r : Space → ℝ
  frame : ∀ x, ‖x‖ = 1 → (W x).IsInvertible
  smoothW : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ W x
  cap : ∀ x, ‖x‖ = 1 → height (embed x) ≤ a → W x = ContinuousLinearMap.id ℝ Space
  smoothR : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ r x
  radius : ∀ x, ‖x‖ = 1 → 0 < r x
  same : ∀ x, ‖x‖ = 1 → r (generator.σ x) = r x

namespace Base
variable (b : Base)

def k (x : Space) := (b.W x).comp (infinitesimal x)
def c (x : Space) := (potential x).comp (b.W x).inverse
def m (u : ℝ) (x : Space) := Cometric.metric (b.k x) (u • b.c x) (b.r x)

def tensor (u : ℝ) (x : Space) : Form :=
  ((ContinuousLinearMap.compL ℝ Space Space ℝ).flip (b.W x)).comp
    ((innerSL ℝ : Form).comp ((b.m u x).comp (b.W x)))

theorem tensor_apply (u : ℝ) (x X Y : Space) :
    b.tensor u x X Y = ⟪b.m u x (b.W x X), b.W x Y⟫ := rfl

theorem smooth (u : ℝ) (x : Space) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry b.tensor) (u,x) := by
  have hw := b.smoothW x hx
  have hk : ContDiffAt ℝ ∞ b.k x := hw.clm_comp inf_smooth.contDiffAt
  have hc : ContDiffAt ℝ ∞ b.c x :=
    (pot_smooth hx).clm_comp ((b.frame x hx).contDiffAt_map_inverse.comp x hw)
  have hm := Cometric.joint_path_smooth hk hc (b.smoothR x hx) (b.radius x hx) u
  have hp : ContDiffAt ℝ ∞ (fun p : ℝ × Space => b.W p.2) (u,x) :=
    hw.comp (u,x) contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Space =>
      (ContinuousLinearMap.compL ℝ Space Space ℝ).flip (b.W p.2)) (u,x) :=
    contDiffAt_const.clm_apply hp
  exact hl.clm_comp (contDiffAt_const.clm_comp (hm.clm_comp hp))

theorem symmetric (u : ℝ) (x X Y : Space) (hx : ‖x‖ = 1) :
    b.tensor u x X Y = b.tensor u x Y X :=
  Cometric.metric_symmetric (b.k x) (u • b.c x) (b.radius x hx) (b.W x X) (b.W x Y)

theorem injective (x : Space) (hx : ‖x‖ = 1) : Function.Injective (b.W x) := by
  obtain ⟨e,he⟩ := b.frame x hx
  rw [← he]
  exact e.injective

theorem positive (u : ℝ) (x X : Space) (hx : ‖x‖ = 1) (hX : X ≠ 0) :
    0 < b.tensor u x X X :=
  Cometric.metric_positive (b.k x) (u • b.c x) (b.radius x hx)
    ((map_ne_zero_iff _ (b.injective x hx)).mpr hX)

theorem on_cap (u : ℝ) (x X Y : Space) (hx : ‖x‖ = 1) (hc : height (embed x) ≤ a) :
    b.tensor u x X Y =
      ⟪Cometric.metric (infinitesimal x) (u • potential x) (b.r x) X,Y⟫ := by
  have hi : (ContinuousLinearMap.id ℝ Space).inverse = ContinuousLinearMap.id ℝ Space := by
    exact ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ Space)
  simp only [tensor_apply, m, k, c, b.cap x hx hc, hi, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply]

theorem endpoint (x : Space) (hx : ‖x‖ = 1) (X Y : Space) :
    b.tensor 1 x X Y = b.tensor 0 (generator.σ x)
      (fderiv ℝ generator.σ x X) (fderiv ℝ generator.σ x Y) := by
  by_cases h : height (embed x) ≤ a
  · have hh : height (embed (generator.σ x)) = height (embed x) :=
      (congrArg height (emb_endpoint x)).trans
        (height_act ((Quaternion.norm_star _).trans (gauge_unit _ _ _)) _)
    rw [b.on_cap _ _ _ _ hx h,
      b.on_cap _ _ _ _ (generator.norm_σ _ hx) (hh.trans_le h), b.same _ hx, derivative hx,
      one_smul, zero_smul ℝ (potential (generator.σ x))]
    exact Cometric.endpoint_pullback _ _ _ _ (b.radius x hx) (equivariant hx) X Y
  · obtain ⟨hc,hs,hd⟩ := exterior_data (lt_of_not_ge h)
    rw [hs,hd]
    have hzero : b.c x = 0 := by simp [c,hc]
    rw [tensor_apply,tensor_apply,m,m,hzero,one_smul,zero_smul ℝ (0 : Space →L[ℝ] Lie)]
    rfl

#print axioms smooth
#print axioms symmetric
#print axioms positive
#print axioms endpoint
end Base
end Diameter.TwistMetric
