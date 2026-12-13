import Formal.EndCheckBridge

/-!
# The sectional numerators in fixed coordinates

The common coordinate curvature is positive on both stages of return,
including the endpoints. The quotient calculation includes variable
vertical radius. The affine angular calculation uses the exact pullback
under a constant dilation of the chart.
-/
set_option maxHeartbeats 950000
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
open Return
open QuotCheck (MetricAt MetricNear num gram sec)
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f g : ℝ → ℝ} {b u : ℝ}

namespace Affine

theorem fixed_metric (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hb : 0 < b)
    (hu : u ∈ Icc (0:ℝ) 1) : MetricNear (fixed f b u : E → Form E) 0 := by
  have hm := cart_metric (E := E) (normalized_smooth hf b u) (normalized_pole hf hp hb hu)
  filter_upwards [hm] with z hz
  refine ⟨contDiffAt_const.smul hz.smooth,fun X hX =>
    mul_pos (sq_pos_of_pos (speed_pos hb hu)) (hz.pos X hX),?_⟩
  intro X Y
  exact congrArg (fun x => (speed b u)^2 * x) (hz.symm X Y)

variable [FiniteDimensional ℝ E]

theorem fixed_num (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (X Y : E) :
    num (fixed f b u) 0 X Y =
      -deriv (deriv (deriv (warp f b u))) 0 * gram (fixed f b u) 0 X Y := by
  let P : E →L[ℝ] E := speed b u • ContinuousLinearMap.id ℝ E
  have he (z : E) : fderiv ℝ P z = P := P.hasFDerivAt.fderiv
  have hi : Function.Bijective P := (isUnit_iff_ne_zero.mpr (speed_pos hb hu).ne').smul_bijective
  have hm : MetricNear (cart (warp f b u)) (P 0) := by
    rw [map_zero]
    exact cart_metric (warp_smooth hf b u) (warp_pole hf hp hb hu)
  have hc := QuotCheck.pullback_num (P := P) (fixed_metric hf hp hb hu) hm
    (Eventually.of_forall fun _ => P.contDiff.contDiffAt)
    (Eventually.of_forall fun z => by rw [he]; exact hi)
    (Eventually.of_forall fun z => by rw [he]; exact pullback hf hp hb hu z) X Y
  rw [hc,he,map_zero,cart_num (warp_smooth hf b u) (warp_pole hf hp hb hu),gram,gram]
  simp only [pullback hf hp hb hu,smul_zero]
  rfl

theorem fixed_num_positive (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (X Y : E) (h : 0 < gram (fixed f b u) 0 X Y) :
    0 < num (fixed f b u) 0 X Y := by
  rw [fixed_num hf hp hb hu]
  exact mul_pos (neg_pos.mpr (warp_pole hf hp hb hu).2.2.2) h

theorem fixed_sec (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (X Y : E) (h : 0 < gram (fixed f b u) 0 X Y) :
    sec (fixed f b u) 0 X Y =
      ((1-u) * (-deriv (deriv (deriv f)) 0) + u*b^3) / (speed b u)^3 := by
  rw [sec,fixed_num hf hp hb hu,mul_div_cancel_right₀ _ h.ne',warp_third hf hb hu]

end Affine

namespace Stage
variable [CompleteSpace E] [CompleteSpace V] [FiniteDimensional ℝ E] (L : Action E V)
variable {μ : E → ℝ}

def quotientForm (f : ℝ → ℝ) (μ : E → ℝ) (L : Action E V) (z : E) : Form E :=
  (innerSL ℝ : Form E).comp (met f μ L z)

omit [FiniteDimensional ℝ E] in
theorem qeval (f : ℝ → ℝ) (μ : E → ℝ) (X Y z : E) :
    quotientForm f μ L z X Y = entry f μ L X Y z := rfl

theorem qmetric (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ μ z) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z) :
    MetricNear (quotientForm f μ L) 0 := by
  let a : (E →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] E) := ContinuousLinearMap.adjoint
  have ha : ContDiff ℝ ∞ (fun z : E => (L z)†) :=
    a.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp L.contDiff
  filter_upwards [op_positive (E := E) hf hp,hm,hμ] with z hz hd h
  have hb : ContDiffAt ℝ ∞ (fun w : E => (op f w).inverse) z :=
    hz.inv.contDiffAt_map_inverse.comp z (op_smooth hf hp).contDiffAt
  have hc : ContDiffAt ℝ ∞ (co f μ L) z :=
    hb.add (hd.smul ((ha.clm_comp L.contDiff).contDiffAt))
  have hi := co_positive L hz h
  have hw : ContDiffAt ℝ ∞ (met f μ L) z := hi.inv.contDiffAt_map_inverse.comp z hc
  refine ⟨contDiffAt_const.clm_comp hw,hi.inverse,?_⟩
  intro X Y
  rw [qeval,qeval,entry,entry,met,(co_symm (μ := μ) L hz).inverse hi.inv X Y,real_inner_comm]

theorem qnum (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ μ z) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z)
    (ha : ∀ X, L X X = 0) (X Y : E) :
    num (quotientForm f μ L) 0 X Y =
      -deriv (deriv (deriv f)) 0 * gram (quotientForm f μ L) 0 X Y + 3*μ 0*‖L X Y‖^2 := by
  rw [normal_num (qmetric L hf hp hm hμ) (entry_normal L hf hp hm.self_of_nhds hμ)]
  change curvature (entry f μ L) X Y Y X = _
  rw [fixed_formula L hf hp hm.self_of_nhds hμ ha,gram]
  simp only [qeval,entry,met_zero,ContinuousLinearMap.id_apply,real_inner_comm Y X,sq]

theorem qnum_positive (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ μ z) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z)
    (ha : ∀ X, L X X = 0) (X Y : E) (h : 0 < gram (quotientForm f μ L) 0 X Y) :
    0 < num (quotientForm f μ L) 0 X Y := by
  rw [qnum L hf hp hm hμ ha]
  exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hp.2.2.2) h)
    (mul_nonneg (mul_nonneg (by norm_num) hμ.self_of_nhds) (sq_nonneg _))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem coeff_regular (hg : ContDiff ℝ ∞ g) (he : EvenGerm g)
    (h0 : 0 < g 0) (hu : u ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (0:E), ContDiffAt ℝ ∞ (coeff g u) z := by
  have hv : ContDiff ℝ ∞ (fun z : E => (1-u)*g ‖z‖ + u) :=
    (contDiff_const.mul (he.radial hg)).add contDiff_const
  have hn : 0 < (1-u)*g ‖(0:E)‖ + u := by
    rw [norm_zero]
    rcases hu.2.eq_or_lt with h|h
    · simp [h]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) h0) hu.1
  filter_upwards [hv.continuous.continuousAt.eventually (lt_mem_nhds hn)] with z hz
  exact (contDiffAt_const.div hv.contDiffAt (ne_of_gt hz)).pow 2

theorem removal_metric (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hg : ContDiff ℝ ∞ g) (he : EvenGerm g) (h0 : 0 < g 0) (hu : u ∈ Icc (0:ℝ) 1) :
    MetricNear (quotientForm f (coeff g u) L) 0 :=
  qmetric L hf hp (coeff_regular hg he h0 hu) (Eventually.of_forall fun _ => sq_nonneg _)

theorem removal_num (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hg : ContDiff ℝ ∞ g) (he : EvenGerm g) (h0 : 0 < g 0) (hu : u ∈ Icc (0:ℝ) 1)
    (ha : ∀ X, L X X = 0) (X Y : E) (h : 0 < gram (quotientForm f (coeff g u) L) 0 X Y) :
    0 < num (quotientForm f (coeff g u) L) 0 X Y :=
  qnum_positive L hf hp (coeff_regular hg he h0 hu) (Eventually.of_forall fun _ => sq_nonneg _)
    ha X Y h

end Stage
#print axioms Affine.fixed_num_positive
#print axioms Affine.fixed_sec
#print axioms Stage.removal_num
end Diameter.EndCheck
