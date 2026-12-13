import Formal.QuotCheckMetric
import Formal.PolePullback

/-!
# Pole curvature in the actual Cartesian disk coefficients

First we identify the lowered Christoffel coefficient of the auxiliary
Cartesian chart. At the centre the coefficient vanishes, so differentiating
the lowered coefficient just lowers its derivative. Finally we use the
smooth coordinate change with differential the identity to return to the
original disk coordinates.
-/

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.RoundCheck
open MarkedDouble PolePullback QuotCheck
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem aux_cart_near (b : Schedule) : MetricNear (cart b : E → Bilin E) 0 := by
  have hc : ContinuousAt (fun p : E => b.k^2 * ⟪p,p⟫) 0 :=
    continuousAt_const.mul (continuousAt_id.inner continuousAt_id)
  filter_upwards [hc.eventually (gt_mem_nhds (by simp : b.k^2 * ⟪(0:E),(0:E)⟫ < 1))]
    with p hp
  refine ⟨?_,?_,?_⟩
  · let N (q : E) := ⟪q,q⟫
    have hn : ContDiffAt ℝ ∞ N p := contDiffAt_id.inner ℝ contDiffAt_id
    have hj := (PoleChart.smooth_j b.c b.ha (z := N p)
      real_inner_self_nonneg).comp (f := N) p hn
    have hd := (PoleChart.smooth_d b.c b.ha (k := b.k) (z := N p)
      real_inner_self_nonneg hp).comp (f := N) p hn
    have hi : ContDiffAt ℝ ∞ (innerSL ℝ : Bilin E) p := (innerSL ℝ).contDiff.contDiffAt
    have hh : ContDiffAt ℝ ∞ (fun _ : E => (innerSL ℝ : Bilin E)) p := contDiffAt_const
    exact (hh.add (hd.smul (hi.smulRight hi))).sub ((hj.mul hn).smul hh)
  · intro U hU
    rw [cart_apply]
    exact PoleChart.metric_pos b.hc b.hc' b.ha hp hU
  · intro U V
    rw [cart_apply,cart_apply,PoleChart.symmetry b.c b.k b.scale p U V]

private theorem entry_diff (b : Schedule) (U X Y : E) :
    ∀ᶠ p in 𝓝 (0:E), PoleChart.D (PoleChart.entry b.c b.k b.scale X Y) U p =
      fderiv ℝ (cart b) p U X Y := by
  have he : PoleChart.entry b.c b.k b.scale X Y = (fun p => cart b p X Y) :=
    funext fun p => (cart_apply b p X Y).symm
  filter_upwards [aux_cart_near b] with p hp
  have hg := (hp.smooth.differentiableAt (by simp)).hasFDerivAt
  have hd := (hg.clm_apply (hasFDerivAt_const X p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Y p (𝕜 := ℝ))
  rw [he,PoleChart.D,hd.fderiv]
  simp

private theorem cart_zero (b : Schedule) (X Y : E) : cart b (0:E) X Y = ⟪X,Y⟫ := by
  rw [cart_apply,PoleChart.origin]

variable [FiniteDimensional ℝ E]

private theorem lowered (b : Schedule) (X Y Z : E) :
    PoleChart.gamma b.c b.k b.scale X Y Z =ᶠ[𝓝 (0:E)]
      fun p => cart b p (QuotCheck.gamma (cart b) p X Y) Z := by
  filter_upwards [aux_cart_near b,entry_diff b X Y Z,entry_diff b Y X Z,entry_diff b Z X Y]
    with p hp hx hy hz
  have h := DFunLike.congr_fun
    ((hp.invertible.inverse_apply_eq (y := first (fderiv ℝ (cart b) p) X Y)).mp rfl) Z
  rw [PoleChart.gamma,hx,hy,hz,gamma_apply]
  exact h

private theorem vanishing (b : Schedule) (X Y : E) :
    QuotCheck.gamma (cart b) 0 X Y = 0 := by
  have h (Z : E) := (lowered b X Y Z).self_of_nhds
  have hz := h (QuotCheck.gamma (cart b) 0 X Y)
  dsimp only at hz
  rw [PoleChart.gamma_zero b.c b.k b.ha,cart_zero] at hz
  exact inner_self_eq_zero.mp hz.symm

private theorem lowered_deriv (b : Schedule) (U X Y Z : E) :
    PoleChart.D (PoleChart.gamma b.c b.k b.scale X Y Z) U 0 =
    cart b 0 (fderiv ℝ (QuotCheck.gamma (cart b)) 0 U X Y) Z := by
  have h : MetricAt (cart b) (0:E) := (aux_cart_near b).self_of_nhds
  have hg := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hc := (h.gamma_smooth.differentiableAt (by simp)).hasFDerivAt
  have hd := (hc.clm_apply (hasFDerivAt_const X (0:E) (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Y (0:E) (𝕜 := ℝ))
  have ha := (hg.clm_apply hd).clm_apply (hasFDerivAt_const Z (0:E) (𝕜 := ℝ))
  rw [PoleChart.D,(lowered b X Y Z).fderiv_eq,ha.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,zero_add,
    vanishing b X Y,add_zero]

theorem cart_num (b : Schedule) (X Y : E) :
    QuotCheck.num (cart b) 0 X Y = PoleChart.curvature b.c b.k b.scale X Y Y X := by
  simp only [QuotCheck.num,QuotCheck.curvature,PoleChart.curvature,lowered_deriv,
    vanishing b, map_sub, ContinuousLinearMap.sub_apply,add_zero]

variable [Nontrivial E]

private theorem radial_near (b : Schedule) :
    ∀ᶠ q in 𝓝 (0:E), ContDiffAt ℝ ∞ (PoleChange.change b.k) q ∧
      Function.Bijective (fderiv ℝ (PoleChange.change b.k) q) := by
  have h := PoleChange.analytic_change (E := E) b.k
  have hi : (fderiv ℝ (PoleChange.change b.k) (0:E)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E,(PoleChange.derivative _).fderiv.symm⟩
  have hd := h.fderiv_right (m := ∞) le_top
  have hc := ((hi.contDiffAt_map_inverse (n := ∞)).comp (0:E) hd).continuousAt
  have hn : (fderiv ℝ (PoleChange.change b.k) (0:E)).inverse ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    have he := (hi.inverse_apply_eq (x := v)
      (y := fderiv ℝ (PoleChange.change b.k) (0:E) v)).mpr rfl
    intro hz
    rw [hz, ContinuousLinearMap.zero_apply] at he
    exact hv he.symm
  filter_upwards [h.eventually (by simp),hc.eventually (isOpen_ne.mem_nhds hn)] with q hq ht
  refine ⟨hq.of_le le_top,?_⟩
  have hj : (fderiv ℝ (PoleChange.change b.k) q).IsInvertible := by
    by_contra hq'
    exact ht (ContinuousLinearMap.inverse_of_not_isInvertible hq')
  obtain ⟨e,he⟩ := hj
  rw [← he]
  exact e.bijective

private theorem smooth_linear {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : A →L[ℝ] A) (a : A) : ContDiffAt ℝ ∞ T a := T.contDiff.contDiffAt

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem smooth_flip {p : E} {g : E → Bilin E} (h : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => (g z).flip) p := by
  let T : Bilin E →L[ℝ] Bilin E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have ht : ContDiffAt ℝ ∞ T (g p) := smooth_linear (A := Bilin E) T _
  exact ht.comp (f := g) p h

theorem form_near (b : Schedule) : MetricNear (form b : E → Bilin E) 0 := by
  have hr : MetricNear (cart b) (PoleChange.change b.k (0:E)) := by
    rw [PoleChange.change_zero]
    exact aux_cart_near _
  have hc := (PoleChange.analytic_change (E := E) b.k).continuousAt
  filter_upwards [radial_near b,hc.eventually hr] with q hq ht
  refine ⟨?_,?_,?_⟩
  · have h := hq.1
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (PoleChange.change b.k)) q :=
      h.fderiv_right (by simp)
    have hp := ht.smooth.comp (f := PoleChange.change b.k) q h
    exact smooth_flip ((smooth_flip (hp.clm_comp hd)).clm_comp hd)
  · intro X hX
    apply ht.pos (fderiv ℝ (PoleChange.change b.k) q X)
    intro hz
    exact hX (hq.2.1 (hz.trans (map_zero _).symm))
  · intro X Y
    exact ht.symm _ _

theorem form_num (b : Schedule) (X Y : E) :
    QuotCheck.num (form b) 0 X Y = PoleChart.curvature b.c b.k b.scale X Y Y X := by
  have hr : MetricNear (cart b) (PoleChange.change b.k (0:E)) := by
    rw [PoleChange.change_zero]
    exact aux_cart_near _
  have he := QuotCheck.pullback_num (form_near b) hr
    ((radial_near b).mono fun _ h => h.1) ((radial_near b).mono fun _ h => h.2)
    (Eventually.of_forall fun _ _ _ => rfl) X Y
  rw [PoleChange.change_zero,(PoleChange.derivative b.k).fderiv] at he
  exact he.trans (cart_num b X Y)

theorem cart_sec (b : Schedule) (X Y : E) (h : Orthonormal ℝ ![X,Y]) :
    QuotCheck.sec (form b) 0 X Y = PoleChart.curvature b.c b.k b.scale X Y Y X := by
  have hx : ‖X‖ = 1 := h.1 0
  have hy : ‖Y‖ = 1 := h.1 1
  have hxy : ⟪X,Y⟫ = 0 := h.2 (show (0:Fin 2) ≠ 1 by decide)
  rw [QuotCheck.sec,form_num,QuotCheck.gram,PolePullback.zero]
  change _ / (⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ ^ 2) = _
  rw [hxy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hy]
  norm_num

#print axioms cart_num
#print axioms form_near
#print axioms form_num
#print axioms cart_sec
end Diameter.RoundCheck
