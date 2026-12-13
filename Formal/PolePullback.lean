import Formal.PoleChange

/-!
# The metric in the original marked disk coordinates

Pull back the Cartesian metric through the smooth radial change of
coordinates. The resulting coefficient is smooth at the origin as a
map into continuous bilinear forms. On polar vectors its expression is
the prescribed round metric in the inward arclength parameter.
-/
noncomputable section
open Real Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.PolePullback
open MarkedDouble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cart (b : Schedule) (p : E) : Bilin E :=
  let G : Bilin E := innerSL ℝ
  G + PoleChart.d b.c b.k b.scale ⟪p,p⟫ •
    ((innerSL ℝ p).smulRight (innerSL ℝ p)) -
      (PoleChart.j b.c b.scale ⟪p,p⟫ * ⟪p,p⟫) • G

theorem cart_apply (b : Schedule) (p X Y : E) :
    cart b p X Y = PoleChart.metric b.c b.k b.scale p X Y := by
  simp only [cart, PoleChart.metric, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_eq_mul]
  ring

theorem cart_smooth (b : Schedule) : ContDiffAt ℝ ∞ (cart b : E → Bilin E) 0 := by
  let N (p : E) := ⟪p,p⟫
  have hn : ContDiffAt ℝ ∞ N 0 := contDiffAt_id.inner ℝ contDiffAt_id
  have hj := (PoleChart.smooth_j b.c b.ha (z := N (0:E)) (by simp [N])).comp (f := N) 0 hn
  have hd := (PoleChart.smooth_d b.c b.ha (k := b.k) (z := N (0:E)) (by simp [N])
    (by simp [N])).comp (f := N) 0 hn
  have hi : ContDiffAt ℝ ∞ (innerSL ℝ : Bilin E) 0 := (innerSL ℝ).contDiff.contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun _ : E => (innerSL ℝ : Bilin E)) 0 := contDiffAt_const
  exact (hh.add (hd.smul (hi.smulRight hi))).sub ((hj.mul hn).smul hh)

def form (b : Schedule) (z : E) : Bilin E :=
  let T := fderiv ℝ (PoleChange.change b.k) z
  (cart b (PoleChange.change b.k z)).bilinearComp T T

theorem form_apply (b : Schedule) (z X Y : E) :
    form b z X Y = PoleChart.metric b.c b.k b.scale (PoleChange.change b.k z)
      (fderiv ℝ (PoleChange.change b.k) z X) (fderiv ℝ (PoleChange.change b.k) z Y) := by
  simp only [form, ContinuousLinearMap.bilinearComp_apply, cart_apply]

private theorem smooth_linear {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : A →L[ℝ] A) (a : A) : ContDiffAt ℝ ∞ T a := T.contDiff.contDiffAt

private theorem smooth_flip {g : E → Bilin E} (h : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun z => (g z).flip) 0 := by
  let T : Bilin E →L[ℝ] Bilin E := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have ht : ContDiffAt ℝ ∞ T (g 0) := smooth_linear (A := Bilin E) T _
  exact ht.comp (f := g) 0 h

theorem smooth (b : Schedule) : ContDiffAt ℝ ∞ (form b : E → Bilin E) 0 := by
  have h : ContDiffAt ℝ ∞ (PoleChange.change b.k) (0:E) :=
    (PoleChange.analytic_change _).of_le le_top
  have ht : ContDiffAt ℝ ∞ (fderiv ℝ (PoleChange.change b.k)) (0:E) :=
    h.fderiv_right (by simp)
  have hg : ContDiffAt ℝ ∞ (cart b) (PoleChange.change b.k (0:E)) := by
    rw [PoleChange.change_zero]
    exact cart_smooth b
  have hp := hg.comp (f := PoleChange.change b.k) 0 h
  exact smooth_flip ((smooth_flip (hp.clm_comp ht)).clm_comp ht)

theorem zero (b : Schedule) : form b (0:E) = innerSL ℝ := by
  ext X Y
  rw [form_apply, PoleChange.change_zero, (PoleChange.derivative b.k).fderiv, PoleChart.origin]
  rfl

private theorem diff_change (b : Schedule) {z : E} (hz : 0 < ‖z‖) :
    DifferentiableAt ℝ (PoleChange.change b.k) z := by
  have h : DifferentiableAt ℝ (fun y : E => ‖y‖) z := differentiableAt_id.norm ℝ (norm_pos_iff.mp hz)
  have hv := h.const_mul b.k
  have hne : (fun y : E => b.k * ‖y‖) z ≠ 0 := (mul_pos b.hk hz).ne'
  have hd : DifferentiableAt ℝ (fun y : E => (Real.sin (b.k * ‖y‖) / (b.k * ‖y‖)) • y) z :=
    by
      simp only [div_eq_mul_inv]
      exact (hv.sin.mul (hv.inv hne)).smul (differentiableAt_id (x := z) (𝕜 := ℝ))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hv.continuousAt.eventually_ne hne] with y hy
  change b.k * ‖y‖ ≠ 0 at hy
  simp only [PoleChange.change, PoleChange.scale, sinc_of_ne_zero hy]

theorem velocity (b : Schedule) {s : ℝ} (hs : 0 < s) {x X : E}
    (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) (a : ℝ) :
    fderiv ℝ (PoleChange.change b.k) (s • x) (a • x + s • X) =
      PoleChart.vel b.k s x a X := by
  obtain ⟨γ, he, hd, hn⟩ := tangent_curve hx hX
  let r (t : ℝ) := s + a*t
  have hr : r 0 = s := by simp [r]
  have hrd : HasDerivAt r a 0 := by
    simpa [r] using (((hasDerivAt_id' (0:ℝ)).const_mul a).const_add s)
  have hp : 0 < ‖r 0 • γ 0‖ := by
    rw [hr, he, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hx, mul_one]; exact hs
  have h := (diff_change b hp).hasFDerivAt.comp_hasDerivAt 0 (hrd.fun_smul hd)
  have ht : (fun t => PoleChart.x b.k (r t) • γ t) =ᶠ[𝓝 0]
      (PoleChange.change b.k ∘ fun t => r t • γ t) := by
    have hh : 0 < r 0 := hr.symm ▸ hs
    filter_upwards [hn, hrd.continuousAt.eventually (lt_mem_nhds hh)] with t hγ ht
    exact (PoleChange.on_ray b.hk (le_of_lt ht) hγ).symm
  have hh := (h.congr_of_eventuallyEq ht).unique (PoleChart.velocity b.hk hrd hd)
  simpa only [hr, he, add_comm] using hh

theorem polar (b : Schedule) {s : ℝ} (hs : 0 < s) (hc : Real.cos (b.k*s) ≠ 0)
    {x X Y : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) (hY : ⟪x,Y⟫ = 0) (a d : ℝ) :
    form b (s • x) (a • x + s • X) (d • x + s • Y) = a*d + b.w s ^ 2 * ⟪X,Y⟫ := by
  rw [form_apply, PoleChange.on_ray b.hk hs.le hx, velocity b hs hx hX, velocity b hs hx hY]
  exact PoleChart.polar b.c b.hk b.ha hc hx hX hY a d

#print axioms smooth
#print axioms zero
#print axioms polar

end Diameter.PolePullback
