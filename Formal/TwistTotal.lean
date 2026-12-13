import Formal.TwistChart

/-! The actual source and target forms of the second projection in
immersed charts. We use right-translated fiber velocities for the metric
formula, so no inversion in the quaternion algebra is needed for regularity. -/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
open Filter
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace Diameter.TwistMetric.Base
open QuotCheck
variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {p : T}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pull_smooth {g : T → SliceChart.Form E} {D : T → T →L[ℝ] E}
    (hg : ContDiffAt ℝ ∞ g p) (hd : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun z => (g z).bilinearComp (D z) (D z)) p := by
  have h : ContDiffAt ℝ ∞ (fun z => (ContinuousLinearMap.compL ℝ T E ℝ).flip (D z)) p :=
    contDiffAt_const.clm_apply hd
  exact h.clm_comp (hg.clm_comp hd)

variable (b : Base) (u : ℝ)

def shifted (x : T → Space) (v : T → ℍ) (q : T) : T →L[ℝ] ℍ :=
  ((ContinuousLinearMap.mul ℝ ℍ).flip (v q)).comp
    (u • ((A a 1 (embed (x q))).comp (embed.comp (fderiv ℝ x q)))) + fderiv ℝ v q

def total (x : T → Space) (v : T → ℍ) (q : T) : SliceChart.Form T :=
  let H := (b.W (x q)).comp (fderiv ℝ x q)
  let V := shifted u x v q
  (innerSL ℝ).bilinearComp H H + b.r (x q) ^ 2 • (innerSL ℝ).bilinearComp V V

def target (y : B → Space) (z : B) : SliceChart.Form B :=
  (b.tensor u (y z)).bilinearComp (fderiv ℝ y z) (fderiv ℝ y z)

variable {x : T → Space} {v : T → ℍ} {y : B → Space} {z : B}

theorem total_apply (U V : T) :
    b.total u x v p U V =
      ⟪b.W (x p) (fderiv ℝ x p U), b.W (x p) (fderiv ℝ x p V)⟫ +
      b.r (x p) ^ 2 * ⟪shifted u x v p U,shifted u x v p V⟫ := rfl

theorem total_diagonal (hv : ‖v p‖ = 1) (U : T) :
    b.total u x v p U U = b.normSq u (x p) (fderiv ℝ x p U) (v p) (fderiv ℝ v p U) := by
  rw [total_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,normSq,
    Twisting.omega,mul_assoc,← mul_add,norm_mul,norm_inv,hv,inv_one,one_mul]
  rfl

theorem total_metric (hx : ‖x p‖ = 1)
    (dx : ContDiffAt ℝ ∞ x p) (dv : ContDiffAt ℝ ∞ v p)
    (hi : ∀ U, fderiv ℝ x p U = 0 → fderiv ℝ v p U = 0 → U = 0) :
    MetricAt (b.total u x v) p := by
  constructor
  · have he := dx.fderiv_right (m := ∞) (by simp)
    have hh : ContDiffAt ℝ ∞ (fun q => (b.W (x q)).comp (fderiv ℝ x q)) p :=
      ((b.smoothW _ hx).comp p dx).clm_comp he
    have ha := (smooth_A a_pos one_mem (unit hx)).comp p
      (embed.contDiff.contDiffAt.comp p dx)
    have ht : ContDiffAt ℝ ∞ (fun q => (ContinuousLinearMap.mul ℝ ℍ).flip (v q)) p :=
      contDiffAt_const.clm_apply dv
    have hs : ContDiffAt ℝ ∞ (shifted u x v) p :=
      (ht.clm_comp (contDiffAt_const.smul (ha.clm_comp (contDiffAt_const.clm_comp he)))).add
        (dv.fderiv_right (by simp))
    have hr := (b.smoothR _ hx).comp p dx
    exact (pull_smooth contDiffAt_const hh).add ((hr.pow 2).smul (pull_smooth contDiffAt_const hs))
  · intro U hu
    rw [total_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    have hr := b.radius (x p) hx
    by_cases he : fderiv ℝ x p U = 0
    · have hv : fderiv ℝ v p U ≠ 0 := fun h => hu (hi U he h)
      have hs : shifted u x v p U = fderiv ℝ v p U := by
        change (u • A a 1 (embed (x p)) (embed (fderiv ℝ x p U))) * v p + _ = _
        rw [he,map_zero,map_zero,smul_zero,zero_mul,zero_add]
        rfl
      rw [hs]
      have := norm_pos_iff.mpr hv
      positivity
    · have hn := norm_pos_iff.mpr ((map_ne_zero_iff _ (b.injective _ hx)).mpr he)
      positivity
  · intro U V
    rw [total_apply,total_apply,real_inner_comm,real_inner_comm (shifted u x v p U)]

theorem target_metric (hy : ‖y z‖ = 1)
    (dy : ContDiffAt ℝ ∞ y z) (hi : Function.Injective (fderiv ℝ y z)) :
    MetricAt (b.target u y) z := by
  constructor
  · have hp : ContDiffAt ℝ ∞ (fun w => (u,y w)) z := contDiffAt_const.prodMk dy
    have hs : ContDiffAt ℝ ∞ (fun w => b.tensor u (y w)) z :=
      by
        change ContDiffAt ℝ ∞ ((Function.uncurry b.tensor) ∘ (fun w => (u,y w))) z
        exact ContDiffAt.comp (g := Function.uncurry b.tensor) (f := fun w => (u,y w)) z (b.smooth u (y z) hy) hp
    exact pull_smooth hs (dy.fderiv_right (by simp))
  · exact fun U hU => b.positive u _ _ hy ((map_ne_zero_iff _ hi).mpr hU)
  · exact fun _ _ => b.symmetric u _ _ _ hy

theorem submersion [FiniteDimensional ℝ T] [FiniteDimensional ℝ B] {F : T → B}
    (hi : b.Invariant) (hdim : Module.finrank ℝ T = 9)
    (dx : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ x q)
    (dv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ v q)
    (dy : ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ ∞ y z)
    (dF : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q)
    (hx : ∀ᶠ q in 𝓝 p, ‖x q‖ = 1) (hv : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1)
    (hy : ∀ᶠ z in 𝓝 (F p), ‖y z‖ = 1)
    (comm : ∀ᶠ q in 𝓝 p, P (embed (x q),v q) = embed (y (F q)))
    (iT : ∀ᶠ q in 𝓝 p, ∀ U, fderiv ℝ x q U = 0 → fderiv ℝ v q U = 0 → U = 0)
    (iB : ∀ᶠ z in 𝓝 (F p), Function.Injective (fderiv ℝ y z)) :
    Submersion F (b.total u x v) (b.target u y) p := by
  apply b.chart_submersion hi u hdim _ _
    (dx.mono fun _ h => h.differentiableAt (by simp))
    (dv.mono fun _ h => h.differentiableAt (by simp))
    (dy.mono fun _ h => h.differentiableAt (by simp)) dF hx hv hy comm
    (hv.mono fun _ h => b.total_diagonal u h) (Eventually.of_forall fun _ _ => rfl)
  · filter_upwards [hx,dx,dv,iT] with q a c d e
    exact b.total_metric u a c d e
  · filter_upwards [hy,dy,iB] with q a c d
    exact b.target_metric u a c d

#print axioms total_metric
#print axioms target_metric
#print axioms submersion
end Diameter.TwistMetric.Base
