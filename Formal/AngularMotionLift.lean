import Formal.AngularMotionTrial

/-!
# Lifting suspension trials to the actual metric

Undo the angular marking on the entire unit-vector curve and divide the
angle by the schedule frequency. The northern chart proves global C¹
regularity of the lift. The final-region condition is only used on the
part of the curve over which length is computed.
-/
noncomputable section
open Real Filter Topology Set Module Manifold Bundle MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble ExplicitDisk BandLimit AngularProof IntrinsicDiameter MetricRealization AngularMotion
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Mark E} (g : Angular m) (b : Schedule) (a : Arc E)
local notation "I₀" => 𝓘(ℝ,E)

theorem lift_inside (t : ℝ) : a.θ t / b.k ∈ Ioo 0 b.L :=
  ⟨div_pos (a.inside t).1 b.hk,(div_lt_div_iff_of_pos_right b.hk).mpr (a.inside t).2⟩

def liftArc (m : Mark E) (t : ℝ) : Double E b.L :=
  collapse b.L (⟨a.θ t / b.k,(lift_inside b a t).1.le,(lift_inside b a t).2.le⟩,
      ⟨m.τ (a.Y t),mem_sphere_zero_iff_norm.mpr (m.norm_τ _ (a.unit t))⟩)

theorem liftArc_coords (m : Mark E) :
    a.θ = theta b (liftArc b a m) ∧ a.Y = AngularMotion.image b m (liftArc b a m) := by
  constructor
  · funext t
    change a.θ t = b.k * (a.θ t / b.k)
    rw [mul_div_cancel₀ _ b.hk.ne']
  · funext t
    unfold AngularMotion.image liftArc
    rw [angular_collapse b.length_pos (lift_inside b a t)]
    exact (m.right _ (a.unit t)).symm

theorem liftArc_smooth (m : Mark E) :
    letI := charts b.length_pos m
    ContMDiff 𝓘(ℝ) I₀ 1 (liftArc b a m) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  let e := MarkedDouble.north E b.length_pos
  have he : e ∈ atlas E (Double E b.L) := Or.inl rfl
  let l := fun t : ℝ => (a.θ t / b.k) • m.τ (a.Y t)
  have heq : liftArc b a m = e.symm ∘ l := by
    funext t
    have hn : e (liftArc b a m t) = l t := north_label b.length_pos _
      (lift_inside b a t).2 _
    rw [Function.comp_apply, ← hn, e.left_inv (show liftArc b a m t ∈ e.source from
      (lift_inside b a t).2)]
  rw [heq]
  intro t
  have hm : l t ∈ e.target := by
    change ‖(a.θ t / b.k) • m.τ (a.Y t)‖ < b.L
    rw [norm_smul,m.norm_τ _ (a.unit t),mul_one,Real.norm_eq_abs,abs_of_pos (lift_inside b a t).1]
    exact (lift_inside b a t).2
  have hc : ContMDiffAt I₀ I₀ 1 e.symm (l t) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hm
  have ht := (m.smooth_τ _ (a.unit t)).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have hl : ContDiffAt ℝ 1 l t :=
    (a.thetaC.contDiffAt.div_const b.k).smul (ht.comp t a.labelC.contDiffAt)
  exact hc.comp t hl.contMDiffAt

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem dist_le_trial (hr : ∀ t ∈ Icc (0:ℝ) 1, a.θ t ∈ roundRegion b.k b.scale b.T) :
    dist ((correspondence g b).symm (atAngle a 0)) ((correspondence g b).symm (atAngle a 1)) ≤
      trial b a := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
    ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
  have hp : 0 ≤ trial b a := by
    unfold trial Trace.length
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  obtain ⟨ht,hY⟩ := liftArc_coords b a m
  have hc := liftArc_smooth b a m
  have h := atAngle_match g b a _ ht hY
  rw [h, h, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← ENNReal.ofReal_le_ofReal_iff hp, ← edist_dist,
    trial_path g b a _ hr ht hY hc]
  exact riemannianEDist_le_pathELength hc.contMDiffOn rfl rfl zero_le_one

#print axioms liftArc_smooth
#print axioms dist_le_trial
end Diameter.Suspension
