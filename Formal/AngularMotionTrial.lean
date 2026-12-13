import Formal.AngularMotion
import Formal.SuspensionCost

/-!
# Actual curves give suspension trials

An arbitrary C¹ curve in the final angular region admits a global C¹
angle and unit label. The equality compares the full intrinsic path length
in mathlib to the real interval integral of the proposed trial speed.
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
    {m : Mark E} (g : Angular m) (b : Schedule)
local notation "I₀" => 𝓘(ℝ,E)

theorem trial_integral (a : Arc E) :
    ENNReal.ofReal (trial b a) =
    ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed (1/b.k)
      (radius b.c b.k b.scale (a.θ t)) (deriv a.θ t) ‖deriv a.Y t‖) := by
  have hc : Continuous (fun t => speed (1/b.k)
      (radius b.c b.k b.scale ((trace a).θ t)) ((trace a).u t) ((trace a).v t)) :=
    (((continuous_const.mul (trace a).ucont).pow 2).add
      ((((radius_cont _ _ _).comp (trace a).θcont).mul (trace a).vcont).pow 2)).sqrt
  unfold trial Trace.length
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    (Eventually.of_forall fun t => Real.sqrt_nonneg _)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem trial_path (a : Arc E) (c : ℝ → Double E b.L)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, a.θ t ∈ roundRegion b.k b.scale b.T)
    (ht : a.θ = theta b c) (hY : a.Y = AngularMotion.image b m c) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
      ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
    ContMDiff 𝓘(ℝ) I₀ 1 c →
    ENNReal.ofReal (trial b a) = pathELength I₀ c 0 1 := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
    ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
  intro hc
  rw [trial_integral, pathELength_eq_lintegral_mfderiv_Icc, ht, hY]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht'
  have h : theta b c t ∈ roundRegion b.k b.scale b.T := ht ▸ hr t ht'
  exact (speed_at g h (hc t)).symm

omit [FiniteDimensional ℝ E] in
theorem atAngle_match (a : Arc E) (c : ℝ → Double E b.L)
    (ht : a.θ = theta b c) (hY : a.Y = AngularMotion.image b m c) (t : ℝ) :
    atAngle a t = correspondence g b (c t) := by
  have hp : theta b c t ∈ Ioo 0 π := ht ▸ a.inside t
  have hu : angular (c t) = (label (c t)).val :=
    (congrArg angular (collapse_label (c t))).symm.trans
      (angular_collapse b.length_pos (in_level hp) (label (c t)))
  have he := marking_match g b ⟨level (c t),(c t).property.1⟩ (label (c t))
  rw [collapse_label] at he
  rw [he]
  unfold atAngle
  congr 2
  · exact Subtype.ext (congrFun ht t)
  · exact Subtype.ext ((congrFun hY t).trans (congrArg m.σ hu))

theorem to_arc :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
      ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
    ∀ c : ℝ → Double E b.L, ContMDiff 𝓘(ℝ) I₀ 1 c →
    (∀ t, b.k * level (c t) ∈ roundRegion b.k b.scale b.T) →
    ∃ a : Arc E, (∀ t, a.θ t = b.k * level (c t)) ∧
      (∀ t, atAngle a t = correspondence g b (c t)) ∧
      ENNReal.ofReal (trial b a) = pathELength I₀ c 0 1 := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
    ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
  intro c hc hr
  have ht (t : ℝ) : theta b c t ∈ Ioo 0 π := (hr t).1
  have hy (t : ℝ) := coords m (ht t) (hc t)
  let a : Arc E := ⟨theta b c, AngularMotion.image b m c,
    contDiff_iff_contDiffAt.mpr (fun t => (hy t).1),
    contDiff_iff_contDiffAt.mpr (fun t => (hy t).2.1),ht,fun t => (hy t).2.2⟩
  exact ⟨a, fun _ => rfl, atAngle_match g b a c rfl rfl,
    trial_path g b a c (fun t _ => hr t) rfl rfl hc⟩

#print axioms to_arc
end Diameter.Suspension
