import Formal.AngularCorrespondence

/-!
# Velocities of curves expressed in the shared angular coordinates

The northern chart is preferred along the open cylinder. Its angular
coordinate is composed with the actual endpoint marking, accounting for
its differential before taking the velocity norm. No fixed angular chart
along the curve is needed.
-/
noncomputable section
open Real Filter Topology Set Module Manifold Bundle MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularMotion
open MarkedDouble ExplicitDisk BandLimit AngularProof IntrinsicDiameter MetricRealization
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Mark E} (g : Angular m) (b : Schedule)
local notation "I₀" => 𝓘(ℝ,E)

def theta (γ : ℝ → Double E b.L) (t : ℝ) : ℝ := b.k * level (γ t)
def image (m : Mark E) (γ : ℝ → Double E b.L) (t : ℝ) : E := m.σ (angular (γ t))

variable {b} {γ : ℝ → Double E b.L} {t : ℝ}

omit [InnerProductSpace ℝ E] in
lemma in_level (h : theta b γ t ∈ Ioo 0 π) : level (γ t) ∈ Ioo 0 b.L := by
  have hs : theta b γ t / b.k ∈ Ioo 0 b.L :=
    ⟨div_pos h.1 b.hk,(div_lt_div_iff_of_pos_right b.hk).mpr h.2⟩
  rwa [theta,mul_div_cancel_left₀ _ b.hk.ne'] at hs

lemma unit (h : theta b γ t ∈ Ioo 0 π) : ‖angular (γ t)‖ = 1 := by
  have hp := in_level h
  apply norm_dir
  exact norm_pos_iff.mp ((norm_fromNorth _ hp.2).symm ▸ hp.1)

lemma coords (m : Mark E) (h : theta b γ t ∈ Ioo 0 π) :
    letI := charts b.length_pos m
    ContMDiffAt 𝓘(ℝ) I₀ 1 γ t →
      ContDiffAt ℝ 1 (theta b γ) t ∧ ContDiffAt ℝ 1 (image b m γ) t ∧ ‖image b m γ t‖ = 1 := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  intro hγ
  obtain ⟨hr,ha⟩ := coordinates b.length_pos m _ (in_level h)
  have hs := (m.smooth_σ _ (unit h)).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  exact ⟨contDiffAt_const.mul (hr.comp t hγ).contDiffAt,hs.comp t (ha.comp t hγ).contDiffAt,
    m.norm_σ _ (unit h)⟩

lemma differential (m : Mark E) (h : theta b γ t ∈ Ioo 0 π) :
    letI := charts b.length_pos m
    ContMDiffAt 𝓘(ℝ) I₀ 1 γ t →
      let U := mfderiv 𝓘(ℝ) I₀ γ t 1
      deriv (theta b γ) t = b.k * evalR (mfderiv I₀ 𝓘(ℝ) level (γ t) U) ∧
      deriv (image b m γ) t = fderiv ℝ m.σ (angular (γ t))
        (evalE (mfderiv I₀ I₀ angular (γ t) U)) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  intro hγ
  obtain ⟨hr,ha⟩ := coordinates b.length_pos m _ (in_level h)
  have hs := (m.smooth_σ _ (unit h)).differentiableAt (by simp)
  have dr := mfderiv_comp t (hr.mdifferentiableAt le_rfl) (hγ.mdifferentiableAt le_rfl)
  have da := mfderiv_comp t (ha.mdifferentiableAt le_rfl) (hγ.mdifferentiableAt le_rfl)
  rw [mfderiv_eq_fderiv] at dr da
  constructor
  · have he := (((hr.comp t hγ).contDiffAt.differentiableAt le_rfl).hasDerivAt.const_mul b.k).deriv
    have hl : deriv (theta b γ) t = b.k * deriv (level ∘ γ) t := he
    rw [hl,← fderiv_deriv,dr]
    rfl
  · have he := hs.hasFDerivAt.comp_hasDerivAt t
      ((ha.comp t hγ).contDiffAt.differentiableAt le_rfl).hasDerivAt
    have hl : deriv (image b m γ) t =
        fderiv ℝ m.σ (angular (γ t)) (deriv (angular ∘ γ) t) := he.deriv
    rw [hl,← fderiv_deriv,da]
    rfl

variable [FiniteDimensional ℝ E] [Nontrivial E]

lemma speed_at (h : theta b γ t ∈ roundRegion b.k b.scale b.T) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
      ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ) I₀ 1 γ t →
      ‖mfderiv 𝓘(ℝ) I₀ γ t 1‖ₑ =
        ENNReal.ofReal (speed (1/b.k) (radius b.c b.k b.scale (theta b γ t))
          (deriv (theta b γ) t) ‖deriv (image b m γ) t‖) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace I₀ x) :=
    ⟨(ExplicitDisk.metric g b).toRiemannianMetric⟩
  intro hγ
  let U := mfderiv 𝓘(ℝ) I₀ γ t 1
  let a := evalR (mfderiv I₀ 𝓘(ℝ) level (γ t) U)
  let X := evalE (mfderiv I₀ I₀ angular (γ t) U)
  have hp := in_level h.1
  have ht : ⟪angular (γ t),X⟫ = 0 := (polar_derivatives m b.length_pos _ hp U).1
  have hf : level (γ t) ∈ b.finalRegion := by
    have hh : theta b γ t / b.k ∈ b.finalRegion := Or.inl h.2
    rwa [theta,mul_div_cancel_left₀ _ b.hk.ne'] at hh
  have hw : radius b.c b.k b.scale (theta b γ t) = b.w (level (γ t)) := by
    rw [radius,theta,mul_div_cancel_left₀ _ b.hk.ne']
    rfl
  obtain ⟨hr,ha⟩ := differential m h.1 hγ
  have he : (ExplicitDisk.metric g b).inner (γ t) U U =
      a*a + b.w (level (γ t)) ^ 2 * ‖fderiv ℝ m.σ (angular (γ t)) X‖ ^ 2 := by
    rw [ExplicitDisk.metric_polar g b _ hp]
    change a*a+b.w (level (γ t))^2*g.h (b.index (level (γ t))) (angular (γ t)) X X = _
    rw [b.frozen hf,g.last _ _ _ (unit h.1) ht ht,real_inner_self_eq_norm_sq]
  rw [← ofReal_norm_eq_enorm,norm_eq_sqrt_real_inner,hw,hr,ha,speed]
  change ENNReal.ofReal (Real.sqrt ((ExplicitDisk.metric g b).inner (γ t) U U)) =
    ENNReal.ofReal (Real.sqrt (((1/b.k)*(b.k*a))^2 +
      (b.w (level (γ t))*‖fderiv ℝ m.σ (angular (γ t)) X‖)^2))
  rw [he,one_div,inv_mul_cancel_left₀ b.hk.ne',mul_pow,← sq]

#print axioms differential
#print axioms speed_at
end Diameter.AngularMotion
