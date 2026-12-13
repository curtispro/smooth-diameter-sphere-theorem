import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Warping inequalities at the round seams in Section 5

The three entries of a jet are the value, slope and second derivative of
a radial profile. A normalized positive average preserves the inequalities
strictly, even when the input satisfies them only almost everywhere.
The convolution lemma differentiates through the average twice. At the
second step local Lipschitz control of the slope suffices, so the second
derivative may be undefined at a seam of zero kernel measure.
-/

noncomputable section
open MeasureTheory Filter Metric
open scoped Topology

namespace Diameter.Smoothing

/-- Conditions for a round warped metric to be positive definite with
both warped curvature expressions strictly greater than one. -/
def Good (w v z : ℝ) : Prop := 0 < w ∧ z + w < 0 ∧ w ^ 2 + v ^ 2 < 1

section Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem strict_average {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ s ∂μ, f s < g s) :
    (∫ s, f s ∂μ) < ∫ s, g s ∂μ := by
  have hle : f ≤ᵐ[μ] g := h.mono fun _ ha => ha.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) ?_
  intro he
  obtain ⟨s, hs, hse⟩ := (h.and ((integral_eq_iff_of_ae_le hf hg hle).mp he)).exists
  exact hs.ne hse

/-- Tangent-plane inequality for the open unit disk, integrated at the mean.
Only first moments are needed. -/
theorem average_disk {w v : Ω → ℝ}
    (hw : Integrable w μ) (hv : Integrable v μ)
    (h : ∀ᵐ s ∂μ, w s ^ 2 + v s ^ 2 < 1) :
    (∫ s, w s ∂μ) ^ 2 + (∫ s, v s ∂μ) ^ 2 < 1 := by
  let a := ∫ s, w s ∂μ
  let b := ∫ s, v s ∂μ
  have hlin : ∀ᵐ s ∂μ, 2 * a * w s + 2 * b * v s < 1 + a ^ 2 + b ^ 2 := by
    filter_upwards [h] with s hs
    linarith [sq_nonneg (w s - a), sq_nonneg (v s - b)]
  have hmean := strict_average ((hw.const_mul (2 * a)).add (hv.const_mul (2 * b)))
    (integrable_const (1 + a ^ 2 + b ^ 2)) hlin
  simp only [Pi.add_apply, integral_add (hw.const_mul (2 * a)) (hv.const_mul (2 * b)),
    integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul] at hmean
  change 2 * a * a + 2 * b * b < 1 + a ^ 2 + b ^ 2 at hmean
  change a ^ 2 + b ^ 2 < 1
  linarith

/-- The averaged jet satisfies all three strict conditions. -/
theorem average_good {w v z : Ω → ℝ}
    (hw : Integrable w μ) (hv : Integrable v μ) (hz : Integrable z μ)
    (h : ∀ᵐ s ∂μ, Good (w s) (v s) (z s)) :
    Good (∫ s, w s ∂μ) (∫ s, v s ∂μ) (∫ s, z s ∂μ) := by
  refine ⟨?_, ?_, average_disk hw hv (h.mono fun _ hs => hs.2.2)⟩
  · simpa using strict_average (integrable_const 0) hw (h.mono fun _ hs => hs.1)
  · have hneg := strict_average (hz.add hw) (integrable_const 0) (h.mono fun _ hs => hs.2.1)
    simpa only [Pi.add_apply, integral_add hz hw, integral_zero] using hneg

end Average

/-- Convolution against a probability law for the shift. -/
def smooth (μ : Measure ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s, W (x - s) ∂μ

section Convolution
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {W V Z : ℝ → ℝ} {x r : ℝ}

/-- The value and slope need only be Lipschitz on the sampled collar.
The second derivative is used almost everywhere at the sampled points.
This covers a continuous slope with a corner at the join. -/
theorem smooth_derivatives (hr : 0 < r)
    (hW : ∀ t, HasDerivAt W (V t) t) (hV : Continuous V)
    (hint : ∀ᶠ y in 𝓝 x, Integrable (fun s => W (y - s)) μ)
    (hZ : AEStronglyMeasurable (fun s => Z (x - s)) μ)
    {L₀ L₁ : ℝ}
    (hLipW : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₀) (fun y => W (y - s)) (ball x r))
    (hLipV : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₁) (fun y => V (y - s)) (ball x r))
    (hd : ∀ᵐ s ∂μ, HasDerivAt V (Z (x - s)) (x - s)) :
    Integrable (fun s => V (x - s)) μ ∧ Integrable (fun s => Z (x - s)) μ ∧
      (∀ᶠ y in 𝓝 x, HasDerivAt (smooth μ W) (smooth μ V y) y) ∧
      HasDerivAt (deriv (smooth μ W)) (smooth μ Z x) x := by
  have wc : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW t).continuousAt
  have wm (y : ℝ) : AEStronglyMeasurable (fun s => W (y - s)) μ :=
    (wc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have vm (y : ℝ) : AEStronglyMeasurable (fun s => V (y - s)) μ :=
    (hV.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hfirst : ∀ᶠ y in 𝓝 x, Integrable (fun s => V (y - s)) μ ∧
      HasDerivAt (smooth μ W) (smooth μ V y) y := by
    filter_upwards [hint, ball_mem_nhds x hr] with y hy hyb
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hyb)
    refine hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun t s => W (t - s)) (F' := fun s => V (y - s))
      (bound := fun _ => L₀) hε (Eventually.of_forall wm) hy (vm y)
      (hLipW.mono fun s hs => hs.mono hsub) (integrable_const _) ?_
    refine Eventually.of_forall fun s => ?_
    simpa [Function.comp_def] using
      (hW (y - s)).comp y ((hasDerivAt_id' y).sub_const s)
  have hd₁ : deriv (smooth μ W) =ᶠ[𝓝 x] smooth μ V :=
    hfirst.mono fun _ hy => hy.2.deriv
  obtain ⟨hzint, hd₂⟩ : Integrable (fun s => Z (x - s)) μ ∧
      HasDerivAt (smooth μ V) (smooth μ Z x) x := by
    refine hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun t s => V (t - s)) (F' := fun s => Z (x - s))
      (bound := fun _ => L₁) hr (Eventually.of_forall vm) hfirst.self_of_nhds.1 hZ
      hLipV (integrable_const _) ?_
    filter_upwards [hd] with s hs
    simpa [Function.comp_def] using hs.comp x ((hasDerivAt_id' x).sub_const s)
  exact ⟨hfirst.self_of_nhds.1, hzint, hfirst.mono fun _ hy => hy.2,
    hd₂.congr_of_eventuallyEq hd₁⟩

/-- The actual function and both derivatives satisfy the strict conditions. -/
theorem smooth_good (hr : 0 < r)
    (hW : ∀ t, HasDerivAt W (V t) t) (hV : Continuous V)
    (hint : ∀ᶠ y in 𝓝 x, Integrable (fun s => W (y - s)) μ)
    (hZ : AEStronglyMeasurable (fun s => Z (x - s)) μ)
    {L₀ L₁ : ℝ}
    (hLipW : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₀) (fun y => W (y - s)) (ball x r))
    (hLipV : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₁) (fun y => V (y - s)) (ball x r))
    (hd : ∀ᵐ s ∂μ, HasDerivAt V (Z (x - s)) (x - s))
    (hg : ∀ᵐ s ∂μ, Good (W (x - s)) (V (x - s)) (Z (x - s))) :
    Good (smooth μ W x) (deriv (smooth μ W) x) (deriv (deriv (smooth μ W)) x) := by
  obtain ⟨hvint, hzint, hd₁, hd₂⟩ := smooth_derivatives hr hW hV hint hZ hLipW hLipV hd
  rw [hd₁.self_of_nhds.deriv, hd₂.deriv]
  exact average_good hint.self_of_nhds hvint hzint hg
end Convolution

section Blend

/-- Coordinates in the order value, slope, second derivative. -/
abbrev Jet := ℝ × ℝ × ℝ

def jet (W : ℝ → ℝ) (x : ℝ) : Jet := (W x, deriv W x, deriv (deriv W) x)

def admissible (j : Jet) : Prop := Good j.1 j.2.1 j.2.2

def blend (W χ D : ℝ → ℝ) (x : ℝ) : ℝ := W x + χ x * D x

/-- The jet of W + χ D, with D the difference of the smoothed and original profiles. -/
def blendJet (w c d : Jet) : Jet :=
  (w.1 + c.1 * d.1,
   w.2.1 + (c.2.1 * d.1 + c.1 * d.2.1),
   w.2.2 + ((c.2.2 * d.1 + c.2.1 * d.2.1) + (c.2.1 * d.2.1 + c.1 * d.2.2)))

/-- Only local differentiability is needed on the fixed transition bands. -/
def TwiceAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x

theorem jet_blend {W χ D : ℝ → ℝ} {x : ℝ}
    (hW : TwiceAt W x) (hχ : TwiceAt χ x) (hD : TwiceAt D x) :
    jet (blend W χ D) x = blendJet (jet W x) (jet χ x) (jet D x) := by
  have hfirst : deriv (blend W χ D) =ᶠ[𝓝 x] fun y =>
      deriv W y + (deriv χ y * D y + χ y * deriv D y) := by
    filter_upwards [hW.1, hχ.1, hD.1] with y hw hc hd
    exact (hw.hasDerivAt.fun_add (hc.hasDerivAt.fun_mul hd.hasDerivAt)).deriv
  have hc := hχ.1.self_of_nhds.hasDerivAt
  have hd := hD.1.self_of_nhds.hasDerivAt
  have hsecond := (hW.2.hasDerivAt.fun_add
    ((hχ.2.hasDerivAt.fun_mul hd).fun_add (hc.fun_mul hD.2.hasDerivAt))).congr_of_eventuallyEq
      hfirst
  exact Prod.ext rfl (Prod.ext hfirst.eq_of_nhds hsecond.deriv)

private theorem admissible_open : IsOpen {j : Jet | admissible j} := by
  have hw : Continuous (fun j : Jet => j.1) := continuous_fst
  have hv : Continuous (fun j : Jet => j.2.1) := continuous_snd.fst
  have hz : Continuous (fun j : Jet => j.2.2) := continuous_snd.snd
  exact (isOpen_lt continuous_const hw).inter
    ((isOpen_lt (hz.add hw) continuous_const).inter
      (isOpen_lt ((hw.pow 2).add (hv.pow 2)) continuous_const))

private theorem blendJet_cont {X : Type*} [TopologicalSpace X] {w c d : X → Jet}
    (hw : Continuous w) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => blendJet (w x) (c x) (d x) := by
  exact (hw.fst.add (hc.fst.mul hd.fst)).prodMk <|
    (hw.snd.fst.add ((hc.snd.fst.mul hd.fst).add (hc.fst.mul hd.snd.fst))).prodMk <|
    hw.snd.snd.add (((hc.snd.snd.mul hd.fst).add (hc.snd.fst.mul hd.snd.fst)).add
      ((hc.snd.fst.mul hd.snd.fst).add (hc.fst.mul hd.snd.snd)))

/-- One tolerance works on an entire compact transition band K. The constant
may depend on the cutoff and the band. No uniformity over shrinking collars
is assumed. The norm on Jet is the maximum of the three coordinate norms. -/
theorem compact_blend {K : Set ℝ} (hK : IsCompact K) {W χ : ℝ → ℝ}
    (hW : ContinuousOn (jet W) K) (hχ : ContinuousOn (jet χ) K)
    (dW : ∀ x ∈ K, TwiceAt W x) (dχ : ∀ x ∈ K, TwiceAt χ x)
    (hg : ∀ x ∈ K, admissible (jet W x)) :
    ∃ δ > (0 : ℝ), ∀ D : ℝ → ℝ, ∀ x ∈ K, TwiceAt D x → ‖jet D x‖ < δ →
      admissible (jet (blend W χ D) x) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K × Jet → Jet := fun y => blendJet (jet W y.1) (jet χ y.1) y.2
  have hF : Continuous F :=
    blendJet_cont (hW.restrict.comp continuous_fst) (hχ.restrict.comp continuous_fst)
      continuous_snd
  have hzero : (Set.univ : Set K) ×ˢ ({0} : Set Jet) ⊆
      F ⁻¹' {j | admissible j} := by
    rintro ⟨x, d⟩ ⟨_, hd⟩
    have hd0 : d = 0 := hd
    change admissible (blendJet (jet W x) (jet χ x) d)
    rw [hd0]
    simpa [blendJet] using hg x x.property
  obtain ⟨U, V, _, ho, hU, hV, hp⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (admissible_open.preimage hF) hzero
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hV (Set.mem_singleton 0)))
  refine ⟨δ, hδ, ?_⟩
  intro D x hx dD hsmall
  rw [jet_blend (dW x hx) (dχ x hx) dD]
  have hd : jet D x ∈ V := hs (by simpa [Metric.mem_ball] using hsmall)
  exact hp (show (⟨x, hx⟩, jet D x) ∈ U ×ˢ V from ⟨hU (Set.mem_univ _), hd⟩)

end Blend

section Approximation

/-- At a point, smoothing averages the two-jet. -/
def AveragesJet (μ : Measure ℝ) (W : ℝ → ℝ) (x : ℝ) : Prop :=
  TwiceAt (smooth μ W) x ∧ Integrable (fun s => jet W (x - s)) μ ∧
  jet (smooth μ W) x = ∫ s, jet W (x - s) ∂μ

theorem averagesJet_of_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {W : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hW : Differentiable ℝ W) (hV : Continuous (deriv W))
    (hint : ∀ᶠ y in 𝓝 x, Integrable (fun s => W (y - s)) μ)
    (hZ : AEStronglyMeasurable (fun s => deriv (deriv W) (x - s)) μ)
    {L₀ L₁ : ℝ}
    (hLipW : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₀) (fun y => W (y - s)) (ball x r))
    (hLipV : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs L₁) (fun y => deriv W (y - s)) (ball x r))
    (hd : ∀ᵐ s ∂μ, DifferentiableAt ℝ (deriv W) (x - s)) :
    AveragesJet μ W x := by
  obtain ⟨hv, hz, hd₁, hd₂⟩ := smooth_derivatives hr (fun t => (hW t).hasDerivAt)
    hV hint hZ hLipW hLipV (hd.mono fun _ hs => hs.hasDerivAt)
  have hw := hint.self_of_nhds
  refine ⟨⟨hd₁.mono fun _ h => h.differentiableAt, hd₂.differentiableAt⟩,
    hw.prodMk (hv.prodMk hz), ?_⟩
  unfold jet
  rw [hd₁.self_of_nhds.deriv, hd₂.deriv, integral_pair hw (hv.prodMk hz),
    integral_pair hv hz]
  rfl

theorem twiceAt_sub {f g : ℝ → ℝ} {x : ℝ} (hf : TwiceAt f x) (hg : TwiceAt g x) :
    TwiceAt (f - g) x ∧ jet (f - g) x = jet f x - jet g x := by
  have hfirst : deriv (f - g) =ᶠ[𝓝 x] deriv f - deriv g := by
    filter_upwards [hf.1, hg.1] with y fy gy
    exact deriv_sub fy gy
  have hsecond := (hf.2.hasDerivAt.sub hg.2.hasDerivAt).congr_of_eventuallyEq hfirst
  refine ⟨⟨?_, hsecond.differentiableAt⟩, Prod.ext rfl (Prod.ext hfirst.eq_of_nhds hsecond.deriv)⟩
  filter_upwards [hf.1, hg.1] with y fy gy
  exact fy.sub gy

/-- Uniform C² approximation on compact transition bands. The radius is independent
of the probability law, as long as the sampled shifts are small almost surely
and both derivative identities hold. Continuity is needed only at band points. -/
theorem uniform_jet_approximation {K : Set ℝ} (hK : IsCompact K) {W : ℝ → ℝ}
    (hW : ∀ x ∈ K, ContinuousAt (jet W) x) (dW : ∀ x ∈ K, TwiceAt W x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ s ∂μ, ‖s‖ < δ) →
      ∀ x ∈ K, AveragesJet μ W x →
        TwiceAt (smooth μ W - W) x ∧ ‖jet (smooth μ W - W) x‖ < ε := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (jet W) hW (dist_mem_uniformity (half_pos hε)))
  refine ⟨δ, hδ, ?_⟩
  intro μ inst hμ x hx hav
  obtain ⟨hD, hjet⟩ := twiceAt_sub hav.1 (dW x hx)
  refine ⟨hD, ?_⟩
  have hb : ∀ᵐ s ∂μ, ‖jet W (x - s) - jet W x‖ ≤ ε / 2 := by
    filter_upwards [hμ] with s hsmall
    have hs' : dist x (x - s) < δ := by simpa [dist_eq_norm] using hsmall
    have bound : dist (jet W x) (jet W (x - s)) < ε / 2 := hs hs' hx
    rw [dist_comm, dist_eq_norm] at bound
    exact bound.le
  have hnorm := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hav.2.1 (integrable_const _), integral_const, measureReal_univ_eq_one,
    one_smul, mul_one] at hnorm
  rw [hjet, hav.2.2]
  exact lt_of_le_of_lt hnorm (half_lt_self hε)

/-- The compact cutoff step for every sufficiently small smoothing radius. -/
theorem compact_smooth_blend {K : Set ℝ} (hK : IsCompact K) {W χ : ℝ → ℝ}
    (hW : ∀ x ∈ K, ContinuousAt (jet W) x) (hχ : ContinuousOn (jet χ) K)
    (dW : ∀ x ∈ K, TwiceAt W x) (dχ : ∀ x ∈ K, TwiceAt χ x)
    (hg : ∀ x ∈ K, admissible (jet W x)) :
    ∃ δ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ s ∂μ, ‖s‖ < δ) →
      ∀ x ∈ K, AveragesJet μ W x →
        admissible (jet (blend W χ (smooth μ W - W)) x) := by
  obtain ⟨ε, hε, hblend⟩ := compact_blend hK (fun x hx => (hW x hx).continuousWithinAt)
    hχ dW dχ hg
  obtain ⟨δ, hδ, happ⟩ := uniform_jet_approximation hK hW dW hε
  refine ⟨δ, hδ, ?_⟩
  intro μ inst hμ x hx hav
  obtain ⟨hd, hsmall⟩ := happ μ hμ x hx hav
  exact hblend _ x hx hd hsmall

end Approximation
end Diameter.Smoothing
