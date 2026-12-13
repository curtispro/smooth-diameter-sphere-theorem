import Formal.TwistProduct
import Formal.TwistTotal

/-! Exact germ of the total metric in the product region. -/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.TwistProduct
open TwistMetric TwistMark TwistNorth Stereo Stereo.Interior DoubleWarp
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L ε A u s₀ : ℝ} {f w r : ℝ → ℝ} {b : Base} {z : E → Space} {j : Lie → ℍ}
  {q : Triple E Lie}

lemma shifted_eq (hj : DifferentiableAt ℝ j q.2.2) (U : Triple E Lie)
    (hq : ‖x L z q‖ = 1)
    (hc : u = 0 ∨ a < Compression.height (embed (x L z q))) :
    Base.shifted u (x L z) (g E j) q U = fderiv ℝ j q.2.2 U.2.2 := by
  change (u • Differential.A a 1 (embed (x L z q)) (embed (fderiv ℝ (x L z) q U))) *
    (g E j q) + fderiv ℝ (g E j) q U = _
  rw [dg hj,← pot_val hq]
  rcases hc with rfl|hc
  · rw [zero_smul,zero_mul,zero_add]
  · rw [(exterior_data hc).1]
    simp

theorem coefficients (G : Splice.Good L ε A f w)
    (hb : b.W = W G.room f)
    (hr : ∀ s ∈ Ioo 0 L, ∀ Z, ‖Z‖ = 1 → ⟪N,Z⟫ = 0 →
      b.r (point (Marking.marking L (L-s)) Z) = r s)
    (hs : s₀ ∈ Ioo 0 L)
    (hc : u = 0 ∨ a < Compression.height (embed (x L z (s₀,0,0))))
    (he : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0 ∧
      ∀ U W, ⟪fderiv ℝ z v U,fderiv ℝ z v W⟫ =
        (1/(f s₀)^2) * roundPair (f s₀) v U W)
    (hj : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ j v ∧ ‖j v‖ = 1 ∧
      ∀ U W, ⟪fderiv ℝ j v U,fderiv ℝ j v W⟫ =
        (1/(r s₀)^2) * roundPair (r s₀) v U W) :
    ∀ᶠ q in 𝓝 ((s₀,0,0) : Triple E Lie), ∀ U W,
      b.total u (x L z) (g E j) q U W = DoubleWarp.metric f r (f s₀) (r s₀) q U W := by
  let p : Triple E Lie := (s₀,0,0)
  have h₁ : Tendsto (fun q : Triple E Lie => q.1) (𝓝 p) (𝓝 s₀) := continuousAt_fst
  have h₂ : Tendsto (fun q : Triple E Lie => q.2.1) (𝓝 p) (𝓝 0) := continuousAt_snd.fst
  have h₃ : Tendsto (fun q : Triple E Lie => q.2.2) (𝓝 p) (𝓝 0) := continuousAt_snd.snd
  have hc' : ∀ᶠ q in 𝓝 p, u = 0 ∨ a < Compression.height (embed (x L z q)) := by
    rcases hc with hc|hc
    · exact Eventually.of_forall fun _ => Or.inl hc
    have hx := smooth_x L (q := p) he.self_of_nhds.1
    have hd : ContinuousAt (fun q => Compression.height (embed (x L z q))) p :=
      Compression.smooth_height.continuous.continuousAt.comp
        (embed.continuous.continuousAt.comp hx.continuousAt)
    exact (hd.eventually (lt_mem_nhds hc)).mono fun _ h => Or.inr h
  filter_upwards [h₁.eventually (isOpen_Ioo.eventually_mem hs),
    h₂.eventually (eventually_eventually_nhds.mpr he),h₃.eventually hj,hc']
    with q hq hz hg hclear
  intro U V
  obtain ⟨hd,hu,hn,hpair⟩ := hz.self_of_nhds
  have hn' := hz.mono fun _ h => h.2.2.1
  have hu' := hz.mono fun _ h => h.2.1
  have dz := hd.differentiableAt (by simp)
  have dj := hg.1.differentiableAt (by simp)
  have hx : ‖x L z q‖ = 1 := (ortho hu hn).1
  have hr' : b.r (x L z q) = r q.1 := hr _ hq _ hu hn
  have hw := weight G (q := q) hq dz hn' hu'
  have ho (W : E) :
      ⟪direction (Marking.marking L (L-q.1)) (z q.2.1),fderiv ℝ z q.2.1 W⟫ = 0 :=
    tangent (dN dz hn' W) (dZ dz hu' W)
  have ho₂ : ⟪fderiv ℝ z q.2.1 U.2.1,direction (Marking.marking L (L-q.1)) (z q.2.1)⟫ = 0 := by rw [real_inner_comm,ho]
  rw [Base.total_apply,shifted_eq dj U hx hclear,shifted_eq dj V hx hclear,
    hb,hr',hw,hw,hg.2.2]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    (ortho (θ := Marking.marking L (L-q.1)) hu hn).2.1,ho,
    ho₂,hpair,
    DoubleWarp.metric,warpPair]
  ring

#print axioms coefficients
end Diameter.TwistProduct
