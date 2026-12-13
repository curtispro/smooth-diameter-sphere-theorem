import Formal.QuotCheckTwist
import Formal.QuotCheckBuild
import Formal.TwistWeights
import Formal.AngularLift
import Formal.AngularLatitude

/-!
# Full nonpolar product region on the marked six-sphere

Choose polar coordinates for an arbitrary nonpolar point and construct
the pair of scaled orthographic charts. The same proof applies during
connection deformation off the support and for all radii in the removal
deformation at every nonpolar point. The only analytical hypotheses for
the concrete corollaries are those of the constructed radial profiles.
-/
noncomputable section
open Filter Topology Module Real Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric TwistNorth Stereo Stereo.Interior AngularPolar
open DoubleWarp (Triple)
open TwistProduct (x g)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L ε A u s : ℝ} {f w r : ℝ → ℝ} {b : Base} {Z : Space}

private abbrev Five := EuclideanSpace ℝ (Fin 5)

theorem product_chart (G : Splice.Good L ε A f w)
    (hb : b.W = W G.room f)
    (hr : ∀ s ∈ Ioo 0 L, ∀ Z, ‖Z‖ = 1 → ⟪N,Z⟫ = 0 →
      b.r (point (Marking.marking L (L-s)) Z) = r s)
    (hs : s ∈ Ioo 0 L) (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0)
    (hc : u = 0 ∨ a < Compression.height (embed (point (Marking.marking L (L-s)) Z)))
    (hR : Continuous r) (hpos : 0 < r s) :
    ∃ (z : Five → Space) (j : Lie → ℍ) (K : Lie →L[ℝ] Five), z 0 = Z ∧
      ProductChart b u f r s (x L z) (g Five j) K := by
  have hd : finrank ℝ Five = 5 := by simp [Five]
  have hd' : finrank ℝ Space = finrank ℝ Five + 2 := by rw [real_dimension,hd]
  have hF := (G.loss s hs).1
  obtain ⟨z,hz,he⟩ := scaled_chart N Z TwistNorth.unit hZ hN hd' hF
  obtain ⟨K,hK,hk⟩ := scaled_lift hZ hN hd' hF hz he
  obtain ⟨j,hj₀,hj,hdj⟩ := group_chart hpos
  have hc' : u = 0 ∨ a < Compression.height (embed (x L z (s,0,0))) := by
    simpa only [x,hz] using hc
  have coeff := TwistProduct.coefficients G hb hr hs hc' he hj
  let p : Triple Five Lie := (s,0,0)
  have h₂ : Tendsto (fun q : Triple Five Lie => q.2.1) (𝓝 p) (𝓝 0) := continuousAt_snd.fst
  have h₃ : Tendsto (fun q : Triple Five Lie => q.2.2) (𝓝 p) (𝓝 0) := continuousAt_snd.snd
  have dx : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (x L z) q :=
    (h₂.eventually he).mono fun _ hz => TwistProduct.smooth_x L hz.1
  have dv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (g Five j) q := by
    filter_upwards [h₃.eventually hj] with q hq
    exact hq.1.comp q contDiffAt_snd.snd
  have hx : ∀ᶠ q in 𝓝 p, ‖x L z q‖ = 1 :=
    (h₂.eventually he).mono fun _ hz => (ortho hz.2.1 hz.2.2.1).1
  have hv : ∀ᶠ q in 𝓝 p, ‖g Five j q‖ = 1 :=
    (h₃.eventually hj).mono fun _ hj => hj.2.1
  refine ⟨z,j,K,hz,?_,coeff,hK,?_,?_⟩
  · apply source_from_lengths (b := b) (u := u) hd dx dv hx hv hj₀
      G.smoothF.continuous hR hF hpos
    filter_upwards [hv,coeff] with q hq hcoeff U
    rw [← b.total_diagonal u hq,hcoeff]
  · exact TwistProduct.sphere_velocity L (he.self_of_nhds.1.differentiableAt (by simp))
      (fun a => by rw [hz]; exact hk a) r
  · exact TwistProduct.group_velocity f K hpos (hj.self_of_nhds.1.differentiableAt (by simp)) hdj

theorem product_point (G : Splice.Good L ε A f w)
    (hb : b.W = W G.room f)
    (hr : ∀ s ∈ Ioo 0 L, ∀ Z, ‖Z‖ = 1 → ⟪N,Z⟫ = 0 →
      b.r (point (Marking.marking L (L-s)) Z) = r s)
    (hi : b.Invariant) (hd : finrank ℝ V = 6)
    (hR : ContDiff ℝ ∞ r) (loss : ∀ s ∈ Ioo 0 L, North.LossAt f r s)
    (X : Space) (hX : ‖X‖ = 1) (h₁ : X ≠ N) (h₂ : X ≠ -N)
    (hc : u = 0 ∨ a < Compression.height (embed X)) : PointTest V (b.tensor u) X := by
  obtain ⟨ρ,hρ,Z,hZ,hN,h⟩ := exists_polar G.room X hX h₁ h₂
  have hs := TwistProduct.rev hρ
  have he : X = point (Marking.marking L (L-(L-ρ))) Z := by
    rw [sub_sub_cancel]
    exact h
  rw [he] at hc ⊢
  have hl := loss (L-ρ) hs
  obtain ⟨z,j,K,hz,c⟩ := product_chart G hb hr hs hZ hN hc hR.continuous hl.2.1
  have hh := c.test hi hd G.smoothF hR hl
  simpa only [x,hz] using hh

theorem connection_exterior (G : Splice.Good L ε A f w) (hε : 0 < ε)
    (hd : finrank ℝ V = 6) (u : ℝ)
    (X : Space) (hX : ‖X‖ = 1) (h₁ : X ≠ N) (h₂ : X ≠ -N)
    (hc : u = 0 ∨ a < Compression.height (embed X)) :
    PointTest V ((base G hε).tensor u) X :=
  product_point G rfl (fun _ hs _ hz hn => TwistProduct.radius G hs hz hn)
    (base_invariant G hε) hd G.smoothW G.loss X hX h₁ h₂ hc

theorem raised_interior (G : Splice.Good L ε A f w) (hε : 0 < ε)
    (hd : finrank ℝ V = 6) (t : ℝ) (ht : 0 ≤ t)
    (X : Space) (hX : ‖X‖ = 1) (h₁ : X ≠ N) (h₂ : X ≠ -N) :
    PointTest V (((base G hε).raiseRadius t ht).tensor 0) X := by
  apply product_point (r := fun s => w s + t) G rfl _ (raised_invariant G hε t ht) hd
    (G.smoothW.add contDiff_const) (fun _ hs => raise_losses ht (G.loss _ hs)) X hX h₁ h₂ (Or.inl rfl)
  exact fun _ hs _ hz hn => congrArg (· + t) (TwistProduct.radius G hs hz hn)

#print axioms connection_exterior
#print axioms raised_interior
end Diameter.QuotCheck
