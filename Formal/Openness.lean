import Formal.Blend
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Curvature openness on a compact varying band

The two parameters are c (the linear part of the profile) and b (k times
the cap scale s). The compact set S contains the spatial and plane data.
Continuity is only required at points on the zero-parameter slice. The tube
argument treats the lower bound itself as a third parameter. Thus no
pre-existing uniform positive bound or global choice of frames is required.

The coordinate lemmas use a matrix of metric values, its first and second
coordinate partial derivatives and two spanning vectors. They prove continuity
of the coordinate expression for sectional curvature. Identification with the
geometric metric and construction of the compact space of plane data are
external geometric inputs.
-/

open Set Filter Topology
noncomputable section

namespace Diameter.Openness

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- On a compact set, pointwise positivity at parameter zero yields a
uniform strictly positive margin throughout a parameter box. -/
theorem uniform_positive (hS : IsCompact S) (K : (ℝ × ℝ) × X → ℝ)
    (hc : ∀ x ∈ S, ContinuousAt K ((0,0),x))
    (hp : ∀ x ∈ S, 0 < K ((0,0),x)) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧
      ∀ c b : ℝ, |c| < δ → |b| < δ → ∀ x ∈ S, μ < K ((c,b),x) := by
  have h : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((0,0),0), ∀ x ∈ S, p.2 < K (p.1,x) := by
    refine hS.eventually_forall_of_forall_eventually
      (P := fun (p : (ℝ × ℝ) × ℝ) x => p.2 < K (p.1,x)) ?_
    intro x hx
    let F : ((ℝ × ℝ) × ℝ) × X → (ℝ × ℝ) × X := fun z => (z.1.1,z.2)
    have hF : Continuous F := continuous_fst.fst.prodMk continuous_snd
    have hK : ContinuousAt (K ∘ F) (((0,0),0),x) :=
      (hc x hx).comp (f := F) (hF.continuousAt (x := (((0,0),0),x)))
    exact continuous_fst.snd.continuousAt.eventually_lt hK (hp x hx)
  obtain ⟨d,hd,hbox⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d/2,d,by positivity,hd,?_⟩
  intro c b hc' hb
  apply hbox (y := ((c,b),d/2))
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨⟨hc',hb⟩,by rw [abs_of_pos (by positivity : 0 < d / 2)]; linarith⟩

/-- A single threshold for both parameters and all 1 ≤ k ≤ 2. The second
conclusion gives the strict lower bound after the metric is scaled by s². -/
theorem scaled_positive (hS : IsCompact S) (K : (ℝ × ℝ) × X → ℝ)
    (hc : ∀ x ∈ S, ContinuousAt K ((0,0),x))
    (hp : ∀ x ∈ S, 0 < K ((0,0),x)) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧
      ∀ c k s : ℝ, |c| < δ → 1 ≤ k → k ≤ 2 → 0 < s → s < δ →
      ∀ x ∈ S, μ < K ((c,k*s),x) ∧ 1 < K ((c,k*s),x) / s^2 := by
  obtain ⟨μ,d,hμ,hd,h⟩ := uniform_positive hS K hc hp
  refine ⟨μ,min (d/2) (min 1 μ),hμ,lt_min (by positivity) (lt_min zero_lt_one hμ),?_⟩
  intro c k s hcd hk hk' hs hsd x hx
  obtain ⟨hsd',hu⟩ := lt_min_iff.mp hsd
  obtain ⟨hs₁,hsμ⟩ := lt_min_iff.mp hu
  have hb : |k*s| < d := by
    rw [abs_of_pos (mul_pos (zero_lt_one.trans_le hk) hs)]
    nlinarith
  have hck := h c (k*s) (by linarith [(lt_min_iff.mp hcd).1]) hb x hx
  refine ⟨hck,(lt_div_iff₀ (sq_pos_of_pos hs)).mpr ?_⟩
  nlinarith

private theorem sumAt {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
    {f : Z → ι → ℝ} {z : Z} (h : ∀ i, ContinuousAt (fun u => f u i) z) :
    ContinuousAt (fun u => ∑ i, f u i) z :=
  tendsto_finset_sum (f := fun i u => f u i) (a := f z) Finset.univ (fun i _ => h i)

/-- Coordinate data at a point, with d i j k = ∂ᵢ gⱼₖ and
dd i j k l = ∂ᵢ∂ⱼ gₖₗ. The two vectors can be any spanning frame. -/
structure Jet (ι : Type*) where
  g : Matrix ι ι ℝ
  d : ι → ι → ι → ℝ
  dd : ι → ι → ι → ι → ℝ
  v : ι → ℝ
  w : ι → ℝ

namespace Jet

variable {ι Z : Type*} [TopologicalSpace Z] {J : Z → Jet ι} {z : Z}

/-- Joint continuity of the metric coefficients, both coordinate derivatives
and the two vectors at one parameter/point/frame triple. -/
structure RegularAt (J : Z → Jet ι) (z : Z) : Prop where
  metric : ∀ i j, ContinuousAt (fun u => (J u).g i j) z
  first : ∀ i j k, ContinuousAt (fun u => (J u).d i j k) z
  second : ∀ i j k l, ContinuousAt (fun u => (J u).dd i j k l) z
  left : ∀ i, ContinuousAt (fun u => (J u).v i) z
  right : ∀ i, ContinuousAt (fun u => (J u).w i) z

def gamma (a : Jet ι) (i j k : ι) : ℝ :=
  (a.d i j k + a.d j i k - a.d k i j) / 2

theorem gamma_continuous (h : RegularAt J z) (i j k : ι) :
    ContinuousAt (fun u => (J u).gamma i j k) z :=
  (((h.first i j k).add (h.first j i k)).sub (h.first k i j)).div_const 2

variable [Fintype ι]

def pair (a : Jet ι) (v w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, a.g i j * v i * w j

def areaSq (a : Jet ι) : ℝ :=
  a.pair a.v a.v * a.pair a.w a.w - (a.pair a.v a.w)^2

theorem pair_continuous (h : RegularAt J z) {v w : Z → ι → ℝ}
    (hv : ∀ i, ContinuousAt (fun u => v u i) z)
    (hw : ∀ j, ContinuousAt (fun u => w u j) z) :
    ContinuousAt (fun u => (J u).pair (v u) (w u)) z := by
  unfold pair
  apply sumAt
  intro i
  apply sumAt
  intro j
  exact ((h.metric i j).mul (hv i)).mul (hw j)

theorem areaSq_continuous (h : RegularAt J z) :
    ContinuousAt (fun u => (J u).areaSq) z := by
  let v := fun u => (J u).v
  let w := fun u => (J u).w
  have hv := pair_continuous h (v := v) (w := v) h.left h.left
  have hw := pair_continuous h (v := w) (w := w) h.right h.right
  have hvw := pair_continuous h (v := v) (w := w) h.left h.right
  exact (hv.mul hw).sub (hvw.pow 2)

variable [DecidableEq ι]

/-- Lowered coordinate curvature G(R(∂ᵢ,∂ⱼ)∂ₖ,∂ₗ). -/
def component (a : Jet ι) (i j k l : ι) : ℝ :=
  (a.dd i k j l - a.dd i l j k - a.dd j k i l + a.dd j l i k) / 2 +
  ∑ p, ∑ q, a.g⁻¹ p q *
    (a.gamma i k p * a.gamma j l q - a.gamma i l p * a.gamma j k q)

def numerator (a : Jet ι) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a.component i j k l * a.v i * a.w j * a.w k * a.v l

def sectional (a : Jet ι) : ℝ := a.numerator / a.areaSq

theorem inverse_continuous (h : RegularAt J z) (hd : (J z).g.det ≠ 0) (i j : ι) :
    ContinuousAt (fun u => (J u).g⁻¹ i j) z := by
  have hG : ContinuousAt (fun u => (J u).g) z := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    exact h.metric a
  have hi : ContinuousAt Ring.inverse (J z).g.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  have he : Continuous (fun A : Matrix ι ι ℝ => A i j) :=
    continuous_id.matrix_elem i j
  have hh : ContinuousAt (fun u => (J u).g⁻¹) z :=
    (continuousAt_matrix_inv (J z).g hi).comp (f := fun u => (J u).g) hG
  exact he.continuousAt.comp hh

theorem component_continuous (h : RegularAt J z) (hd : (J z).g.det ≠ 0)
    (i j k l : ι) : ContinuousAt (fun u => (J u).component i j k l) z := by
  unfold component
  refine ContinuousAt.add ?_ ?_
  · exact ((((h.second i k j l).sub (h.second i l j k)).sub
      (h.second j k i l)).add (h.second j l i k)).div_const 2
  apply sumAt
  intro p
  apply sumAt
  intro q
  exact (inverse_continuous h hd p q).mul
    (((gamma_continuous h i k p).mul (gamma_continuous h j l q)).sub
      ((gamma_continuous h i l p).mul (gamma_continuous h j k q)))

theorem numerator_continuous (h : RegularAt J z) (hd : (J z).g.det ≠ 0) :
    ContinuousAt (fun u => (J u).numerator) z := by
  unfold numerator
  apply sumAt
  intro i
  apply sumAt
  intro j
  apply sumAt
  intro k
  apply sumAt
  intro l
  exact ((((component_continuous h hd i j k l).mul (h.left i)).mul
    (h.right j)).mul (h.right k)).mul (h.left l)

/-- No moving orthonormalization is necessary. A nonsingular metric and a
nondegenerate reference plane suffice for continuity at the center. -/
theorem sectional_continuous (h : RegularAt J z) (hd : (J z).g.det ≠ 0)
    (ha : (J z).areaSq ≠ 0) : ContinuousAt (fun u => (J u).sectional) z :=
  (numerator_continuous h hd).div (areaSq_continuous h) ha

end Jet

/-- Only a local coordinate description is required at each point and plane.
A different chart, with a different local spanning frame, can be used at
each x. The coordinate expressions away from the chart do not matter. -/
def LocalAt (n : ℕ) (K : (ℝ × ℝ) × X → ℝ) (x : X) : Prop :=
  ∃ J : (ℝ × ℝ) × X → Jet (Fin n), Jet.RegularAt J ((0,0),x) ∧
    (J ((0,0),x)).g.det ≠ 0 ∧ (J ((0,0),x)).areaSq ≠ 0 ∧
    (fun y => (J y).sectional) =ᶠ[𝓝 ((0,0),x)] K

theorem LocalAt.continuousAt {n : ℕ} {K : (ℝ × ℝ) × X → ℝ} {x : X}
    (h : LocalAt n K x) : ContinuousAt K ((0,0),x) := by
  obtain ⟨J,hJ,hd,ha,he⟩ := h
  exact (Jet.sectional_continuous hJ hd ha).congr he

/-- A compact band with local C² metric data and positive limiting sectional
curvature admits one common margin and one common scale threshold. -/
theorem scaled_positive_of_local {n : ℕ} (hS : IsCompact S) (K : (ℝ × ℝ) × X → ℝ)
    (hc : ∀ x ∈ S, LocalAt n K x)
    (hp : ∀ x ∈ S, 0 < K ((0,0),x)) :
    ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧
      ∀ c k s : ℝ, |c| < δ → 1 ≤ k → k ≤ 2 → 0 < s → s < δ →
      ∀ x ∈ S, μ < K ((c,k*s),x) ∧ 1 < K ((c,k*s),x) / s^2 :=
  scaled_positive hS K (fun x hx => (hc x hx).continuousAt) hp

/-! ### The coefficients of the single-profile family in the cap chart -/

namespace Band

/-- The coefficient of dt² in the normalized metric, with b = k s. -/
def radial (b t : ℝ) : ℝ := (1 - b^2*t^2)⁻¹

def radialFirst (b t : ℝ) : ℝ := 2*b^2*t * radial b t ^ 2

def radialSecond (b t : ℝ) : ℝ :=
  2*b^2 * radial b t ^ 2 + 8*b^4*t^2 * radial b t ^ 3

theorem radial_deriv {b t : ℝ} (h : 1 - b^2*t^2 ≠ 0) :
    HasDerivAt (radial b) (radialFirst b t) t := by
  have h₀ : HasDerivAt (fun y : ℝ => 1 - b^2*y^2) (-(2*b^2*t)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (b^2)).const_sub 1 using 1
    ring
  have h₁ := h₀.fun_inv h
  rw [neg_neg, div_eq_mul_inv, ← inv_pow] at h₁
  exact h₁

theorem radialSecond_deriv {b t : ℝ} (h : 1 - b^2*t^2 ≠ 0) :
    HasDerivAt (deriv (radial b)) (radialSecond b t) t := by
  have hnear : deriv (radial b) =ᶠ[𝓝 t] radialFirst b := by
    have hcont : Continuous (fun y : ℝ => 1 - b^2*y^2) := by fun_prop
    exact (hcont.continuousAt.eventually_ne h).mono fun y hy => (radial_deriv hy).deriv
  have h₁ := ((hasDerivAt_id' t).const_mul (2*b^2)).mul ((radial_deriv h).pow 2)
  have h₂ : HasDerivAt (radialFirst b) (radialSecond b t) t := by
    convert h₁ using 1
    simp only [radialSecond, radialFirst, Pi.pow_apply]
    ring
  exact h₂.congr_of_eventuallyEq hnear

/-- Concrete joint continuity of the radial coefficient and its two actual
t derivatives. The statement holds on the whole nonsingular chart. -/
theorem radial_jets {b t : X → ℝ} {x : X} (hb : ContinuousAt b x)
    (ht : ContinuousAt t x) (hn : 1 - b x^2*t x^2 ≠ 0) :
    ContinuousAt (fun y => radial (b y) (t y)) x ∧
    ContinuousAt (fun y => deriv (radial (b y)) (t y)) x ∧
    ContinuousAt (fun y => deriv (deriv (radial (b y))) (t y)) x := by
  have hden : ContinuousAt (fun y => 1 - b y^2*t y^2) x :=
    continuousAt_const.sub ((hb.pow 2).mul (ht.pow 2))
  have hN : ∀ᶠ y in 𝓝 x, 1 - b y^2*t y^2 ≠ 0 := hden.eventually_ne hn
  have hf : ContinuousAt (fun y => radial (b y) (t y)) x := hden.inv₀ hn
  have h₁ : ContinuousAt (fun y => radialFirst (b y) (t y)) x := by
    unfold radialFirst
    exact (((continuousAt_const.mul (hb.pow 2)).mul ht).mul (hf.pow 2))
  have h₂ : ContinuousAt (fun y => radialSecond (b y) (t y)) x := by
    unfold radialSecond
    exact ((continuousAt_const.mul (hb.pow 2)).mul (hf.pow 2)).add
      (((continuousAt_const.mul (hb.pow 4)).mul (ht.pow 2)).mul (hf.pow 3))
  refine ⟨hf, h₁.congr ?_, h₂.congr ?_⟩
  · exact hN.mono fun y hy => (radial_deriv hy).deriv.symm
  · exact hN.mono fun y hy => (radialSecond_deriv hy).deriv.symm

/-- On the zero parameter slice the radial jets are exactly (1,0,0). -/
theorem radial_zero (t : ℝ) :
    radial 0 t = 1 ∧ deriv (radial 0) t = 0 ∧ deriv (deriv (radial 0)) t = 0 := by
  have h : 1 - (0:ℝ)^2*t^2 ≠ 0 := by simp
  rw [(radialSecond_deriv h).deriv, (radial_deriv h).deriv]
  simp [radialFirst, radialSecond, radial]

/-- Joint continuity in the blend parameter and spatial coordinate. -/
theorem blend_jets {c t : X → ℝ} {x : X} (hc : ContinuousAt c x)
    (ht : ContinuousAt t x) :
    ContinuousAt (fun y => Blend.F (c y) (t y)) x ∧
    ContinuousAt (fun y => deriv (Blend.F (c y)) (t y)) x ∧
    ContinuousAt (fun y => deriv (deriv (Blend.F (c y))) (t y)) x := by
  have hf : ContinuousAt (fun y => CapProfile.f (t y)) x :=
    CapProfile.smooth_f.continuous.continuousAt.comp ht
  have hs : ContinuousAt (fun y => CapProfile.slope (t y)) x :=
    (CapProfile.hasDerivAt_slope (t x)).continuousAt.comp ht
  have hr : ContinuousAt (fun y => CapProfile.radial (t y)) x := by
    have hR : Continuous CapProfile.radial := by
      unfold CapProfile.radial
      exact (continuous_const.add (continuous_id.pow 2)).div
        (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).pow 2))
        (fun t => by dsimp; positivity)
    exact hR.continuousAt.comp ht
  have hd : ContinuousAt (fun y => 1-c y) x := continuousAt_const.sub hc
  simp only [Blend.second_F, Blend.deriv_F]
  exact ⟨(hc.mul ht).add (hd.mul hf),hc.add (hd.mul hs),hd.mul (hr.neg.mul hf)⟩

end Band
#print axioms uniform_positive
#print axioms scaled_positive
#print axioms Jet.sectional_continuous
#print axioms scaled_positive_of_local
#print axioms Band.radial_jets
#print axioms Band.blend_jets
end Diameter.Openness
