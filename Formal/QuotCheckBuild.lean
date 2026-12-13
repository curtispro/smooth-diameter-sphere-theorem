import Formal.QuotCheckProjection

/-!
# Immersion of the product parametrization from its length formula

The six plus three source dimensions are computed explicitly. There is
no hypothesis that the derivative of the product parametrization is an
isomorphism. A positive diagonal formula supplies that fact on a germ.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric Differential
open DoubleWarp (Triple)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

theorem dim_lie : finrank ℝ Lie = 3 := by
  let L : ℍ →ₗ[ℝ] ℝ := {
    toFun := fun z => z.re
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have he : LinearMap.ker L = Lie := by ext z; rfl
  have hr : Function.Surjective L := fun y => ⟨(y : ℍ),rfl⟩
  have hl := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr,he,Quaternion.finrank_eq_four,finrank_top,finrank_self] at hl
  omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Base} {u : ℝ} {f r : ℝ → ℝ} {s : ℝ} {x : Triple E Lie → Space} {v : Triple E Lie → ℍ}

theorem source_from_lengths (hd : finrank ℝ E = 5)
    (dx : ∀ᶠ q in 𝓝 (s,0,0), ContDiffAt ℝ ∞ x q)
    (dv : ∀ᶠ q in 𝓝 (s,0,0), ContDiffAt ℝ ∞ v q)
    (hx : ∀ᶠ q in 𝓝 (s,0,0), ‖x q‖ = 1)
    (hv : ∀ᶠ q in 𝓝 (s,0,0), ‖v q‖ = 1) (h₀ : v (s,0,0) = 1)
    (hf : Continuous f) (hr : Continuous r) (hf' : 0 < f s) (hr' : 0 < r s)
    (coeff : ∀ᶠ q in 𝓝 ((s,0,0) : Triple E Lie), ∀ U,
      b.normSq u (x q) (fderiv ℝ x q U) (v q) (fderiv ℝ v q U) =
      DoubleWarp.metric f r (f s) (r s) q U U) :
    Source x v (s,0,0) := by
  refine ⟨?_,dx,dv,hx,hv,h₀,?_⟩
  · rw [finrank_prod,finrank_prod,finrank_self,hd,dim_lie]
  have hc : Continuous (fun q : Triple E Lie => DoubleWarp.heightSq (f s) q.2.1) :=
    continuous_const.sub (continuous_snd.fst.inner continuous_snd.fst)
  have he : Continuous (fun q : Triple E Lie => DoubleWarp.heightSq (r s) q.2.2) :=
    continuous_const.sub (continuous_snd.snd.inner continuous_snd.snd)
  have h₁ : 0 < DoubleWarp.heightSq (f s) (0 : E) := by
    simpa [DoubleWarp.heightSq] using sq_pos_of_pos hf'
  have h₂ : 0 < DoubleWarp.heightSq (r s) (0 : Lie) := by
    simpa [DoubleWarp.heightSq] using sq_pos_of_pos hr'
  let p : Triple E Lie := (s,0,0)
  filter_upwards [coeff,(hc.continuousAt (x := p)).eventually (lt_mem_nhds h₁),
    (he.continuousAt (x := p)).eventually (lt_mem_nhds h₂),
    ((hf.comp continuous_fst).continuousAt (x := p)).eventually (lt_mem_nhds hf'),
    ((hr.comp continuous_fst).continuousAt (x := p)).eventually (lt_mem_nhds hr')]
    with q hq h₃ h₄ h₅ h₆ U hu hv
  by_contra hn
  have hp := DoubleWarp.metric_positive (F := f) (r := r) (p := q) hf' hr' h₃ h₄ h₅ h₆ hn
  rw [← hq,hu,hv] at hp
  simp [Base.normSq,Twisting.omega] at hp

#print axioms source_from_lengths
end Diameter.QuotCheck
