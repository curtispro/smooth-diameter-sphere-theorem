import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Local sphere inverses by adjoining the scalar radial parameter.
The domain may carry any finite-dimensional real norm. -/
open Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Diameter.TwistMetric
variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphere_tangent {p : W}
    {x : W → E} (h : DifferentiableAt ℝ x p)
    (hn : ∀ᶠ q in 𝓝 p, ‖x q‖ = 1) (U : W) : ⟪x p,fderiv ℝ x p U⟫ = 0 := by
  let k (t : ℝ) := p + t • U
  have h₀ : k 0 = p := by simp [k]
  have hd : HasDerivAt k U 0 := by
    simpa [k] using (((hasDerivAt_id' (0:ℝ)).smul_const U).const_add p)
  have hr : DifferentiableAt ℝ x (k 0) := h₀.symm ▸ h
  have hh := hr.hasFDerivAt.comp_hasDerivAt 0 hd
  have hc : Tendsto k (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt,h₀] using hd.continuousAt
  have hq : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0] fun t => ‖x (k t)‖^2 := by
    filter_upwards [hc.eventually hn] with t ht
    rw [ht,one_pow]
  have ha := (hh.norm_sq.congr_of_eventuallyEq hq).unique (hasDerivAt_const _ _)
  simpa [k] using ha

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  {ψ : W → E} {p : W}
set_option maxHeartbeats 1000000
theorem sphere_inverse
    (hψ : ContDiffAt ℝ ∞ ψ p) (hy : ∀ᶠ q in 𝓝 p, ‖ψ q‖ = 1)
    (hi : Function.Injective (fderiv ℝ ψ p))
    (hd : Module.finrank ℝ E = Module.finrank ℝ W + 1) :
    ∃ R : E → W, R (ψ p) = p ∧ ContDiffAt ℝ ∞ R (ψ p) ∧
      ∀ᶠ z in 𝓝 (ψ p), ‖z‖ = 1 → ψ (R z) = z := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ _
  let f : ℝ × W → E := fun z => z.1 • ψ z.2
  let a : ℝ × W := (1,p)
  have ha : f a = ψ p := one_smul ℝ _
  have hf : ContDiffAt ℝ ∞ f a :=
    contDiffAt_fst.smul (hψ.comp a contDiffAt_snd)
  have h₁ : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have dψ := hψ.differentiableAt h₁
  have ht := sphere_tangent dψ hy
  let L := fderiv ℝ f a
  have eq (z : ℝ × W) : L z = fderiv ℝ ψ p z.2 + z.1 • ψ p := by
    have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := a)).fun_smul
      (dψ.hasFDerivAt.comp a hasFDerivAt_snd)
    change fderiv ℝ (fun q : ℝ × W => q.1 • (ψ ∘ Prod.snd) q) a z = _
    rw [he.fderiv]
    change (1:ℝ) • (fderiv ℝ ψ p z.2) + z.1 • ψ p = _
    rw [one_smul]
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨r,w⟩ e
    change L (r,w) = 0 at e
    rw [eq] at e
    have he := congrArg (fun u => ⟪ψ p,u⟫) e
    simp only [inner_add_right,ht,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hy.self_of_nhds,one_pow,mul_one,zero_add,inner_zero_right] at he
    subst r
    simp only [zero_smul,add_zero] at e
    exact Prod.ext rfl (hi (e.trans (map_zero _).symm))
  have dim : Module.finrank ℝ (ℝ × W) = Module.finrank ℝ E := by
    rw [Module.finrank_prod,Module.finrank_self,hd,add_comm]
  have hs : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
      (LinearMap.ker_eq_bot.mp hk))
  let D := ContinuousLinearEquiv.ofBijective L hk hs
  have hD : HasFDerivAt f (D : ℝ × W →L[ℝ] E) a := by
    rw [show (D : ℝ × W →L[ℝ] E) = L from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact (hf.differentiableAt h₁).hasFDerivAt
  let G := hf.localInverse hD h₁
  have hg : ContDiffAt ℝ ∞ G (f a) := hf.to_localInverse hD h₁
  have eg : G (f a) = a := hf.localInverse_apply_image hD h₁
  have inv : ∀ᶠ q in 𝓝 (f a), f (G q) = q :=
    (hf.hasStrictFDerivAt' hD h₁).eventually_right_inverse
  rw [ha] at hg eg inv
  refine ⟨fun z => (G z).2, congrArg Prod.snd eg, hg.snd, ?_⟩
  have hr : ∀ᶠ z in 𝓝 (ψ p), 0 < (G z).1 :=
    hg.fst.continuousAt.eventually (lt_mem_nhds (by change 0 < (G (ψ p)).1; rw [eg]; exact zero_lt_one))
  have hw : Tendsto (fun z => (G z).2) (𝓝 (ψ p)) (𝓝 p) := by
    have he := hg.snd.continuousAt
    simpa only [ContinuousAt,eg,a] using he
  filter_upwards [hr,hw.eventually hy,inv] with z hz hn h
  intro hu
  have he := congrArg norm h
  change ‖(G z).1 • ψ (G z).2‖ = ‖z‖ at he
  rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos hz,hu] at he
  change (G z).1 • ψ (G z).2 = z at h
  rwa [he,one_smul] at h

#print axioms sphere_inverse
end Diameter.TwistMetric
