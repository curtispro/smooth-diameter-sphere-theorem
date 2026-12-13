import Formal.QuotCheckMetric
import Formal.RoundCheckChange
import Formal.MetricPath

/-!
# The coordinate test on sphere charts of arbitrary shape

The chart may use a product norm and need not be normalized.
Only the comparison parametrization uses the Euclidean norm.
The connection of the latter need only be a regular extension
in an auxiliary time variable, with agreement on a single slice.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.QuotCheck
open MetricPath
variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Tensor E} {ψ : W → E} {p : W} {φ : V → E} {R : E → W}

def tensorCoord (g : Tensor E) (ψ : W → E) (q : W) : SliceChart.Form W :=
  (g (ψ q)).bilinearComp (fderiv ℝ ψ q) (fderiv ℝ ψ q)

theorem coord_injective (ha : MetricAt (tensorCoord g ψ) p) :
    Function.Injective (fderiv ℝ ψ p) := by
  intro U W h
  by_contra he
  have hp := ha.pos _ (sub_ne_zero.mpr he)
  change 0 < g (ψ p) (fderiv ℝ ψ p (U-W)) (fderiv ℝ ψ p (U-W)) at hp
  rw [map_sub,h,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

theorem transition (hψ : ContDiffAt ℝ ∞ ψ p) (hφ : parametrized φ)
    (hc : φ 0 = ψ p) (hr : R (ψ p) = p) (hs : ContDiffAt ℝ ∞ R (ψ p))
    (hi : ∀ᶠ z in 𝓝 (ψ p), ‖z‖ = 1 → ψ (R z) = z)
    {G : ℝ × V → SliceChart.Form V} {t : ℝ}
    (he : ∀ᶠ v in 𝓝 (0:V), G (t,v) = coord g φ v) :
    ∃ F : V → W, F 0 = p ∧ ContDiffAt ℝ ∞ F 0 ∧
      Change.Pull (fun v => G (t,v)) (tensorCoord g ψ) F 0 := by
  let F := R ∘ φ
  have h₀ : F 0 = p := by rw [show F 0 = R (φ 0) from rfl,hc,hr]
  rw [← hc] at hi hs
  have hf : ContDiffAt ℝ ∞ F 0 := hs.comp _ hφ.1
  refine ⟨F,h₀,hf,?_⟩
  have hh : φ =ᶠ[𝓝 (0:V)] ψ ∘ F := by
    filter_upwards [hφ.1.continuousAt.eventually hi,hφ.2] with q hq hn
    exact (hq hn).symm
  have h₁ : ∀ᶠ q in 𝓝 (0:V), DifferentiableAt ℝ F q :=
    ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  have h₂ : ∀ᶠ q in 𝓝 (F 0), DifferentiableAt ℝ ψ q := by
    rw [h₀]
    exact ((hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  unfold Change.Pull
  filter_upwards [hh,he,hh.eventually_nhds,h₁,hf.continuousAt.eventually h₂]
    with q hq heq hq' hd hd' X Y
  have hv : φ =ᶠ[𝓝 q] ψ ∘ F := hq'
  rw [heq,coord,hq,hv.fderiv_eq,fderiv_comp q hd' hd]
  rfl

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]

theorem MetricNear.compatible {h : W → SliceChart.Form W} (a : MetricNear h p) :
    Change.Compatible h (gamma h) p := by
  have h' := eventually_eventually_nhds.mpr a
  exact ⟨a.mono fun _ ha => ha.smooth.differentiableAt (by simp),
    a.self_of_nhds.gamma_smooth.differentiableAt (by simp),a.mono fun _ ha => ha.symm,
    h'.mono fun _ ha => MetricNear.torsion ha,h'.mono fun _ ha => MetricNear.compat ha⟩

theorem test_transfer [Nontrivial V] [Nontrivial W] {F : V → W}
    {G : ℝ × V → SliceChart.Form V} {C : ℝ × V → SliceChart.Coeff V}
    {S : ℝ × V → SliceChart.Endo V} {t : ℝ} {h : W → SliceChart.Form W}
    (hd : finrank ℝ V = finrank ℝ W)
    (hr : SliceChart.Regular G C S (t,0)) (hn : ∀ X Y, G (t,0) X Y = ⟪X,Y⟫)
    (hf : ContDiffAt ℝ ∞ F 0) (hp : Change.Pull (fun v => G (t,v)) h F 0)
    (ha : MetricNear h (F 0))
    (hk : ∀ X Y, 0 < gram h (F 0) X Y → 0 < sec h (F 0) X Y)
    (X Y : V) (ho : Orthonormal ℝ ![X,Y]) :
    0 < ⟪SliceChart.sliceCurvature C (t,0) X Y Y,X⟫ := by
  let L := fderiv ℝ F 0
  have hi (U W : V) : h (F 0) (L U) (L W) = ⟪U,W⟫ :=
    (hp.self_of_nhds U W).symm.trans (hn U W)
  have hL : Function.Injective L.toLinearMap := by
    intro U W e
    change L U = L W at e
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hi,map_sub,e,sub_self,map_zero]
  have hv : L.IsInvertible :=
    ⟨(L.toLinearMap.linearEquivOfInjective hL hd).toContinuousLinearEquiv,rfl⟩
  have hx : ‖X‖ = 1 := ho.1 0
  have hy : ‖Y‖ = 1 := ho.1 1
  have hxy : ⟪X,Y⟫ = 0 := ho.2 (show (0:Fin 2) ≠ 1 by decide)
  have hg : gram h (F 0) (L X) (L Y) = 1 := by
    rw [gram,hi,hi,hi,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hy,hxy]
    norm_num
  have he := hk _ _ (hg.symm ▸ zero_lt_one : 0 < gram h (F 0) (L X) (L Y))
  rw [sec,hg,div_one] at he
  have hc := Change.riemann (Change.slice_compatible hr) ha.compatible hf hp
    ha.self_of_nhds.invertible hv X Y Y
  rw [Change.slice_riem hr] at hc
  rw [← hi]
  unfold L
  rw [hc]
  exact he

#print axioms test_transfer
end Diameter.QuotCheck
