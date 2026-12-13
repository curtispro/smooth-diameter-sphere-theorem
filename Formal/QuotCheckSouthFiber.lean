import Formal.QuotCheckBuild
import Formal.SouthCheckQuaternion

/-!
# The graph chart of the unit quaternion fiber

The imaginary component is the coordinate itself, giving its derivative
without dividing by the real component. The right inverse property and
the positive round expression on the base prove the immersion condition.
-/
noncomputable section
open Filter Topology Module Real
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric
open DoubleWarp (roundPair)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fiber (q : E × Lie) : ℍ := CoveredPath.sphere 1 Lie.subtypeL q.2

omit [InnerProductSpace ℝ E] in
theorem fiber_one : fiber (0 : E × Lie) = 1 := CoveredPath.sphere_zero _ _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem fiber_inv (q : E × Lie) : SouthCheck.project (fiber q) = q.2 := by
  have h₀ : SouthCheck.project (1:ℍ) = 0 := by
    apply Subtype.ext
    change (1:ℍ).im = 0
    simp
  have h₁ : SouthCheck.project (Lie.subtypeL q.2) = q.2 := by
    apply Subtype.ext
    exact Quaternion.ext _ _ (show q.2.val.re = 0 from q.2.property).symm rfl rfl rfl
  rw [fiber,CoveredPath.sphere,map_add,map_smul,h₀,smul_zero,zero_add,h₁]

theorem fiber_chart :
    ∀ᶠ q in 𝓝 (0 : E × Lie), ContDiffAt ℝ ∞ fiber q ∧ ‖fiber q‖ = 1 ∧
      ∀ U, SouthCheck.project (fderiv ℝ fiber q U) = U.2 := by
  have hj : ∀ U, ⟪(1:ℍ),Lie.subtypeL U⟫ = 0 := by
    intro U
    change ⟪(1:ℍ),U.val⟫ = 0
    simpa [Quaternion.inner_def] using (show U.val.re = 0 from U.property)
  have hu := CoveredPath.sphere_unit (show ‖(1:ℍ)‖ = 1 from norm_one) Lie.subtypeL hj
  have hc : Continuous (fun v : Lie => ⟪Lie.subtypeL v,Lie.subtypeL v⟫) :=
    Lie.subtypeL.continuous.inner Lie.subtypeL.continuous
  have hp := hc.continuousAt.eventually (gt_mem_nhds
    (by simp : ⟪Lie.subtypeL 0,Lie.subtypeL 0⟫ < 1))
  have ht : Tendsto (@Prod.snd E Lie) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [ht.eventually hu,ht.eventually hp] with q hu hp
  have hi : ContDiffAt ℝ ∞ Lie.subtypeL q.2 := Lie.subtypeL.contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (CoveredPath.sphere 1 Lie.subtypeL) q.2 :=
    (((contDiffAt_const.sub (hi.inner ℝ hi)).sqrt (sub_pos.mpr hp).ne').smul contDiffAt_const).add hi
  have hv : ContDiffAt ℝ ∞ fiber q := hs.comp q contDiffAt_snd
  refine ⟨hv,hu,?_⟩
  have hd := SouthCheck.project.hasFDerivAt.comp q (hv.differentiableAt (by simp)).hasFDerivAt
  have h : SouthCheck.project ∘ fiber = (@Prod.snd E Lie) := funext fiber_inv
  rw [h] at hd
  exact fun U => DFunLike.congr_fun (hd.unique hasFDerivAt_snd) U

theorem south_source [FiniteDimensional ℝ E] {y : E → Space} (hd : finrank ℝ E = 6)
    (hy : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ y p ∧ ‖y p‖ = 1 ∧
      ∀ U W, ⟪fderiv ℝ y p U,fderiv ℝ y p W⟫ = roundPair 1 p U W) :
    Source (y ∘ Prod.fst) fiber (0 : E × Lie) := by
  have ht : Tendsto (@Prod.fst E Lie) (𝓝 0) (𝓝 0) := continuousAt_fst
  have hx := ht.eventually hy
  have hv := fiber_chart (E := E)
  refine ⟨by rw [finrank_prod,hd,dim_lie],hx.mono fun q h => h.1.comp q contDiffAt_fst,
    hv.mono fun _ h => h.1,hx.mono fun _ h => h.2.1,hv.mono fun _ h => h.2.1,fiber_one,?_⟩
  have hc : Continuous (DoubleWarp.heightSq 1 : E → ℝ) :=
    continuous_const.sub (continuous_id.inner continuous_id)
  have hh := hc.continuousAt.eventually (lt_mem_nhds
    (by simp [DoubleWarp.heightSq] : 0 < DoubleWarp.heightSq 1 (0 : E)))
  filter_upwards [hx,hv,ht.eventually hh] with q hg he hh U h₁ h₂
  have hv' := he.2.2 U
  rw [h₂,map_zero] at hv'
  apply Prod.ext _ hv'.symm
  change U.1 = 0
  by_contra hne
  have hf : fderiv ℝ y q.1 U.1 = 0 :=
    (DFunLike.congr_fun (((hg.1.differentiableAt (by simp)).hasFDerivAt.comp q
      hasFDerivAt_fst).fderiv) U).symm.trans h₁
  have hp := hg.2.2 U.1 U.1
  rw [hf,inner_zero_left,roundPair,real_inner_self_eq_norm_sq] at hp
  have hn := add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hne))
    (div_nonneg (mul_self_nonneg ⟪q.1,U.1⟫) hh.le)
  exact hn.ne hp

#print axioms south_source
end Diameter.QuotCheck
