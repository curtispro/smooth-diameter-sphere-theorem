import Formal.QuotCheckTarget
import Formal.TwistChart

/-!
# The quotient projection in a pair of actual sphere charts

Construct the target chart and the local expression of the projection at
the section. The differential kills the orbit directions by quaternion
differentiation, independently of the rank of the infinitesimal action.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric Differential
set_option maxHeartbeats 1200000

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {x : T → Space} {v : T → ℍ} {p : T}

structure Source (x : T → Space) (v : T → ℍ) (p : T) : Prop where
  dim : finrank ℝ T = 9
  dx : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ x q
  dv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ v q
  hx : ∀ᶠ q in 𝓝 p, ‖x q‖ = 1
  hv : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1
  section_eq : v p = 1
  inj : ∀ᶠ q in 𝓝 p, ∀ U, fderiv ℝ x q U = 0 → fderiv ℝ v q U = 0 → U = 0

structure Target (x : T → Space) (v : T → ℍ) (p : T) (y : V → Space) (F : T → V) : Prop where
  center : y (F p) = x p
  smooth : ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ ∞ y z
  unit : ∀ᶠ z in 𝓝 (F p), ‖y z‖ = 1
  inj : ∀ᶠ z in 𝓝 (F p), Function.Injective (fderiv ℝ y z)
  proj : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q
  comm : ∀ᶠ q in 𝓝 p, P (embed (x q),v q) = embed (y (F q))

theorem Source.target [FiniteDimensional ℝ V] (a : Source x v p) (hd : finrank ℝ V = 6) :
    ∃ (y : V → Space) (F : T → V), Target x v p y F := by
  have hdim : finrank ℝ Space = finrank ℝ V + 1 := by rw [real_dimension,hd]
  obtain ⟨y,R,hy,hR,hs,hu,hi,hz⟩ := target_chart (x p) a.hx.self_of_nhds hdim
  let w := fun q => project (P (embed (x q),v q))
  have hw : w p = x p := by simp [w,a.section_eq,P,H_apply]
  have dw : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ w q := by
    filter_upwards [a.dx,a.dv] with q dx dv
    exact project.contDiff.contDiffAt.comp q
      (smooth_P.contDiffAt.comp q ((embed.contDiff.contDiffAt.comp q dx).prodMk dv))
  let F := fun q => R (w q)
  have hf : F p = 0 := by simp only [F,hw,hR]
  refine ⟨y,F,⟨by rw [hf,hy],by rwa [hf],by rwa [hf],by rwa [hf],?_,?_⟩⟩
  · exact dw.mono fun q dq => R.contDiff.contDiffAt.comp q dq
  · have ht : Tendsto w (𝓝 p) (𝓝 (x p)) := by
      rw [← hw]
      exact dw.self_of_nhds.continuousAt
    filter_upwards [a.hx,a.hv,ht.eventually hz] with q hx hv he
    have hq : w q = isom hv (x q) := by
      unfold w
      rw [← embed_isom hv,project_embed]
    have h₁ : ‖w q‖ = 1 := by rw [hq,(isom hv).norm_map,hx]
    unfold F
    rw [he h₁,hq,embed_isom]

theorem Source.kernel (a : Source x v p) {y : V → Space} {F : T → V}
    (c : Target x v p y F) (U : T) (Z : Lie)
    (hx : fderiv ℝ x p U = infinitesimal (x p) Z)
    (hv : fderiv ℝ v p U = Z.val) : fderiv ℝ F p U = 0 := by
  have he := chart_derivative (a.dx.self_of_nhds.differentiableAt (by simp))
    (a.dv.self_of_nhds.differentiableAt (by simp))
    (c.smooth.self_of_nhds.differentiableAt (by simp))
    (c.proj.self_of_nhds.differentiableAt (by simp)) c.comm U
  rw [a.section_eq,hx,hv,← projected,sub_self] at he
  apply c.inj.self_of_nhds
  rw [map_zero]
  exact embedding he.symm

#print axioms Source.target
#print axioms Source.kernel
end Diameter.QuotCheck
