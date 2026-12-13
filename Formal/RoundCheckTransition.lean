import Formal.MetricPath
import Formal.AngularConclusion
import Formal.AngularContinuity
import Formal.RoundCheckChange
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FinCases

/-!
# Testing arbitrary regular parametrizations of the angular metric

The comparison map into an orthographic chart is the linear projection of
the arbitrary parametrization. Its differential is orthogonal because the
two metrics are normalized at their centres. The curvature transformation
formula applies even if the two time-dependent extensions of the metric
agree, after pullback, only on a single slice.
-/

set_option maxHeartbeats 1000000
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.RoundCheck
open MarkedDouble PathConstants CoveredPath AngularProof MetricPath

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {p : SpherePath E}

private theorem ortho {L : V →L[ℝ] V} (hl : ∀ X Y, ⟪L X,L Y⟫ = ⟪X,Y⟫)
    {X Y : V} (hxy : Orthonormal ℝ ![X,Y]) : Orthonormal ℝ ![L X,L Y] := by
  have h : ![L X,L Y] = L ∘ ![X,Y] := by ext j; fin_cases j <;> rfl
  rw [h,orthonormal_iff_ite]
  intro i j
  rw [Function.comp_apply,Function.comp_apply,hl]
  exact orthonormal_iff_ite.mp hxy i j

private theorem invertible [FiniteDimensional ℝ V] {L : V →L[ℝ] V}
    (hl : ∀ X Y, ⟪L X,L Y⟫ = ⟪X,Y⟫) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := by
    intro x y h
    change L x = L y at h
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hl,map_sub,h,sub_self,inner_zero_left]
  exact ⟨(L.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv,rfl⟩

private theorem chart_eq (x : E) (hx : ‖x‖ = 1) (i : V →L[ℝ] E) (P : E →L[ℝ] V)
    (hp : P x = 0) (hP : ∀ W, ⟪x,W⟫ = 0 → i (P W) = W)
    {z : E} (hz : ‖z‖ = 1) (ho : 0 < ⟪x,z⟫) :
    sphere x i (P z) = z := by
  have hy : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have ht := hP (z - ⟪x,z⟫ • x) (by
    rw [inner_sub_right, real_inner_smul_right, hy, mul_one,sub_self])
  rw [map_sub,map_smul,hp,smul_zero,sub_zero] at ht
  have hh : 1 - ⟪i (P z),i (P z)⟫ = ⟪x,z⟫^2 := by
    rw [ht]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm z x,hy,real_inner_self_eq_norm_sq z,hz]
    ring
  rw [sphere, hh, Real.sqrt_sq ho.le, ht]
  exact add_sub_cancel _ _

/-- The arbitrary normalized parametrization maps smoothly into the chosen
orthographic chart. Its pullback agreement holds on a full neighborhood. -/
theorem transition {φ : V → E} (hφ : parametrized φ)
    {t : ℝ} {G : ℝ × V → SliceChart.Form V}
    (he : ∀ᶠ v in 𝓝 (0:V), G (t,v) = coord (g.h p.1.val) φ v)
    (hy : position p = φ 0) (i : V →L[ℝ] E) (P : E →L[ℝ] V)
    (hp : P (position p) = 0)
    (hP : ∀ W, ⟪position p,W⟫ = 0 → i (P W) = W) :
    ∃ F : V → V, F 0 = 0 ∧ ContDiffAt ℝ ∞ F 0 ∧
      Change.Pull (fun v => G (t,v))
        (fun v => angular g (position p) i (p.1.val,v)) F 0 := by
  let F := P ∘ φ
  have h0 : F 0 = 0 := by simp only [F,Function.comp_apply,← hy,hp]
  have hf : ContDiffAt ℝ ∞ F 0 := P.contDiff.contDiffAt.comp _ hφ.1
  refine ⟨F,h0,hf,?_⟩
  have hx : ‖position p‖ = 1 := by simp [position]
  have hξ : ContinuousAt (fun v => ⟪position p,φ v⟫) 0 :=
    continuousAt_const.inner hφ.1.continuousAt
  have hη : 0 < ⟪position p,φ 0⟫ := by rw [← hy,real_inner_self_eq_norm_sq,hx];norm_num
  have hh : φ =ᶠ[𝓝 (0:V)] sphere (position p) i ∘ F := by
    filter_upwards [hφ.2,hξ.eventually (lt_mem_nhds hη)] with v hv h
    exact (chart_eq _ hx i P hp hP hv h).symm
  have h₁ : ∀ᶠ q in 𝓝 (0:V), DifferentiableAt ℝ F q :=
    ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  have h₂ : ∀ᶠ q in 𝓝 (F 0), DifferentiableAt ℝ (sphere (position p) i) q := by
    rw [h0]
    exact (((sphere_smooth (position p) i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      ).eventually (by simp)).mono fun _ h => h.differentiableAt le_rfl
  unfold Change.Pull
  filter_upwards [hh,he,hh.eventually_nhds,h₁,hf.continuousAt.eventually h₂]
    with q hq heq hq' hd hd' X Y
  have hv : φ =ᶠ[𝓝 q] sphere (position p) i ∘ F := hq'
  rw [heq,coord,hq,hv.fderiv_eq,fderiv_comp q hd' hd]
  rfl

variable [FiniteDimensional ℝ V] [Nontrivial V]

/-- Transport one normalized chart test to every other normalized
parametrization, allowing arbitrary smooth metric extensions in time. -/
theorem transfer {G H : ℝ × V → SliceChart.Form V}
    {C K : ℝ × V → SliceChart.Coeff V} {A B : ℝ × V → SliceChart.Endo V}
    {s t : ℝ} {F : V → V}
    (hg : SliceChart.Regular G C A (s,0)) (hh : SliceChart.Regular H K B (t,0))
    (hg₀ : ∀ X Y, G (s,0) X Y = ⟪X,Y⟫) (hh₀ : ∀ X Y, H (t,0) X Y = ⟪X,Y⟫)
    (h₀ : F 0 = 0) (hf : ContDiffAt ℝ ∞ F 0)
    (he : Change.Pull (fun v => G (s,v)) (fun v => H (t,v)) F 0)
    (hk : ∀ X Y : V, Orthonormal ℝ ![X,Y] →
      0 < ⟪SliceChart.sliceCurvature K (t,0) X Y Y,X⟫)
    (X Y : V) (ho : Orthonormal ℝ ![X,Y]) :
    0 < ⟪SliceChart.sliceCurvature C (s,0) X Y Y,X⟫ := by
  have hi (U W : V) : ⟪fderiv ℝ F 0 U,fderiv ℝ F 0 W⟫ = ⟪U,W⟫ := by
    have h := he.self_of_nhds U W
    rw [h₀,hg₀,hh₀] at h
    exact h.symm
  have hH : Change.Compatible (fun v => H (t,v)) (fun v => K (t,v)) (F 0) :=
    h₀.symm ▸ Change.slice_compatible hh
  have hH₀ : (H (t,F 0)).IsInvertible := by
    rw [h₀]
    refine ⟨(InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv,?_⟩
    ext X Y
    exact (hh₀ X Y).symm
  have hc := Change.riemann (Change.slice_compatible hg) hH hf he hH₀ (invertible hi) X Y Y
  rw [h₀,Change.slice_riem hg, Change.slice_riem hh] at hc
  rw [← hi, hc]
  exact hk _ _ (ortho hi ho)

#print axioms transition
#print axioms transfer
end Diameter.RoundCheck
