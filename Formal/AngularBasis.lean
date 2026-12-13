import Formal.QuotCheckMetric

/-!
# Independence from the spanning pair

For any smooth positive definite metric, differentiating metric compatibility
twice in commuting directions gives skew symmetry in the last two slots.
Both the numerator and the Gram determinant then scale by the same square
under a change of the two spanning vectors.
-/
noncomputable section
open Filter Topology Set Module
open scoped ContDiff
namespace Diameter.AngularBasis
open QuotCheck
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → SliceChart.Form E} {p : E}

section Geometry
variable [FiniteDimensional ℝ E]

theorem double (h : MetricNear g p) (X Y Z : E) :
    fderiv ℝ (fderiv ℝ g) p X Y Z Z =
    2 * (g p (fderiv ℝ (gamma g) p X Y Z + gamma g p X (gamma g p Y Z)) Z +
      g p (gamma g p Y Z) (gamma g p X Z)) := by
  have hc := h.self_of_nhds
  have hd := (hc.smooth.differentiableAt (by simp)).hasFDerivAt
  have hd2 := ((hc.smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hΓ := (hc.gamma_smooth.differentiableAt (by simp)).hasFDerivAt
  have hY := hasFDerivAt_const Y p (𝕜 := ℝ)
  have hZ := hasFDerivAt_const Z p (𝕜 := ℝ)
  have hl := ((hd2.clm_apply hY).clm_apply hZ).clm_apply hZ
  have hr := ((hd.clm_apply ((hΓ.clm_apply hY).clm_apply hZ)).clm_apply hZ).fun_const_smul (2:ℝ)
  have he : (fun q => fderiv ℝ g q Y Z Z) =ᶠ[𝓝 p]
      (fun q => (2:ℝ) • g q (gamma g q Y Z) Z) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    change MetricNear g q at hq
    rw [hq.compat Y Z Z, hq.self_of_nhds.symm Z,smul_eq_mul,two_mul]
  have e := congrArg (fun d : E →L[ℝ] ℝ => d X) he.fderiv_eq
  rw [hl.fderiv,hr.fderiv] at e
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,
    map_zero,zero_add,smul_eq_mul,h.compat] at e
  rw [e,map_add,ContinuousLinearMap.add_apply]
  ring

theorem diagonal (h : MetricNear g p) (X Y Z : E) :
    g p (curvature (gamma g) p X Y Z) Z = 0 := by
  have hh := h.self_of_nhds.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hs := (hh.isSymmSndFDerivAt (by simp)).eq X Y
  have e := congrArg (fun B : SliceChart.Form E => B Z Z) hs
  change fderiv ℝ (fderiv ℝ g) p X Y Z Z = fderiv ℝ (fderiv ℝ g) p Y X Z Z at e
  rw [double h,double h,h.self_of_nhds.symm (gamma g p Y Z) (gamma g p X Z)] at e
  rw [curvature,map_sub,ContinuousLinearMap.sub_apply]
  linarith only [e]

theorem skew (h : MetricNear g p) (X Y Z W : E) :
    g p (curvature (gamma g) p X Y Z) W = -g p (curvature (gamma g) p X Y W) Z := by
  have e := diagonal h X Y (Z + W)
  have ha : curvature (gamma g) p X Y (Z + W) =
      curvature (gamma g) p X Y Z + curvature (gamma g) p X Y W := by
    simp only [curvature,map_add]
    abel
  simp only [ha,map_add,ContinuousLinearMap.add_apply,diagonal h] at e
  linarith only [e]

end Geometry

theorem change_first (C : E → SliceChart.Coeff E) (p X Y Z : E) (a b c d : ℝ) :
    curvature C p (a • X + b • Y) (c • X + d • Y) Z =
      (a*d-b*c) • curvature C p X Y Z := by
  simp only [curvature,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  module

theorem change_last (C : E → SliceChart.Coeff E) (p X Y Z W : E) (c d : ℝ) :
    curvature C p X Y (c • Z + d • W) =
      c • curvature C p X Y Z + d • curvature C p X Y W := by
  simp only [curvature,map_add,map_smul]
  module

variable [FiniteDimensional ℝ E]

theorem change_num (h : MetricNear g p) (X Y : E) (a b c d : ℝ) :
    num g p (a • X + b • Y) (c • X + d • Y) =
      (a*d-b*c)^2 * num g p X Y := by
  rw [num,num,change_first,change_last]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,diagonal h,skew h X Y X Y]
  ring

omit [FiniteDimensional ℝ E] in
theorem change_gram (h : MetricNear g p) (X Y : E) (a b c d : ℝ) :
    gram g p (a • X + b • Y) (c • X + d • Y) =
      (a*d-b*c)^2 * gram g p X Y := by
  simp only [gram,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,h.self_of_nhds.symm Y X]
  ring

theorem sec_span (h : MetricNear g p) {X Y U W : E}
    (hU : U ∈ Submodule.span ℝ {X,Y}) (hW : W ∈ Submodule.span ℝ {X,Y})
    (hgram : gram g p U W ≠ 0) : sec g p X Y = sec g p U W := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hU
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hW
  rw [change_gram h] at hgram
  rw [sec,sec,change_num h,change_gram h,mul_div_mul_left _ _ (left_ne_zero_of_mul hgram)]

#print axioms diagonal
#print axioms sec_span
end Diameter.AngularBasis
