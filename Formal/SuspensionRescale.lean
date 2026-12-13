import Formal.MarkedDouble
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Smooth independence of the double from the meridian length. Its
length-two representative consists of the two closed unit balls glued on
their common boundary by exactly the prescribed marking. -/
noncomputable section
open Real Set Filter Topology Manifold
open scoped ContDiff
namespace Diameter.MarkedDouble
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D L : ℝ} (hD : 0 < D) (hL : 0 < L)

theorem difference (h : 0 < D) (L t : ℝ) :
    L - L/D*t = L/D*(D-t) := by field_simp

def stretch (hD : 0 < D) (hL : 0 < L) (p : Double E D) : Double E L :=
  ⟨(L/D*level p,(L/D)^2 • p.val.2),by
    have hp : 0 < L/D := div_pos hL hD
    change L/D*level p ∈ Icc 0 L ∧
      ‖(L/D)^2 • p.val.2‖ = L/D*level p * (L - L/D*level p)
    have h : 0 ≤ L/D * (D-level p) :=
      mul_nonneg hp.le (sub_nonneg.mpr p.property.1.2)
    rw [← difference hD] at h
    refine ⟨⟨mul_nonneg hp.le p.property.1.1,sub_nonneg.mp h⟩,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),p.property.2,difference hD]
    unfold level
    ring⟩

theorem stretch_level (p : Double E D) : level (stretch hD hL p) = L/D*level p := rfl

theorem stretch_continuous : Continuous (stretch (E:=E) hD hL) :=
  ((continuous_const.mul continuous_level).prodMk
    (continuous_const.smul continuous_subtype_val.snd)).subtype_mk
      (fun x => (stretch hD hL x).property)

theorem stretch_inverse (p : Double E D) : stretch hL hD (stretch hD hL p) = p := by
  have hr : D / L * (L / D) = 1 := by field_simp
  apply Subtype.ext
  apply Prod.ext
  · change D/L * (L/D * level p) = _
    rw [← mul_assoc,hr,one_mul]
    rfl
  · change (D/L)^2 • ((L/D)^2 • p.val.2) = _
    rw [smul_smul,← mul_pow,hr,one_pow,one_smul]

def rescale (hD : 0 < D) (hL : 0 < L) : Double E D ≃ₜ Double E L where
  toFun := stretch hD hL
  invFun := stretch hL hD
  left_inv := stretch_inverse hD hL
  right_inv := stretch_inverse hL hD
  continuous_toFun := stretch_continuous hD hL
  continuous_invFun := stretch_continuous hL hD

theorem stretch_north (p : Double E D) :
    north E hL (stretch hD hL p) = (L/D) • north E hD p := by
  change (L - L/D*level p)⁻¹ • ((L/D)^2 • p.val.2) =
    (L/D) • ((D-level p)⁻¹ • p.val.2)
  rw [difference hD,smul_smul,smul_smul,mul_inv_rev]
  congr 1
  have hh := (div_pos hL hD).ne'
  rw [sq,← mul_assoc, mul_assoc (D - level p)⁻¹,inv_mul_cancel₀ hh, mul_one,mul_comm]

theorem stretch_flip (m : Mark E) (p : Double E D) :
    flip m (stretch hD hL p) = stretch hD hL (flip m p) := by
  apply Subtype.ext
  apply Prod.ext
  · exact difference hD L (level p)
  · change cone m ((L/D)^2 • p.val.2) = (L/D)^2 • cone m p.val.2
    have hh : 0 < (L/D)^2 := by positivity
    have hd : dir ((L/D)^2 • p.val.2) = dir p.val.2 := by
      rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_inv_rev,smul_smul,
        mul_assoc,inv_mul_cancel₀ hh.ne',mul_one,dir]
    rw [cone,cone,hd,norm_smul,Real.norm_eq_abs,abs_of_pos hh,smul_smul]

theorem stretch_south (m : Mark E) (p : Double E D) :
    south hL m (stretch hD hL p) = (L/D) • south hD m p := by
  change north E hL (flip m (stretch hD hL p)) = (L/D) • north E hD (flip m p)
  rw [stretch_flip,stretch_north]

theorem stretch_chart (m : Mark E) (p x : Double E D) :
    letI := charts hD m
    letI := charts hL m
    chartAt E (stretch hD hL p) (stretch hD hL x) = (L/D) • chartAt E p x := by
  letI := charts hD m
  letI := charts hL m
  have hh : level (stretch hD hL p) < L ↔ level p < D := by
    rw [stretch_level,← sub_pos,difference hD,mul_pos_iff_of_pos_left (div_pos hL hD),sub_pos]
  by_cases hp : level p < D
  · rw [show chartAt E p = north E hD from if_pos hp,
      show chartAt E (stretch hD hL p) = north E hL from if_pos (hh.mpr hp)]
    exact stretch_north hD hL x
  · rw [show chartAt E p = south hD m from if_neg hp,
      show chartAt E (stretch hD hL p) = south hL m from if_neg (mt hh.mp hp)]
    exact stretch_south hD hL m x

theorem stretch_smooth (m : Mark E) :
    letI := charts hD m
    letI := charts hL m
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (stretch (E:=E) hD hL) := by
  letI := charts hD m
  letI := charts hL m
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(stretch_continuous hD hL).continuousAt,?_⟩
  let e := chartAt E p
  have he : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hk : ContDiff ℝ ∞ (fun z : E => (L/D) • z) := by fun_prop
  change ContDiffWithinAt ℝ ∞
    (fun z => chartAt E (stretch hD hL p) (stretch hD hL (e.symm z))) _ (e p)
  apply ContDiffAt.contDiffWithinAt
  apply hk.contDiffAt.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds he] with z hz
  rw [stretch_chart]
  exact congrArg (fun w => (L/D) • w) (e.right_inv hz)

theorem smooth_rescaling (m : Mark E) :
    letI := charts hD m
    letI := charts hL m
    ∃ e : Double E D ≃ₜ Double E L, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm :=
  ⟨rescale hD hL,stretch_smooth hD hL m,stretch_smooth hL hD m⟩

#print axioms smooth_rescaling
end Diameter.MarkedDouble
