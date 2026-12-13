import Formal.MarkedDouble
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The underlying topological space of every marked double is a sphere.
The map from the round sphere uses only multiplication by the norm of the
angular component, hence extends continuously at both poles. No smoothness
of this homeomorphism is asserted. -/
noncomputable section
open Real Set WithLp
namespace Diameter.MarkedDouble

variable {E : Type*} [NormedAddCommGroup E] {D : ℝ}

abbrev Extended (E : Type*) := WithLp 2 (ℝ × E)

theorem norm_split (x : Extended E) : ‖x‖^2 = x.fst^2 + ‖x.snd‖^2 := by
  rw [prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]

theorem sphere_equation (x : UnitSphere (Extended E)) :
    x.val.fst^2 + ‖x.val.snd‖^2 = 1 := by
  rw [← norm_split,unit_norm,one_pow]

def latitude (D t : ℝ) := D*(1-t)/2

variable [InnerProductSpace ℝ E]

def fromSphere (hD : 0 < D) (x : UnitSphere (Extended E)) : Double E D :=
  ⟨(latitude D x.val.fst, (D^2 / 4 * ‖x.val.snd‖) • x.val.snd), by
    have h := sphere_equation x
    have ht : -1 ≤ x.val.fst ∧ x.val.fst ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ‖x.val.snd‖]
    change latitude D x.val.fst ∈ Icc 0 D ∧
      ‖(D^2 / 4 * ‖x.val.snd‖) • x.val.snd‖ = latitude D x.val.fst * (D - latitude D x.val.fst)
    unfold latitude
    refine ⟨⟨div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr ht.2)) (by norm_num),?_⟩,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 hD.le]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      linear_combination D^2/4 * h⟩

theorem fromSphere_continuous (hD : 0 < D) : Continuous (fromSphere (E:=E) hD) := by
  have h : Continuous (fun x : UnitSphere (Extended E) => x.val.ofLp) :=
    (prod_continuous_ofLp 2 ℝ E).comp continuous_subtype_val
  exact (((continuous_const.mul (continuous_const.sub h.fst)).div_const 2).prodMk
    ((continuous_const.mul h.snd.norm).smul h.snd)).subtype_mk
      (fun x => (fromSphere hD x).property)

theorem fromSphere_injective (hD : 0 < D) :
    Function.Injective (fromSphere (E:=E) hD) := by
  intro x y h
  have hh := congrArg level h
  change latitude D x.val.fst = latitude D y.val.fst at hh
  unfold latitude at hh
  have hx : x.val.fst = y.val.fst := by
    apply mul_left_cancel₀ hD.ne'
    linarith
  have hn : ‖x.val.snd‖ = ‖y.val.snd‖ := by
    have he := sphere_equation x
    rw [hx] at he
    nlinarith [sphere_equation y, norm_nonneg x.val.snd, norm_nonneg y.val.snd]
  have hw : x.val.snd = y.val.snd := by
    by_cases hu : ‖y.val.snd‖ = 0
    · rw [norm_eq_zero.mp (hn.trans hu),norm_eq_zero.mp hu]
    have hp : 0 < ‖y.val.snd‖ := (norm_nonneg _).lt_of_ne (Ne.symm hu)
    have hm := congrArg (fun p : Double E D => p.val.2) h
    change (D^2 / 4 * ‖x.val.snd‖) • x.val.snd = (D^2 / 4 * ‖y.val.snd‖) • y.val.snd at hm
    rw [hn] at hm
    exact smul_right_injective E (show D^2 / 4 * ‖y.val.snd‖ ≠ 0 by positivity) hm
  apply Subtype.ext
  exact congrArg (toLp 2) (Prod.ext hx hw)

variable [Nontrivial E]

theorem fromSphere_surjective (hD : 0 < D) :
    Function.Surjective (fromSphere (E:=E) hD) := by
  intro p
  obtain ⟨⟨s,y⟩,rfl⟩ := collapse_surjective D p
  let t := 2 * s.val / D
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) s.property.1) hD.le
  have ht' : t ≤ 2 := (div_le_iff₀ hD).mpr (by linarith [s.property.2])
  let r := Real.sqrt (t*(2-t))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r^2 = t*(2-t) := Real.sq_sqrt (mul_nonneg ht (sub_nonneg.mpr ht'))
  let U : Extended E := toLp 2 (1-t,r • y.val)
  have hn : ‖r • y.val‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,unit_norm,mul_one]
  have hU : ‖U‖ = 1 := by
    have hq : ‖U‖^2 = 1 := by
      rw [norm_split]
      change (1-t)^2 + ‖r • y.val‖^2 = _
      rw [hn,hr']
      ring
    nlinarith [norm_nonneg U]
  refine ⟨⟨U,mem_sphere_zero_iff_norm.mpr hU⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change D * (1-(1-t))/2 = s.val
    unfold t
    field_simp
    ring
  · change (D^2/4*‖r • y.val‖) • (r • y.val) = (s.val * (D-s.val)) • y.val
    rw [hn,smul_smul,mul_assoc,← sq,hr']
    congr 1
    unfold t
    field_simp
    ring

def topologicalSphere [FiniteDimensional ℝ E] (hD : 0 < D) :
    Double E D ≃ₜ UnitSphere (Extended E) := by
  let e := Equiv.ofBijective (fromSphere (E:=E) hD)
    ⟨fromSphere_injective hD,fromSphere_surjective hD⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f:=e) (fromSphere_continuous hD)).symm

#print axioms topologicalSphere
end Diameter.MarkedDouble
