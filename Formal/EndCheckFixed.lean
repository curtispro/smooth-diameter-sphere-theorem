import Formal.EndCheckQuotient

/-!
# Fixed pole curvature of the product quotient

Use the exact inverse cometric and a product formula for differentiating
the two vanishing infinitesimal action terms at zero. This gives the
entire sectional numerator on the quotient in one Cartesian chart.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
open Return

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : ℝ → ℝ} {μ : E → ℝ} (L : Action E V)

theorem DD_congr {F G : E → ℝ} (h : F =ᶠ[𝓝 0] G) (U W : E) :
    DD F U W = DD G U W := by
  refine D_congr ?_ U
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  exact DFunLike.congr_fun hz W

theorem inner_jet {F G : E → V} (hf : ContDiffAt ℝ ∞ F 0)
    (hg : ContDiffAt ℝ ∞ G 0) (hf0 : F 0 = 0) (hg0 : G 0 = 0) (U W : E) :
    D (fun z => ⟪F z,G z⟫) U 0 = 0 ∧ DD (fun z => ⟪F z,G z⟫) U W =
      ⟪fderiv ℝ F 0 U,fderiv ℝ G 0 W⟫ + ⟪fderiv ℝ F 0 W,fderiv ℝ G 0 U⟫ := by
  have hfd := hf.differentiableAt (by simp)
  have hgd := hg.differentiableAt (by simp)
  refine ⟨?_,?_⟩
  · rw [D, fderiv_inner_apply ℝ hfd hgd, hf0,hg0]; simp
  let f₁ (z : E) := fderiv ℝ F z W
  let g₁ (z : E) := fderiv ℝ G z W
  have hff : DifferentiableAt ℝ f₁ 0 :=
    ((hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hgg : DifferentiableAt ℝ g₁ 0 :=
    ((hg.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have he : D (fun z => ⟪F z,G z⟫) W =ᶠ[𝓝 0] fun z =>
      ⟪F z,g₁ z⟫ + ⟪f₁ z,G z⟫ := by
    filter_upwards [(hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z h1 h2
    exact fderiv_inner_apply ℝ h1.differentiableAt_one h2.differentiableAt_one W
  rw [DD,D_congr he,D_add (hfd.inner ℝ hgg) (hff.inner ℝ hgd)]
  unfold D
  rw [fderiv_inner_apply ℝ hfd hgg,fderiv_inner_apply ℝ hff hgd,hf0,hg0,
    inner_zero_left,inner_zero_right,zero_add,add_zero]

def raised (L : Action E V) (A : E → Op E) (X : E) (z : E) := L z (A z X)

theorem raised_jet {A : E → Op E} (h : ContDiffAt ℝ ∞ A 0)
    (h0 : A 0 = ContinuousLinearMap.id ℝ E) (X : E) :
    ContDiffAt ℝ ∞ (raised L A X) 0 ∧ raised L A X 0 = 0 ∧
      ∀ U, fderiv ℝ (raised L A X) 0 U = L U X := by
  have hd : ContDiffAt ℝ ∞ (fun z => A z X) 0 := h.clm_apply contDiffAt_const
  refine ⟨L.contDiff.contDiffAt.clm_apply hd,by simp [raised],?_⟩
  intro U
  unfold raised
  rw [fderiv_clm_apply L.differentiableAt (hd.differentiableAt (by simp))]
  simp [h0]

section
variable [CompleteSpace E] [CompleteSpace V] [FiniteDimensional ℝ E]

def excess (f : ℝ → ℝ) (μ : E → ℝ) (L : Action E V) (X Y z : E) :=
  μ z * ⟪raised L (met f μ L) X z,raised L (op f) Y z⟫

omit [FiniteDimensional ℝ E] in
theorem excess_jet (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hm : ContDiffAt ℝ ∞ μ 0)
    (X Y U W : E) : ContDiffAt ℝ ∞ (excess f μ L X Y) 0 ∧
    D (excess f μ L X Y) U 0 = 0 ∧ DD (excess f μ L X Y) U W =
      μ 0 * (⟪L U X,L W Y⟫ + ⟪L W X,L U Y⟫) := by
  obtain ⟨h₁,h₂,h₃⟩ := raised_jet L (met_smooth L hf hp hm) (met_zero L f μ) X
  obtain ⟨h₄,h₅,h₆⟩ := raised_jet L (op_smooth hf hp).contDiffAt (op_zero f) Y
  have h := h₁.inner ℝ h₄
  have hu := inner_jet h₁ h₄ h₂ h₅ U W
  have hw := inner_jet h₁ h₄ h₂ h₅ W U
  refine ⟨hm.mul h,?_,?_⟩
  · unfold excess
    rw [D_mul (diff hm) (diff h),hu.1,h₂,inner_zero_left,mul_zero,zero_mul,add_zero]
  · unfold excess
    rw [DD_mul hm h,hu.1,hw.1,hu.2,h₃,h₆,h₃,h₆,h₂,inner_zero_left]
    ring

theorem entry_normal (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z) :
    Normal (entry f μ L) := by
  refine ⟨fun X Y => ?_,fun X Y => ?_,fun U X Y => ?_⟩
  · exact ((met_smooth L hf hp hm).clm_apply contDiffAt_const).inner ℝ contDiffAt_const
  · simp [entry]
  · have he : entry f μ L X Y =ᶠ[𝓝 0] fun z => base f X Y z - excess f μ L X Y z :=
      entry_germ L hf hp hμ X Y
    have hb := base_normal (E := E) hf hp
    have hx := excess_jet L hf hp hm X Y U U
    rw [D_congr he, D_sub (diff (hb.1 X Y)) (diff hx.1),hb.2.2,hx.2.1,sub_zero]

theorem entry_second (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z) (X Y U W : E) :
    DD (entry f μ L X Y) U W = DD (base f X Y) U W -
      μ 0 * (⟪L U X,L W Y⟫ + ⟪L W X,L U Y⟫) := by
  have he : entry f μ L X Y =ᶠ[𝓝 0] fun z => base f X Y z - excess f μ L X Y z :=
    entry_germ L hf hp hμ X Y
  have hx := excess_jet L hf hp hm X Y U W
  rw [DD_congr he,DD_sub ((base_normal hf hp).1 X Y) hx.1,hx.2.2]

theorem fixed_formula (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z)
    (ha : ∀ X, L X X = 0) (X Y : E) :
    curvature (entry f μ L) X Y Y X =
    -deriv (deriv (deriv f)) 0 * (⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ * ⟪Y,X⟫) +
      3 * μ 0 * ‖L X Y‖^2 := by
  have ha' : L Y X = -L X Y := by
    have h := ha (X + Y)
    simp only [map_add,ContinuousLinearMap.add_apply,ha,add_zero,zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [← curvature_base hf hp X Y Y X]
  simp only [curvature, (entry_normal L hf hp hm hμ).gamma_deriv,
    (base_normal hf hp).gamma_deriv, entry_second L hf hp hm hμ, ha, ha',
    inner_neg_left,inner_neg_right,inner_zero_right,
    real_inner_self_eq_norm_sq]
  ring

theorem fixed_positive (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z)
    (ha : ∀ X, L X X = 0) {X Y : E} (h : 0 < ⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ * ⟪Y,X⟫) :
    0 < curvature (entry f μ L) X Y Y X := by
  rw [fixed_formula L hf hp hm hμ ha]
  exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hp.2.2.2) h)
    (mul_nonneg (mul_nonneg (by norm_num) hμ.self_of_nhds) (sq_nonneg _))

end
#print axioms fixed_formula
#print axioms fixed_positive
end Diameter.EndCheck
