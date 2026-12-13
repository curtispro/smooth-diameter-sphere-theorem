import Formal.EndCheckFixed
import Formal.EndCheckReturn

/-!
# The actual Cartesian product quotient during the return

The polar form works in any sufficiently small disk at a pole.
The inverse squared radius changes from r⁻² to 0 along a smooth
deformation. The same argument applies to the two-stage alternative
of flattening r and decreasing the inverse squared radius separately.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck.Stage
open Return
variable {Tang Lie : Type*} [NormedAddCommGroup Tang] [InnerProductSpace ℝ Tang]
    [NormedAddCommGroup Lie] [InnerProductSpace ℝ Lie]
    [CompleteSpace Tang] [CompleteSpace Lie] [FiniteDimensional ℝ Tang]
    {L₀ : Action Tang Lie}
variable {f g : ℝ → ℝ} {μ : Tang → ℝ} {t b : ℝ} {z : Tang}

def Down (L₀ : Action Tang Lie) (z : Tang) (p : Tang × Lie) := p.1 - ((L₀ z)†) p.2

def total (f : ℝ → ℝ) (r : ℝ) (z : Tang) (p q : Tang × Lie) :=
  cart f z p.1 q.1 + r^2 * ⟪p.2,q.2⟫

def lift (L₀ : Action Tang Lie) (f : ℝ → ℝ) (μ : Tang → ℝ) (z X : Tang) : Tang × Lie :=
  let M := met f μ L₀ z
  ((op f z).inverse (M X), -(μ z • L₀ z (M X)))

theorem projects (hp : Positive (op f z)) (hm : 0 ≤ μ z) (X : Tang) :
    Down L₀ z (lift L₀ f μ z X) = X := by
  have h : co f μ L₀ z (met f μ L₀ z X) = X := undo (co_positive _ hp hm).inv X
  rw [co] at h
  simp only [lift,Down,map_neg,map_smul,sub_neg_eq_add]
  exact h

theorem lift_pair (hp : Positive (op f z)) {r : ℝ} (hr : 0 < r) (hm : μ z = (r^2)⁻¹)
    (X : Tang) (p : Tang × Lie) :
    total f r z (lift L₀ f μ z X) p = entry f μ L₀ X (Down L₀ z p) z := by
  simp only [lift,total,← op_inner,undo hp.inv,entry,Down,inner_neg_left,
    real_inner_smul_left,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,hm]
  field_simp
  try ring

theorem submersion (hp : Positive (op f z)) {r : ℝ} (hr : 0 < r) (hm : μ z = (r^2)⁻¹)
    (X Y : Tang) :
    Down L₀ z (lift L₀ f μ z X) = X ∧
    (∀ p, Down L₀ z p = 0 → total f r z (lift L₀ f μ z X) p = 0) ∧
    total f r z (lift L₀ f μ z X) (lift L₀ f μ z Y) = entry f μ L₀ X Y z := by
  have hn : 0 ≤ μ z := by rw [hm]; positivity
  refine ⟨projects hp hn X, ?_,?_⟩
  · intro p hv
    rw [lift_pair hp hr hm, hv,entry,inner_zero_right]
  · rw [lift_pair hp hr hm, projects hp hn]

/-- A linear action at a pole makes a positive scalar contribution
to every curvature plane on the quotient. -/
def Certified (L₀ : Action Tang Lie) (f : ℝ → ℝ) (μ : Tang → ℝ) : Prop :=
  ContDiffAt ℝ ∞ (met f μ L₀) 0 ∧
  (∀ᶠ z in 𝓝 0, Positive (met f μ L₀ z) ∧ Symmetric (met f μ L₀ z)) ∧
  Normal (entry f μ L₀) ∧
  ∀ X Y : Tang, 0 < ⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ * ⟪Y,X⟫ →
    0 < curvature (entry f μ L₀) X Y Y X

variable (alternating : ∀ X, L₀ X X = 0)
include alternating in
theorem certify (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z) :
    Certified L₀ f μ := by
  refine ⟨met_smooth _ hf hp hm,?_,entry_normal _ hf hp hm hμ,fun _ _ h =>
    fixed_positive L₀ hf hp hm hμ alternating h⟩
  filter_upwards [op_positive (E := Tang) hf hp,hμ] with z hz h
  have hi := co_positive L₀ hz h
  exact ⟨hi.inverse,(co_symm (μ := μ) L₀ hz).inverse hi.inv⟩

/-- Each fixed point of the base manifold uses the same Cartesian
model for the group action. The inward angular and fiber profiles may
be different. -/
def coeff (g : ℝ → ℝ) (t : ℝ) (z : Tang) :=
  ((1-t) / ((1-t) * g ‖z‖ + t))^2

omit [InnerProductSpace ℝ Tang] [CompleteSpace Tang] [FiniteDimensional ℝ Tang] in
theorem coeff_start (g : ℝ → ℝ) (z : Tang) : coeff g 0 z = ((g ‖z‖)^2)⁻¹ := by
  simp [coeff,inv_pow]

omit [InnerProductSpace ℝ Tang] [CompleteSpace Tang] [FiniteDimensional ℝ Tang] in
theorem coeff_finish (g : ℝ → ℝ) (z : Tang) : coeff g 1 z = 0 := by simp [coeff]

omit [InnerProductSpace ℝ Tang] [CompleteSpace Tang] [FiniteDimensional ℝ Tang] in
theorem coeff_raised (g : ℝ → ℝ) (ht : t < 1) (z : Tang) :
    coeff g t z = ((g ‖z‖ + t/(1-t))^2)⁻¹ := by
  rw [coeff,← inv_pow]
  congr 1
  rw [← inv_div, mul_comm (1-t), add_div, mul_div_cancel_right₀ _ (sub_pos.mpr ht).ne']

omit [CompleteSpace Tang] [FiniteDimensional ℝ Tang] in
theorem coeff_joint (hg : ContDiff ℝ ∞ g) (he : EvenGerm g)
    (h0 : 0 < g 0) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Tang => coeff g p.1 p.2) (t,0) := by
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Tang => g ‖p.2‖) (t,0) :=
    ((he.radial hg).comp contDiff_snd).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Tang => 1 - p.1) (t,0) :=
    contDiffAt_const.sub contDiffAt_fst
  refine (h1.div ((h1.mul hv).add contDiffAt_fst) ?_).pow 2
  simp only [norm_zero]
  rcases ht.2.eq_or_lt with h|h
  · simp [h]
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) h0) ht.1).ne'

include alternating in
theorem removal (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hg : ContDiff ℝ ∞ g)
    (he : EvenGerm g) (h0 : 0 < g 0) (ht : t ∈ Icc (0:ℝ) 1) :
    Certified L₀ f (coeff g t) := by
  have hc := coeff_joint (Tang := Tang) hg he h0 ht
  have h : ContDiffAt ℝ ∞ (coeff g t) (0:Tang) :=
    hc.comp (f := fun z : Tang => (t,z)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact certify alternating hf hp h (Eventually.of_forall fun _ => sq_nonneg _)

include alternating in
theorem flattening (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hg : ContDiff ℝ ∞ g)
    (he : EvenGerm g) (h0 : 0 < g 0) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    Certified L₀ f (fun z => (path t g (fun _ => b) ‖z‖ ^ 2)⁻¹) := by
  have hc : ContDiff ℝ ∞ (fun z : Tang => path t g (fun _ => b) ‖z‖) :=
    (joint_fiber hg he b).comp (contDiff_const.prodMk contDiff_id)
  have hh : 0 < path t g (fun _ => b) ‖(0:Tang)‖ := by
    rw [norm_zero,path,blend]
    rcases ht.2.eq_or_lt with h|h
    · simpa [h] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) h0) (mul_nonneg ht.1 hb.le)
  exact certify alternating hf hp ((hc.contDiffAt.pow 2).inv (sq_pos_of_pos hh).ne')
    (Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))

include alternating in
theorem dropping (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Certified L₀ f (fun _ => (1-t) * (b^2)⁻¹) :=
  certify alternating hf hp contDiffAt_const (Eventually.of_forall fun _ =>
    mul_nonneg (sub_nonneg.mpr ht.2) (by positivity))

#print axioms submersion
#print axioms removal
#print axioms flattening
#print axioms dropping
end Diameter.EndCheck.Stage
