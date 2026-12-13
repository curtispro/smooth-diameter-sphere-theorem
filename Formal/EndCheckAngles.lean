import Formal.StereoFrame
import Formal.DirectReturnArc

/-!
# Polar charts in the meridian frame

Use the angular variable as a function of the new arclength. Its derivative
contains the reciprocal of the new meridian speed. The unit meridian and
angular directions are exact eigenvectors of the original frame.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo.Interior
open TwistMark TwistNorth DirectReturn
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
variable {L ε A u ρ : ℝ} {f w : ℝ → ℝ} {x Z U : Space}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z : V → Space} {p : ℝ × V}

def point (θ : ℝ) (Z : Space) := -cos θ • N + sin θ • Z
def direction (θ : ℝ) (Z : Space) := sin θ • N + cos θ • Z

lemma ortho {θ : ℝ} (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0) :
    ‖point θ Z‖ = 1 ∧ ⟪direction θ Z,direction θ Z⟫ = 1 ∧
    ⟪point θ Z,N⟫ = -cos θ := by
  have ha : ⟪N,N⟫ = 1 := by rw [real_inner_self_eq_norm_sq,TwistNorth.unit,one_pow]
  have hb : ⟪Z,Z⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hZ,one_pow]
  have hc : ⟪Z,N⟫ = 0 := (real_inner_comm _ _).trans hN
  have hn : ⟪point θ Z,point θ Z⟫ = 1 := by
    simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,ha,hb,hN,hc]
    linarith [sin_sq_add_cos_sq θ]
  rw [real_inner_self_eq_norm_sq] at hn
  refine ⟨by nlinarith [norm_nonneg (point θ Z)],?_,?_⟩
  · simp only [direction,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,ha,hb,hN,hc]
    linarith [sin_sq_add_cos_sq θ]
  · simp only [point,inner_add_left,real_inner_smul_left,ha,hc,mul_one,mul_zero,add_zero]

lemma radial {θ : ℝ} (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0) :
    v (point θ Z) = sin θ • direction θ Z := by
  rw [v,(ortho hZ hN).2.2]
  unfold point direction
  rw [smul_add,smul_smul,smul_smul,smul_add,smul_smul,smul_smul,
    show -cos θ * -cos θ = 1 - sin θ * sin θ by linarith [sin_sq_add_cos_sq θ]]
  module

lemma tangent {θ : ℝ} (ho : ⟪N,U⟫ = 0) (hz : ⟪Z,U⟫ = 0) :
    ⟪direction θ Z,U⟫ = 0 := by
  simp only [direction,inner_add_left,real_inner_smul_left,ho,hz,mul_zero,zero_add]

variable (hL : π/2 < L) (hu : u ∈ Icc (0:ℝ) 1)

def ψ (z : V → Space) (p : ℝ × V) :=
  -cos (Marking.marking L (rev hL hu p.1)) • N + sin (Marking.marking L (rev hL hu p.1)) • z p.2

lemma ψ_smooth (hz : ContDiffAt ℝ ∞ z p.2) :
    ContDiffAt ℝ ∞ (ψ hL hu z) p := by
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × V => Marking.marking L (rev hL hu q.1)) p :=
    ((Marking.marking_smooth L).comp (rev_smooth hL hu)).comp_contDiffAt p contDiffAt_fst
  exact (hd.cos.neg.smul contDiffAt_const).add (hd.sin.smul (hz.comp p contDiffAt_snd))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma ψ_norm (hz : ‖z p.2‖ = 1) (hN : ⟪N,z p.2⟫ = 0) :
    ‖ψ hL hu z p‖ = 1 := (ortho hz hN).1

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma ψ_arc (z : V → Space) (ρ : ℝ) (y : V) :
    ψ hL hu z (arc L u ρ,y) = -cos (Marking.marking L ρ) • N + sin (Marking.marking L ρ) • z y := by
  simp only [ψ,rev_arc]

lemma angle_at (hr : ρ ∈ Ioo 0 L) (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0) :
    let q := point (Marking.marking L ρ) Z
    0 < lat q ∧ theta (t q) = Marking.marking L ρ ∧ rho hL (t q) = ρ := by
  let q := point (Marking.marking L ρ) Z
  obtain ⟨hq,_,hc⟩ := ortho (θ := Marking.marking L ρ) hZ hN
  have hl : lat q = 1-cos (Marking.marking L ρ) := by rw [lat,hc,sub_eq_add_neg]
  have ha := marking_range hL hr
  have hp : 0 < lat q := by
    rw [hl]
    exact sub_pos.mpr (by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ha.2.le ha.1)
  have ht : theta (t q) = Marking.marking L ρ :=
    injOn_cos ⟨(theta_pos _).le,theta_le (norm_nonneg _)⟩ ⟨ha.1.le,ha.2.le⟩
      (sub_right_inj.mp ((lat_eq hq hp).symm.trans hl))
  exact ⟨hp,ht,(Stereo.strict hL).injective ((rho_spec hL _).trans ht)⟩

variable (G : Splice.Good L ε A f w)

lemma axis_frame (hr : ρ ∈ Ioo 0 L) (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0) :
    let θ := Marking.marking L ρ
    W G.room f (point θ Z) (direction θ Z) =
      (deriv (Marking.marking L) ρ)⁻¹ • direction θ Z := by
  let θ := Marking.marking L ρ
  let q := point θ Z
  obtain ⟨hp,ht,hρ⟩ := angle_at G.room hr hZ hN
  have ha := adjust_spec G (t q)
  rw [ht,slope,hρ] at ha
  have ho := ortho (θ := θ) hZ hN
  change W G.room f q (direction θ Z) = _
  rw [W,dir_eq ho.1,rawW,if_pos hp]
  change breadth G.room f (t q) • direction θ Z +
    adjust G.room f (t q) • (⟪v (point θ Z),direction θ Z⟫ • v (point θ Z)) = _
  rw [radial hZ hN,real_inner_smul_left,ho.2.1,mul_one,smul_smul,smul_smul,← add_smul,mul_assoc,← sq]
  exact congrArg (fun r : ℝ => r • direction θ Z) ha

lemma angular_frame (hr : ρ ∈ Ioo 0 L) (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0)
    (ho : ⟪N,U⟫ = 0) (hz : ⟪Z,U⟫ = 0) :
    let θ := Marking.marking L ρ
    W G.room f (point θ Z) (sin θ • U) = f (L-ρ) • U := by
  let θ := Marking.marking L ρ
  let q := point θ Z
  obtain ⟨hp,ht,hρ⟩ := angle_at G.room hr hZ hN
  have ha := breadth_spec G (t q)
  rw [ht,s,hρ] at ha
  have hv : ⟪v q,U⟫ = 0 := by
    rw [radial hZ hN,real_inner_smul_left,tangent ho hz,mul_zero]
  change W G.room f q (sin θ • U) = _
  rw [W,dir_eq (ortho hZ hN).1,rawW,if_pos hp,map_smul,angular G hv,smul_smul,mul_comm]
  exact congrArg (fun r : ℝ => r • U) ha

#print axioms ψ_smooth
#print axioms axis_frame
#print axioms angular_frame
end Diameter.Stereo.Interior
