import Formal.EndCheckAffine
import Formal.DirectReturn

/-!
# Matching the pole metrics to the simultaneous return

The pole metric in the fixed chart is exactly the pullback of the computed
Cartesian metric by the invertible linear change to arclength coordinates.
The formula holds on the entire Cartesian space, including its center.
The cap identities identify both expressions with the two ends of a,j.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck.Affine
open Return Marking DirectReturn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → ℝ} {b u s L ε A : ℝ}

theorem fixed_start (f : ℝ → ℝ) (b : ℝ) (z : E) : fixed f b 0 z = cart f z := by
  have he : normalized f b 0 = f := by
    funext x
    simp [normalized,path,blend,weight]
  simp [fixed,he,speed]

theorem warp_end (f : ℝ → ℝ) (hb : 0 < b) : warp f b 1 = sin := by
  funext x
  have h := warp_radius f hb (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) (x/b)
  simpa [speed,mul_div_cancel₀ _ hb.ne'] using h

theorem correction_scale (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (hs : s ≠ 0) :
    correction (warp f b u) (speed b u * s) * speed b u ^ 2 =
      correction (normalized f b u) s := by
  have hd := speed_pos hb hu
  have hw := warp_pole hf hp hb hu
  have hn := normalized_pole hf hp hb hu
  have he : quotient (warp f b u) (speed b u * s) = quotient (normalized f b u) s := by
    apply mul_left_cancel₀ (mul_ne_zero hd.ne' hs)
    rw [cancel,hw.2.1,sub_zero,mul_assoc,cancel,hn.2.1,sub_zero]
    rw [warp_radius f hb hu,normalized_radius f hb hu]
  have h₁ := correction_identity (warp_smooth hf b u) hw (speed b u * s)
  have h₂ := correction_identity (normalized_smooth hf b u) hn s
  rw [he,mul_pow] at h₁
  apply mul_right_cancel₀ (pow_ne_zero 2 hs)
  linarith

theorem pullback (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (z X Y : E) :
    fixed f b u z X Y =
    cart (warp f b u) (speed b u • z) (speed b u • X) (speed b u • Y) := by
  have hd := speed_pos hb hu
  by_cases hz : z = 0
  · simp only [hz,fixed,smul_zero,cart_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,inner_zero_left,zero_mul,mul_zero,add_zero,sub_zero,
      real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [fixed,ContinuousLinearMap.smul_apply,smul_eq_mul,cart_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos hd,real_inner_smul_left,real_inner_smul_right,
    ← correction_scale hf hp hb hu (norm_ne_zero_iff.mpr hz)]
  ring

def Chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (b u : ℝ) : Prop :=
  (∀ z : E, ContDiffAt ℝ ∞ (fun p : ℝ × E => fixed f b p.1 p.2) (u,z)) ∧
  (∀ z X Y : E, fixed f b u z X Y =
     cart (warp f b u) (speed b u • z) (speed b u • X) (speed b u • Y)) ∧
  0 < speed b u ∧ Normal (base (warp f b u) : Entries E) ∧
  (∀ᶠ z in 𝓝 (0:E), ∀ X : E, X ≠ 0 → 0 < fixed f b u z X X) ∧
  ∀ X Y : E, 0 < ⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ * ⟪Y,X⟫ →
    0 < curvature (base (warp f b u)) X Y Y X

theorem chart (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) : Chart E f b u := by
  refine ⟨fixed_joint hf hp hb hu,pullback hf hp hb hu,speed_pos hb hu,
    base_normal (warp_smooth hf b u) (warp_pole hf hp hb hu),?_,
    fun _ _ h => Affine.positive hf hp hb hu h⟩
  filter_upwards [cart_pos_near (E := E) (normalized_smooth hf b u)
    (normalized_pole hf hp hb hu)] with z hz
  exact fun X hX => mul_pos (sq_pos_of_pos (speed_pos hb hu)) (hz X hX)

theorem both (G : Splice.Good L ε A f g) (hu : u ∈ Icc (0:ℝ) 1) :
    Chart E f (northSpeed L) u ∧ Chart E (fun s => f (L-s)) 1 u :=
  ⟨chart G.smoothF G.northPole (northSpeed_pos G.room) hu,
    chart (G.smoothF.comp (contDiff_const.sub contDiff_id)) G.southPole one_pos hu⟩

theorem north (G : Splice.Good L ε A f g) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : 0 ≤ s) (hr : π/2 ≤ L-s) {y X Y : E} (hy : ‖y‖ = 1)
    (hx : ⟪y,X⟫ = 0) (hz : ⟪y,Y⟫ = 0) (c d : ℝ) :
    fixed f (northSpeed L) u (s • y) (c • y + s • X) (d • y + s • Y) =
      (a L u (L-s))^2 * (c*d) + j L f u (L-s)^2 * ⟪X,Y⟫ := by
  rw [fixed_polar G.smoothF G.northPole (northSpeed_pos G.room) hu hs hy hx hz,
    a,(marking_derivative L _).deriv,ψ_zero hr,j,marking_affine G.room hr,
    show π + northSpeed L * (L-s-L) = π - northSpeed L * s by ring,sin_pi_sub]
  simp [speed]

theorem south (G : Splice.Good L ε A f g) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : 0 ≤ s) (hr : s ≤ 5*π/12) {y X Y : E} (hy : ‖y‖ = 1)
    (hx : ⟪y,X⟫ = 0) (hz : ⟪y,Y⟫ = 0) (c d : ℝ) :
    fixed (fun t => f (L-t)) 1 u (s • y) (c • y + s • X) (d • y + s • Y) =
      (a L u s)^2 * (c*d) + j L f u s ^ 2 * ⟪X,Y⟫ := by
  have hf : ContDiff ℝ ∞ (fun t => f (L-t)) := G.smoothF.comp (contDiff_const.sub contDiff_id)
  rw [fixed_polar hf G.southPole one_pos hu hs hy hx hz,a,(marking_derivative L _).deriv,
    ψ_one hr,j,marking_identity L hr]
  simp [speed]

#print axioms pullback
#print axioms both
#print axioms north
#print axioms south
end Diameter.EndCheck.Affine
