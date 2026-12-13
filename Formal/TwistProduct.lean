import Formal.EndCheckDerivative
import Formal.QuotCheckProjection
import Formal.TwistStereo

/-!
# The product region in the actual meridian and angular coordinates

The coordinates are measured from the north pole. The angular and group
charts use scale factors fixed at the center of the chart.
-/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.TwistProduct
open TwistMetric TwistMark TwistNorth Stereo Stereo.Interior DoubleWarp
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L ε A u s₀ : ℝ} {f w r : ℝ → ℝ} {b : Base} {z : E → Space} {j : Lie → ℍ}
  {q : Triple E Lie}

def x (L : ℝ) (z : E → Space) (q : Triple E Lie) :=
  point (Marking.marking L (L - q.1)) (z q.2.1)

def g (E : Type) (j : Lie → ℍ) (q : Triple E Lie) := j q.2.2

lemma smooth_x (L : ℝ) (hz : ContDiffAt ℝ ∞ z q.2.1) :
    ContDiffAt ℝ ∞ (x L z) q := by
  have hm : ContDiffAt ℝ ∞ (fun p : Triple E Lie => Marking.marking L (L - p.1)) q :=
    (Marking.marking_smooth L).contDiffAt.comp q (contDiffAt_const.sub contDiffAt_fst)
  exact (hm.cos.neg.smul contDiffAt_const).add
    (hm.sin.smul (hz.comp q contDiffAt_snd.fst))

lemma dg (hj : DifferentiableAt ℝ j q.2.2) (U : Triple E Lie) :
    fderiv ℝ (g E j) q U = fderiv ℝ j q.2.2 U.2.2 := by
  exact DFunLike.congr_fun (hj.hasFDerivAt.comp q (hasFDerivAt_snd.snd)).fderiv U

lemma dx (L : ℝ) (hz : DifferentiableAt ℝ z q.2.1) (U : Triple E Lie) :
    fderiv ℝ (x L z) q U =
    (deriv (Marking.marking L) (L-q.1) * -U.1) •
      direction (Marking.marking L (L-q.1)) (z q.2.1) +
    sin (Marking.marking L (L-q.1)) • fderiv ℝ z q.2.1 U.2.1 := by
  have hr := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_sub L
  have he := hz.hasFDerivAt.comp q (hasFDerivAt_snd.fst)
  have h := dY L hr.differentiableAt he.differentiableAt U
  rw [hr.fderiv,he.fderiv] at h
  exact h

lemma rev {s : ℝ} (hs : s ∈ Ioo 0 L) : L-s ∈ Ioo 0 L :=
  ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩

variable (G : Splice.Good L ε A f w)
include G

lemma radius {s : ℝ} {Z : Space} (hs : s ∈ Ioo 0 L) (hz : ‖Z‖ = 1)
    (hn : ⟪N,Z⟫ = 0) :
    rad G.room ε A w (point (Marking.marking L (L-s)) Z) = w s := by
  obtain ⟨hp,_,hr⟩ := angle_at G.room (rev hs) hz hn
  rw [rad,dir_eq (ortho hz hn).1,rawR,if_pos hp,num,Stereo.s,hr,sub_sub_cancel]

lemma weight (hq : q.1 ∈ Ioo 0 L) (hz : DifferentiableAt ℝ z q.2.1)
    (hn : ∀ᶠ e in 𝓝 q.2.1, ⟪N,z e⟫ = 0) (hu : ∀ᶠ e in 𝓝 q.2.1, ‖z e‖ = 1)
    (U : Triple E Lie) :
    W G.room f (x L z q) (fderiv ℝ (x L z) q U) =
      (-U.1) • direction (Marking.marking L (L-q.1)) (z q.2.1) +
        f q.1 • fderiv ℝ z q.2.1 U.2.1 := by
  have hm := Marking.marking_deriv_pos G.room (L-q.1)
  rw [dx L hz,map_add,map_smul]
  unfold x
  rw [axis_frame G (rev hq) hu.self_of_nhds hn.self_of_nhds,
    angular_frame G (rev hq) hu.self_of_nhds hn.self_of_nhds (dN hz hn _) (dZ hz hu _),
    sub_sub_cancel,smul_smul,mul_comm _ (-U.1),mul_assoc,mul_inv_cancel₀ hm.ne',mul_one]


omit G in
lemma infinitesimal_point (θ : ℝ) (Z : Space) (w : Lie) :
    infinitesimal (point θ Z) w = sin θ • infinitesimal Z w := by
  apply embedding
  rw [emb_inf,map_smul,emb_inf,point,map_add,map_smul,map_smul,TwistNorth.coord]
  simp [Differential.K_apply,mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    smul_sub]

omit G in
lemma sphere_velocity {K : Lie →L[ℝ] E} (L : ℝ)
    (hz : DifferentiableAt ℝ z 0)
    (hk : ∀ a, fderiv ℝ z 0 (f s₀ • K a) = infinitesimal (z 0) a) (r : ℝ → ℝ)
    (w : Lie) : fderiv ℝ (x L z) (s₀,0,0) (0,f s₀ • K w,r s₀ • w) =
    infinitesimal (x L z (s₀,0,0)) w := by
  rw [dx L (q := (s₀,0,0)) hz]
  simp only [neg_zero,mul_zero,zero_smul,zero_add,hk,x,infinitesimal_point]

omit G in
lemma group_velocity (f : ℝ → ℝ) (K : Lie →L[ℝ] E) (hr : 0 < r s₀)
    (hj : DifferentiableAt ℝ j 0)
    (hk : ∀ a : Lie, fderiv ℝ j 0 a = (r s₀)⁻¹ • a.val) (w : Lie) :
    fderiv ℝ (g E j) (s₀,0,0) (0,f s₀ • K w,r s₀ • w) = w.val := by
  rw [dg (q := (s₀,0,0)) hj]
  simp only [hk,Submodule.coe_smul_of_tower,inv_smul_smul₀ hr.ne']

#print axioms weight
#print axioms sphere_velocity
#print axioms group_velocity
end Diameter.TwistProduct
