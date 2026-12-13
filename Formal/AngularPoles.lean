import Formal.EndCheckAngles
import Formal.ExpSphere

/-!
# Uniform radial and transverse eigenvalues in the fixed pole charts

The same punctured interval works for every unit ray and every angular
direction. At the north end the change of arclength reverses the meridian.
-/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Stereo
open TwistMark TwistNorth Marking
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
variable {L ε A : ℝ} {f w : ℝ → ℝ} (G : Splice.Good L ε A f w)

theorem scale_north : ExpSphere.Scales (W G.room f) N (northSpeed L) f := by
  have hr := G.room
  filter_upwards [gt_mem_nhds (sub_pos.mpr hr)] with r h hr' Y X hY hn hx hy
  have hρ : L-r ∈ Ioo 0 L := by
    change r < L - π/2 at h
    constructor <;> linarith [pi_pos]
  have hu : π/2 ≤ L-r := by change r < L - π/2 at h; linarith
  have ha : marking L (L-r) = π - northSpeed L * r := by
    rw [marking_affine hr hu]
    ring
  have hd : deriv (marking L) (L-r) = northSpeed L := by
    rw [(marking_derivative _ _).deriv, ψ_zero hu]
    ring
  have hp : Interior.point (marking L (L-r)) Y = ExpSphere.point N Y (northSpeed L) r := by
    rw [Interior.point, ExpSphere.point, ha, cos_pi_sub, sin_pi_sub, neg_neg]
  have hq : Interior.direction (marking L (L-r)) Y = - ExpSphere.rad N Y (northSpeed L) r := by
    rw [Interior.direction, ExpSphere.rad, ha, cos_pi_sub, sin_pi_sub]
    module
  have a := Interior.axis_frame G hρ hY hn
  have b := Interior.angular_frame G hρ hY hn hx hy
  dsimp only at a b
  rw [hp,hq,hd,map_neg,smul_neg,neg_inj] at a
  rw [hp,ha,sin_pi_sub,sub_sub_cancel] at b
  refine ⟨?_,b⟩
  rw [map_smul,a,smul_inv_smul₀ (northSpeed_pos hr).ne']

theorem scale_south : ExpSphere.Scales (W G.room f) (-N) 1 (fun r => f (L-r)) := by
  have hr := G.room
  filter_upwards [gt_mem_nhds (by positivity : 0 < 5*π/12)] with r h hr' Y X hY hn hx hy
  change r < 5*π/12 at h
  have hρ : r ∈ Ioo 0 L := ⟨hr',by linarith [pi_pos]⟩
  rw [inner_neg_left,neg_eq_zero] at hn hx
  have hd : deriv (marking L) r = 1 := by
    rw [(marking_derivative _ _).deriv,ψ_one h.le]
    ring
  have hp : Interior.point (marking L r) Y = ExpSphere.point (-N) Y 1 r := by
    rw [Interior.point,ExpSphere.point,marking_identity L h.le,one_mul,smul_neg,neg_smul]
  have hq : Interior.direction (marking L r) Y = ExpSphere.rad (-N) Y 1 r := by
    rw [Interior.direction,ExpSphere.rad,marking_identity L h.le,one_mul,smul_neg,neg_smul,neg_neg]
  have a := Interior.axis_frame G hρ hY hn
  have b := Interior.angular_frame G hρ hY hn hx hy
  dsimp only at a b
  rw [hp,hq,hd,inv_one,one_smul] at a
  rw [hp,marking_identity L h.le] at b
  rw [one_smul,one_mul]
  exact ⟨a,b⟩

#print axioms scale_north
#print axioms scale_south
end Diameter.Stereo
