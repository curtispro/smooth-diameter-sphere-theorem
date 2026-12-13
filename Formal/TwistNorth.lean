import Formal.TwistMark

/-! The pole and latitude in the Euclidean seven-space of the marked twist. -/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
open WithLp
noncomputable section
namespace Diameter.TwistNorth

def N : Space := project (0,1)

theorem coord : embed N = (0,1) := embed_project rfl

theorem unit : ‖N‖ = 1 := by
  apply TwistMark.norm_one
  rw [coord]
  exact ⟨rfl,by simp⟩

theorem axis (x : Space) : ⟪x,N⟫ = (embed x).2.re := by
  rw [pair_inner,coord,prod_inner_apply]
  change ⟪(embed x).1,(0:ℍ)⟫ + ⟪(embed x).2,(1:ℍ)⟫ = _
  simp [Quaternion.inner_def]

theorem preserve (x : Space) (_hx : ‖x‖ = 1) :
    height (embed (generator.σ x)) = height (embed x) := by
  change height (embed (pos _ _ x)) = _
  rw [embed_pos]
  exact height_act ((Quaternion.norm_star _).trans (gauge_unit _ _ _)) _

theorem latitude (x : Space) : height (embed x) = 1 + ⟪x,N⟫ := by
  rw [axis,height]

#print axioms unit
#print axioms axis
#print axioms preserve
end Diameter.TwistNorth
