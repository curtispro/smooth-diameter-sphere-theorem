import Formal.TwistBase

/-!
# The restricted quotient in the actual seven-dimensional coordinates

The horizontal lifts constructed using the ambient seven-space automatically
satisfy the extra tangent equation whenever the target vector does. Thus
the induced tensor on the sphere is exactly the quotient metric.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000
namespace Diameter.TwistMetric

theorem inf_tangent (x : Space) (q : Lie) : ⟪x, infinitesimal x q⟫ = 0 := by
  rw [pair_inner, emb_inf]
  exact (K_tangent _ _).2

theorem projected (x X : Space) (q : Lie) :
    embed (X - infinitesimal x q) = fderiv ℝ P (embed x,1) (embed X, q.val) := by
  rw [map_sub, emb_inf, dP_one _ _ (show q.val.re = 0 from q.property)]

theorem projected_tangent (x X : Space) (q : Lie) :
    ⟪x, X - infinitesimal x q⟫ = 0 ↔ ⟪x,X⟫ = 0 := by
  rw [inner_sub_right,inf_tangent,sub_zero]

namespace Base
variable (b : Base)

def source (u : ℝ) (x X : Space) (q : Lie) :=
  ‖b.W x X‖ ^ 2 + b.r x ^ 2 * ‖q + u • potential x X‖ ^ 2

theorem inverse_frame {x : Space} (hx : ‖x‖ = 1) (X : Space) :
    (b.W x).inverse (b.W x X) = X :=
  (b.frame x hx).inverse_apply_eq.mpr rfl

theorem frame_inverse {x : Space} (hx : ‖x‖ = 1) (X : Space) :
    b.W x ((b.W x).inverse X) = X :=
  ((b.frame x hx).inverse_apply_eq.mp rfl).symm

theorem nonexpanding (u : ℝ) (x X : Space) (q : Lie) (hx : ‖x‖ = 1) :
    b.tensor u x (X - infinitesimal x q) (X - infinitesimal x q) ≤ b.source u x X q := by
  have h := (Cometric.quotient_length_unsplit (b.k x) (u • b.c x)
    (b.radius x hx)).1 (b.W x X,q)
  simp only [ContinuousLinearMap.smul_apply, c, ContinuousLinearMap.comp_apply,
    b.inverse_frame hx] at h
  rw [tensor_apply, map_sub]
  exact h

theorem tangent_lift (u : ℝ) (x Z : Space) (hx : ‖x‖ = 1) (hZ : ⟪x,Z⟫ = 0) :
    ∃ X : Space, ∃ q : Lie, ⟪x,X⟫ = 0 ∧ X - infinitesimal x q = Z ∧
      fderiv ℝ P (embed x,1) (embed X,q.val) = embed Z ∧
      b.source u x X q = b.tensor u x Z Z := by
  obtain ⟨⟨Y,q⟩,hY,he⟩ := (Cometric.quotient_length_unsplit (b.k x) (u • b.c x)
    (b.radius x hx)).2 (b.W x Z)
  let X := (b.W x).inverse Y
  have hw : b.W x X = Y := b.frame_inverse hx _
  have ht : X - infinitesimal x q = Z := by
    apply b.injective x hx
    rw [map_sub, hw]
    exact hY
  refine ⟨X,q, (projected_tangent x X q).mp (by rw [ht,hZ]), ht, ?_,?_⟩
  · rw [← projected,ht]
  · rw [tensor_apply,source,hw]
    exact he

theorem potential_connection {x : Space} (hx : ‖x‖ = 1) (u : ℝ) (X : Space) (q : Lie) :
    b.source u x X q =
      ‖b.W x X‖ ^ 2 + b.r x ^ 2 *
      ‖Twisting.omega (u • A a 1 (embed x) (embed X)) (1 : ℍ) q.val‖ ^ 2 := by
  have he : (q + u • potential x X).val =
      Twisting.omega (u • A a 1 (embed x) (embed X)) (1 : ℍ) q.val := by
    rw [Submodule.coe_add,Submodule.coe_smul_of_tower,pot_val hx]
    simp [Twisting.omega,add_comm]
  change _ + _ * ‖(q + u • potential x X).val‖ ^ 2 = _
  rw [he]

#print axioms nonexpanding
#print axioms tangent_lift
#print axioms potential_connection
end Base
end Diameter.TwistMetric
