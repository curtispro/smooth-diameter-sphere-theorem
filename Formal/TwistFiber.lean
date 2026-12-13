import Formal.TwistSubmersion
import Formal.TwistNorth

/-!
# Quotient lengths at every group coordinate

Left translate by the inverse of the group coordinate on the group factor
and simultaneously conjugate on the sphere. The two base norm invariances
are the only geometric hypotheses besides the input data for the section.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000
namespace Diameter.TwistMetric

variable {x : Space} {v U : ℍ}

theorem embed_isom (hv : ‖v‖ = 1) (x : Space) :
    embed (isom hv x) = P (embed x,v) :=
  emb_conj v x

theorem action_axis (hv : ‖v‖ = 1) (x : Space) :
    ⟪isom hv x,TwistNorth.N⟫ = ⟪x,TwistNorth.N⟫ := by
  have hh : height (embed (isom hv x)) = height (embed x) := by
    rw [embed_isom]
    exact height_act ((Quaternion.norm_star _).trans hv) _
  rw [TwistNorth.latitude,TwistNorth.latitude] at hh
  exact add_left_cancel hh

theorem fiber_projection (hv : ‖v‖ = 1) (hu : (star v * U).re = 0)
    (x X : Space) :
    fderiv ℝ P (embed x,v) (embed X,U) =
      embed (isom hv X - infinitesimal (isom hv x) ⟨star v * U, hu⟩) := by
  rw [map_sub,emb_inf,embed_isom,embed_isom,dP _ _ hv hu]
  rfl

theorem fiber_connection (hv : ‖v‖ = 1) (hu : (star v * U).re = 0)
    (hx : ‖x‖ = 1) (X : Space) (u : ℝ) :
    Twisting.omega (u • A a 1 (embed x) (embed X)) v U =
      ((⟨star v * U,hu⟩ : Lie) + u • potential (isom hv x) (isom hv X)).val := by
  have hy : ‖isom hv x‖ = 1 := (isom hv).norm_map x |>.trans hx
  have h := A_act a_pos one_mem (unit hx) ((Quaternion.norm_star _).trans hv) (embed X)
  rw [Submodule.coe_add,Submodule.coe_smul_of_tower,pot_val hy,embed_isom,embed_isom]
  change _ = star v * U + u • A a 1 (act (star v) (embed x)) (act (star v) (embed X))
  rw [h,star_star,Twisting.omega,inv_unit hv,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,add_comm]

namespace Base
variable (b : Base)

def Invariant : Prop :=
  ∀ (x : Space), ‖x‖ = 1 → ∀ (v : ℍ) (hv : ‖v‖ = 1), b.r (isom hv x) = b.r x ∧
    ∀ X : Space, ‖b.W (isom hv x) (isom hv X)‖ = ‖b.W x X‖

def normSq (u : ℝ) (x X : Space) (v U : ℍ) :=
  ‖b.W x X‖ ^ 2 + b.r x ^ 2 * ‖Twisting.omega (u • A a 1 (embed x) (embed X)) v U‖ ^ 2

theorem reduction (hi : b.Invariant) (hx : ‖x‖ = 1)
    (hv : ‖v‖ = 1) (hu : (star v * U).re = 0) (u : ℝ) (X : Space) :
    b.normSq u x X v U =
      b.source u (isom hv x) (isom hv X) ⟨star v * U,hu⟩ := by
  obtain ⟨hr,hW⟩ := hi x hx v hv
  rw [normSq,source,hW,hr,fiber_connection hv hu hx]
  rfl

theorem fiber_bound (hi : b.Invariant) (hx : ‖x‖ = 1)
    (hv : ‖v‖ = 1) (hu : (star v * U).re = 0) (u : ℝ) (X : Space) (Z : Space)
    (hz : fderiv ℝ P (embed x,v) (embed X,U) = embed Z) :
    b.tensor u (isom hv x) Z Z ≤ b.normSq u x X v U := by
  rw [fiber_projection hv hu] at hz
  rw [← embedding hz,b.reduction hi hx hv hu]
  exact b.nonexpanding _ _ _ _ ((isom hv).norm_map x |>.trans hx)

theorem fiber_lift (hi : b.Invariant) (hx : ‖x‖ = 1)
    (hv : ‖v‖ = 1) (u : ℝ) (Z : Space) (hz : ⟪isom hv x,Z⟫ = 0) :
    ∃ (X : Space) (U : ℍ), ⟪x,X⟫ = 0 ∧ (star v * U).re = 0 ∧
      fderiv ℝ P (embed x,v) (embed X,U) = embed Z ∧
      b.normSq u x X v U = b.tensor u (isom hv x) Z Z := by
  obtain ⟨Y,q,hy,hz',_,he⟩ := b.tangent_lift u _ Z ((isom hv).norm_map x |>.trans hx) hz
  have heq : star v * (v * q.val) = q.val := by
    rw [← mul_assoc,← inv_unit hv,inv_mul_cancel₀,one_mul]
    exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hu : (star v * (v * q.val)).re = 0 := heq.symm ▸ (show q.val.re = 0 from q.property)
  have hq : (⟨star v * (v * q.val),hu⟩ : Lie) = q := Subtype.ext heq
  refine ⟨(isom hv).symm Y,v*q.val,?_,hu,?_,?_⟩
  · rwa [← (isom hv).inner_map_map,(isom hv).apply_symm_apply]
  · rw [fiber_projection hv hu,hq,(isom hv).apply_symm_apply,hz']
  · rw [b.reduction hi hx hv hu,hq,(isom hv).apply_symm_apply,he]

#print axioms fiber_connection
#print axioms fiber_bound
#print axioms fiber_lift
end Base
end Diameter.TwistMetric
