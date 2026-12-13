import Formal.EndCheckAction
import Formal.ExpSphere
import Formal.TwistNorth
import Formal.TwistMetric

/-!
# Equivariance of the two actual pole charts

The canonical inclusion of pairs of imaginary quaternions is an isometry
into the seven-space. Differentiating the radial formula shows that it
intertwines the tangent and ambient infinitesimal conjugation actions.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace Quaternion InnerProduct
namespace Diameter.EndCheck.Polar
open TwistMark TwistNorth ExpSphere Differential
open TwistMetric (infinitesimal emb_inf)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4200

def incl : Tang →L[ℝ] Space :=
  Tang.subtypeL.codRestrict Space (fun z => (space_iff _).mpr (tangent_iff _ |>.mp z.property).1)

lemma incl_embed (z : Tang) : embed (incl z) = emb z := rfl

lemma incl_inner (X Y : Tang) : ⟪incl X,incl Y⟫ = ⟪X,Y⟫ := rfl

lemma incl_north (X : Tang) : ⟪N,incl X⟫ = 0 := by
  rw [real_inner_comm,TwistNorth.axis]
  exact ((tangent_iff _).mp X.property).2

lemma incl_south (X : Tang) : ⟪-N,incl X⟫ = 0 := by
  rw [inner_neg_left,incl_north,neg_zero]

lemma incl_K (z : Tang) (a : Lie) : incl (K₀ z a) = infinitesimal (incl z) a := by
  apply embedding
  rw [incl_embed,emb_inf,incl_embed]
  rfl

lemma linear_K (x y : Space) (a : Lie) (c d : ℝ) :
    infinitesimal (c • x + d • y) a = c • infinitesimal x a + d • infinitesimal y a := by
  apply embedding
  rw [emb_inf,map_add,map_smul,map_smul,map_add,map_smul,map_smul,emb_inf,emb_inf]
  simp [K_apply,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub,add_mul,mul_add]
  constructor <;> abel

lemma north_K (a : Lie) : infinitesimal N a = 0 := by
  apply embedding
  rw [emb_inf,map_zero,TwistNorth.coord]
  simp [K_apply]

lemma south_K (a : Lie) : infinitesimal (-N) a = 0 := by
  apply embedding
  rw [emb_inf,map_zero,map_neg,TwistNorth.coord]
  simp [K_apply]

lemma perpendicular (z : Tang) (a : Lie) : ⟪z,K₀ z a⟫ = 0 := by
  have h := alternating z
  rw [adj] at h
  rw [← ContinuousLinearMap.adjoint_inner_left,h,inner_zero_left]

lemma chart_K {P : Space} (hK : ∀ a, infinitesimal P a = 0)
    (b : ℝ) (z : Tang) (a : Lie) :
    fderiv ℝ (chart P incl b) z (K₀ z a) = infinitesimal (chart P incl b z) a := by
  have hc := ((ce b).radial_derivative (cs b) z).smul_const P
  have hq := ((so b).quot.radial_derivative (quotient_smooth (ss b)) z).smul
    (incl.hasFDerivAt (x := z))
  rw [show fderiv ℝ (chart P incl b) z = _ from (hc.add hq).fderiv]
  change (quotient (deriv (ExpSphere.co b)) ‖z‖ * ⟪z,K₀ z a⟫) • P +
    (quotient (si b) ‖z‖ • incl (K₀ z a) +
     (quotient (deriv (quotient (si b))) ‖z‖ * ⟪z,K₀ z a⟫) • incl z) = _
  rw [perpendicular,mul_zero,mul_zero,zero_smul,zero_smul,zero_add,add_zero,
    chart,linear_K,hK,smul_zero,zero_add,incl_K]

#print axioms chart_K
end Diameter.EndCheck.Polar
