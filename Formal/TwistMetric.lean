import Formal.TwistMark

/-!
# Endpoint identity for the actual compressed attaching map

A smooth field of invertible linear maps W gives the norm of the marked
base as ‖W x X‖ on a tangent vector X at x. On the supported cap W is the
identity. The group direction is the genuine three-dimensional space of
imaginary quaternions. The potential, infinitesimal action, derivative and
conjugation identity below use no choices of local differential data.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
open WithLp
noncomputable section
namespace Diameter.TwistMetric

abbrev a := capHeight (Real.pi / 6)
abbrev Lie := Differential.space
abbrev Op := Space →L[ℝ] Space
abbrev Form := MarkedDouble.Bilin Space

theorem one_mem : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp

/-- The Lie algebra projection is defined also off the unit sphere. -/
def imag : ℍ →L[ℝ] Lie := imaginary.codRestrict Lie (fun _ => rfl)

def potential (x : Space) : Space →L[ℝ] Lie :=
  imag.comp ((A a 1 (embed x)).comp embed)

def infinitesimal (x : Space) : Lie →L[ℝ] Space :=
  project.comp ((K (embed x)).comp Lie.subtypeL)

def conjugate (v : ℍ) : Op := project.comp ((H v).comp embed)

theorem emb_inf (x : Space) (q : Lie) :
    embed (infinitesimal x q) = K (embed x) q.val :=
  embed_project (K_tangent (embed x) q.val).1

theorem emb_conj (v : ℍ) (X : Space) :
    embed (conjugate v X) = H v (embed X) :=
  embed_project (act_imag (star v) X)

theorem pot_val {x : Space} (hx : ‖x‖ = 1) (X : Space) :
    (potential x X).val = A a 1 (embed x) (embed X) :=
  Quaternion.ext _ _ (A_imaginary a_pos one_mem (unit hx) (embed X)).symm rfl rfl rfl

theorem pot_smooth {x : Space} (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ potential x :=
  contDiffAt_const.clm_comp (((smooth_A a_pos one_mem (unit hx)).comp x
    embed.contDiff.contDiffAt).clm_comp contDiffAt_const)

set_option maxHeartbeats 1500000 in
theorem inf_smooth : ContDiff ℝ ∞ infinitesimal := by
  let L : Space →ₗ[ℝ] (Lie →L[ℝ] Space) := {
    toFun := infinitesimal
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro q
      apply embedding
      rw [ContinuousLinearMap.add_apply, map_add, emb_inf, emb_inf, emb_inf, map_add]
      simp [K_apply, mul_add, add_mul]
      constructor <;> abel
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro q
      apply embedding
      simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, map_smul, emb_inf]
      simp [K_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
  let L' : Space →L[ℝ] (Lie →L[ℝ] Space) := L.toContinuousLinearMap
  have he : infinitesimal = (L' : Space → Lie →L[ℝ] Space) := rfl
  rw [he]
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Space) (F := Lie →L[ℝ] Space) L'

def isom {v : ℍ} (hv : ‖v‖ = 1) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv := {
    toLinearMap := (conjugate v).toLinearMap
    invFun := conjugate (star v)
    left_inv := by
      intro x
      apply embedding
      change embed (conjugate (star v) (conjugate v x)) = _
      rw [emb_conj,emb_conj,H_inverse hv]
    right_inv := by
      intro x
      apply embedding
      change embed (conjugate v (conjugate (star v) x)) = _
      rw [emb_conj,emb_conj]
      simpa only [star_star] using H_inverse ((Quaternion.norm_star _).trans hv) (embed x) }
  norm_map' x := by
    change ‖conjugate v x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← length, ← length x, emb_conj,H_energy hv]

def rot (x : Space) := isom (gauge_unit a 1 (embed x))

theorem emb_rot (x X : Space) : embed (rot x X) = H (gauge a 1 (embed x)) (embed X) :=
  emb_conj _ _

theorem emb_endpoint (x : Space) : embed (generator.σ x) = sigma a 1 (embed x) :=
  embed_pos _ _ _

theorem equivariant {x : Space} (hx : ‖x‖ = 1) (q : Lie) :
    rot x (infinitesimal x q) =
      infinitesimal (generator.σ x) (q + potential x (infinitesimal x q)) := by
  apply embedding
  rw [emb_rot,emb_inf,emb_inf,emb_endpoint,Submodule.coe_add,pot_val hx,emb_inf]
  exact HK a_pos one_mem (unit hx) q.property

theorem derivative {x : Space} (hx : ‖x‖ = 1) :
    fderiv ℝ generator.σ x =
      Cometric.endpoint (infinitesimal (generator.σ x)) (rot x) (potential x) := by
  apply ContinuousLinearMap.ext
  intro X
  apply embedding
  rw [Cometric.endpoint_apply, map_sub, emb_rot, emb_inf, emb_endpoint, pot_val hx]
  exact (mark_deriv a_pos one_mem hx X).trans
    (DFunLike.congr_fun (sigma_deriv a_pos one_mem (unit hx)).fderiv (embed X))

theorem exterior_data {x : Space} (hx : a < height (embed x)) :
    potential x = 0 ∧ generator.σ x = x ∧
    fderiv ℝ generator.σ x = ContinuousLinearMap.id ℝ Space := by
  obtain ⟨_,ha,hs,hd⟩ := exterior a_pos hx
  refine ⟨by simp [potential, ha],embedding ((emb_endpoint x).trans hs),?_⟩
  have e : generator.σ =ᶠ[𝓝 x] id := by
    have ho : IsOpen {p | a < height (embed p)} :=
      isOpen_lt continuous_const (smooth_height.continuous.comp embed.continuous)
    filter_upwards [ho.eventually_mem hx] with y hy
    exact embedding ((emb_endpoint y).trans (exterior a_pos hy).2.2.1)
  exact ((hasFDerivAt_id x).congr_of_eventuallyEq e).fderiv

#print axioms inf_smooth
#print axioms derivative
#print axioms equivariant
#print axioms exterior_data
end Diameter.TwistMetric
