import Formal.Differential
import Formal.MarkedDouble

/-!
The concrete compressed twist as a smooth mark on a Euclidean seven-space.
The model has the sum of the squared quaternion norms as its squared norm.
No smoothness of a conical extension through either pole is required.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential
open WithLp
noncomputable section
namespace Diameter.TwistMark

abbrev Space := tangent (0 : Ambient)
def embed := forget (0 : Ambient)

theorem space_iff (z : Euclidean) : z ∈ Space ↔ z.1.re = 0 := by
  change (z.1.re = 0 ∧ ⟪(0 : Euclidean), z⟫ = 0) ↔ _
  simp

theorem real_dimension : Module.finrank ℝ Space = 7 := by
  let L : Euclidean →ₗ[ℝ] ℝ := {
    toFun := fun z => z.1.re
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have he : LinearMap.ker L = Space := by
    ext z
    exact (space_iff z).symm
  have hr : Function.Surjective L := fun y => ⟨toLp 2 ((y : ℍ),0),rfl⟩
  have hd : Module.finrank ℝ Euclidean = 8 := by
    rw [(prodContinuousLinearEquiv 2 ℝ ℍ ℍ).toLinearEquiv.finrank_eq, Module.finrank_prod,
      Quaternion.finrank_eq_four]
  have hl := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, he, hd, finrank_top, Module.finrank_self] at hl
  omega

instance space_nontrivial : Nontrivial Space :=
  Module.finrank_pos_iff.mp (by rw [real_dimension]; norm_num : 0 < Module.finrank ℝ Space)

theorem first (x : Space) : (embed x).1.re = 0 := x.property.1

theorem length (x : Space) : energy (embed x) = ‖x‖ ^ 2 :=
  (forget_length _ x).symm

theorem unit {x : Space} (hx : ‖x‖ = 1) : embed x ∈ sphere :=
  ⟨first x, (length x).trans (by rw [hx]; norm_num)⟩

theorem norm_one {x : Space} (hx : embed x ∈ sphere) : ‖x‖ = 1 := by
  have he := (length x).symm.trans hx.2
  nlinarith [norm_nonneg x]

def project : Ambient →L[ℝ] Space :=
  ((prodContinuousLinearEquiv 2 ℝ ℍ ℍ).symm.toContinuousLinearMap.comp
    (imaginary.prodMap (ContinuousLinearMap.id ℝ ℍ))).codRestrict Space
      (fun _ => (space_iff _).mpr rfl)

theorem embed_project {z : Ambient} (hz : z.1.re = 0) : embed (project z) = z := by
  change (z.1.im, z.2) = z
  exact Prod.ext (Quaternion.ext _ _ hz.symm rfl rfl rfl) rfl

theorem embedding : Function.Injective embed := forget_injective _

@[simp] theorem project_embed (x : Space) : project (embed x) = x :=
  embedding (embed_project (first x))

theorem pair_inner (x y : Space) : ⟪x,y⟫ = ⟪toLp 2 (embed x),toLp 2 (embed y)⟫ := rfl

/-- Both signs are extended by using the polynomial conjugation formula. -/
def pos (a t : ℝ) (x : Space) := project (sigma a t (embed x))
def neg (a t : ℝ) (x : Space) := project (P (embed x, star (gauge a t (embed x))))

variable {a t : ℝ} {x : Space}

theorem act_imag (q : ℍ) (y : Space) : (act q (embed y)).1.re = 0 := by
  apply Quaternion.star_eq_neg.mp
  simp [act, star_mul, Quaternion.star_eq_neg.mpr (first y), mul_assoc]

theorem embed_pos (a t : ℝ) (x : Space) : embed (pos a t x) = sigma a t (embed x) :=
  embed_project (act_imag (star (gauge a t (embed x))) x)

theorem embed_neg (a t : ℝ) (x : Space) :
    embed (neg a t x) = act (gauge a t (embed x)) (embed x) := by
  change embed (project (act (star (star (gauge a t (embed x)))) (embed x))) = _
  rw [star_star]
  exact embed_project (act_imag _ x)

theorem pos_eq (a t : ℝ) (hx : ‖x‖ = 1) : embed (pos a t x) = forward a (t, embed x) :=
  (embed_pos _ _ _).trans (sigma_eq _ _ (unit hx))

theorem neg_eq (a t : ℝ) (hx : ‖x‖ = 1) : embed (neg a t x) = backward a (t, embed x) := by
  rw [embed_neg, gauge_eq _ _ (unit hx)]
  rfl

theorem pos_unit (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1) : ‖pos a t x‖ = 1 :=
  norm_one (by rw [pos_eq _ _ hx]; exact (twists_map ha (x := (t,embed x)) ⟨ht, unit hx⟩).1)

theorem neg_unit (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1) : ‖neg a t x‖ = 1 :=
  norm_one (by rw [neg_eq _ _ hx]; exact (twists_map ha (x := (t,embed x)) ⟨ht, unit hx⟩).2)

theorem inverses (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    neg a t (pos a t x) = x ∧ pos a t (neg a t x) = x := by
  have h := twists_inverse ha (x := (t, embed x)) ⟨ht, unit hx⟩
  constructor
  · apply embedding
    rw [neg_eq _ _ (pos_unit ha ht hx),pos_eq _ _ hx]
    exact h.1
  · apply embedding
    rw [pos_eq _ _ (neg_unit ha ht hx),neg_eq _ _ hx]
    exact h.2

def mark (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) : MarkedDouble.Mark Space where
  σ := pos a t
  τ := neg a t
  norm_σ _ := pos_unit ha ht
  norm_τ _ := neg_unit ha ht
  left _ hx := (inverses ha ht hx).1
  right _ hx := (inverses ha ht hx).2
  smooth_σ x hx := project.contDiff.contDiffAt.comp x
    (smooth_P.contDiffAt.comp x (embed.contDiff.contDiffAt.prodMk
    ((smooth_gauge ha ht (unit hx)).comp x embed.contDiff.contDiffAt)))
  smooth_τ x hx := project.contDiff.contDiffAt.comp x
    (smooth_P.contDiffAt.comp x (embed.contDiff.contDiffAt.prodMk
      (smooth_star.contDiffAt.comp x ((smooth_gauge ha ht (unit hx)).comp x
        embed.contDiff.contDiffAt))))

theorem a_pos : 0 < capHeight (Real.pi / 6) :=
  capHeight_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

def generator : MarkedDouble.Mark Space :=
  mark a_pos (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)

/-- Joint smoothness in an open neighborhood, including the parameter endpoints.
The chord normalization lands on the sphere for every nearby seven-vector. -/
theorem joint_gauge (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Space => gauge a p.1 (embed p.2)) (t,x) := by
  let f : ℝ × Space → Parameter := fun p => prep p.1 (embed p.2)
  have hf : ContDiff ℝ ∞ f := by
    have he : ContDiff ℝ ∞ (fun p : ℝ × Space => embed p.2) := embed.contDiff.comp (contDiff_snd (E := ℝ))
    exact contDiff_fst.prodMk ((imaginary.contDiff.comp he.fst).prodMk he.snd)
  have hcyl : f (t,x) ∈ cylinder := by
    unfold f
    rw [prep_eq _ (unit hx)]
    exact ⟨ht, unit hx⟩
  have hc := (smooth_compress_at ha hcyl).comp (t,x) hf.contDiffAt
  obtain ⟨U,hU,hu,F,hF,he⟩ := blakers_chart (compress_maps ha hcyl)
  refine ((hF.contDiffAt (hU.mem_nhds hu)).comp (t,x) hc).congr_of_eventuallyEq ?_
  have hr : f (t,x) ∈ region a := raw_energy_pos ha hcyl
  filter_upwards [hc.continuousAt.eventually (hU.eventually_mem hu),
    hf.continuous.continuousAt.eventually ((region_open a).eventually_mem hr)] with p h hp
  refine he ⟨h,prep_re a p.1 (embed p.2),?_⟩
  change energy (compress a (f p)) = 1
  have hh : 0 < energy (raw a (f p)) := hp
  rw [compress, energy_scale, inv_pow, Real.sq_sqrt hh.le, inv_mul_cancel₀ hh.ne']

theorem joint_twists (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Space => pos a p.1 p.2) (t,x) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × Space => neg a p.1 p.2) (t,x) := by
  have h := joint_gauge ha ht hx
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × Space => embed p.2) (t,x) := embed.contDiff.contDiffAt.comp (t,x) contDiffAt_snd
  exact ⟨project.contDiff.contDiffAt.comp (t,x)
      (smooth_P.contDiffAt.comp (t,x) (hf.prodMk h)),
    project.contDiff.contDiffAt.comp (t,x)
      (smooth_P.contDiffAt.comp (t,x) (hf.prodMk (smooth_star.contDiffAt.comp (t,x) h)))⟩

theorem mark_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : ‖x‖ = 1)
    (v : Space) :
    embed (fderiv ℝ (mark ha ht).σ x v) = fderiv ℝ (sigma a t) (embed x) (embed v) := by
  have h := (embed.hasFDerivAt.comp x
    (((mark ha ht).smooth_σ x hx).differentiableAt (by simp)).hasFDerivAt)
  have h' := (sigma_deriv ha ht (unit hx)).comp x embed.hasFDerivAt
  have e : embed ∘ (mark ha ht).σ = sigma a t ∘ embed := funext (embed_pos a t)
  rw [e] at h
  rw [(sigma_deriv ha ht (unit hx)).fderiv]
  exact DFunLike.congr_fun (h.unique h') v

theorem initial (ha : 0 < a) (hx : ‖x‖ = 1) :
    embed ((mark ha (t := 0) (by simp)).σ x) = attach (embed x) ∧
    embed ((mark ha (t := 0) (by simp)).τ x) = reverseAttach (embed x) :=
  ⟨(pos_eq _ _ hx).trans (twists_initial _ (unit hx)).1,
    (neg_eq _ _ hx).trans (twists_initial _ (unit hx)).2⟩

theorem support (ha : 0 < a) (hx : ‖x‖ = 1) (hh : a ≤ height (embed x)) :
    (mark ha (t := 1) (by simp)).σ x = x ∧ (mark ha (t := 1) (by simp)).τ x = x :=
  ⟨embedding ((pos_eq _ _ hx).trans (twists_final ha hh).1),
    embedding ((neg_eq _ _ hx).trans (twists_final ha hh).2)⟩

theorem compression_isotopy :
    ∃ f g : ℝ → Space → Space,
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : Space, ‖x‖ = 1 →
        ContDiffAt ℝ ∞ (Function.uncurry f) (t,x) ∧
        ContDiffAt ℝ ∞ (Function.uncurry g) (t,x) ∧
        ‖f t x‖ = 1 ∧ ‖g t x‖ = 1 ∧ g t (f t x) = x ∧ f t (g t x) = x) ∧
      (∀ x : Space, ‖x‖ = 1 → embed (f 0 x) = attach (embed x) ∧
        embed (g 0 x) = reverseAttach (embed x)) ∧
      f 1 = generator.σ ∧ g 1 = generator.τ := by
  refine ⟨pos _,neg _,?_,fun _ hx => initial a_pos hx,rfl,rfl⟩
  intro t ht x hx
  exact ⟨(joint_twists a_pos ht hx).1,(joint_twists a_pos ht hx).2,
    pos_unit a_pos ht hx,neg_unit a_pos ht hx,inverses a_pos ht hx⟩

#print axioms real_dimension
#print axioms generator
#print axioms compression_isotopy
#print axioms mark_deriv
end Diameter.TwistMark
