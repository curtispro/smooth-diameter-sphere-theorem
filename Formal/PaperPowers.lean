import Formal.MarkedImplication
import Formal.AngularTangent

/-! # All powers of a marked deformation, with actual tangent-plane conclusions -/
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.MetricPath
open MarkedDouble AngularProof
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {g h j : Tensor E} {m : Mark E}

def identity (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Mark E :=
  ⟨id,id,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
   fun _ _ => contDiffAt_id,fun _ _ => contDiffAt_id⟩

def composite (m n : Mark E) : Mark E where
  σ := m.σ ∘ n.σ
  τ := n.τ ∘ m.τ
  norm_σ := fun x hx => m.norm_σ _ (n.norm_σ x hx)
  norm_τ := fun x hx => n.norm_τ _ (m.norm_τ x hx)
  left := by
    intro x hx
    simp only [Function.comp_apply,m.left _ (n.norm_σ x hx),n.left _ hx]
  right := by
    intro x hx
    simp only [Function.comp_apply,n.right _ (m.norm_τ x hx),m.right _ hx]
  smooth_σ := fun x hx => (m.smooth_σ _ (n.norm_σ x hx)).comp x (n.smooth_σ x hx)
  smooth_τ := fun x hx => (n.smooth_τ _ (m.norm_τ x hx)).comp x (m.smooth_τ x hx)

def power (m : Mark E) : ℕ → Mark E
  | 0 => identity E
  | n+1 => composite m (power m n)

lemma iterate_eq (m : Mark E) (n : ℕ) (x : E) : (power m n).σ x = m.σ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change m.σ ((power m n).σ x) = _
    rw [ih,Function.iterate_succ_apply']

lemma composite_pull (m n : Mark E) (g : Tensor E) :
    Same (pullback n (pullback m g)) (pullback (composite m n) g) := by
  intro x X Y hx _ _
  have h := fderiv_comp x ((m.smooth_σ _ (n.norm_σ x hx)).differentiableAt (by simp))
    ((n.smooth_σ x hx).differentiableAt (by simp))
  simp only [pullback,composite,h]
  rfl

lemma Route.target (r : Route V g h) (e : Same h j) : Route V g j := by
  obtain ⟨f,h₀,h₁,hf⟩ := r
  exact ⟨f,h₀,h₁.trans e,hf⟩

theorem Route.powers (r : Route V g (pullback m g)) (n : ℕ) :
    Route V g (pullback (power m n) g) := by
  induction n with
  | zero =>
    apply (r.concat r.reverse).target
    intro x X Y _ _ _
    simp only [power,identity,pullback,fderiv_id]
    rfl
  | succ n ih => exact (ih.concat (r.pull (power m n))).target (composite_pull m _ g)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [Nontrivial E]

def Conclusion (m : Mark E) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  ∃ d : Angular m, Positive d V ∧
   (∀ u, u ≤ 1/4 → d.h u = d.h 0) ∧ (∀ u, 3/4 ≤ u → d.h u = d.h 1) ∧
   ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
    ∀ K : ℝ, 1 < K → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
     b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = K ∧ b.scale < δ ∧
     Verified d V b (π/K) ∧ Intrinsic d b (π/K) ∧
       (letI := charts b.length_pos m
        letI := manifold b.length_pos m
        AllTangent (ExplicitDisk.metric d b))

theorem all_powers (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (D : Route V g round) (k : Route V g (pullback m g)) (n : ℕ) :
    Conclusion (power m n) V := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨d,h,hl,hr⟩ := (((D.reverse.concat k).concat (D.pull m)).powers n).close
  have hp := positive d h
  obtain ⟨t₀,α,c,ht,ha,hc,hc',hb⟩ := prescribed d hd hm hp
  refine ⟨d,hp,hl,hr,t₀,α,c,ht,ha,hc,hc',?_⟩
  intro K hK δ hδ
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,H⟩ := hb K hK δ hδ
  exact ⟨b,h₁,h₂,h₃,h₄,h₅,H,H.distance,all_tangent H⟩

#print axioms iterate_eq
#print axioms all_powers
end Diameter.MetricPath
