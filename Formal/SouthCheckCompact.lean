import Formal.SouthCheckConnection

/-! Uniformity over jointly smooth coordinate families without
assuming any continuous tensor fields or bounds on tensors. -/
open scoped RealInnerProductSpace ContDiff
open Topology Filter Set ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
namespace Diameter.SouthCheck
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Ops V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : X}

theorem with_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : X → E → G}
    (hb : ContDiffAt ℝ ∞ (Function.uncurry B) (s,0)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => fderiv ℝ (B t))) (s,0) := by
  have h : ContDiffAt ℝ ∞
      (Function.uncurry (fun t : X × E => B t.1)) ((s,0),(0:E)) :=
    hb.comp ((s,0),0) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact h.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)

theorem at_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : X → E → G}
    (hb : ContDiffAt ℝ ∞ (Function.uncurry B) (s,0)) :
    ContinuousAt (fun t => B t 0) s :=
  hb.continuousAt.comp (f:=fun t => (t,(0:E))) (continuousAt_id.prodMk continuousAt_const)

theorem fixed_index {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : X → E → G} (hb : ContDiffAt ℝ ∞ (Function.uncurry B) (s,0)) :
    ContDiffAt ℝ ∞ (B s) 0 :=
  hb.comp (f:=fun v => (s,v)) 0 (contDiffAt_const.prodMk contDiffAt_id)

open CapKoszul
def firstBound (K : ℝ) := 2*K + 2*K^2
def secondBound (K : ℝ) := 2*K + 4*K^2 + 2*K*firstBound K

local instance nTwo : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
local instance sTwo : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] V) :=
  ContinuousLinearMap.toNormedSpace
local instance nThree : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

theorem estimate {A : One E V} {P : Two E V} {Q : Three E V}
    {K : ℝ} (hK : 0 ≤ K) (ha : ‖A‖ ≤ K) (hp : ‖P‖ ≤ K) (hq : ‖Q‖ ≤ K)
    (hc : ∀ x y : V, ‖Ops.br x y‖ ≤ 2*‖x‖*‖y‖) :
    (∀ x y, ‖omega A P x y‖ ≤ firstBound K * ‖x‖ * ‖y‖) ∧
    (∀ a x y, ‖Domega A P Q a x y‖ ≤ secondBound K * ‖a‖ * ‖x‖ * ‖y‖) := by
  have a1 (x : E) := A.le_of_opNorm_le ha x
  have p1 (x y : E) : ‖P x y‖ ≤ K*‖x‖*‖y‖ :=
    P.le_of_opNorm₂_le_of_le hp le_rfl le_rfl
  have q1 (a x y : E) : ‖Q a x y‖ ≤ K*‖a‖*‖x‖*‖y‖ :=
    (Q a x).le_of_opNorm_le (Q.le_of_opNorm₂_le_of_le hq le_rfl le_rfl) _
  have o1 (x y : E) : ‖omega A P x y‖ ≤ firstBound K * ‖x‖ * ‖y‖ := by
    rw [omega_apply]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (p1 x y) (p1 y x)))
      ((hc _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a1 x) (by norm_num))
        (a1 y) (norm_nonneg _) (by positivity)))).trans ?_
    unfold firstBound
    exact le_of_eq (by ring)
  refine ⟨o1,?_⟩
  intro a x y
  have t (a x y : E) : ‖Q a x y + Ops.br (P a x) (A y)‖ ≤
      K*‖a‖*‖x‖*‖y‖ + 2*(K*‖a‖*‖x‖)*(K*‖y‖) :=
    (norm_add_le _ _).trans (add_le_add (q1 a x y)
      ((hc _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (p1 a x) (by norm_num))
        (a1 y) (norm_nonneg _) (by positivity))))
  rw [Domega_apply]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (t a x y) (t a y x)))
    ((hc _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a1 a) (by norm_num))
        (o1 x y) (norm_nonneg _) (by positivity)))).trans ?_
  unfold secondBound
  exact le_of_eq (by ring)

omit [Ops V] in
theorem jet_bound {S : Set X} (hS : IsCompact S)
    (B : X → E → One E V) (hb : ∀ t ∈ S, ContDiffAt ℝ ∞ (Function.uncurry B) (t,0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ‖B t 0‖ ≤ K ∧ ‖fderiv ℝ (B t) 0‖ ≤ K ∧
      ‖fderiv ℝ (fderiv ℝ (B t)) 0‖ ≤ K := by
  have h₁ : ContinuousOn (fun t => B t 0) S :=
    fun t ht => (at_zero (hb t ht)).continuousWithinAt
  have h₂ : ContinuousOn (fun t => fderiv ℝ (B t) 0) S :=
    fun t ht => (at_zero (with_derivative (hb t ht))).continuousWithinAt
  have h₃ : ContinuousOn (fun t => fderiv ℝ (fderiv ℝ (B t)) 0) S :=
    fun t ht => (at_zero (with_derivative (with_derivative (hb t ht)))).continuousWithinAt
  obtain ⟨a,ha⟩ := hS.exists_bound_of_continuousOn h₁
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn (f:=fun t => fderiv ℝ (B t) 0) h₂
  obtain ⟨c,hc⟩ := hS.exists_bound_of_continuousOn (f:=fun t => fderiv ℝ (fderiv ℝ (B t)) 0) h₃
  exact ⟨max (max a b) (max c 0),le_max_of_le_right (le_max_right _ _),
    fun t ht => ⟨le_max_of_le_left (le_max_of_le_left (ha t ht)),
      le_max_of_le_left (le_max_of_le_right (hb t ht)),le_max_of_le_right (le_max_of_le_left (hc t ht))⟩⟩

variable [CompleteSpace E] [CompleteSpace V]
open EntryBounds

theorem family {S : Set X} (hS : IsCompact S)
    (B : X → E → One E V) (hb : ∀ t ∈ S, ContDiffAt ℝ ∞ (Function.uncurry B) (t,0))
    (z : X → ℝ) (g : X → E) (hz : ∀ t ∈ S, 1/2 ≤ z t ∧ z t ≤ 1 ∧ ‖g t‖ ≤ 1) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ e ∈ Ioo 0 c, e < 1/4 ∧ e*A < 1/4 ∧
      ∀ t, ∀ ht : t ∈ S, ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 →
          0 < curv ((atCenter (B t) (z t) (g t) (fixed_index (hb t ht))).frame e A)
                    (x,u) (y,v) (x,u) (y,v) := by
  obtain ⟨K,hK,h⟩ := jet_bound hS B hb
  obtain ⟨A,hA,ha⟩ := EntryBounds.uniform (firstBound K) (secondBound K)
  obtain ⟨c,hc,hc'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp ha
  refine ⟨A,c,hA,hc,?_⟩
  intro e he
  obtain ⟨he',he1,he2,hs⟩ := hc' he
  refine ⟨he1,he2,?_⟩
  intro t ht
  let p := atCenter (B t) (z t) (g t) (fixed_index (hb t ht))
  have hP := p.primitives e A he'
  have hh := h t ht
  have hb' : ∀ u v : V, ‖Ops.br u v‖ ≤ 2*‖u‖*‖v‖ := bracket_bound hP
  obtain ⟨h₁,h₂⟩ := estimate hK hh.1 hh.2.1 hh.2.2 hb'
  have hp := hz t ht
  have hF : 0 ≤ firstBound K := by unfold firstBound; positivity
  have hG : 0 ≤ secondBound K := by unfold secondBound; positivity
  have bounds : Bounds (p.data e A) (firstBound K) (secondBound K) := by
    refine ⟨hF,hG,hp.1,hp.2.1,hp.2.2,?_,h₁,h₂,hP.dual,hb'⟩
    intro u
    apply ext_inner_right ℝ
    intro v
    have hn := congrArg (fun w => ⟪w,v⟫) (hP.skew u u)
    simp only [inner_neg_left] at hn
    rw [inner_zero_left]
    linarith only [hn]
  exact hs _ _ bounds (components (p.rules e A he')) (p.symmetric e A he')

#print axioms family
#print axioms jet_bound
end Diameter.SouthCheck
