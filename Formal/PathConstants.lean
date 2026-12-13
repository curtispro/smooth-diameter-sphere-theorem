import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform constants for a compact path of angular metrics

X is a compact parameter space, for example the closed time interval times
the standard sphere. n is the ambient normal at the point and h is a family
of bilinear forms, required to be positive only on unit tangent vectors.
E is the ambient Euclidean space. No global tangent trivialization is used.
-/
open scoped RealInnerProductSpace
open Set Metric
noncomputable section
namespace Diameter.PathConstants

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

structure Family (n : X → E) (h : X → Form E) : Prop where
  normal : Continuous n
  metric : Continuous h
  pos : ∀ x y, ⟪n x,y⟫ = 0 → ‖y‖ = 1 → 0 < h x y y

def reference (n : X → E) : Set (X × E) :=
  {z | ⟪n z.1,z.2⟫ = 0 ∧ ‖z.2‖ = 1}

def unit (n : X → E) (h : X → Form E) : Set (X × E) :=
  {z | ⟪n z.1,z.2⟫ = 0 ∧ h z.1 z.2 z.2 = 1}

/-- All pairs of unit vectors. Estimating ∇B needs nonorthogonal pairs too. -/
def pairs (n : X → E) (h : X → Form E) : Set (X × E × E) :=
  {z | (z.1,z.2.1) ∈ unit n h ∧ (z.1,z.2.2) ∈ unit n h}

def frames (n : X → E) (h : X → Form E) : Set (X × E × E) :=
  {z | z ∈ pairs n h ∧ h z.1 z.2.1 z.2.2 = 0}

private theorem lower {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hs : IsCompact S)
    {g : Y → ℝ} (hg : ContinuousOn g S) (hp : ∀ x ∈ S, 0 < g x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ g x := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,h⟩ := hs.exists_isMinOn hn hg
    exact ⟨g x,hp x hx,fun _ hy => h hy⟩
  · exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩

variable {n : X → E} {h : X → Form E} [CompactSpace X] [ProperSpace E]

theorem compact_reference (hn : Continuous n) : IsCompact (reference n) := by
  refine (isCompact_univ.prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq ((hn.comp continuous_fst).inner continuous_snd) continuous_const).inter
      (isClosed_eq continuous_snd.norm continuous_const)
  · intro z hz
    exact ⟨mem_univ _,by simpa [mem_sphere] using hz.2⟩

/-- Bounds are simultaneous in both the path time and the base point. -/
theorem equivalence (g : Family n h) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x y, ⟪n x,y⟫ = 0 →
      m*‖y‖^2 ≤ h x y y ∧ h x y y ≤ M*‖y‖^2 := by
  have hc := compact_reference g.normal
  have hd : Continuous (fun z : X × E => h z.1 z.2 z.2) :=
    ((g.metric.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨m,hm,hl⟩ := lower hc hd.continuousOn (fun z hz => g.pos _ _ hz.1 hz.2)
  obtain ⟨M,hu⟩ := hc.bddAbove_image hd.continuousOn
  refine ⟨m,max 1 M,hm,lt_max_of_lt_left one_pos,?_⟩
  intro x y ho
  by_cases hy : y = 0
  · simp [hy]
  have hp := norm_pos_iff.mpr hy
  let u := ‖y‖⁻¹ • y
  have hr : (x,u) ∈ reference n :=
    ⟨by simp [u,real_inner_smul_right,ho],by simp [u,norm_smul,hp.ne']⟩
  have hl' : m ≤ h x u u := hl (x,u) hr
  have hu' : h x u u ≤ max 1 M := (hu ⟨(x,u),hr,rfl⟩).trans (le_max_right _ _)
  have eq : h x u u * ‖y‖^2 = h x y y := by
    simp only [u,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp
  rw [← eq]
  exact ⟨mul_le_mul_of_nonneg_right hl' (sq_nonneg _),
    mul_le_mul_of_nonneg_right hu' (sq_nonneg _)⟩

theorem compact_unit (g : Family n h) : IsCompact (unit n h) := by
  obtain ⟨m,_,hm,_,hb⟩ := equivalence g
  refine (isCompact_univ.prod (isCompact_closedBall (0 : E) (Real.sqrt (1/m)))).of_isClosed_subset
    ?_ ?_
  · exact (isClosed_eq ((g.normal.comp continuous_fst).inner continuous_snd) continuous_const).inter
      (isClosed_eq (((g.metric.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
        continuous_const)
  · intro z hz
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm,mul_comm]
    exact (hb _ _ hz.1).1.trans_eq hz.2

theorem compact_pairs (g : Family n h) : IsCompact (pairs n h) := by
  have hu := compact_unit g
  have hb := hu.image continuous_snd
  refine (isCompact_univ.prod (hb.prod hb)).of_isClosed_subset ?_ ?_
  · have hclosed : IsClosed (unit n h) :=
      (isClosed_eq ((g.normal.comp continuous_fst).inner continuous_snd) continuous_const).inter
        (isClosed_eq (((g.metric.comp continuous_fst).clm_apply continuous_snd).clm_apply
          continuous_snd) continuous_const)
    exact (hclosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (hclosed.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · intro z hz
    exact ⟨mem_univ _,⟨(z.1,z.2.1),hz.1,rfl⟩,⟨(z.1,z.2.2),hz.2,rfl⟩⟩

theorem compact_frames (g : Family n h) : IsCompact (frames n h) := by
  apply (compact_pairs g).inter_right
  exact isClosed_eq (((g.metric.comp continuous_fst).clm_apply
    (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))
    continuous_const

/-- The curvature function is only required to be continuous where it is
tested. Likewise the operators may be given merely by continuous evaluations
on tangent inputs, without any continuous choice of bases. -/
structure Operators (n : X → E) (h : X → Form E) (Q : X × E × E → ℝ)
    (B D : X → E → E) (L : X → E → E → E) : Prop where
  curvature : ContinuousOn Q (frames n h)
  positive : ∀ z ∈ frames n h, 0 < Q z
  shape : ContinuousOn (fun z : X × E => B z.1 z.2) (unit n h)
  time : ContinuousOn (fun z : X × E => D z.1 z.2) (unit n h)
  angular : ContinuousOn (fun z : X × E × E => L z.1 z.2.1 z.2.2) (pairs n h)

variable {Q : X × E × E → ℝ} {B D : X → E → E} {L : X → E → E → E}

omit [CompactSpace X] [ProperSpace E] in
theorem of_continuous {b d : X → E →L[ℝ] E} {l : X → E →L[ℝ] E →L[ℝ] E}
    (hq : ContinuousOn Q (frames n h)) (hp : ∀ z ∈ frames n h, 0 < Q z)
    (hb : Continuous b) (hd : Continuous d) (hl : Continuous l) :
    Operators n h Q (fun x v => b x v) (fun x v => d x v) (fun x u v => l x u v) := by
  refine ⟨hq,hp,?_,?_,?_⟩
  · exact ((hb.comp continuous_fst).clm_apply continuous_snd).continuousOn
  · exact ((hd.comp continuous_fst).clm_apply continuous_snd).continuousOn
  · exact (((hl.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)).continuousOn

/-- Bounds in h-length, for a single vector and a pair. -/
theorem constants (g : Family n h) (o : Operators n h Q B D L) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ (∀ z ∈ frames n h, κ ≤ Q z) ∧
      (∀ x y, (x,y) ∈ unit n h →
        Real.sqrt (h x (B x y) (B x y)) ≤ K ∧ Real.sqrt (h x (D x y) (D x y)) ≤ K) ∧
      ∀ x y z, (x,y,z) ∈ pairs n h → Real.sqrt (h x (L x y z) (L x y z)) ≤ K := by
  obtain ⟨κ,hκ,hq⟩ := lower (compact_frames g) o.curvature o.positive
  have hb := ((((g.metric.comp continuous_fst).continuousOn.clm_apply o.shape).clm_apply
    o.shape).sqrt)
  have hd := ((((g.metric.comp continuous_fst).continuousOn.clm_apply o.time).clm_apply
    o.time).sqrt)
  have hl := ((((g.metric.comp continuous_fst).continuousOn.clm_apply o.angular).clm_apply
    o.angular).sqrt)
  obtain ⟨b,hb'⟩ := (compact_unit g).bddAbove_image hb
  obtain ⟨d,hd'⟩ := (compact_unit g).bddAbove_image hd
  obtain ⟨l,hl'⟩ := (compact_pairs g).bddAbove_image hl
  refine ⟨κ,max 0 (max b (max d l)),hκ,le_max_left _ _,hq,?_,?_⟩
  · intro x y hu
    constructor
    · exact le_max_of_le_right (le_max_of_le_left (hb' ⟨(x,y),hu,rfl⟩))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hd' ⟨(x,y),hu,rfl⟩)))
  · intro x y z hp
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hl' ⟨(x,y,z),hp,rfl⟩)))

/-- Each coordinate space V carries the inner product of the current
angular metric. The injection into the ambient tangent hyperplane and
the three tensor identifications need only be supplied at the point. -/
structure Realization {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : X → E) (h : X → Form E) (B D : X → E → E) (L : X → E → E → E)
    (x : X) (i : V → E) (b d : V →L[ℝ] V) (l : V →L[ℝ] V →L[ℝ] V) : Prop where
  tangent : ∀ u, ⟪n x,i u⟫ = 0
  isometry : ∀ u v, h x (i u) (i v) = ⟪u,v⟫
  shape : ∀ u, B x (i u) = i (b u)
  time : ∀ u, D x (i u) = i (d u)
  angular : ∀ u v, L x (i u) (i v) = i (l u v)

universe w

/-- Uniform κ and K in arbitrary, point-dependent angular coordinates.
The norm of l is the full bilinear operator norm, not a restriction to
orthogonal inputs. -/
theorem uniform (g : Family n h) (o : Operators n h Q B D L) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧
      ∀ {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      ∀ (x : X) (i : V → E) (b d : V →L[ℝ] V) (l : V →L[ℝ] V →L[ℝ] V),
      Realization n h B D L x i b d l →
      ‖b‖ ≤ K ∧ ‖d‖ ≤ K ∧ ‖l‖ ≤ K ∧
      ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u,v⟫ = 0 → κ ≤ Q (x,i u,i v) := by
  obtain ⟨κ,K,hκ,hK,hq,hb,hl⟩ := constants g o
  refine ⟨κ,K,hκ,hK,?_⟩
  intro V _ _ x i b d l r
  have hu (u : V) (h : ‖u‖ = 1) : (x,i u) ∈ unit n _ :=
    ⟨r.tangent u,by rw [r.isometry,real_inner_self_eq_norm_sq,h,one_pow]⟩
  have hb' (u : V) (h : ‖u‖ = 1) : ‖b u‖ ≤ K ∧ ‖d u‖ ≤ K := by
    have ha := hb x (i u) (hu u h)
    simpa only [r.shape,r.time,r.isometry,real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)] using ha
  refine ⟨ContinuousLinearMap.opNorm_le_of_unit_norm hK (fun u h => (hb' u h).1),
    ContinuousLinearMap.opNorm_le_of_unit_norm hK (fun u h => (hb' u h).2),?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro u h₁
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro v h₂
    have ha := hl x (i u) (i v) ⟨hu u h₁,hu v h₂⟩
    simpa only [r.angular,r.isometry,real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)] using ha
  · intro u v h₁ h₂ ho
    exact hq _ ⟨⟨hu u h₁,hu v h₂⟩,(r.isometry u v).trans ho⟩

/-- A concrete closed time interval times the ambient unit sphere. -/
abbrev SpherePath (E : Type*) [NormedAddCommGroup E] :=
  ↥(Icc (0 : ℝ) 1) × ↥(sphere (0 : E) 1)

def position (x : SpherePath E) : E := x.2.val

theorem sphere_path {h : SpherePath E → Form E}
    {Q : SpherePath E × E × E → ℝ} {B D : SpherePath E → E → E}
    {L : SpherePath E → E → E → E} (hh : Continuous h)
    (hp : ∀ x y, ⟪position x,y⟫ = 0 → ‖y‖ = 1 → 0 < h x y y)
    (o : Operators position h Q B D L) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧
      ∀ {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      ∀ (x : SpherePath E) (i : V → E) (b d : V →L[ℝ] V) (l : V →L[ℝ] V →L[ℝ] V),
      Realization position h B D L x i b d l →
      ‖b‖ ≤ K ∧ ‖d‖ ≤ K ∧ ‖l‖ ≤ K ∧
      ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u,v⟫ = 0 → κ ≤ Q (x,i u,i v) := by
  letI : CompactSpace ↥(sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn : Continuous (position (E := E)) := continuous_subtype_val.comp continuous_snd
  exact uniform ⟨hn,hh,hp⟩ o

#print axioms equivalence
#print axioms compact_frames
#print axioms constants
#print axioms uniform
#print axioms sphere_path
end Diameter.PathConstants
