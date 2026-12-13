import Formal.Assembly
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Length, poles and diameter

A segment records a parametrized curve on [0,1] and its speed, extended
continuously outside that interval. Its radial coordinate need only be
continuous at a pole. Off the two extreme radii, its speed is the square
root of the squared radial derivative plus a nonnegative angular term.
The class of admissible segments specifies which curves and speeds the
geometry actually allows. Finite chains can be reversed and concatenated.
-/
open Set
noncomputable section
namespace Diameter.Routes

/-- Between the last visit to radius zero (or the start) and the next
visit to radius L (or the finish), every interior time avoids the poles.
This works even with infinitely many pole contacts. -/
theorem interior_passage {r : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn r (Icc 0 1)) (hr : ∀ t ∈ Icc (0:ℝ) 1, r t ∈ Icc 0 L) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ r a ≤ r 0 ∧ r 1 ≤ r b ∧
      ∀ t ∈ Ioo a b, r t ∈ Ioo 0 L := by
  have compactVisits (x y c : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
      IsCompact (Icc x y ∩ r ⁻¹' {c}) := by
    have h := (hc.mono (Icc_subset_Icc hx hy)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := c))
    exact isCompact_Icc.of_isClosed_subset h inter_subset_left
  obtain ⟨a,ha,hmax⟩ := ((compactVisits 0 1 0 le_rfl le_rfl).insert 0).exists_isGreatest
    ⟨0,mem_insert _ _⟩
  have ha' : a ∈ Icc (0:ℝ) 1 ∧ r a ≤ r 0 := by
    rcases ha with h | ⟨h,e⟩
    · subst a
      exact ⟨⟨le_rfl,zero_le_one⟩,le_rfl⟩
    · change r a = 0 at e
      exact ⟨h, e.le.trans (hr 0 ⟨le_rfl,zero_le_one⟩).1⟩
  obtain ⟨b,hb,hmin⟩ := ((compactVisits a 1 L ha'.1.1 le_rfl).insert 1).exists_isLeast
    ⟨1,mem_insert _ _⟩
  have hb' : b ∈ Icc a 1 ∧ r 1 ≤ r b := by
    rcases hb with h | ⟨h,e⟩
    · subst b
      exact ⟨⟨ha'.1.2,le_rfl⟩,le_rfl⟩
    · change r b = L at e
      exact ⟨h,(hr 1 ⟨zero_le_one,le_rfl⟩).2.trans e.ge⟩
  refine ⟨a,b,ha'.1.1,hb'.1.1,hb'.1.2,ha'.2,hb'.2,?_⟩
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ha'.1.1.trans ht.1.le, ht.2.le.trans hb'.1.2⟩
  refine ⟨lt_of_le_of_ne (hr t ht').1 ?_, lt_of_le_of_ne (hr t ht').2 ?_⟩
  · intro h
    exact ht.1.not_ge (hmax (Or.inr ⟨ht',h.symm⟩))
  · intro h
    exact ht.2.not_ge (hmin (Or.inr ⟨⟨ht.1.le,ht'.2⟩,h⟩))

/-- Integrate the signed radial speed bound only between pole contacts.
No differentiability at a pole is needed. -/
theorem signed_bound {r v : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn r (Icc 0 1)) (hr : ∀ t ∈ Icc (0:ℝ) 1, r t ∈ Icc 0 L)
    (hv : Continuous v) (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t)
    (hsplit : ∀ t ∈ Ioo (0:ℝ) 1, r t ∈ Ioo 0 L →
      ∃ d q : ℝ, HasDerivAt r d t ∧ 0 ≤ q ∧ v t = Real.sqrt (d^2+q)) :
    r 1 - r 0 ≤ ∫ t in (0:ℝ)..1, v t := by
  obtain ⟨a,b,ha,hab,hb,hra,hrb,hoff⟩ := interior_passage hc hr
  let A := fun x : ℝ => ∫ t in (0:ℝ)..x, v t
  have hA (x : ℝ) : HasDerivAt A (v x) x :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hmono : MonotoneOn A (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc _ _) hAc.continuousOn
    · exact fun t _ => (hA t).hasDerivWithinAt
    · exact fun t ht => hpos t (interior_subset ht)
  have haux (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivAt (A-r) (v t - deriv r t) t ∧ 0 ≤ v t - deriv r t := by
    rw [interior_Icc] at ht
    obtain ⟨d,q,hd,hq,hv'⟩ :=
      hsplit t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩ (hoff t ht)
    rw [hd.deriv]
    refine ⟨(hA t).sub hd, sub_nonneg.mpr ?_⟩
    rw [hv']
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hq)
  have hcomp : MonotoneOn (A-r) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => v t - deriv r t)
      (convex_Icc _ _) (hAc.continuousOn.sub (hc.mono (Icc_subset_Icc ha hb)))
      (fun t ht => (haux t ht).1.hasDerivWithinAt) (fun t ht => (haux t ht).2)
  have h₁ := hmono (left_mem_Icc.mpr zero_le_one) ⟨ha,hab.trans hb⟩ ha
  have h₂ := hmono ⟨ha.trans hab,hb⟩ (right_mem_Icc.mpr zero_le_one) hb
  have h₃ := hcomp (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h₀ : A 0 = 0 := by simp [A]
  simp only [Pi.sub_apply] at h₃
  change r 1 - r 0 ≤ A 1
  linarith only [h₀,h₁,h₂,h₃,hra,hrb]

/-- The absolute bound follows by applying the signed version in each orientation
of the radial coordinate. -/
theorem segment_bound {r v : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn r (Icc 0 1)) (hr : ∀ t ∈ Icc (0:ℝ) 1, r t ∈ Icc 0 L)
    (hv : Continuous v) (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t)
    (hsplit : ∀ t ∈ Ioo (0:ℝ) 1, r t ∈ Ioo 0 L →
      ∃ d q : ℝ, HasDerivAt r d t ∧ 0 ≤ q ∧ v t = Real.sqrt (d^2+q)) :
    |r 0 - r 1| ≤ ∫ t in (0:ℝ)..1, v t := by
  refine abs_sub_le_iff.mpr ⟨?_,signed_bound hc hr hv hpos hsplit⟩
  rw [show r 0 - r 1 = (L-r 1) - (L-r 0) by ring]
  apply signed_bound (L := L) (r := fun t => L-r t)
    (continuousOn_const.sub hc) _ hv hpos
  · intro t ht hp
    obtain ⟨d,q,hd,hq,he⟩ := hsplit t ht ⟨by linarith [hp.2],by linarith [hp.1]⟩
    exact ⟨-d,q,hd.const_sub L,hq,by rw [neg_sq,he]⟩
  · intro t ht
    exact ⟨sub_nonneg.mpr (hr t ht).2,sub_le_self L (hr t ht).1⟩

variable {X : Type*}

structure Segment (X : Type*) where
  curve : ℝ → X
  speed : ℝ → ℝ

def Segment.length (g : Segment X) : ℝ := ∫ t in (0:ℝ)..1, g.speed t

/-- A radial segment follows a single meridian with affine radius and zero
angular motion. The dependence on the length of the segment is explicit. -/
def radial (ray : ℝ → X) (a b : ℝ) : Segment X where
  curve t := ray (a + t*(b-a))
  speed _ := Real.sqrt ((b-a)^2 + 0)

@[simp] theorem radial_start (ray : ℝ → X) (a b : ℝ) :
    (radial ray a b).curve 0 = ray a := by simp [radial]

@[simp] theorem radial_end (ray : ℝ → X) (a b : ℝ) :
    (radial ray a b).curve 1 = ray b := by simp [radial]

theorem radial_length (ray : ℝ → X) (a b : ℝ) :
    (radial ray a b).length = |b-a| := by
  simp [Segment.length,radial,Real.sqrt_sq_eq_abs]

/-- The geometry supplies a class of admissible segments and states the speed
formula on the regular region. No metric, distance or minimizer is an input.
The rays are used only at radii in [0,L]. -/
structure System (X : Type*) where
  L : ℝ
  N : X
  S : X
  ρ : X → ℝ
  start : ρ N = 0
  finish : ρ S = L
  bounds : ∀ x, ρ x ∈ Icc 0 L
  admissible : Segment X → Prop
  radial_cont : ∀ g, admissible g → ContinuousOn (ρ ∘ g.curve) (Icc 0 1)
  speed_cont : ∀ g, admissible g → Continuous g.speed
  speed_nonneg : ∀ g, admissible g → ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g.speed t
  speed_formula : ∀ g, admissible g → ∀ t ∈ Ioo (0:ℝ) 1, ρ (g.curve t) ∈ Ioo 0 L →
    ∃ d q : ℝ, HasDerivAt (ρ ∘ g.curve) d t ∧ 0 ≤ q ∧ g.speed t = Real.sqrt (d^2+q)
  meridian : ∀ x, ∃ ray : ℝ → X, ray 0 = N ∧ ray L = S ∧ ray (ρ x) = x ∧
    (∀ s ∈ Icc 0 L, ρ (ray s) = s) ∧
    (∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, admissible (radial ray a b))

namespace System
variable (M : System X)

/-- Finite chains with exactly matching endpoints in X, including either pole. -/
inductive Chain : X → X → ℝ → Prop
  | nil (x : X) : Chain x x 0
  | single (g : Segment X) (h : M.admissible g) : Chain (g.curve 0) (g.curve 1) g.length
  | reverse {x y : X} {a : ℝ} (h : Chain x y a) : Chain y x a
  | append {x y z : X} {a b : ℝ} (h₁ : Chain x y a) (h₂ : Chain y z b) : Chain x z (a+b)

theorem chain_bound {x y : X} {a : ℝ} (h : M.Chain x y a) : |M.ρ x - M.ρ y| ≤ a := by
  induction h with
  | nil x => simp
  | single g hg =>
    exact segment_bound (M.radial_cont g hg) (fun t _ => M.bounds (g.curve t))
      (M.speed_cont g hg) (M.speed_nonneg g hg) (M.speed_formula g hg)
  | reverse _ ih => rw [abs_sub_comm]; exact ih
  | append _ _ h₁ h₂ => exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- Both pole routes are realized by single admissible segments. -/
theorem pole_routes (x : X) :
    M.Chain x M.N (M.ρ x) ∧ M.Chain x M.S (M.L - M.ρ x) := by
  obtain ⟨ray,hN,hS,hx,_,hadm⟩ := M.meridian x
  have hL : 0 ≤ M.L := by simpa [M.start] using (M.bounds M.N).2
  have h₁ := Chain.single _ (hadm (M.ρ x) (M.bounds x) 0 ⟨le_rfl,hL⟩)
  have h₂ := Chain.single _ (hadm (M.ρ x) (M.bounds x) M.L ⟨hL,le_rfl⟩)
  rw [radial_start, radial_end, radial_length, hx, hN, zero_sub, abs_neg,
    abs_of_nonneg (M.bounds x).1] at h₁
  rw [radial_start, radial_end, radial_length, hx, hS,
    abs_of_nonneg (sub_nonneg.mpr (M.bounds x).2)] at h₂
  exact ⟨h₁,h₂⟩

def costs (x y : X) : Set ℝ := {a | M.Chain x y a}

def distance (x y : X) : ℝ := sInf (M.costs x y)

theorem reachable (x y : X) : (M.costs x y).Nonempty :=
  ⟨_,(M.pole_routes x).1.append (M.pole_routes y).1.reverse⟩

theorem costs_bounded (x y : X) : BddBelow (M.costs x y) :=
  ⟨_,fun _ h => M.chain_bound h⟩

theorem distance_le {x y : X} {a : ℝ} (h : M.Chain x y a) : M.distance x y ≤ a :=
  csInf_le (M.costs_bounded x y) h

theorem radial_bound (x y : X) : |M.ρ x - M.ρ y| ≤ M.distance x y :=
  le_csInf (M.reachable x y) fun _ h => M.chain_bound h

theorem distance_self (x : X) : M.distance x x = 0 := by
  exact le_antisymm (M.distance_le (.nil x)) ((abs_nonneg _).trans (M.radial_bound x x))

private theorem distance_flip (x y : X) : M.distance x y ≤ M.distance y x := by
  apply le_csInf (M.reachable y x)
  intro a ha
  exact M.distance_le (.reverse ha)

theorem distance_comm (x y : X) : M.distance x y = M.distance y x :=
  le_antisymm (M.distance_flip x y) (M.distance_flip y x)

/-- Triangle inequality by two greatest-lower-bound arguments. -/
theorem distance_triangle (x y z : X) :
    M.distance x z ≤ M.distance x y + M.distance y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (M.reachable x y)
  intro a ha
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_csInf (M.reachable y z)
  intro b hb
  rw [sub_le_iff_le_add, add_comm]
  exact M.distance_le (.append ha hb)

/-- The model may identify different points on one latitude if its admissible
segments are too permissive. Separation is unnecessary for the diameter. -/
def geometry : PseudoMetricSpace X where
  dist := M.distance
  dist_self := M.distance_self
  dist_comm := M.distance_comm
  dist_triangle := M.distance_triangle

theorem north_distance (x : X) : M.distance x M.N = M.ρ x := by
  refine le_antisymm (M.distance_le (M.pole_routes x).1) ?_
  simpa [M.start,abs_of_nonneg (M.bounds x).1] using M.radial_bound x M.N

theorem south_distance (x : X) : M.distance x M.S = M.L - M.ρ x := by
  refine le_antisymm (M.distance_le (M.pole_routes x).2) ?_
  simpa [M.finish,abs_sub_comm (M.ρ x) M.L,abs_of_nonneg (sub_nonneg.mpr (M.bounds x).2)]
    using M.radial_bound x M.S

/-- Any metric whose distance is the infimum of the admissible chain lengths
has the asserted diameter. The identification with a Riemannian distance is
the remaining geometric input in an application to a smooth manifold. -/
theorem diameter_of_distance [PseudoMetricSpace X]
    (hd : ∀ x y, dist x y = M.distance x y) :
    Metric.diam (Set.univ : Set X) = M.L := by
  apply Assembly.diameter_from_poles M.N M.S M.ρ M.L M.start M.finish
  · intro x y
    rw [hd]
    exact (le_abs_self _).trans (M.radial_bound x y)
  · intro x
    rw [hd, M.north_distance]
  · intro x
    rw [hd, M.south_distance]

/-- In the chain pseudometric this identification is definitional. -/
theorem diameter :
    letI := M.geometry
    Metric.diam (Set.univ : Set X) = M.L := by
  letI := M.geometry
  exact M.diameter_of_distance (fun _ _ => rfl)

end System

/-- Coordinates on the collection of meridians. Each point selects a ray
through it and all rays have the same two endpoints. -/
structure Polar (X : Type*) where
  L : ℝ
  N : X
  S : X
  ρ : X → ℝ
  bounds : ∀ x, ρ x ∈ Icc 0 L
  ray : X → ℝ → X
  north : ∀ x, ray x 0 = N
  south : ∀ x, ray x L = S
  through : ∀ x, ray x (ρ x) = x
  coordinate : ∀ x, ∀ s ∈ Icc 0 L, ρ (ray x s) = s

namespace Polar
variable (P : Polar X)

/-- Analytic conditions for arbitrary extra segments. -/
structure Valid (g : Segment X) : Prop where
  radial_cont : ContinuousOn (P.ρ ∘ g.curve) (Icc 0 1)
  speed_cont : Continuous g.speed
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g.speed t
  split : ∀ t ∈ Ioo (0:ℝ) 1, P.ρ (g.curve t) ∈ Ioo 0 P.L →
    ∃ d q : ℝ, HasDerivAt (P.ρ ∘ g.curve) d t ∧ 0 ≤ q ∧ g.speed t = Real.sqrt (d^2+q)

/-- Check the radial trace, its derivative and the zero angular contribution
for an actual parametrization along a meridian. -/
theorem radial_valid (x : X) {a b : ℝ} (ha : a ∈ Icc 0 P.L) (hb : b ∈ Icc 0 P.L) :
    P.Valid (radial (P.ray x) a b) := by
  let f := fun t : ℝ => a + t*(b-a)
  have eq : EqOn (P.ρ ∘ (radial (P.ray x) a b).curve) f (Icc 0 1) := by
    intro t ht
    apply P.coordinate
    have hcomb := convex_Icc (𝕜 := ℝ) 0 P.L ha hb
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcomb
    rw [show a + t*(b-a) = (1-t)*a + t*b by ring]
    exact hcomb
  have hfc : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  refine ⟨hfc.continuousOn.congr eq, continuous_const, fun _ _ => Real.sqrt_nonneg _, ?_⟩
  intro t ht _
  have hdf : HasDerivAt f (b-a) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a)
  exact ⟨b-a,0,hdf.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Icc_mem_nhds ht.1 ht.2) fun _ h => eq h),le_rfl,rfl⟩

/-- Adjoin every meridian segment to a prescribed class of curves.
In particular the input class need not already contain the meridians. -/
def allow (A : Segment X → Prop) (g : Segment X) : Prop :=
  A g ∨ ∃ x : X, ∃ a ∈ Icc 0 P.L, ∃ b ∈ Icc 0 P.L, g = radial (P.ray x) a b

theorem valid_allow (A : Segment X → Prop) (h : ∀ g, A g → P.Valid g)
    (g : Segment X) (hg : P.allow A g) : P.Valid g := by
  rcases hg with hA | ⟨x,a,ha,b,hb,rfl⟩
  · exact h g hA
  · exact P.radial_valid x ha hb

def routes (A : Segment X → Prop) (h : ∀ g, A g → P.Valid g) : System X where
  L := P.L
  N := P.N
  S := P.S
  ρ := P.ρ
  start := by
    have hL := (P.bounds P.N).1.trans (P.bounds P.N).2
    simpa [P.north] using P.coordinate P.N 0 ⟨le_rfl,hL⟩
  finish := by
    have hL := (P.bounds P.S).1.trans (P.bounds P.S).2
    simpa [P.south] using P.coordinate P.S P.L ⟨hL,le_rfl⟩
  bounds := P.bounds
  admissible := P.allow A
  radial_cont g hg := (P.valid_allow A h g hg).radial_cont
  speed_cont g hg := (P.valid_allow A h g hg).speed_cont
  speed_nonneg g hg := (P.valid_allow A h g hg).nonneg
  speed_formula g hg := (P.valid_allow A h g hg).split
  meridian x := ⟨P.ray x,P.north x,P.south x,P.through x,P.coordinate x,
    fun a ha b hb => Or.inr ⟨x,a,ha,b,hb,rfl⟩⟩

theorem diameter (A : Segment X → Prop) (h : ∀ g, A g → P.Valid g) :
    letI := (P.routes A h).geometry
    Metric.diam (Set.univ : Set X) = P.L :=
  (P.routes A h).diameter

end Polar
end Diameter.Routes
