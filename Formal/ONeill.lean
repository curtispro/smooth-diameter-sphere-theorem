import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The horizontal O'Neill identity

B and T model additive groups of local vector fields on the base and total
space. P is the total-space coordinate domain. Scalar fields are functions
P → ℝ. Both connections are additive in each argument over the integers.
Only directional differentiation of inner products is used. On arbitrary
scalar functions the differentiation operation is unconstrained except at
zero, so it may be extended by zero outside the smooth functions.

The bracket is written as the commutator of the two covariant derivatives
of fields, using torsion freeness. The submersion inputs below are the
bracket properties of basic lifts, the constancy of their pairings along
fibers, and the two metric compatibility identities. The projected
connection, the skew pairing, and both curvature corrections are derived.
-/
noncomputable section

namespace Diameter.ONeill

variable {B T P : Type*} [AddCommGroup B] [AddCommGroup T]

abbrev Connection (F : Type*) [AddCommGroup F] := F →+ F →+ F

def bracket (N : Connection T) (X Y : T) : T := N X Y - N Y X

def curvature (N : Connection T) (X Y Z : T) : T :=
  N X (N Y Z) - N Y (N X Z) - N (bracket N X Y) Z

/-- Orthogonality is an equality of scalar fields on the entire domain.
This permits differentiation of an orthogonality identity. -/
def Vertical (g : T →+ T →+ (P → ℝ)) (L : B →+ T) (V : T) : Prop :=
  ∀ Z, g V (L Z) = 0

structure BasicLifts (B T P : Type*) [AddCommGroup B] [AddCommGroup T] where
  base : Connection B
  total : Connection T
  lift : B →+ T
  metric : T →+ T →+ (P → ℝ)
  diff : T → (P → ℝ) → (P → ℝ)
  diff_zero : ∀ X, diff X 0 = 0
  symm : ∀ X Y, metric X Y = metric Y X
  nonneg : ∀ X p, 0 ≤ metric X X p
  compat : ∀ X Y Z, diff X (metric Y Z) =
    metric (total X Y) Z + metric Y (total X Z)
  /-- The base metric pulled back to P is the pairing of the lifts. -/
  baseCompat : ∀ X Y Z, diff (lift X) (metric (lift Y) (lift Z)) =
    metric (lift (base X Y)) (lift Z) + metric (lift Y) (lift (base X Z))
  liftBracket : ∀ X Y, Vertical metric lift
    (bracket total (lift X) (lift Y) - lift (bracket base X Y))
  mixedBracket : ∀ V, Vertical metric lift V → ∀ X,
    Vertical metric lift (bracket total V (lift X))
  basicMetric : ∀ V, Vertical metric lift V → ∀ X Y,
    diff V (metric (lift X) (lift Y)) = 0

namespace BasicLifts

variable (s : BasicLifts B T P)

def A (X Y : B) : T := s.total (s.lift X) (s.lift Y) - s.lift (s.base X Y)

def defect (X Y : B) : T :=
  bracket s.total (s.lift X) (s.lift Y) - s.lift (bracket s.base X Y)

theorem defect_eq (X Y : B) : s.defect X Y = s.A X Y - s.A Y X := by
  unfold defect A bracket
  rw [map_sub, sub_sub_sub_comm]

private lemma torsion (X Y Z : B) (p : P) :
    s.metric (s.A X Y) (s.lift Z) p = s.metric (s.A Y X) (s.lift Z) p := by
  have h := congrFun (s.liftBracket X Y Z) p
  change s.metric (s.defect X Y) (s.lift Z) p = 0 at h
  rw [s.defect_eq, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply] at h
  exact sub_eq_zero.mp h

private lemma skew_last (X Y Z : B) (p : P) :
    s.metric (s.A X Y) (s.lift Z) p + s.metric (s.A X Z) (s.lift Y) p = 0 := by
  have h := congrFun ((s.compat (s.lift X) (s.lift Y) (s.lift Z)).symm.trans
    (s.baseCompat X Y Z)) p
  rw [s.symm (s.lift Y) _, s.symm (s.lift Y) _, Pi.add_apply, Pi.add_apply] at h
  simp only [A, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  linarith

/-- The horizontal projection of the total connection is forced by the
two metric identities and the horizontal component of the bracket. -/
theorem vertical_A (X Y : B) : Vertical s.metric s.lift (s.A X Y) := by
  intro Z
  funext p
  change s.metric (s.A X Y) (s.lift Z) p = 0
  linarith [s.torsion X Y Z p, s.torsion Y Z X p, s.torsion Z X Y p,
    s.skew_last X Y Z p, s.skew_last Y Z X p, s.skew_last Z X Y p]

private lemma projected (X Y Z : B) (p : P) :
    s.metric (s.total (s.lift X) (s.lift Y)) (s.lift Z) p =
      s.metric (s.lift (s.base X Y)) (s.lift Z) p := by
  have h := congrFun (s.vertical_A X Y Z) p
  simp only [A, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply, Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- Differentiate the vanishing pairing of a vertical field with a lift. -/
private lemma cross (V : T) (hv : Vertical s.metric s.lift V) (X Y : B) (p : P) :
    s.metric (s.total (s.lift X) V) (s.lift Y) p = -s.metric V (s.A X Y) p := by
  have h := s.compat (s.lift X) V (s.lift Y)
  rw [hv Y, s.diff_zero] at h
  rw [A, map_sub, hv (s.base X Y), sub_zero]
  exact eq_neg_of_add_eq_zero_left (congrFun h.symm p)

private lemma cross_vertical (V : T) (hv : Vertical s.metric s.lift V) (X Y : B) (p : P) :
    s.metric (s.total V (s.lift X)) (s.lift Y) p = -s.metric V (s.A X Y) p := by
  have h := congrFun (s.mixedBracket V hv X Y) p
  simp only [bracket, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply, Pi.zero_apply] at h
  exact (sub_eq_zero.mp h).trans (s.cross V hv X Y p)

/-- Skew symmetry in the form needed for inner products. This does not
require any nondegeneracy or cancellation assumption on the field spaces. -/
theorem skew_pairing (V : T) (hv : Vertical s.metric s.lift V) (X Y : B) (p : P) :
    s.metric V (s.A X Y) p = -s.metric V (s.A Y X) p := by
  have h := s.compat V (s.lift X) (s.lift Y)
  rw [s.basicMetric V hv X Y, s.symm (s.lift X) _] at h
  have h' := congrFun h p
  rw [Pi.zero_apply, Pi.add_apply, s.cross_vertical V hv X Y p,
    s.cross_vertical V hv Y X p] at h'
  linarith

private lemma iterated (X Y Z W : B) (p : P) :
    s.metric (s.total (s.lift X) (s.total (s.lift Y) (s.lift Z))) (s.lift W) p =
      s.metric (s.lift (s.base X (s.base Y Z))) (s.lift W) p -
      s.metric (s.A Y Z) (s.A X W) p := by
  have h := s.cross (s.A Y Z) (s.vertical_A Y Z) X W p
  conv_lhs at h => rw [A, map_sub, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply,
    s.projected X (s.base Y Z) W p]
  linarith

private lemma bracket_term (X Y Z W : B) (p : P) :
    s.metric (s.total (bracket s.total (s.lift X) (s.lift Y)) (s.lift Z)) (s.lift W) p =
      s.metric (s.lift (s.base (bracket s.base X Y) Z)) (s.lift W) p -
      s.metric (s.defect X Y) (s.A Z W) p := by
  have h := s.cross_vertical (s.defect X Y) (s.liftBracket X Y) Z W p
  conv_lhs at h => rw [defect, map_sub, AddMonoidHom.sub_apply, map_sub,
    AddMonoidHom.sub_apply, Pi.sub_apply, s.projected (bracket s.base X Y) Z W p]
  linarith

/-- The four-input formula before specializing to a two-plane. -/
theorem horizontal_curvature (X Y Z W : B) (p : P) :
    s.metric (s.lift (curvature s.base X Y Z)) (s.lift W) p =
      s.metric (curvature s.total (s.lift X) (s.lift Y) (s.lift Z)) (s.lift W) p +
      s.metric (s.A Y Z) (s.A X W) p - s.metric (s.A X Z) (s.A Y W) p -
      s.metric (s.defect X Y) (s.A Z W) p := by
  simp only [curvature, map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  rw [s.iterated X Y Z W p, s.iterated Y X Z W p, s.bracket_term X Y Z W p]
  linarith

def baseNumerator (X Y : B) (p : P) : ℝ :=
  s.metric (s.lift (curvature s.base X Y Y)) (s.lift X) p

def totalNumerator (X Y : B) (p : P) : ℝ :=
  s.metric (curvature s.total (s.lift X) (s.lift Y) (s.lift Y)) (s.lift X) p

/-- O'Neill's formula for sectional numerators of a horizontal plane.
The vertical bracket is the total bracket minus the lifted base bracket. -/
theorem oneill (X Y : B) (p : P) :
    s.baseNumerator X Y p = s.totalNumerator X Y p +
      3 / 4 * s.metric (s.defect X Y) (s.defect X Y) p := by
  have haa := s.skew_pairing (s.A Y Y) (s.vertical_A Y Y) X X p
  have hxy := s.skew_pairing (s.A X Y) (s.vertical_A X Y) X Y p
  have hyx := s.skew_pairing (s.A Y X) (s.vertical_A Y X) Y X p
  rw [s.symm (s.A Y X) (s.A X Y)] at hyx
  unfold baseNumerator totalNumerator
  rw [s.horizontal_curvature, s.defect_eq]
  simp only [map_sub, AddMonoidHom.sub_apply, Pi.sub_apply]
  rw [s.symm (s.A Y X) (s.A X Y)]
  linarith

theorem positive (X Y : B) (p : P) (h : 0 < s.totalNumerator X Y p) :
    0 < s.baseNumerator X Y p := by
  rw [s.oneill]
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (by norm_num) (s.nonneg _ p))

/-- By isometry on horizontal lifts the same Gram determinant occurs on
both sides. Positivity is the nondegeneracy condition for a two-plane. -/
def gram (X Y : B) (p : P) : ℝ :=
  s.metric (s.lift X) (s.lift X) p * s.metric (s.lift Y) (s.lift Y) p -
    s.metric (s.lift X) (s.lift Y) p ^ 2

def baseSectional (X Y : B) (p : P) : ℝ := s.baseNumerator X Y p / s.gram X Y p

def totalSectional (X Y : B) (p : P) : ℝ := s.totalNumerator X Y p / s.gram X Y p

theorem sectional (X Y : B) (p : P) :
    s.baseSectional X Y p = s.totalSectional X Y p +
      3 / 4 * s.metric (s.defect X Y) (s.defect X Y) p / s.gram X Y p := by
  unfold baseSectional totalSectional
  rw [s.oneill, add_div]

theorem sectional_le (X Y : B) (p : P) (h : 0 < s.gram X Y p) :
    s.totalSectional X Y p ≤ s.baseSectional X Y p := by
  rw [s.sectional]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (s.nonneg _ p)) h.le)

end BasicLifts
end Diameter.ONeill

#print axioms Diameter.ONeill.BasicLifts.vertical_A
#print axioms Diameter.ONeill.BasicLifts.horizontal_curvature
#print axioms Diameter.ONeill.BasicLifts.oneill
#print axioms Diameter.ONeill.BasicLifts.positive
#print axioms Diameter.ONeill.BasicLifts.sectional
#print axioms Diameter.ONeill.BasicLifts.sectional_le
