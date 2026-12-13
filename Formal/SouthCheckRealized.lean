import Formal.SouthCheckAlong
import Formal.SouthCheckBracket
import Formal.SouthCheckCap

/-! The southern-cap bound in terms of metric pairings of the lifted
fields, their brackets and derivatives of scalar Koszul coefficients
along genuine curves on the group. -/
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp CapKoszul Filter
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical

variable (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ)
local notation "P" => atCenter B z g hb
local notation "R" => radius P e A

def liePair (p : E) (q : ℍ) (x y w : T) :=
  metric B R p q (jet B R p q (moving B R p q x) y - jet B R p q (moving B R p q y) x)
    (moving B R p q w)

def kos (p : E) (q : ℍ) (x y w : T) :=
  (liePair B z g hb e A p q x y w - liePair B z g hb e A p q y w x +
    liePair B z g hb e A p q w x y)/2

theorem regular (p : E) (he : 0 < e) : 0 < R p := by unfold radius; positivity

theorem starting (he : 0 < e) (x y w : T) :
    liePair B z g hb e A 0 1 x y w = CapKoszul.pair ((P).b e A x y) w := by
  rw [liePair,lie_metric B P e A 0 1 (by simp [heightSq]) (regular B z g hb e A 0 he)
    (by simp),center_coeffs]

def path (a : T) (t : ℝ) : E × ℍ :=
  (line 0 a.1 t,unitPath (direction B ((P).r e A) a) t)

theorem velocity (a : T) :
    HasDerivAt (path B z g hb e A a) (moving B R 0 1 a) 0 := by
  refine ((line_deriv 0 a.1).prodMk (departure (direction B ((P).r e A) a))).congr_deriv ?_
  simp [moving,horiz,vert,direction]

theorem deriv_liePair (he : 0 < e) (a x y w : T) :
    HasDerivAt (fun t => liePair B z g hb e A (line 0 a.1 t)
      (unitPath (direction B ((P).r e A) a) t) x y w) ((P).db e A a x y w) 0 := by
  apply (deriv_along B z g hb e A he a x y w).congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ => heightSq 1 (line 0 a.1 t)) 0 := by
    unfold heightSq line
    fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (show 0 < heightSq 1 (line 0 a.1 0) by
    simp [heightSq]))] with t ht
  exact lie_metric B P e A _ _ ht (regular B z g hb e A _ he) (on_sphere _ _) x y w

variable [FiniteDimensional ℝ E]

theorem connection (he : 0 < e) (x y w : T) :
    kos B z g hb e A 0 1 x y w =
    metric B R 0 1 (moving B R 0 1 ((P).G e A x y)) (moving B R 0 1 w) := by
  rw [kos,starting B z g hb e A he,starting B z g hb e A he,starting B z g hb e A he,
    ← (P).koszul e A,metric_eq B R 0 1 (by simp [heightSq]) (by simp) (regular B z g hb e A 0 he)]
  ring

def scalarDeriv (a x y w : T) :=
  deriv (fun t => kos B z g hb e A (line 0 a.1 t)
    (unitPath (direction B ((P).r e A) a) t) x y w) 0

theorem differentiated (he : 0 < e) (a x y w : T) :
    scalarDeriv B z g hb e A a x y w = dG ((P).frame e A) a x y w :=
  ((((deriv_liePair B z g hb e A he a x y w).fun_sub
    (deriv_liePair B z g hb e A he a y w x)).fun_add
    (deriv_liePair B z g hb e A he a w x y)).div_const 2).deriv

def numerator (x y : T) :=
  scalarDeriv B z g hb e A x y y x -
  kos B z g hb e A 0 1 y y ((P).G e A x x) -
  (scalarDeriv B z g hb e A y x y x -
  kos B z g hb e A 0 1 x y ((P).G e A y x)) -
  kos B z g hb e A 0 1 (coeffs B P e A 0 1 x y) y x

theorem numerator_eq (he : 0 < e) (x y : T) :
    numerator B z g hb e A x y = curv ((P).frame e A) x y x y := by
  simp only [numerator,differentiated B z g hb e A he,connection B z g hb e A he,
    center_coeffs,metric_eq B R 0 1 (by simp [heightSq]) (by simp) (regular B z g hb e A 0 he)]
  rfl

theorem positive {a : ℝ} (ha : 0 < a) (he : 0 < e) (hp : PositiveCap E ha e A)
    (s : Params E) (hs : s ∈ values) (x y : T)
    (hx : ‖x.1‖^2 + ‖x.2‖^2 = 1) (hy : ‖y.1‖^2 + ‖y.2‖^2 = 1)
    (hxy : CapKoszul.pair x y = 0) :
    0 < numerator (potential a s) (-s.2.1.2.re) s.2.2.2
      (fixed_index (potential_smooth ha s hs)) e A x y := by
  rw [numerator_eq _ _ _ _ _ _ he]
  exact hp s hs _ _ _ _ hx hy hxy

#print axioms velocity
#print axioms deriv_liePair
#print axioms positive
end Diameter.SouthCheck.Lift
