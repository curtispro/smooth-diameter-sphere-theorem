import Formal.EntryBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Curvature from first bracket derivatives in a normalized moving frame

All slots below represent fields with constant coefficients in a local
orthonormal frame of horizontal lifts and normalized fundamental fields.
The base frame is normal at the point. The bracket b is the actual bracket
of those fields at the point, and db a x y z is a⟨[x,y],z⟩. Derivatives of
the base connection are retained through the round-base hypothesis.
The sign convention is J(a,b,c,d) = ⟨Riem(a,b)d,c⟩.
-/
noncomputable section
open scoped RealInnerProductSpace
open Filter Topology
open Diameter.FourFrame Diameter.EntryBounds
namespace Diameter.CapKoszul

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev H (x : E) : E × V := (x,0)
abbrev W (u : V) : E × V := (0,u)

def pair (a b : E × V) : ℝ := ⟪a.1,b.1⟫ + ⟪a.2,b.2⟫

structure Frame (E V : Type*) where
  b : E × V → E × V → E × V
  G : E × V → E × V → E × V
  db : E × V → E × V → E × V → E × V → ℝ
  dr : E × V → ℝ
  dt : E × V → E → ℝ
  dw : E × V → E → E → V

/-- Differentiated Koszul formula for the scalar connection coefficients. -/
def dG (f : Frame E V) (a x y z : E × V) :=
  (f.db a x y z - f.db a y z x + f.db a z x y)/2

/-- The derivative of a pairing subtracts the derivative of its test field. -/
def curv (f : Frame E V) (a b c d : E × V) :=
  dG f a b d c - pair (f.G b d) (f.G a c) -
  (dG f b a d c - pair (f.G a d) (f.G b c)) - pair (f.G (f.b a b) d) c

/-- First-order frame data. No mixed curvature entry is assumed.
The last hypothesis is the base sectional formula in a normal frame. -/
structure Primitives (p : Data E V) (e A : ℝ) (f : Frame E V) : Prop where
  pos : 0 < p.r
  radius : p.r^2 = e*Real.exp (e*A*p.height)
  skew : ∀ x y, p.ω x y = -p.ω y x
  dskew : ∀ a y z, f.dw a y z = -f.dw a z y
  dual : ∀ x y u, ⟪p.adj x u,y⟫ = ⟪p.ω x y,u⟫
  anti : ∀ u v, p.bracket u v = -p.bracket v u
  cyclic : ∀ u v w, ⟪p.bracket u v,w⟫ = ⟪p.bracket v w,u⟫
  quat : ∀ u v, ⟪u,v⟫ = 0 → ‖p.bracket u v‖^2 = 4*(‖u‖*‖v‖)^2
  hh : ∀ x y, f.b (H x) (H y) = W ((-p.r) • p.ω x y)
  hv : ∀ x u, f.b (H x) (W u) = W ((-⟪theta p e A,x⟫) • u)
  vh : ∀ u x, f.b (W u) (H x) = W (⟪theta p e A,x⟫ • u)
  vv : ∀ u v, f.b (W u) (W v) = W ((1/p.r) • p.bracket u v)
  drH : ∀ x, f.dr (H x) = p.r*⟪theta p e A,x⟫
  drV : ∀ u, f.dr (W u) = 0
  dtH : ∀ x y, f.dt (H x) y = -(e*A/2)*p.height*⟪x,y⟫
  dwH : ∀ x y z, f.dw (H x) y z = p.dω x y z
  dwV : ∀ u x y, f.dw (W u) x y = (-1/p.r) • p.bracket u (p.ω x y)
  dhhv : ∀ a x y u, f.db a (H x) (H y) (W u) =
    -(f.dr a * ⟪p.ω x y,u⟫ + p.r*⟪f.dw a x y,u⟫)
  dhvh : ∀ a x u y, f.db a (H x) (W u) (H y) = 0
  dhvv : ∀ a x u v, f.db a (H x) (W u) (W v) = -f.dt a x*⟪u,v⟫
  dvh : ∀ a u x z, f.db a (W u) (H x) z = -f.db a (H x) (W u) z
  dvvh : ∀ a u v x, f.db a (W u) (W v) (H x) = 0
  dvvv : ∀ a u v w, f.db a (W u) (W v) (W w) =
    -(f.dr a)/p.r^2*⟪p.bracket u v,w⟫
  base : ∀ x y, ⟪x,y⟫ = 0 →
    dG f (H x) (H y) (H y) (H x) - dG f (H y) (H x) (H y) (H x) = (‖x‖*‖y‖)^2

structure Rules (R : Curv (E × V)) (p : Data E V) (e A : ℝ) (f : Frame E V)
    : Prop extends Primitives p e A f where
  koszul : ∀ a b c, 2*pair (f.G a b) c =
    pair (f.b a b) c - pair (f.b b c) a + pair (f.b c a) b
  formula : ∀ a b c d, R a b c d = curv f a b c d

variable {p : Data E V} {R : Curv (E × V)} {e A : ℝ} {f : Frame E V}

private theorem split_eq (s t : E × V)
    (h : ∀ x, 2*pair s (H x) = 2*pair t (H x))
    (v : ∀ u, 2*pair s (W u) = 2*pair t (W u)) : s = t := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro x
    simpa [pair,H] using h x
  · apply ext_inner_right ℝ
    intro u
    simpa [pair,W] using v u

theorem Ghh (h : Rules R p e A f) (x y : E) :
    f.G (H x) (H y) = W ((-p.r/2) • p.ω x y) := by
  apply split_eq
  · intro z
    rw [h.koszul,h.hh,h.hh,h.hh]
    simp [pair]
  · intro u
    rw [h.koszul,h.hh,h.hv,h.vh]
    simp [pair,real_inner_smul_left]
    ring

theorem Ghv (h : Rules R p e A f) (x : E) (u : V) :
    f.G (H x) (W u) = H ((p.r/2) • p.adj x u) := by
  apply split_eq
  · intro y
    rw [h.koszul,h.hv,h.vh,h.hh,h.skew y x]
    simp [pair,real_inner_smul_left,h.dual]
    ring
  · intro v
    rw [h.koszul,h.hv,h.vv,h.vh]
    simp [pair,real_inner_smul_left,real_inner_comm u v]

theorem Gvh (h : Rules R p e A f) (u : V) (x : E) :
    f.G (W u) (H x) = ((p.r/2) • p.adj x u, ⟪theta p e A,x⟫ • u) := by
  apply split_eq
  · intro y
    rw [h.koszul,h.vh,h.hh,h.hv]
    simp [pair,real_inner_smul_left,h.dual]
    ring
  · intro v
    rw [h.koszul,h.vh,h.hv,h.vv]
    simp [pair,real_inner_smul_left,real_inner_comm u v]
    ring

theorem Gvv (h : Rules R p e A f) (u v : V) :
    f.G (W u) (W v) = ((-⟪u,v⟫) • theta p e A,(1/(2*p.r)) • p.bracket u v) := by
  apply split_eq
  · intro x
    rw [h.koszul,h.vv,h.vh,h.hv]
    simp [pair,real_inner_smul_left,real_inner_comm u v]
    ring
  · intro w
    rw [h.koszul,h.vv,h.vv,h.vv]
    simp only [pair,inner_zero_right,zero_add,real_inner_smul_left]
    rw [h.cyclic w u v,h.cyclic u v w]
    ring

theorem dGhvh (h : Rules R p e A f) (a : E × V) (x y : E) (u : V) :
    dG f a (H x) (W u) (H y) =
    (f.dr a * ⟪p.ω x y,u⟫ + p.r*⟪f.dw a x y,u⟫)/2 := by
  have ds := h.dskew a y x
  rw [dG,h.dhvh,h.dvh,h.dhvh,h.dhhv,h.skew y x,ds,inner_neg_left,inner_neg_left]
  ring

theorem dGhvv (h : Rules R p e A f) (a : E × V) (x : E) (u v : V) :
    dG f a (H x) (W u) (W v) = 0 := by
  rw [dG,h.dhvv,h.dvvh,h.dvh,h.dhvv,real_inner_comm u v]
  ring

theorem dGvvh (h : Rules R p e A f) (a : E × V) (u v : V) (x : E) :
    dG f a (W u) (W v) (H x) = -f.dt a x*⟪u,v⟫ := by
  rw [dG,h.dvvh,h.dvh,h.dhvv,h.dhvv,real_inner_comm u v]
  ring

theorem dGvvv (h : Rules R p e A f) (a : E × V) (u v w : V) :
    dG f a (W u) (W v) (W w) = -f.dr a/(2*p.r^2)*⟪p.bracket u v,w⟫ := by
  rw [dG,h.dvvv,h.dvvv,h.dvvv,h.cyclic w u v,h.cyclic u v w]
  ring

theorem mixed (h : Rules R p e A f) (x y : E) (u v : V) :
    R (H x) (W u) (H y) (W v) =
      ⟪u,v⟫ * negHess p e A x y + p.r^2/4*⟪p.adj x v,p.adj y u⟫ -
        1/4*⟪p.bracket u v,p.ω x y⟫ := by
  have hr := h.pos
  rw [h.formula,curv,dGvvh h,dGhvh h,h.dtH,h.drV,h.dwV,
    Gvv h,Ghh h,Ghv h,Gvh h,h.hv,Gvv h]
  simp only [pair,negHess,real_inner_smul_left,real_inner_smul_right,
    inner_zero_left,inner_zero_right,add_zero,zero_add,zero_mul]
  rw [h.anti u (p.ω x y),inner_neg_left,h.cyclic (p.ω x y) u v]
  field_simp
  ring

theorem oneV (h : Rules R p e A f) (x y z : E) (u : V) :
    R (H x) (H y) (H z) (W u) =
      p.r/2*(⟪p.dω x y z,u⟫ - ⟪p.dω y x z,u⟫ +
        ⟪theta p e A,x⟫*⟪p.ω y z,u⟫ - ⟪theta p e A,y⟫*⟪p.ω x z,u⟫) -
      p.r*⟪theta p e A,z⟫*⟪p.ω x y,u⟫ := by
  rw [h.formula,curv,dGhvh h,dGhvh h,h.drH,h.drH,h.dwH,h.dwH,
    Ghv h,Ghh h,Ghv h,Ghh h,h.hh,Gvv h]
  simp only [pair,real_inner_smul_left,
    inner_zero_left,inner_zero_right,add_zero]
  ring

theorem threeV (h : Rules R p e A f) (x : E) (u v w : V) :
    R (H x) (W u) (W v) (W w) =
      p.r/2*(⟪u,w⟫*⟪theta p e A,p.adj x v⟫ - ⟪u,v⟫*⟪theta p e A,p.adj x w⟫) := by
  have hr := h.pos
  rw [h.formula,curv,dGvvv h,dGhvv h,h.drH,
    Gvv h,Ghv h,Ghv h,Gvv h,h.hv,Gvv h]
  simp only [pair,real_inner_smul_left,real_inner_smul_right,
    inner_zero_left,inner_zero_right,add_zero,zero_add]
  rw [h.cyclic ((-⟪theta p e A,x⟫) • u) w v,real_inner_smul_right,h.cyclic u w v,
    real_inner_comm (p.adj x w)]
  field_simp
  ring

private theorem vanishes (u : V) (hu : u = -u) : u = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left]
  have hh := congrArg (fun w => ⟪w,v⟫) hu
  dsimp only at hh
  rw [inner_neg_left] at hh
  linarith only [hh]

/-- The base curvature and the vertical part of the bracket determine the
horizontal sectional expression, with no ambient sectional input. -/
theorem horizontal (h : Rules R p e A f) (x y : E) (ho : ⟪x,y⟫ = 0) :
    sectionQ R (H x) (H y) = (‖x‖*‖y‖)^2 - 3*p.r^2/4*‖p.ω x y‖^2 := by
  rw [sectionQ,h.formula,curv,Ghh h,Ghh h,Ghh h,Ghh h,h.hh,Gvh h,
    vanishes _ (h.skew x x),vanishes _ (h.skew y y),h.skew y x]
  simp [pair,real_inner_smul_left,real_inner_smul_right,h.dual,
    h.skew y x,real_inner_self_eq_norm_sq]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [h.base x y ho]

/-- The vertical sectional formula follows from the normalization of the
bracket in the reference Lie algebra and the gradient terms in Gvv. -/
theorem vertical (h : Rules R p e A f) (u v : V) (ho : ⟪u,v⟫ = 0) :
    sectionQ R (W u) (W v) = (1/p.r^2-‖theta p e A‖^2)*(‖u‖*‖v‖)^2 := by
  have hr := h.pos
  have hv : ⟪v,u⟫ = 0 := by rw [real_inner_comm,ho]
  rw [sectionQ,h.formula,curv,dGvvv h,dGvvv h,h.drV,h.drV,Gvv h,Gvv h,Gvv h,Gvv h,
    h.vv,Gvv h,vanishes _ (h.anti u u),vanishes _ (h.anti v v),ho,hv,h.anti v u]
  simp [pair,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h.quat u v ho]
  rw [h.cyclic _ v u,real_inner_smul_right,h.anti v u,inner_neg_left,
    real_inner_self_eq_norm_sq,h.quat u v ho]
  field_simp
  ring

/-- Direct computation of the cross block. No Bianchi axiom is needed. -/
theorem bianchi (h : Rules R p e A f) (x y : E) (u v : V) :
    R (H x) (H y) (W u) (W v) =
      R (H x) (W u) (H y) (W v) - R (H y) (W u) (H x) (W v) := by
  have hr := h.pos
  rw [mixed h,mixed h,h.formula,curv,dGhvv h,dGhvv h,
    Ghv h,Ghv h,Ghv h,Ghv h,h.hh,Gvv h]
  simp [pair,real_inner_smul_left,real_inner_smul_right,negHess,h.skew y x,
    real_inner_comm y x]
  rw [h.cyclic _ v u,inner_neg_right,real_inner_smul_right,h.anti v u,inner_neg_left]
  field_simp
  ring

theorem components (h : Rules R p e A f) : Components R p e A :=
  ⟨h.pos,h.radius,horizontal h,vertical h,mixed h,oneV h,threeV h,bianchi h⟩

/-- Local germs along curves of prescribed velocity. The connection and
bracket are expressed in the same orthonormal moving frame at each time.
The metric rule is the scalar product rule for an iterated covariant
derivative. The last line is the definition of curvature. -/
structure Germs (R : Curv (E × V)) (f : Frame E V) where
  b : E × V → ℝ → E × V → E × V → E × V
  G : E × V → ℝ → E × V → E × V → E × V
  second : E × V → E × V → E × V → E × V
  b0 : ∀ a x y, b a 0 x y = f.b x y
  G0 : ∀ a x y, G a 0 x y = f.G x y
  db : ∀ a x y z, HasDerivAt (fun t => pair (b a t x y) z) (f.db a x y z) 0
  koszul : ∀ a x y z, (fun t => pair (G a t x y) z) =ᶠ[𝓝 (0:ℝ)]
    fun t => (pair (b a t x y) z - pair (b a t y z) x + pair (b a t z x) y)/2
  metric : ∀ a x y z, HasDerivAt (fun t => pair (G a t x y) z)
    (pair (second a x y) z + pair (f.G x y) (f.G a z)) 0
  riemann : ∀ a b c d, R a b c d =
    pair (second a b d) c - pair (second b a d) c - pair (f.G (f.b a b) d) c

theorem differentiate (q : Germs R f) (a x y z : E × V) :
    HasDerivAt (fun t => pair (q.G a t x y) z) (dG f a x y z) 0 := by
  have h := (((q.db a x y z).sub (q.db a y z x)).add (q.db a z x y)).div_const 2
  exact h.congr_of_eventuallyEq (q.koszul a x y z)

theorem of_germs (p0 : Primitives p e A f) (q : Germs R f) : Rules R p e A f := by
  refine ⟨p0,?_,?_⟩
  · intro a b c
    have hk := (q.koszul a a b c).eq_of_nhds
    rw [q.G0,q.b0,q.b0,q.b0] at hk
    linarith only [hk]
  · intro a b c d
    have h₁ := (q.metric a b d c).unique (differentiate q a b d c)
    have h₂ := (q.metric b a d c).unique (differentiate q b a d c)
    rw [q.riemann,curv,← h₁,← h₂]
    ring

/-- The last remaining inputs after fixing pointwise frame data are uniform
operator bounds and the algebraic symmetries of Riemann curvature. -/
theorem uniform (B K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      ∀ (p : Data E V) (f : Frame E V) (R : Curv (E × V)), Bounds p B K →
        Primitives p e A f → Germs R f → Symm R →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨A,hA,hc⟩ := EntryBounds.uniform B K
  refine ⟨A,hA,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨he0,he1,heA,hs⟩ := he
  refine ⟨he0,he1,heA,?_⟩
  intro p f R hb hp q
  exact hs p R hb (components (of_germs hp q))

/-- The bracket normalization on orthogonal pairs yields the global norm
bound. Projection onto the orthogonal complement leaves the bracket fixed. -/
theorem bracket_bound (h : Primitives p e A f) (u v : V) :
    ‖p.bracket u v‖ ≤ 2*‖u‖*‖v‖ := by
  let c := ⟪u,v⟫ / ⟪u,u⟫
  let z := v - c • u
  have hz : ⟪u,z⟫ = 0 := by
    by_cases hu : u = 0
    · simp [hu]
    have hp : ⟪u,u⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
    rw [show z = v - c • u from rfl, inner_sub_right,real_inner_smul_right,
      show c * ⟪u,u⟫ = ⟪u,v⟫ from div_mul_cancel₀ _ hp,sub_self]
  have heq : p.bracket u v = p.bracket u z := by
    apply ext_inner_right ℝ
    intro w
    rw [h.cyclic u v w,h.cyclic v w u,h.cyclic u z w,h.cyclic z w u,
      show z = v - c • u from rfl, inner_sub_right, real_inner_smul_right,
      h.cyclic w u u,vanishes _ (h.anti u u),inner_zero_left,mul_zero,sub_zero]
  have hv : ‖z‖^2 ≤ ‖v‖^2 := by
    have H : v = z + c • u := (sub_add_cancel v (c • u)).symm
    rw [H,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u z,hz,real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖c • u‖]
  rw [heq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.quat u z hz,mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg ‖u‖)]

/-- The same A and eventual range of e work across a compact family in
frames. The input no longer asks for bounds on any connection operator. -/
theorem compact_uniform {X : Type*} [TopologicalSpace X] {S : Set X}
    {ω : X → E →L[ℝ] E →L[ℝ] V} {dω : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] V}
    (hS : IsCompact S) (hω : ContinuousOn ω S) (hdω : ContinuousOn dω S) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      ∀ t ∈ S, ∀ (p : Data E V) (f : Frame E V) (R : Curv (E × V)),
        1/2 ≤ p.height → p.height ≤ 1 → ‖p.grad‖ ≤ 1 →
        (∀ x y, p.ω x y = ω t x y) → (∀ x y z, p.dω x y z = dω t x y z) →
        Primitives p e A f → Germs R f → Symm R →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨A,hA,hc⟩ := EntryBounds.compact_uniform hS hω hdω
  refine ⟨A,hA,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨he0,he1,heA,hs⟩ := he
  refine ⟨he0,he1,heA,?_⟩
  intro t ht p f R h₁ h₂ hg ho hd hp q
  have hb : Compatible p (ω t) (dω t) :=
    ⟨h₁,h₂,hg,fun x => vanishes _ (hp.skew x x),ho,hd,hp.dual,bracket_bound hp⟩
  exact hs t ht p R hb (components (of_germs hp q))

#print axioms components
#print axioms of_germs
#print axioms uniform
#print axioms compact_uniform
end Diameter.CapKoszul
