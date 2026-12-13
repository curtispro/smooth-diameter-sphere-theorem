import Formal.PathToDouble
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Angular chart coverage for the marked double

The model V is fixed, but every time and every position gets its own
chart. The angular metric in that chart is defined by pulling back the
given family on a neighborhood, with the parametrization held fixed as
time varies. Coverage concerns only the angular inputs. The conclusion
ranges over all ambient two-planes tangent to the open cylinder.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.CoveredPath
open MarkedDouble PathConstants PathToDouble ChosenDouble

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {A : PathToDouble.Family g} {b : Schedule}

/-- Inverse orthographic projection, with arbitrary linear coordinates
on the hyperplane perpendicular to the unit vector y. -/
def sphere (y : E) (i : V →L[ℝ] E) (v : V) : E :=
  Real.sqrt (1 - ⟪i v,i v⟫) • y + i v

@[simp] theorem sphere_zero (y : E) (i : V →L[ℝ] E) : sphere y i 0 = y := by
  simp [sphere]

theorem sphere_smooth (y : E) (i : V →L[ℝ] E) :
    ContDiffAt ℝ ∞ (sphere y i) 0 := by
  have hi : ContDiffAt ℝ ∞ i 0 := i.contDiff.contDiffAt
  exact (((contDiffAt_const.sub (hi.inner ℝ hi)).sqrt (by simp)).smul contDiffAt_const).add hi

theorem sphere_deriv (y : E) (i : V →L[ℝ] E) : HasFDerivAt (sphere y i) i 0 := by
  have hi := i.hasFDerivAt (x := (0:V))
  have hr := (((hi.inner ℝ hi).const_sub 1).sqrt (by simp)).smul_const y
  refine (hr.add hi).congr_fderiv ?_
  ext v
  simp

theorem sphere_unit {y : E} (hy : ‖y‖ = 1) (i : V →L[ℝ] E)
    (hi : ∀ X, ⟪y,i X⟫ = 0) : ∀ᶠ v in 𝓝 (0:V), ‖sphere y i v‖ = 1 := by
  have hc : Continuous (fun v => ⟪i v,i v⟫) := i.continuous.inner i.continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simp : ⟪i 0,i 0⟫ < 1))]
    with v hv
  have ha := Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hv))
  have hs : ‖sphere y i v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sphere]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      show ⟪i v,y⟫ = 0 from (real_inner_comm y _).trans (hi v), hi, real_inner_self_eq_norm_sq y, hy]
    linarith only [ha]
  nlinarith only [hs, norm_nonneg (sphere y i v)]

/-- The angular metric as a function on the product chart, at every
time and every point of the coordinate neighborhood. -/
def angular (g : Angular m) (y : E) (i : V →L[ℝ] E) (q : ℝ × V) : SliceChart.Form V :=
  (g.h q.1 (sphere y i q.2)).bilinearComp
    (fderiv ℝ (sphere y i) q.2) (fderiv ℝ (sphere y i) q.2)

structure Patch (A : PathToDouble.Family g) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : SpherePath E) where
  i : V →L[ℝ] E
  proj : E →L[ℝ] V
  left : ∀ v, proj (i v) = v
  kill : proj (position p) = 0
  right : ∀ W, ⟪position p,W⟫ = 0 → i (proj W) = W
  C : ℝ × V → SliceChart.Coeff V
  B : ℝ × V → SliceChart.Endo V
  chart : Chart A p.1.val (angular g (position p) i) C B 0
  at_point : chart.p = p
  at_frame : chart.i = ⇑i

def Covered (A : PathToDouble.Family g) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  Nonempty (UnitSphere E) ∧ ∀ p : SpherePath E, Nonempty (Patch A V p)

namespace Patch

variable {p : SpherePath E} (t : Patch A V p)

theorem tangent (X : V) : ⟪position p,t.i X⟫ = 0 := by
  simpa only [t.at_point,t.at_frame] using t.chart.coeff.tangent X

theorem unit : ∀ᶠ v in 𝓝 (0:V), ‖sphere (position p) t.i v‖ = 1 :=
  sphere_unit (by simp [position]) t.i t.tangent

theorem left_inverse (v : V) : t.proj (sphere (position p) t.i v) = v := by
  simp [sphere,t.kill,t.left]

theorem right_inverse {z : E} (hz : ‖z‖ = 1) (ho : 0 < ⟪position p,z⟫) :
    sphere (position p) t.i (t.proj z) = z := by
  let y := position p
  have hy : ⟪y,y⟫ = 1 := by simp [y,position,real_inner_self_eq_norm_sq]
  have ht := t.right (z - ⟪y,z⟫ • y) (by
    change ⟪y,_⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, hy, mul_one,sub_self])
  rw [map_sub,map_smul,show t.proj y = 0 from t.kill,smul_zero,sub_zero] at ht
  have hh : 1 - ⟪t.i (t.proj z),t.i (t.proj z)⟫ = ⟪y,z⟫^2 := by
    rw [ht]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm z y,hy,real_inner_self_eq_norm_sq z,hz]
    ring
  rw [sphere, hh, Real.sqrt_sq (show 0 ≤ ⟪y,z⟫ from ho.le), ht]
  exact add_sub_cancel _ _

def lift : (ℝ × V) →ₗ[ℝ] (ℝ × E) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap t.i.toLinearMap

theorem lift_injective : Function.Injective t.lift := by
  intro X Y he
  exact Prod.ext (congrArg (fun z : ℝ × E => z.1) he)
    ((show Function.LeftInverse t.proj t.i from t.left).injective (congrArg (fun z : ℝ × E => z.2) he))

def H := angular g (position p) t.i

def product (q : ℝ × V) : ℝ × E := (q.1,sphere (position p) t.i q.2)

theorem product_smooth (s : ℝ) : ContDiffAt ℝ ∞ t.product (s,0) :=
  contDiffAt_fst.prodMk ((sphere_smooth (position p) t.i).comp (s,0) contDiffAt_snd)

theorem product_deriv (q : ℝ × V)
    (hd : DifferentiableAt ℝ (sphere (position p) t.i) q.2) (U : ℝ × V) :
    fderiv ℝ t.product q U =
      (U.1, fderiv ℝ (sphere (position p) t.i) q.2 U.2) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) q
  exact DFunLike.congr_fun (hi.fst.prodMk (hd.hasFDerivAt.comp q hi.snd)).fderiv U

theorem lift_eq (s : ℝ) (U : ℝ × V) :
    fderiv ℝ t.product (s,0) U = t.lift U := by
  rw [t.product_deriv (s,0) (sphere_deriv _ _).differentiableAt, (sphere_deriv _ _).fderiv]
  rfl

/-- The pullback by the differential of the product chart, as germs of
bilinear forms at the center. -/
def Germ (b : Schedule) (s : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ᶠ q in 𝓝 (s,(0:V)), ‖(t.product q).2‖ = 1 ∧ ∀ U W : ℝ × V,
    SliceChart.metric (SliceChart.warp b.w u t.H) q U W =
      g.tensor b (t.product q) (fderiv ℝ t.product q U) (fderiv ℝ t.product q W)

theorem germ {s : ℝ} {u : ℝ → ℝ} (hm : Matches g b s u) : t.Germ b s u := by
  have hd := ((sphere_smooth (position p) t.i).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have ht := continuousAt_snd (p := (s,(0:V)))
  filter_upwards [(continuousAt_fst (p := (s,(0:V)))).eventually hm,
    ht.eventually t.unit, ht.eventually hd] with q hq hq' hd'
  refine ⟨hq',?_⟩
  intro U W
  rw [t.product_deriv q (hd'.differentiableAt le_rfl) U,
    t.product_deriv q (hd'.differentiableAt le_rfl) W]
  unfold MarkedDouble.Angular.tensor product
  rw [hq]
  rfl

theorem center {s : ℝ} {u : ℝ → ℝ} (hm : Matches g b s u) (U W : ℝ × V) :
    SliceChart.metric (SliceChart.warp b.w u t.H) (s,0) U W =
      g.tensor b (s,position p) (t.lift U) (t.lift W) := by
  have he := (t.germ hm).self_of_nhds.2 U W
  rw [t.lift_eq,t.lift_eq,show t.product (s,0) = (s,position p) by simp [product]] at he
  exact he

/-- Every tangent plane of the cylinder, expressed in ambient coordinates.
The spanning vectors have area one for the original tensor. -/
def Planes (b : Schedule) (s : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ P : Submodule ℝ (ℝ × E), finrank ℝ P = 2 →
    (∀ Z ∈ P, ⟪position p,Z.2⟫ = 0) →
    ∃ U W : ℝ × V, Submodule.span ℝ {t.lift U,t.lift W} = P ∧
      (let G := g.tensor b (s,position p)
       G (t.lift U) (t.lift U) * G (t.lift W) (t.lift W) - (G (t.lift U) (t.lift W))^2 = 1) ∧
      1 < SliceChart.sectional (SliceChart.warp b.w u t.H)
         (SliceChart.pull u t.C) (SliceChart.shape b.w u t.B) (s,0) U W

theorem planes {s : ℝ} {u : ℝ → ℝ} (hm : Matches g b s u)
    (h : Band.OnPlanes t.H t.C t.B s 0 b.w u 1) : t.Planes b s u := by
  intro P hP ht
  let Q := P.comap t.lift
  have he : Q.map t.lift = P := by
    ext Z
    constructor
    · rintro ⟨U,hU,rfl⟩
      exact hU
    · intro hz
      have hl : t.lift (Z.1,t.proj Z.2) = Z := Prod.ext rfl (t.right _ (ht Z hz))
      exact ⟨(Z.1,t.proj Z.2), show t.lift _ ∈ P from hl.symm ▸ hz, hl⟩
  have hr : finrank ℝ Q = 2 := by
    rw [(Submodule.equivMapOfInjective t.lift t.lift_injective Q).finrank_eq, he, hP]
  obtain ⟨U,W,hspan,hgram,hcurv⟩ := h Q hr
  refine ⟨U,W,?_,?_,hcurv⟩
  · rw [← he, ← hspan, Submodule.map_span, image_insert_eq, image_singleton]
  · dsimp only at hgram ⊢
    rw [← t.center hm, ← t.center hm, ← t.center hm]
    exact hgram

end Patch

/-- The same smooth clock germ applies simultaneously at every point
of one level. Positions are indexed by the actual unit sphere. -/
def Level (A : PathToDouble.Family g) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : Schedule) (s : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, Matches g b s u ∧ ContDiffAt ℝ ∞ u s ∧
    ∃ hu : u s ∈ Icc (0:ℝ) 1, ∀ y : UnitSphere E,
      ∃ t : Patch A V (⟨u s,hu⟩,y), t.Germ b s u ∧ t.Planes b s u

/-- Regular points and the two pole charts of the same schedule. -/
def Everywhere (A : PathToDouble.Family g) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : Schedule) : Prop :=
  (∀ s ∈ Ioo 0 b.L, Level A V b s) ∧
  ∀ X Y : E, Orthonormal ℝ ![X,Y] → 1 < PoleChart.curvature b.c b.k b.scale X Y Y X

variable [Nontrivial V]

theorem on_level {κ K s : ℝ} (hc : Covered A V) (hr : 1 < Module.rank ℝ V)
    (r : Ready κ K b) (hs : s ∈ Ioo 0 b.L)
    (hb : ∀ (p : SpherePath E) (t : Patch A V p),
      Band.Angular t.H t.C t.B 0 p.1.val κ K) : Level A V b s := by
  rcases ChosenDouble.cover g hs with ⟨z,hz,hm⟩ | ⟨ht,hm⟩
  · have hu : z ∈ Icc (0:ℝ) 1 := by rcases hz with rfl|rfl <;> simp
    refine ⟨fun _ => z,hm,contDiffAt_const,hu,?_⟩
    intro y
    let p : SpherePath E := (⟨z,hu⟩,y)
    obtain ⟨t⟩ := hc.2 p
    refine ⟨t,t.germ hm,t.planes hm ?_⟩
    obtain ⟨hw,h₁,h₂⟩ := r.test s hs
    exact Band.round_all hr ⟨t.chart.regular,(hb p t).normal,fun X Y hXY =>
      (t.chart.intrinsic X Y hXY).trans (t.chart.endpoint hz X Y hXY)⟩ b.smooth_w hw h₁ h₂
  · have hu : b.u s ∈ Icc (0:ℝ) 1 := r.num.window ht
    refine ⟨b.u,hm,b.smooth_u hs,hu,?_⟩
    intro y
    let p : SpherePath E := (⟨b.u s,hu⟩,y)
    obtain ⟨t⟩ := hc.2 p
    refine ⟨t,t.germ hm,t.planes hm ?_⟩
    have h := Band.Settings.annulus hr r.num b.hk b.ha r.gap ht (hb p t)
    intro P hp
    obtain ⟨X,Y,hspan,hgram,hk⟩ := h P hp
    exact ⟨X,Y,hspan,hgram,lt_trans (show 1 < b.k^2 by nlinarith [r.kgt]) hk⟩

theorem parameters [ProperSpace E] (hc : Covered A V) (hr : 1 < Module.rank ℝ V) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ d : ℝ, 0 < d → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧ b.scale < d ∧ Everywhere A V b := by
  obtain ⟨κ,K,hκ,hK,bounds⟩ := sphere_path (PathToDouble.continuous g)
    (PathToDouble.positive g) A.operators
  obtain ⟨t₀,α,c,h₁,h₂,h₃,h₄,hb⟩ := ChosenDouble.choices hκ hK
  refine ⟨t₀,α,c,h₁,h₂,h₃,h₄,?_⟩
  intro k hk d hd
  obtain ⟨b,r,h₅,h₆,h₇,h₈,h₉⟩ := hb k hk d hd
  refine ⟨b,h₅,h₆,h₇,h₈,h₉,?_,fun _ _ h => r.poles h⟩
  intro s hs
  apply on_level hc hr r hs
  intro p t
  obtain ⟨hB,hD,hL,hQ⟩ := bounds t.chart.p t.chart.i _ _ _ t.chart.coeff
  refine ⟨t.chart.regular,fun X Y => (t.chart.metric X Y).trans (t.chart.coeff.isometry X Y),
    ?_,hB,hD,t.chart.L,hL,t.chart.angular⟩
  intro X Y hXY
  rw [t.chart.intrinsic X Y hXY]
  exact hQ X Y (hXY.1 0) (hXY.1 1) (hXY.2 (show (0:Fin 2) ≠ 1 by decide))

theorem arbitrarily_close [ProperSpace E] (hc : Covered A V) (hr : 1 < Module.rank ℝ V)
    {η : ℝ} (he : 0 < η) :
    ∃ b : Schedule, Everywhere A V b ∧ b.scale < η ∧ π/2 < b.L ∧ π-η < b.L ∧ b.L < π := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := parameters hc hr
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := Sine.choose_k he
  obtain ⟨b,_,_,_,hk,hs,h⟩ := hb k h₁ η he
  refine ⟨b,h,hs,?_⟩
  rw [Schedule.L,hk]
  exact ⟨div_lt_div_of_pos_left pi_pos (zero_lt_one.trans h₁) h₂,h₃,h₄⟩

#print axioms sphere_deriv
#print axioms Patch.right_inverse
#print axioms Patch.lift_eq
#print axioms Patch.germ
#print axioms Patch.planes
#print axioms parameters
#print axioms arbitrarily_close
end Diameter.CoveredPath
