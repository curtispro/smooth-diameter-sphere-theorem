import Formal.AngularFrame
import Formal.ExplicitDisk
import Formal.RoundCheck

/-!
# From bounds on normalized angular frames to the metric and its curvature

The only coefficients used in the conclusion are the same functions C and
B which are evaluated on the compact family of all frames. A frame is
constructed at every centre. In each patch the full product germ, regular
connection equations and all ambient tangent planes are included. The
endpoint curvatures follow from the unit sphere constraint.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ChosenDouble
open CoveredPath (angular sphere sphere_unit sphere_smooth sphere_zero sphere_deriv)
open ExplicitDisk

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

structure Panel (g : Angular m) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : SpherePath E) where
  i : V →L[ℝ] E
  frame : (p,i) ∈ Frames g V
  proj : E →L[ℝ] V
  left : ∀ v, proj (i v) = v
  kill : proj (position p) = 0
  right : ∀ W, ⟪position p,W⟫ = 0 → i (proj W) = W
  C : ℝ × V → SliceChart.Coeff V
  B : ℝ × V → SliceChart.Endo V
  regular : SliceChart.Regular (angular g (position p) i) C B (p.1.val,0)

namespace Panel

variable {p : SpherePath E} (t : Panel g V p)

theorem tangent (X : V) : ⟪position p,t.i X⟫ = 0 := t.frame.1 X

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

end Panel


abbrev AngularC (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  SpherePath E → (V →L[ℝ] E) → ℝ × V → SliceChart.Coeff V

abbrev AngularB (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  SpherePath E → (V →L[ℝ] E) → ℝ × V → SliceChart.Endo V

def Level (g : Angular m) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (C : AngularC E V) (B : AngularB E V)
    (b : Schedule) (s : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, Matches g b s u ∧ ContDiffAt ℝ ∞ u s ∧
    ∃ hu : u s ∈ Icc (0:ℝ) 1, ∀ y : UnitSphere E,
      ∃ t : Panel g V (⟨u s,hu⟩,y), t.C = C (⟨u s,hu⟩,y) t.i ∧ t.B = B (⟨u s,hu⟩,y) t.i ∧
        t.Germ b s u ∧ SliceChart.Regular (SliceChart.warp b.w u t.H)
          (SliceChart.pull u t.C) (SliceChart.shape b.w u t.B) (s,0) ∧ t.Planes b s u

def Everywhere (g : Angular m) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (C : AngularC E V) (B : AngularB E V) (b : Schedule) : Prop :=
  (∀ s ∈ Ioo 0 b.L, Level g V C B b s) ∧
  ∀ X Y : E, Orthonormal ℝ ![X,Y] → 1 < PoleChart.curvature b.c b.k b.scale X Y Y X

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem on_level [Nontrivial V] {κ K s : ℝ} (hd : finrank ℝ E = finrank ℝ V + 1)
    (hr : 1 < Module.rank ℝ V) (r : Ready κ K b) (hs : s ∈ Ioo 0 b.L)
    (C : AngularC E V) (B : AngularB E V)
    (hb : ∀ p : SpherePath E, ∀ i : V →L[ℝ] E, (p,i) ∈ Frames g V →
      Band.Angular (angular g (position p) i) (C p i) (B p i) 0 p.1.val κ K) :
    Level g V C B b s := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  rcases ChosenDouble.cover g hs with ⟨z,hz,hm⟩ | ⟨ht,hm⟩
  · have hu : z ∈ Icc (0:ℝ) 1 := by rcases hz with rfl|rfl <;> simp
    refine ⟨fun _ => z,hm,contDiffAt_const,hu,?_⟩
    intro y
    let p : SpherePath E := (⟨z,hu⟩,y)
    obtain ⟨i,hi,P,l,k,ri⟩ := frame_exists g hd p
    have hg := hb p i hi
    let t : Panel g V p := ⟨i,hi,P,l,k,ri,C p i,B p i,hg.regular⟩
    obtain ⟨hw,h₁,h₂⟩ := r.test s hs
    refine ⟨t,rfl,rfl,t.germ hm,?_,t.planes hm ?_⟩
    · exact SliceChart.Regular.warped (u := fun _ => z) hg.regular
        (b.smooth_w.contDiffAt.of_le h2) contDiffAt_const hw
    · exact Band.round_all hr ⟨hg.regular,hg.normal,RoundCheck.endpoint
        hd hi.1 hg.regular hg.normal hz⟩ b.smooth_w hw h₁ h₂
  · have hu : b.u s ∈ Icc (0:ℝ) 1 := r.num.window ht
    refine ⟨b.u,hm,b.smooth_u hs,hu,?_⟩
    intro y
    let p : SpherePath E := (⟨b.u s,hu⟩,y)
    obtain ⟨i,hi,P,l,k,ri⟩ := frame_exists g hd p
    have hg := hb p i hi
    let t : Panel g V p := ⟨i,hi,P,l,k,ri,C p i,B p i,hg.regular⟩
    refine ⟨t,rfl,rfl,t.germ hm,?_,t.planes hm ?_⟩
    · exact SliceChart.Regular.warped (u := b.u) hg.regular (b.smooth_w.contDiffAt.of_le h2)
        ((b.smooth_u hs).of_le h2) (b.w_pos hs)
    · have h := Band.Settings.annulus hr r.num b.hk b.ha r.gap ht hg
      intro Q hp
      obtain ⟨X,Y,hspan,hgram,hk⟩ := h Q hp
      exact ⟨X,Y,hspan,hgram,lt_trans (show 1 < b.k^2 by nlinarith [r.kgt]) hk⟩

variable [Nontrivial E]
def Intrinsic (g : Angular m) (b : Schedule) (d : ℝ) : Prop :=
  letI := ExplicitDisk.geometry g b
  Metric.diam (Set.univ : Set (Double E b.L)) = d

structure Result (g : Angular m) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (C : AngularC E V) (B : AngularB E V) (b : Schedule) (d : ℝ) : Prop where
  north : g.NorthFormula b (N g b)
  south : g.SouthFormula b (S g b)
  centers : (N g b =ᶠ[𝓝 0] PolePullback.form b) ∧ (S g b =ᶠ[𝓝 0] PolePullback.form b)
  polar_tensor (p : Double E b.L) (hp : level p ∈ Ioo 0 b.L) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    ∀ u v : TangentSpace 𝓘(ℝ,E) p,
      (ExplicitDisk.metric g b).inner p u v = g.tensor b (level p, IntrinsicDiameter.angular p)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) IntrinsicDiameter.angular p u)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) IntrinsicDiameter.angular p v)
  curvature : Everywhere g V C B b
  distance : Intrinsic g b d


theorem prescribed_aux (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (C : AngularC E V) (B : AngularB E V)
    (hg : ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ p : SpherePath E, ∀ i : V →L[ℝ] E, (p,i) ∈ Frames g V →
      Band.Angular (angular g (position p) i) (C p i) (B p i) 0 p.1.val κ K) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧
          b.scale < δ ∧ Result g V C B b (π / k) := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  have hr : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ V from hm)
  obtain ⟨κ,K,hκ,hK,bounds⟩ := hg
  obtain ⟨t₀,α,c,h₁,h₂,h₃,h₄,hb⟩ := ChosenDouble.choices hκ hK
  refine ⟨t₀,α,c,h₁,h₂,h₃,h₄,?_⟩
  intro k hk δ hd'
  obtain ⟨b,r,h₅,h₆,h₇,h₈,h₉⟩ := hb k hk δ hd'
  refine ⟨b,h₅,h₆,h₇,h₈,h₉,north_formula g b,south_formula g b,polar_germs g b,
    ExplicitDisk.metric_polar g b,⟨fun s hs => on_level hd hr r hs C B bounds,
    fun _ _ h => r.poles h⟩,?_⟩
  rw [← h₈]
  exact ExplicitDisk.diameter g b

#print axioms on_level
#print axioms prescribed_aux
end Diameter.AngularProof
