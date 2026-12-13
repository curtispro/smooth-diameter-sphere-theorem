import Formal.ExplicitDisk
import Formal.CoveredPath
import Formal.JoinPaths

/-!
# Smooth paths on a fixed Euclidean unit sphere

All endpoint equations below live on tangent vectors. Ambient coefficients
can disagree in the normal direction or off the sphere. Canonical extension
before each join gives an actual equality on an open neighbourhood.
Curvature is tested in normalized parametrizations against the coordinate
connection of the local metric. Only the spatial germ at the given time
enters that test.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Diameter.MetricPath
open MarkedDouble SliceChart Twisting

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Tensor (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E → Bilin E

def round : Tensor E := fun _ => innerSL ℝ

def Same (g h : Tensor E) : Prop :=
  ∀ x X Y : E, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 → g x X Y = h x X Y

variable {g h j : Tensor E} {m : Mark E}

theorem Same.refl (g : Tensor E) : Same g g := fun _ _ _ _ _ _ => rfl
theorem Same.symm (e : Same g h) : Same h g :=
  fun x X Y hx hX hY => (e x X Y hx hX hY).symm
theorem Same.trans (e : Same g h) (d : Same h j) : Same g j :=
  fun x X Y hx hX hY => (e x X Y hx hX hY).trans (d x X Y hx hX hY)

def pullback (m : Mark E) (g : Tensor E) : Tensor E :=
  fun x => ExplicitDisk.pull (g (m.σ x)) (fderiv ℝ m.σ x)

theorem Same.pullback_eq (m : Mark E) (e : Same g h) :
    Same (pullback m g) (pullback m h) :=
  fun _ _ _ hx hX hY => e _ _ _ (m.norm_σ _ hx) (m.tangent hx hX) (m.tangent hx hY)

def parametrized (φ : V → E) : Prop :=
  ContDiffAt ℝ ∞ φ 0 ∧ ∀ᶠ v in 𝓝 (0:V), ‖φ v‖ = 1

theorem parametrized.tangent {φ : V → E} (hp : parametrized φ) :
    ∀ᶠ v in 𝓝 (0:V), ∀ X : V, ⟪φ v, fderiv ℝ φ v X⟫ = 0 := by
  have hd := (hp.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [hd, eventually_eventually_nhds.mpr hp.2] with v hv hn
  intro X
  let k (t : ℝ) := v + t • X
  have h₀ : k 0 = v := by simp [k]
  have hd' : HasDerivAt k X 0 := by
    simpa [k] using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add v)
  have hr : DifferentiableAt ℝ φ (k 0) := h₀.symm ▸ hv.differentiableAt le_rfl
  have hh := hr.hasFDerivAt.comp_hasDerivAt 0 hd'
  have hq : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0] fun t => ‖φ (v+t • X)‖^2 := by
    have hc : Continuous (fun t : ℝ => v + t • X) := by fun_prop
    have hc' : Tendsto (fun t : ℝ => v + t • X) (𝓝 0) (𝓝 v) := by
      simpa [ContinuousAt] using hc.continuousAt (x := (0:ℝ))
    filter_upwards [hc'.eventually hn] with t ht
    rw [ht, one_pow]
  have ha := (hh.norm_sq.congr_of_eventuallyEq hq).unique (hasDerivAt_const _ _)
  simpa [k] using ha

def coord (g : Tensor E) (φ : V → E) (v : V) : Form V :=
  (g (φ v)).bilinearComp (fderiv ℝ φ v) (fderiv ℝ φ v)

/-- Test every normalized coordinate system. The parameter t is inert
in the curvature formula, which only uses fderiv in directions (0,X).
The existence of admissible charts is treated separately. -/
def Curved (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : Tensor E) : Prop :=
  ∀ φ : V → E, parametrized φ → ∀ t : ℝ, ∀ H : ℝ × V → Form V,
    (∀ᶠ v in 𝓝 (0:V), H (t,v) = coord g φ v) →
    (∀ X Y, H (t,0) X Y = ⟪X,Y⟫) →
    ∀ (C : ℝ × V → Coeff V) (B : ℝ × V → Endo V), Regular H C B (t,0) →
    ∀ X Y : V, Orthonormal ℝ ![X,Y] → 0 < ⟪sliceCurvature C (t,0) X Y Y,X⟫

theorem Curved.congr (c : Curved V g) (e : Same g h) : Curved V h := by
  intro φ hp t H he
  apply c φ hp t H
  filter_upwards [he,hp.2,hp.tangent] with v hv hn hT
  rw [hv]
  ext X Y
  exact e.symm _ _ _ hn (hT X) (hT Y)

theorem Curved.pull (c : Curved V g) (m : Mark E) : Curved V (pullback m g) := by
  intro φ hp t H he
  have hφ : parametrized (m.σ ∘ φ) :=
    ⟨(m.smooth_σ _ hp.2.self_of_nhds).comp _ hp.1,
      hp.2.mono fun _ h => m.norm_σ _ h⟩
  apply c _ hφ t H
  have hd := (hp.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [he,hp.2,hd] with v hv hn hh
  rw [hv]
  unfold coord
  rw [fderiv_comp v ((m.smooth_σ _ hn).differentiableAt (by simp)) (hh.differentiableAt le_rfl)]
  rfl

structure Admissible (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Tensor E) : Prop where
  positive : ∀ x X, ‖x‖ = 1 → ⟪x,X⟫ = 0 → X ≠ 0 → 0 < g x X X
  symmetric : ∀ x X Y, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 → g x X Y = g x Y X
  curved : Curved V g

theorem Admissible.congr (a : Admissible V g) (e : Same g h) : Admissible V h := by
  refine ⟨?_,?_,a.curved.congr e⟩
  · intro x X hx hX hne
    rw [← e _ _ _ hx hX hX]
    exact a.positive _ _ hx hX hne
  · intro x X Y hx hX hY
    rw [← e _ _ _ hx hX hY, ← e _ _ _ hx hY hX]
    exact a.symmetric _ _ _ hx hX hY

theorem Admissible.pull (a : Admissible V g) (m : Mark E) :
    Admissible V (pullback m g) := by
  refine ⟨?_,fun _ _ _ hx hX hY =>
    a.symmetric _ _ _ (m.norm_σ _ hx) (m.tangent hx hX) (m.tangent hx hY),a.curved.pull m⟩
  intro x X hx hX hne
  apply a.positive _ _ (m.norm_σ _ hx) (m.tangent hx hX)
  intro h
  apply hne
  have h' : fderiv ℝ m.τ (m.σ x) (fderiv ℝ m.σ x X) = X :=
    ExplicitDisk.tangent_inverse m.symm hx hX
  rw [h, map_zero] at h'
  exact h'.symm

def project (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x

theorem project_tangent {x : E} (hx : ‖x‖ = 1) (X : E) : ⟪x,project x X⟫ = 0 := by
  change ⟪x,X - ⟪x,X⟫ • x⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

open Classical in
def normed (g : Tensor E) (z : E) : Bilin E :=
  if z = 0 then 0 else ExplicitDisk.pull (g (dir z)) (project (dir z))

theorem normed_eq (e : Same g h) : normed g = normed h := by
  funext z
  unfold normed
  split
  · rfl
  next hz =>
    ext X Y
    exact e _ _ _ (norm_dir hz) (project_tangent (norm_dir hz) X) (project_tangent (norm_dir hz) Y)

theorem same_normed (g : Tensor E) : Same (normed g) g := by
  intro x X Y hx hX hY
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  rw [normed, if_neg hn, dir, hx, inv_one, one_smul, ExplicitDisk.pull_apply]
  change g x (X - ⟪x,X⟫ • x) (Y - ⟪x,Y⟫ • x) = _
  rw [hX,hY,zero_smul,sub_zero,sub_zero]

end Diameter.MetricPath
