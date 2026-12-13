import Formal.AngularSequence
import Formal.AngularCorrespondence

/-!
# A common compact metric limit on the angle model

Use the exact intrinsic distances of the smooth doubles, transported by the
global angular correspondence. Uniform convergence gives continuity also
at the tips. Compactness of the original topological double identifies its
topology with that of the limiting distance once separation is known.
-/
noncomputable section
open Real Filter Topology Set GromovHausdorff
open scoped RealInnerProductSpace
namespace Diameter.AngularProof
open MarkedDouble
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E}

private theorem continuous_resize {a D D' : ℝ} (ha : 0 < a) (he : a*D = D') :
    Continuous (resize (E := E) ha he) :=
  ((continuous_const.mul continuous_subtype_val.fst).prodMk
    (continuous_const.smul continuous_subtype_val.snd)).subtype_mk
      (fun p => (resize ha he p).property)

private theorem continuous_relabel (m : Mark E) (D : ℝ) :
    Continuous (relabel m D) :=
  (continuous_subtype_val.fst.prodMk ((continuous_cone m).comp continuous_subtype_val.snd)).subtype_mk
    (fun p => (relabel m D p).property)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem continuous_correspondence_symm (g : Angular m) (b : Schedule) :
    Continuous (correspondence g b).symm := by
  have he : b.k⁻¹ * π = b.L := by rw [Schedule.L,div_eq_mul_inv,mul_comm]
  exact (continuous_relabel m.symm b.L).comp (continuous_resize (inv_pos.mpr b.hk) he)

theorem continuous_correspondence (g : Angular m) (b : Schedule) :
    Continuous (correspondence g b) :=
  (continuous_resize b.hk (mul_div_cancel₀ π b.hk.ne')).comp (continuous_relabel m b.L)

variable {I : Type*} {marks : I → Mark E}
  {paths : ∀ i, Angular (marks i)} {b : ℕ → Schedule}
  {D : Double E π → Double E π → ℝ} {c T : ℝ}

def UniformLimit (paths : ∀ i, Angular (marks i)) (b : ℕ → Schedule)
    (D : Double E π → Double E π → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i x y,
    |dist ((correspondence (paths i) (b n)).symm x)
      ((correspondence (paths i) (b n)).symm y) - D x y| ≤ ε

namespace UniformLimit
variable (hu : UniformLimit paths b D)
include hu

theorem uniform (i : I) :
    TendstoUniformly (fun n (p : Double E π × Double E π) =>
      dist ((correspondence (paths i) (b n)).symm p.1)
        ((correspondence (paths i) (b n)).symm p.2)) (Function.uncurry D) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [hu _ (half_pos he)] with n hn p
  rw [dist_comm,Real.dist_eq]
  exact (hn i _ _).trans_lt (half_lt_self he)

theorem pointwise (i : I) (x y : Double E π) :
    Tendsto (fun n => dist ((correspondence (paths i) (b n)).symm x)
      ((correspondence (paths i) (b n)).symm y)) atTop (𝓝 (D x y)) :=
  (hu.uniform i).tendsto_at (x,y)

variable [Nonempty I]

theorem continuous : Continuous (Function.uncurry D) := by
  let i := Classical.arbitrary I
  apply (hu.uniform i).continuous
  apply Eventually.of_forall
  intro n
  have hf := continuous_correspondence_symm (paths i) (b n)
  exact (hf.comp continuous_fst).dist (hf.comp continuous_snd)

theorem diagonal (x : Double E π) : D x x = 0 := by
  have he := hu.pointwise (Classical.arbitrary I) x x
  simp only [dist_self] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem symmetric (x y : Double E π) : D x y = D y x := by
  let i := Classical.arbitrary I
  apply tendsto_nhds_unique (hu.pointwise i x y)
  exact (hu.pointwise i y x).congr (fun _ => dist_comm _ _)

theorem triangle (x y z : Double E π) : D x z ≤ D x y + D y z := by
  let i := Classical.arbitrary I
  exact le_of_tendsto_of_tendsto' (hu.pointwise i x z)
    ((hu.pointwise i x y).add (hu.pointwise i y z)) fun _ => dist_triangle _ _ _

end UniformLimit

namespace Common

/-- Separate the metric instances while keeping the very same points. -/
def Model (_h : Common paths V b c T) (D : Double E π → Double E π → ℝ)
    (_hu : UniformLimit paths b D) (_hs : ∀ x y, D x y = 0 → x = y) := Double E π

variable (h : Common paths V b c T) (D : Double E π → Double E π → ℝ)
    (hu : UniformLimit paths b D) (hs : ∀ x y, D x y = 0 → x = y)

instance nonemptyModel : Nonempty (h.Model D hu hs) := ⟨(polar E pi_pos).N⟩

variable [Nonempty I]

instance metricModel : MetricSpace (h.Model D hu hs) where
  dist := D
  dist_self := hu.diagonal
  dist_comm := hu.symmetric
  dist_triangle := hu.triangle
  eq_of_dist_eq_zero := hs _ _

theorem model_dist (x y : h.Model D hu hs) : dist x y = D x y := rfl

def modelHomeo : Double E π ≃ₜ h.Model D hu hs := by
  letI := MarkedDouble.compact (E := E) π
  let j : Double E π ≃ h.Model D hu hs := Equiv.refl _
  refine Continuous.homeoOfEquivCompactToT2 (f := j) ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y => D y x) :=
    hu.continuous.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun y => D y x) (𝓝 x) (𝓝 (D x x)) := hc.continuousAt
  rw [hu.diagonal] at ht
  exact ht

instance compactModel : CompactSpace (h.Model D hu hs) := by
  letI := MarkedDouble.compact (E := E) π
  exact (h.modelHomeo D hu hs).compactSpace

theorem distance_at (x y : Double E π) :
    dist (h.modelHomeo D hu hs x) (h.modelHomeo D hu hs y) = D x y := rfl


private theorem graph_bound {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] (f : X ≃ Y) (ε : ℝ)
    (he : ∀ x y : Y, |dist (f.symm x) (f.symm y) - dist x y| ≤ ε) :
    ghDist X Y ≤ ε/2 := by
  let g : ↥(Set.univ : Set X) → Y := fun x => f x
  have left (x : X) : ∃ y ∈ (univ : Set X), dist x y ≤ 0 :=
    ⟨x,mem_univ x,(dist_self x).le⟩
  have right (y : Y) : ∃ x : (univ : Set X), dist y (g x) ≤ 0 :=
    ⟨⟨f.symm y,mem_univ _⟩,by simp [g]⟩
  have h (x y : (univ : Set X)) : |dist x y - dist (g x) (g y)| ≤ ε := by
    simpa only [g,f.symm_apply_apply] using he (f x) (f y)
  simpa only [zero_add,add_zero] using ghDist_le_of_approx_subsets g left right h

theorem uniform_gh {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ghDist (Actual (paths i) (b n)) (h.Model D hu hs) < ε := by
  filter_upwards [hu _ he] with n hn i
  let f := (correspondence (paths i) (b n)).trans (h.modelHomeo D hu hs).toEquiv
  exact (graph_bound f ε (hn i)).trans_lt (half_lt_self he)

theorem gh_dist_converges (σ : ℕ → I) :
    Tendsto (fun n => ghDist (Actual (paths (σ n)) (b n)) (h.Model D hu hs)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.uniform_gh D hu hs he] with n hn
  have hp : 0 ≤ ghDist (Actual (paths (σ n)) (b n)) (h.Model D hu hs) := dist_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact hn (σ n)

theorem gh_converges (σ : ℕ → I) :
    Tendsto (fun n => toGHSpace (Actual (paths (σ n)) (b n)))
      atTop (𝓝 (toGHSpace (h.Model D hu hs))) :=
  tendsto_iff_dist_tendsto_zero.mpr (h.gh_dist_converges D hu hs σ)

private theorem approx_poles (g : Angular m) (a : Schedule) (hk : 1 < a.k)
    (x : Double E π) :
    let j := (correspondence g a).symm
    dist (j x) (j (polar E pi_pos).N) = 1/a.k * level x ∧
    dist (j x) (j (polar E pi_pos).S) = 1/a.k * (π - level x) := by
  let j := (correspondence g a).symm
  let P := actualPolar g a hk
  have e (y : Double E π) : P.angle (j y) = level y := by
    unfold j
    rw [show P = actualPolar g a hk from rfl,← angle_match,Equiv.apply_symm_apply]
  have hn : j (polar E pi_pos).N = P.N := by
    apply dist_eq_zero.mp
    rw [P.north,e]
    exact mul_zero _
  have hs : j (polar E pi_pos).S = P.S := by
    apply dist_eq_zero.mp
    rw [P.south,e]
    change P.scale * (π-π) = 0
    rw [sub_self,mul_zero]
  change dist (j x) (j (polar E pi_pos).N) = _ ∧ dist (j x) (j (polar E pi_pos).S) = _
  rw [hn,hs,P.north,P.south,e]
  exact ⟨rfl,rfl⟩

include h hu in
theorem limit_poles (x : Double E π) :
    D x (polar E pi_pos).N = level x ∧ D x (polar E pi_pos).S = π - level x := by
  let i := Classical.arbitrary I
  have hk : Tendsto (fun n => 1/(b n).k) atTop (𝓝 1) := by
    simpa only [one_div,inv_one] using h.k_limit.inv₀ one_ne_zero
  have hn := hu.pointwise i x (polar E pi_pos).N
  have hq := hu.pointwise i x (polar E pi_pos).S
  have hh (n : ℕ) := approx_poles (paths i) (b n) (h.k_gt n) x
  constructor
  · apply tendsto_nhds_unique hn
    simpa only [one_mul] using
      ((hk.mul_const (level x)).congr (fun n => (hh n).1.symm))
  · apply tendsto_nhds_unique hq
    simpa only [one_mul] using
      ((hk.mul_const (π-level x)).congr (fun n => (hh n).2.symm))

theorem model_poles (x : Double E π) :
    dist (h.modelHomeo D hu hs x) (h.modelHomeo D hu hs (polar E pi_pos).N) = level x ∧
    dist (h.modelHomeo D hu hs x) (h.modelHomeo D hu hs (polar E pi_pos).S) = π - level x :=
  h.limit_poles D hu x

theorem model_diameter : Metric.diam (Set.univ : Set (h.Model D hu hs)) = π := by
  let N := h.modelHomeo D hu hs (polar E pi_pos).N
  let S := h.modelHomeo D hu hs (polar E pi_pos).S
  let ρ : h.Model D hu hs → ℝ := level
  have hn (x : h.Model D hu hs) : dist x N = ρ x := (h.limit_poles D hu x).1
  have hq (x : h.Model D hu hs) : dist x S = π - ρ x := (h.limit_poles D hu x).2
  apply Assembly.diameter_from_poles N S ρ π rfl rfl _ (fun x => (hn x).le) (fun x => (hq x).le)
  intro x y
  rw [← hn,← hn]
  exact sub_le_iff_le_add.mpr (dist_triangle _ _ _)

#print axioms metricModel
#print axioms compactModel
#print axioms distance_at
#print axioms uniform_gh
#print axioms gh_converges
#print axioms model_poles
#print axioms model_diameter
end Common
end Diameter.AngularProof
