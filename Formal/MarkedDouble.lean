import Mathlib.Analysis.SpecialFunctions.Sqrt
import Formal.PoleChart
import Formal.OneProfile
import Formal.Routes
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The marked double and the single angular path

Use the compact model (s,u) = (s,s(D-s)x) with x a unit vector. The two
disk charts read sx and (D-s)σ(x). Only their transition on the punctured
disks has to be smooth. No differentiability of the cone on σ at zero
is imposed. The metric formulas below are written in the first label x
throughout the open cylinder, and in the second label on the final collar.
-/

open Real Set Filter Topology CapProfile
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
namespace Diameter.MarkedDouble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D s : ℝ}

/-- Smooth extensions near the unit sphere, mutually inverse on it. -/
structure Mark (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  σ : E → E
  τ : E → E
  norm_σ : ∀ x, ‖x‖ = 1 → ‖σ x‖ = 1
  norm_τ : ∀ x, ‖x‖ = 1 → ‖τ x‖ = 1
  left : ∀ x, ‖x‖ = 1 → τ (σ x) = x
  right : ∀ x, ‖x‖ = 1 → σ (τ x) = x
  smooth_σ : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ σ x
  smooth_τ : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ τ x

def Mark.symm (m : Mark E) : Mark E :=
  ⟨m.τ,m.σ,m.norm_τ,m.norm_σ,m.right,m.left,m.smooth_τ,m.smooth_σ⟩

def dir (x : E) := ‖x‖⁻¹ • x

theorem norm_dir {x : E} (hx : x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def cone (m : Mark E) (x : E) : E := ‖x‖ • m.σ (dir x)

theorem cone_zero (m : Mark E) : cone m 0 = 0 := by simp [cone]

theorem norm_cone (m : Mark E) (x : E) : ‖cone m x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, cone_zero]
  rw [cone, norm_smul, Real.norm_eq_abs, abs_norm, m.norm_σ _ (norm_dir hx), mul_one]

theorem cone_ray (m : Mark E) {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : ‖x‖ = 1) :
    cone m (r • x) = r • m.σ x := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_smul, cone_zero, zero_smul]
  simp only [cone, dir, norm_smul, Real.norm_eq_abs, abs_of_pos h, hx, mul_one,
    inv_smul_smul₀ h.ne']

theorem cone_inv (m : Mark E) (x : E) : cone m.symm (cone m x) = x := by
  by_cases hx : x = 0
  · rw [hx, cone_zero, cone_zero]
  change cone m.symm (‖x‖ • m.σ (dir x)) = x
  rw [cone_ray m.symm (norm_nonneg x) (m.norm_σ _ (norm_dir hx))]
  change ‖x‖ • m.τ (m.σ (dir x)) = x
  rw [m.left _ (norm_dir hx), dir, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

theorem smooth_cone (m : Mark E) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (cone m) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hd : ContDiffAt ℝ ∞ dir x :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact hn.smul ((m.smooth_σ _ (norm_dir hx)).comp x hd)

theorem continuous_cone (m : Mark E) : Continuous (cone m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε, fun y hy => ?_⟩
    simpa [cone_zero, dist_zero_right, norm_cone] using hy
  exact (smooth_cone m hx).continuousAt

/-- The underlying Hausdorff space before the choice of smooth atlas. -/
def Double (E : Type*) [NormedAddCommGroup E] (D : ℝ) :=
  {p : ℝ × E // p.1 ∈ Icc 0 D ∧ ‖p.2‖ = p.1 * (D - p.1)}
  deriving TopologicalSpace, T2Space

def level (p : Double E D) : ℝ := p.val.1

def fromNorth (p : Double E D) : E := (D - level p)⁻¹ • p.val.2

omit [InnerProductSpace ℝ E] in
theorem continuous_level : Continuous (level : Double E D → ℝ) :=
  continuous_subtype_val.fst

theorem norm_fromNorth (p : Double E D) (hp : level p < D) :
    ‖fromNorth p‖ = level p := by
  have hd := sub_pos.mpr hp
  rw [fromNorth, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), p.property.2]
  change (D - level p)⁻¹ * (level p * (D - level p)) = _
  rw [mul_comm (level p), inv_mul_cancel_left₀ hd.ne']

/-- A continuous formula for the chart inverse, clipped outside its target. -/
def disk (hD : 0 < D) (x : E) : Double E D :=
  ⟨(min ‖x‖ D, (D - min ‖x‖ D) • x), by
    dsimp
    have h : 0 ≤ D - min ‖x‖ D := sub_nonneg.mpr (min_le_right _ _)
    refine ⟨⟨le_min (norm_nonneg _) hD.le, min_le_right _ _⟩, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
    rcases le_total ‖x‖ D with he | he
    · rw [min_eq_left he, mul_comm]
    · simp [min_eq_right he]⟩

theorem disk_val (hD : 0 < D) {x : E} (hx : ‖x‖ < D) :
    (disk hD x).val = (‖x‖, (D - ‖x‖) • x) := by
  simp [disk, min_eq_left hx.le]

def north (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hD : 0 < D) : OpenPartialHomeomorph (Double E D) E where
  toFun := fromNorth
  invFun := disk hD
  source := {p | level p < D}
  target := {x | ‖x‖ < D}
  map_source' p hp := (norm_fromNorth p hp).trans_lt hp
  map_target' x hx := by
    change (disk hD x).val.1 < D
    rw [disk_val hD hx]
    exact hx
  left_inv' p hp := by
    apply Subtype.ext
    rw [disk_val hD ((norm_fromNorth p hp).trans_lt hp), norm_fromNorth p hp, fromNorth,
      smul_inv_smul₀ (sub_pos.mpr hp).ne']
    rfl
  right_inv' x hx := by
    change (D - (disk hD x).val.1)⁻¹ • (disk hD x).val.2 = x
    rw [disk_val hD hx]
    exact inv_smul_smul₀ (sub_pos.mpr hx).ne' x
  open_source := isOpen_lt continuous_level continuous_const
  open_target := isOpen_lt continuous_norm continuous_const
  continuousOn_toFun := ((continuous_const.sub continuous_level).continuousOn.inv₀
    (fun _ hp => (sub_pos.mpr hp).ne')).smul continuous_subtype_val.snd.continuousOn
  continuousOn_invFun := by
    have hm : Continuous (fun x : E => min ‖x‖ D) := continuous_norm.min continuous_const
    exact (hm.prodMk ((continuous_const.sub hm).smul continuous_id)).subtype_mk
      (fun x => (disk hD x).property) |>.continuousOn

def flip (m : Mark E) (p : Double E D) : Double E D :=
  ⟨(D - p.val.1, cone m p.val.2), by
    exact ⟨⟨sub_nonneg.mpr p.property.1.2, sub_le_self _ p.property.1.1⟩,
      by dsimp; rw [norm_cone, p.property.2, sub_sub_cancel, mul_comm]⟩⟩

theorem flip_flip (m : Mark E) (p : Double E D) : flip m.symm (flip m p) = p := by
  apply Subtype.ext
  simp [flip, cone_inv]

theorem continuous_flip (m : Mark E) : Continuous (flip m : Double E D → Double E D) :=
  ((continuous_const.sub continuous_subtype_val.fst).prodMk
    ((continuous_cone m).comp continuous_subtype_val.snd)).subtype_mk
    (fun p => (flip m p).property)

def turn (D : ℝ) (m : Mark E) : Double E D ≃ₜ Double E D where
  toFun := flip m
  invFun := flip m.symm
  left_inv := flip_flip m
  right_inv := flip_flip m.symm
  continuous_toFun := continuous_flip m
  continuous_invFun := continuous_flip m.symm

def south (hD : 0 < D) (m : Mark E) : OpenPartialHomeomorph (Double E D) E :=
  (turn D m).transOpenPartialHomeomorph (north E hD)

theorem south_mem (hD : 0 < D) (m : Mark E) (p : Double E D) :
    p ∈ (south hD m).source ↔ 0 < level p := by
  change D - level p < D ↔ _
  exact sub_lt_self_iff _

/-- The coordinate transition includes the reversal of the inward radius. -/
def changeDisk (D : ℝ) (m : Mark E) (x : E) : E :=
  ‖x‖⁻¹ • cone m ((D - ‖x‖) • x)

theorem smooth_changeDisk (m : Mark E) {x : E} (hx : 0 < ‖x‖) (h : ‖x‖ < D) :
    ContDiffAt ℝ ∞ (changeDisk D m) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)
  have hf : ContDiffAt ℝ ∞ (fun y : E => (D - ‖y‖) • y) x :=
    (contDiffAt_const.sub hn).smul contDiffAt_id
  have hne := smul_ne_zero (sub_pos.mpr h).ne' (norm_pos_iff.mp hx)
  exact (hn.inv hx.ne').smul ((smooth_cone m hne).comp x (f := fun y : E => (D - ‖y‖) • y) hf)

theorem cross_formula (hD : 0 < D) (m : Mark E) {x : E} (hx : ‖x‖ < D) :
    fromNorth (flip m (disk hD x)) = changeDisk D m x := by
  change (D - (D - (disk hD x).val.1))⁻¹ • cone m (disk hD x).val.2 = _
  rw [disk_val hD hx, sub_sub_cancel]
  rfl

theorem north_south (hD : 0 < D) (m : Mark E) :
    ContDiffOn ℝ ∞ ((north E hD).symm.trans (south hD m))
      ((north E hD).symm.trans (south hD m)).source := by
  have hh {x : E} (hx : x ∈ ((north E hD).symm.trans (south hD m)).source) :
      ‖x‖ ∈ Ioo 0 D := by
    have hl := (south_mem hD m (disk hD x)).mp hx.2
    rw [level, disk_val hD hx.1] at hl
    exact ⟨hl,hx.1⟩
  exact (show ContDiffOn ℝ ∞ (changeDisk D m)
    ((north E hD).symm.trans (south hD m)).source from
    fun _ hx => (smooth_changeDisk m (hh hx).1 (hh hx).2).contDiffWithinAt).congr
    fun _ hx => cross_formula hD m (hh hx).2

theorem south_north (hD : 0 < D) (m : Mark E) :
    ContDiffOn ℝ ∞ ((south hD m).symm.trans (north E hD))
      ((south hD m).symm.trans (north E hD)).source := by
  have hh {x : E} (hx : x ∈ ((south hD m).symm.trans (north E hD)).source) :
      ‖x‖ ∈ Ioo 0 D := by
    have hl : D - (disk hD x).val.1 < D := hx.2
    rw [disk_val hD hx.1] at hl
    exact ⟨(sub_lt_self_iff D).mp hl,hx.1⟩
  exact (show ContDiffOn ℝ ∞ (changeDisk D m.symm)
    ((south hD m).symm.trans (north E hD)).source from
    fun _ hx => (smooth_changeDisk m.symm (hh hx).1 (hh hx).2).contDiffWithinAt).congr
    fun _ hx => cross_formula hD m.symm (hh hx).2

def charts (hD : 0 < D) (m : Mark E) : ChartedSpace E (Double E D) where
  atlas := {north E hD, south hD m}
  chartAt p := if level p < D then north E hD else south hD m
  mem_chart_source p := by
    split
    · assumption
    next h => exact (south_mem hD m p).mpr (hD.trans_le (le_of_not_gt h))
  chart_mem_atlas p := by split <;> simp

theorem manifold (hD : 0 < D) (m : Mark E) :
    letI := charts hD m
    IsManifold 𝓘(ℝ, E) ∞ (Double E D) := by
  letI := charts hD m
  have hs (e : OpenPartialHomeomorph (Double E D) E) :
      ContDiffOn ℝ ∞ (e.symm.trans e) (e.symm.trans e).source :=
    contDiffOn_id.congr fun _ hx => e.right_inv hx.1
  apply isManifold_of_contDiffOn
  intro e f he hf
  suffices h : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source from
    fun x hx => (h x hx.1).mono (fun _ hy => hy.1)
  change e = north E hD ∨ e = south hD m at he
  change f = north E hD ∨ f = south hD m at hf
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact hs _
  · exact north_south hD m
  · exact south_north hD m
  · exact hs _

/-! ## The quotient of the closed cylinder and its meridians -/

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

omit [InnerProductSpace ℝ E] in
theorem unit_norm (x : UnitSphere E) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def collapse (D : ℝ) (p : Icc 0 D × UnitSphere E) : Double E D :=
  ⟨(p.1.val, (p.1.val * (D - p.1.val)) • p.2.val),
    p.1.property, by
      have h := mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2)
      dsimp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h, unit_norm, mul_one]⟩

theorem continuous_collapse (D : ℝ) :
    Continuous (collapse D : Icc 0 D × UnitSphere E → Double E D) := by
  have hr : Continuous (fun p : Icc 0 D × UnitSphere E => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (hr.prodMk ((hr.mul (continuous_const.sub hr)).smul
    (continuous_subtype_val.comp continuous_snd))).subtype_mk (fun p => (collapse D p).property)

theorem collapse_eq {p q : Icc 0 D × UnitSphere E} :
    collapse D p = collapse D q ↔ p.1 = q.1 ∧ (p.1.val = 0 ∨ p.1.val = D ∨ p.2 = q.2) := by
  obtain ⟨s,x⟩ := p
  obtain ⟨t,y⟩ := q
  constructor
  · intro h
    have hs : s = t := Subtype.ext (congrArg level h)
    subst t
    refine ⟨rfl, ?_⟩
    by_cases h0 : s.val = 0
    · exact .inl h0
    by_cases hD : s.val = D
    · exact .inr (.inl hD)
    exact .inr (.inr (Subtype.ext (smul_right_injective E
      (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm hD))) (congrArg (fun z => z.val.2) h))))
  · rintro ⟨he,h⟩
    change s = t at he
    subst t
    rcases (show s.val = 0 ∨ s.val = D ∨ x = y from h) with h|h|h <;> simp [collapse,h]

theorem north_label (hD : 0 < D) (r : Icc 0 D) (hr : r.val < D) (x : UnitSphere E) :
    north E hD (collapse D (r,x)) = r.val • x.val := by
  change (D - r.val)⁻¹ • ((r.val * (D - r.val)) • x.val) = _
  rw [smul_smul, mul_comm r.val, inv_mul_cancel_left₀ (sub_pos.mpr hr).ne']

theorem south_label (hD : 0 < D) (m : Mark E) (r : Icc 0 D) (hr : 0 < r.val)
    (x : UnitSphere E) :
    south hD m (collapse D (r,x)) = (D - r.val) • m.σ x.val := by
  change (D - (D - r.val))⁻¹ • cone m ((r.val * (D - r.val)) • x.val) = _
  rw [sub_sub_cancel, cone_ray m (mul_nonneg hr.le (sub_nonneg.mpr r.property.2)) (unit_norm x),
    smul_smul, inv_mul_cancel_left₀ hr.ne']

/-- The same point of the seam has the two prescribed boundary labels. -/
theorem seam (hD : 0 < D) (m : Mark E) (x : UnitSphere E) :
    ∃ p : Double E D, level p = D / 2 ∧ north E hD p = (D/2) • x.val ∧
      south hD m p = (D/2) • m.σ x.val := by
  let r : Icc 0 D := ⟨D/2, by constructor <;> linarith⟩
  have h : D - r.val = D/2 := by dsimp [r]; ring
  exact ⟨collapse D (r,x), rfl, north_label hD r (half_lt_self hD) x,
    (south_label hD m r (half_pos hD) x).trans (by rw [h])⟩

section Nontrivial
variable [Nontrivial E]

open scoped Classical in
def label (p : Double E D) : UnitSphere E :=
  if h : p.val.2 = 0 then
    ⟨dir (Classical.choose (exists_ne (0:E))),
      mem_sphere_zero_iff_norm.mpr (norm_dir (Classical.choose_spec (exists_ne (0:E))))⟩
  else ⟨dir p.val.2, mem_sphere_zero_iff_norm.mpr (norm_dir h)⟩

theorem collapse_label (p : Double E D) :
    collapse D (⟨level p,p.property.1⟩, label p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (p.val.1 * (D - p.val.1)) • (label p).val = p.val.2
  rw [← p.property.2]
  by_cases h : p.val.2 = 0
  · rw [h, norm_zero, zero_smul]
  simp only [label, dif_neg h, dir, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem collapse_surjective (D : ℝ) :
    Function.Surjective (collapse D : Icc 0 D × UnitSphere E → Double E D) :=
  fun p => ⟨_, collapse_label p⟩

theorem quotient [FiniteDimensional ℝ E] (D : ℝ) :
    IsQuotientMap (collapse D : Icc 0 D × UnitSphere E → Double E D) :=
  (continuous_collapse D).isClosedMap.isQuotientMap (continuous_collapse D)
    (collapse_surjective D)

theorem compact [FiniteDimensional ℝ E] (D : ℝ) : CompactSpace (Double E D) := by
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr (collapse_surjective D (E := E))]
  exact isCompact_range (continuous_collapse D)

def polar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (hD : 0 < D) : Routes.Polar (Double E D) where
  L := D
  N := ⟨(0,0), ⟨le_rfl,hD.le⟩, by simp⟩
  S := ⟨(D,0), ⟨hD.le,le_rfl⟩, by simp⟩
  ρ := level
  bounds p := p.property.1
  ray p s := collapse D (projIcc 0 D hD.le s, label p)
  north p := by apply Subtype.ext; simp [collapse]
  south p := by apply Subtype.ext; simp [collapse]
  through p := by rw [projIcc_of_mem hD.le (show level p ∈ Icc 0 D from p.property.1)]; exact collapse_label p
  coordinate p s hs := by rw [projIcc_of_mem hD.le hs]; rfl

end Nontrivial

/-! ## The profile and a collar of the equator -/

structure Schedule where
  k : ℝ
  scale : ℝ
  rate : ℝ
  start : ℝ
  c : ℝ
  hk : 0 < k
  ha : 0 < scale
  hα : 0 < rate
  ht : 0 < start
  hc : 0 ≤ c
  hc' : c < 1
  gap : k * scale * finish rate start < 1 / 2

namespace Schedule
variable (b : Schedule)

def L : ℝ := π / b.k
def T : ℝ := finish b.rate b.start
def t : ℝ → ℝ := Sine.q b.k b.scale
def w : ℝ → ℝ := Sine.w (Blend.F b.c) b.k b.scale
def u (s : ℝ) : ℝ := clock b.rate b.start (b.t s)

/-- The clock is stopped at 1 on the first branch and remains there
on the second, including the second pole. -/
def index (s : ℝ) : ℝ := if s ≤ b.L/2 then min 1 (b.u s) else 1

theorem length_pos : 0 < b.L := div_pos pi_pos b.hk

theorem T_pos : 0 < b.T := b.ht.trans (finish_gt_start b.hα b.ht)

theorem smooth_t : ContDiff ℝ ∞ b.t :=
  (contDiff_const.mul contDiff_id).sin.div_const _

theorem smooth_w : ContDiff ℝ ∞ b.w := Sine.smooth (Blend.smooth_F _) _ _

theorem w_reverse (s : ℝ) : b.w (b.L - s) = b.w s := Sine.reverse _ b.hk _ _

theorem t_pos (hs : s ∈ Ioo 0 b.L) : 0 < b.t s := Sine.q_pos b.hk b.ha hs.1 hs.2

theorem w_pos (hs : s ∈ Ioo 0 b.L) : 0 < b.w s :=
  mul_pos b.ha (Blend.F_pos b.hc b.hc' (b.t_pos hs))

theorem smooth_u (hs : s ∈ Ioo 0 b.L) : ContDiffAt ℝ ∞ b.u s :=
  contDiffAt_const.mul ((b.smooth_t.contDiffAt.div_const b.start).log
    (div_pos (b.t_pos hs) b.ht).ne')

theorem late (hs : b.T ≤ b.t s) : 1 ≤ b.u s := by
  rw [← clock_finish b.hα b.ht]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos b.T_pos b.ht)
    (div_le_div_of_nonneg_right hs b.ht.le)) b.hα.le

theorem equator : b.T < b.t (b.L/2) := by
  have he : b.k * (b.L / 2) = π / 2 := by
    rw [L, ← mul_div_assoc, mul_div_cancel₀ _ b.hk.ne']
  rw [t, Sine.q, he, sin_pi_div_two, lt_div_iff₀ (mul_pos b.hk b.ha), mul_comm]
  exact b.gap.trans (by norm_num)

/-- An open collar and the whole second branch, as a single open set. -/
def finalRegion : Set ℝ := {s | b.T < b.t s ∨ b.L/2 < s}

theorem final_open : IsOpen b.finalRegion :=
  (isOpen_lt continuous_const b.smooth_t.continuous).union
    (isOpen_lt continuous_const continuous_id)

theorem second {s : ℝ} (hs : b.L/2 ≤ s) : s ∈ b.finalRegion := by
  rcases hs.eq_or_lt with h|h
  · subst s; exact .inl b.equator
  exact .inr h

theorem collar : b.finalRegion ∈ 𝓝 (b.L/2) := b.final_open.mem_nhds (b.second le_rfl)

theorem frozen (hs : s ∈ b.finalRegion) : b.index s = 1 := by
  unfold index
  split
  next hl => exact min_eq_left (b.late (hs.resolve_right (not_lt.mpr hl)).le)
  · rfl

theorem start_region : {s | s < b.L/2 ∧ b.t s < b.start} ∈ 𝓝 (0 : ℝ) := by
  apply ((isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt b.smooth_t.continuous continuous_const)).mem_nhds
  exact ⟨half_pos b.length_pos, by simpa [t,Sine.q] using b.ht⟩

theorem early (hs : s ∈ Ioo 0 b.L) (he : s ≤ b.L/2) (ht : b.t s ≤ b.start) :
    b.index s ≤ 0 := by
  rw [index, if_pos he]
  exact (min_le_right _ _).trans (clock_nonpos b.hα b.ht (b.t_pos hs) ht)

end Schedule

/-! ## Joint smoothness of the full tensor, including the seam -/

abbrev Bilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- A smoothly extended path of positive angular forms. The endpoint
conditions only evaluate the forms on vectors tangent to the sphere. -/
structure Angular (m : Mark E) where
  h : ℝ → E → Bilin E
  smooth : ∀ u x, ‖x‖ = 1 → ContDiffAt ℝ ∞ (Function.uncurry h) (u,x)
  before : ∀ u, u ≤ 0 → h u = h 0
  after : ∀ u, 1 ≤ u → h u = h 1
  first : ∀ x X Y, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 → h 0 x X Y = ⟪X,Y⟫
  last : ∀ x X Y, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 →
    h 1 x X Y = ⟪fderiv ℝ m.σ x X, fderiv ℝ m.σ x Y⟫
  positive : ∀ u x X, ‖x‖ = 1 → ⟪x,X⟫ = 0 → X ≠ 0 → 0 < h u x X X
  symmetric : ∀ u x X Y, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 →
    h u x X Y = h u x Y X

namespace Angular
variable {m : Mark E} (g : Angular m) (b : Schedule) {x : E}

def slice (z : ℝ × E) : Bilin E := g.h (b.index z.1) z.2

theorem uncapped (hs : s ≤ b.L/2) (x : E) : g.slice b (s,x) = g.h (b.u s) x := by
  simp only [slice, Schedule.index, if_pos hs]
  rcases le_total 1 (b.u s) with h|h
  · rw [min_eq_left h, g.after _ h]
  · rw [min_eq_right h]

theorem smooth_slice (hs : s ∈ Ioo 0 b.L) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (g.slice b) (s,x) := by
  by_cases he : s < b.L/2
  · have hu : ContDiffAt ℝ ∞ (fun z : ℝ × E => (b.u z.1,z.2)) (s,x) :=
      ((b.smooth_u hs).comp (s,x) contDiffAt_fst).prodMk contDiffAt_snd
    refine ((g.smooth _ _ hx).comp (s,x) (f := fun z : ℝ × E => (b.u z.1,z.2)) hu
      ).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds he)] with z hz
    exact g.uncapped b (le_of_lt hz) z.2
  · have hc : ContDiffAt ℝ ∞ (fun z : ℝ × E => ((1 : ℝ),z.2)) (s,x) :=
      contDiffAt_const.prodMk contDiffAt_snd
    refine ((g.smooth _ _ hx).comp (s,x) (f := fun z : ℝ × E => ((1 : ℝ),z.2)) hc
      ).congr_of_eventuallyEq ?_
    have hmem := b.final_open.mem_nhds (b.second (le_of_not_gt he))
    filter_upwards [continuous_fst.continuousAt.eventually hmem] with z hz
    simp only [slice, b.frozen hz, Function.comp_apply, Function.uncurry]

def tensor (z V W : ℝ × E) : ℝ :=
  V.1 * W.1 + b.w z.1 ^ 2 * g.slice b z V.2 W.2

theorem smooth_tensor (hs : s ∈ Ioo 0 b.L) (hx : ‖x‖ = 1) (V W : ℝ × E) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × E) × (ℝ × E) × (ℝ × E) =>
      g.tensor b p.1 p.2.1 p.2.2) ((s,x),V,W) := by
  have h := (g.smooth_slice b hs hx).comp ((s,x),V,W) contDiffAt_fst
  exact (contDiffAt_snd.fst.fst.mul contDiffAt_snd.snd.fst).add
    (((b.smooth_w.contDiffAt.comp _ contDiffAt_fst.fst).pow 2).mul
      ((h.clm_apply contDiffAt_snd.fst.snd).clm_apply contDiffAt_snd.snd.snd))

theorem tensor_pos (hs : s ∈ Ioo 0 b.L) (hx : ‖x‖ = 1) {V : ℝ × E}
    (ht : ⟪x,V.2⟫ = 0) (hv : V ≠ 0) : 0 < g.tensor b (s,x) V V := by
  change 0 < V.1 * V.1 + b.w s ^ 2 * g.h (b.index s) x V.2 V.2
  by_cases h : V.2 = 0
  · have hl : V.1 ≠ 0 := fun e => hv (Prod.ext e h)
    simpa [h, ← sq] using sq_pos_of_ne_zero hl
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
    (mul_pos (sq_pos_of_pos (b.w_pos hs)) (g.positive _ _ _ hx ht h))

theorem tensor_symmetric (s : ℝ) (hx : ‖x‖ = 1) {V W : ℝ × E}
    (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    g.tensor b (s,x) V W = g.tensor b (s,x) W V := by
  simp only [tensor, slice, g.symmetric _ _ _ _ hx hv hw, mul_comm V.1 W.1]

/-- The actual collar coordinate change, with both radii measured inwards. -/
def turnPolar (m : Mark E) (D : ℝ) (z : ℝ × E) : ℝ × E := (D-z.1,m.σ z.2)

theorem turnPolar_deriv (m : Mark E) (D s : ℝ) (hx : ‖x‖ = 1) (V : ℝ × E) :
    fderiv ℝ (turnPolar m D) (s,x) V = (-V.1, fderiv ℝ m.σ x V.2) := by
  have hd := hasFDerivAt_id (𝕜 := ℝ) (s,x)
  have hm := ((m.smooth_σ _ hx).differentiableAt (by simp)).hasFDerivAt
  have h := ((hasFDerivAt_const D (s,x)).sub hd.fst).prodMk (hm.comp (s,x) hd.snd)
  have hh := DFunLike.congr_fun h.fderiv V
  change fderiv ℝ (turnPolar m D) (s,x) V = ((0:ℝ) - V.1, fderiv ℝ m.σ x V.2) at hh
  simpa only [zero_sub] using hh

def round (b : Schedule) (z V W : ℝ × E) : ℝ :=
  V.1 * W.1 + b.w z.1 ^ 2 * ⟪V.2,W.2⟫

theorem initial (hs : s ∈ Ioo 0 b.L) (he : s ≤ b.L/2) (ht : b.t s ≤ b.start)
    (hx : ‖x‖ = 1) {V W : ℝ × E} (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    g.tensor b (s,x) V W = round b (s,x) V W := by
  simp only [tensor, round, slice, g.before _ (b.early hs he ht), g.first _ _ _ hx hv hw]

/-- Pullback by the *differential* of the marked polar transition
on an open collar, continuing throughout the second hemisphere. -/
theorem match_collar (hs : s ∈ b.finalRegion) (hx : ‖x‖ = 1) {V W : ℝ × E}
    (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    g.tensor b (s,x) V W =
      round b (turnPolar m b.L (s,x))
        (fderiv ℝ (turnPolar m b.L) (s,x) V)
        (fderiv ℝ (turnPolar m b.L) (s,x) W) := by
  rw [turnPolar_deriv m _ _ hx, turnPolar_deriv m _ _ hx]
  simp only [tensor, round, turnPolar, slice, b.frozen hs, g.last _ _ _ hx hv hw,
    b.w_reverse, neg_mul_neg]

/-- The first and second inward round descriptions are exactly the
Cartesian pole model in the sine radius. -/
theorem pole_model (hs : cos (b.k*s) ≠ 0) (hx : ‖x‖ = 1) {V W : ℝ × E}
    (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    round b (s,x) V W =
      PoleChart.metric b.c b.k b.scale (PoleChart.x b.k s • x)
        (PoleChart.vel b.k s x V.1 V.2) (PoleChart.vel b.k s x W.1 W.2) :=
  (PoleChart.polar _ b.hk b.ha hs hx hv hw V.1 W.1).symm

/-- Radial evaluation and angular nonnegativity on the open cylinder. -/
theorem speed (s : ℝ) (hx : ‖x‖ = 1) {V : ℝ × E} (hv : ⟪x,V.2⟫ = 0) :
    ∃ q : ℝ, 0 ≤ q ∧ g.tensor b (s,x) V V = V.1^2 + q := by
  refine ⟨b.w s ^ 2 * g.h (b.index s) x V.2 V.2, mul_nonneg (sq_nonneg _) ?_, ?_⟩
  · by_cases h : V.2 = 0
    · simp [h]
    exact (g.positive _ _ _ hx hv h).le
  · rw [sq]; rfl

theorem meridian (s : ℝ) (x : E) (r : ℝ) : g.tensor b (s,x) (r,0) (r,0) = r^2 := by
  simp [tensor, sq]

end Angular
/-! ## Tangents in the two polar coordinates -/

theorem tangent_curve {x X : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) :
    ∃ f : ℝ → E, f 0 = x ∧ HasDerivAt f X 0 ∧ ∀ᶠ t in 𝓝 0, ‖f t‖ = 1 := by
  let g : ℝ → E := fun t => x + t • X
  have he : g 0 = x := by simp [g]
  have hd : HasDerivAt g X 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add x)
  have hn : HasDerivAt (fun t => ‖g t‖) 0 0 := by
    have hq := hd.norm_sq.sqrt (by simp [he,hx])
    simpa [he,hx,hX,Real.sqrt_sq (norm_nonneg _)] using hq
  refine ⟨fun t => dir (g t), by simp [dir,he,hx], ?_, ?_⟩
  · simpa [dir,he,hx] using ((hn.inv (by simp [he,hx])).fun_smul hd)
  · exact (hd.continuousAt.eventually_ne (show g 0 ≠ 0 from
      norm_ne_zero_iff.mp (by rw [he,hx]; exact one_ne_zero))).mono fun _ ht => norm_dir ht

theorem Mark.tangent (m : Mark E) {x X : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) :
    ⟪m.σ x, fderiv ℝ m.σ x X⟫ = 0 := by
  obtain ⟨f,he,hd,hn⟩ := tangent_curve hx hX
  have hm := ((m.smooth_σ (f 0) (by rw [he,hx])).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hc : (fun t => (1 : ℝ)) =ᶠ[𝓝 (0:ℝ)] (fun t => ‖(m.σ ∘ f) t‖ ^ 2) := by
    filter_upwards [hn] with t ht
    rw [Function.comp_apply, m.norm_σ _ ht, one_pow]
  have hh := (hm.norm_sq.congr_of_eventuallyEq hc).unique (hasDerivAt_const _ _)
  simp only [Function.comp_apply, he] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

/-- The transition on Cartesian tangent vectors follows by differentiating
along a unit angular curve and a radial curve in the overlap. -/
theorem changeDisk_derivative (m : Mark E) {x X : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0)
    (hs : s ∈ Ioo 0 D) (v : ℝ) :
    fderiv ℝ (changeDisk D m) (s • x) (v • x + s • X) =
      (-v) • m.σ x + (D-s) • fderiv ℝ m.σ x X := by
  obtain ⟨f,he,hd,hn⟩ := tangent_curve hx hX
  let r (t : ℝ) := s + v*t
  have hr : r 0 = s := by simp [r]
  have hrd : HasDerivAt r v 0 := by
    simpa [r] using (((hasDerivAt_id' (0:ℝ)).const_mul v).const_add s)
  have hrn : ‖r 0 • f 0‖ = s := by
    rw [hr, he, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hx, mul_one]
  have h := ((smooth_changeDisk m (x := r 0 • f 0) (hrn.symm ▸ hs.1) (hrn.symm ▸ hs.2)
    ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hrd.fun_smul hd)
  have hm := ((m.smooth_σ (f 0) (by rw [he,hx])).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (hrd.const_sub D).fun_smul hm
  have hc : (fun t => (D-r t) • (m.σ ∘ f) t) =ᶠ[𝓝 (0:ℝ)]
      (changeDisk D m ∘ fun t => r t • f t) := by
    have hmem : Ioo 0 D ∈ 𝓝 (r 0) := hr.symm ▸ Ioo_mem_nhds hs.1 hs.2
    filter_upwards [hn,hrd.continuousAt.eventually hmem] with t ht hrt
    have hl : 0 < r t := hrt.1
    have hu : 0 < D - r t := sub_pos.mpr hrt.2
    simp only [Function.comp_apply, changeDisk, norm_smul, Real.norm_eq_abs,
      abs_of_pos hl, ht, mul_one, smul_smul, cone_ray m (mul_pos hu hl).le ht]
    rw [mul_comm (D - r t), inv_mul_cancel_left₀ hl.ne']
  have heq := (h.congr_of_eventuallyEq hc).unique hh
  simpa only [Function.comp_apply, hr, he, add_comm] using heq

namespace Angular
variable {m : Mark E} (g : Angular m) (b : Schedule) {x : E}

/-- The actual northern expression in the Cartesian sine coordinate. -/
theorem initial_cartesian (hs : s ∈ Ioo 0 b.L) (he : s ≤ b.L/2)
    (ht : b.t s ≤ b.start) (hc : cos (b.k*s) ≠ 0) (hx : ‖x‖ = 1) {V W : ℝ × E}
    (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    g.tensor b (s,x) V W =
      PoleChart.metric b.c b.k b.scale (PoleChart.x b.k s • x)
        (PoleChart.vel b.k s x V.1 V.2) (PoleChart.vel b.k s x W.1 W.2) :=
  (g.initial b hs he ht hx hv hw).trans (pole_model b hc hx hv hw)

/-- In the second Cartesian pole chart, the radial velocity changes sign
and the angular velocities are pushed forward by the derivative of σ. -/
theorem final_cartesian (hs : s ∈ b.finalRegion) (hc : cos (b.k*(b.L-s)) ≠ 0)
    (hx : ‖x‖ = 1) {V W : ℝ × E} (hv : ⟪x,V.2⟫ = 0) (hw : ⟪x,W.2⟫ = 0) :
    g.tensor b (s,x) V W =
      PoleChart.metric b.c b.k b.scale (PoleChart.x b.k (b.L-s) • m.σ x)
        (PoleChart.vel b.k (b.L-s) (m.σ x) (-V.1) (fderiv ℝ m.σ x V.2))
        (PoleChart.vel b.k (b.L-s) (m.σ x) (-W.1) (fderiv ℝ m.σ x W.2)) := by
  rw [g.match_collar b hs hx hv hw, turnPolar_deriv m _ _ hx, turnPolar_deriv m _ _ hx]
  exact pole_model b hc (m.norm_σ _ hx) (m.tangent hx hv) (m.tangent hx hw)

end Angular

/-! ## The two closed disks give the same marked quotient -/

abbrev HalfBall (E : Type*) [NormedAddCommGroup E] (D : ℝ) :=
  Metric.closedBall (0:E) (D/2)

omit [InnerProductSpace ℝ E] in
theorem half_bound (X : HalfBall E D) : ‖X.val‖ ≤ D/2 :=
  mem_closedBall_zero_iff.mp X.property

def glue (hD : 0 < D) (m : Mark E) : HalfBall E D ⊕ HalfBall E D → Double E D :=
  Sum.elim (fun X => disk hD X.val) (fun Y => flip m.symm (disk hD Y.val))

theorem disk_continuous (hD : 0 < D) : Continuous (disk hD : E → Double E D) := by
  have hm : Continuous (fun x : E => min ‖x‖ D) := continuous_norm.min continuous_const
  exact (hm.prodMk ((continuous_const.sub hm).smul continuous_id)).subtype_mk
    (fun x => (disk hD x).property)

theorem glue_continuous (hD : 0 < D) (m : Mark E) : Continuous (glue hD m) :=
  continuous_sum_dom.mpr ⟨(disk_continuous hD).comp continuous_subtype_val,
    (continuous_flip m.symm).comp ((disk_continuous hD).comp continuous_subtype_val)⟩

theorem glue_surjective (hD : 0 < D) (m : Mark E) : Function.Surjective (glue hD m) := by
  intro p
  rcases le_total (level p) (D/2) with h|h
  · have ht := h.trans_lt (half_lt_self hD)
    have hn : ‖fromNorth p‖ ≤ D/2 := (norm_fromNorth p ht).trans_le h
    exact ⟨.inl ⟨fromNorth p,mem_closedBall_zero_iff.mpr hn⟩, (north E hD).left_inv ht⟩
  · have ht : level (flip m p) < D := sub_lt_self _ ((half_pos hD).trans_le h)
    have hn : ‖fromNorth (flip m p)‖ ≤ D/2 :=
      (norm_fromNorth _ ht).trans_le (show D - level p ≤ D/2 by linarith)
    exact ⟨.inr ⟨fromNorth (flip m p),mem_closedBall_zero_iff.mpr hn⟩,
      (south hD m).left_inv ((south_mem hD m p).mpr ((half_pos hD).trans_le h))⟩

theorem glue_quotient [FiniteDimensional ℝ E] (hD : 0 < D) (m : Mark E) :
    IsQuotientMap (glue hD m) :=
  (glue_continuous hD m).isClosedMap.isQuotientMap (glue_continuous hD m) (glue_surjective hD m)

theorem disk_injections (hD : 0 < D) (m : Mark E) :
    Function.Injective (glue hD m ∘ Sum.inl) ∧ Function.Injective (glue hD m ∘ Sum.inr) := by
  have hi (e : OpenPartialHomeomorph (Double E D) E) (ht : ∀ X : HalfBall E D, X.val ∈ e.target) :
      Function.Injective (fun X : HalfBall E D => e.symm X.val) := by
    intro X Y h
    have he := congrArg e h
    simpa only [e.right_inv (ht X), e.right_inv (ht Y), Subtype.val_inj] using he
  exact ⟨hi (north E hD) (fun X => (half_bound X).trans_lt (half_lt_self hD)),
    hi (south hD m) (fun X => (half_bound X).trans_lt (half_lt_self hD))⟩

theorem glue_iff (hD : 0 < D) (m : Mark E) (X Y : HalfBall E D) :
    glue hD m (.inl X) = glue hD m (.inr Y) ↔ ‖X.val‖ = D/2 ∧ Y.val = cone m X.val := by
  have hx := (half_bound X).trans_lt (half_lt_self hD)
  have hy := (half_bound Y).trans_lt (half_lt_self hD)
  have hc (he : ‖X.val‖ = D/2) :
      south hD m (disk hD X.val) = cone m X.val := by
    change fromNorth (flip m (disk hD X.val)) = _
    rw [cross_formula hD m hx,changeDisk,he,show D-D/2=D/2 by ring]
    have hs : cone m ((D/2) • X.val) = (D/2) • cone m X.val := by
      have hh := half_pos hD
      simp only [cone,dir,norm_smul,Real.norm_eq_abs,abs_of_pos hh,smul_smul,
        mul_inv_rev, mul_assoc, inv_mul_cancel₀ hh.ne',mul_one]
    rw [hs,inv_smul_smul₀ (half_pos hD).ne']
  change disk hD X.val = flip m.symm (disk hD Y.val) ↔ _
  constructor
  · intro he
    have hr := congrArg level he
    change (disk hD X.val).val.1 = D - (disk hD Y.val).val.1 at hr
    rw [disk_val hD hx,disk_val hD hy] at hr
    dsimp at hr
    have hx' : ‖X.val‖ = D/2 := by linarith [half_bound X,half_bound Y]
    refine ⟨hx',?_⟩
    rw [← hc hx',he]
    exact ((south hD m).right_inv (x := Y.val) hy).symm
  · rintro ⟨hx',hy'⟩
    have hs : disk hD X.val ∈ (south hD m).source := by
      rw [south_mem,level,disk_val hD hx]
      exact hx'.symm ▸ half_pos hD
    exact ((south hD m).left_inv hs).symm.trans
      (congrArg (south hD m).symm ((hc hx').trans hy'.symm))

theorem glue_mark (hD : 0 < D) (m : Mark E) (X Y : HalfBall E D)
    {x y : E} (hx : ‖x‖ = 1) (hX : X.val = (D/2) • x) (hY : Y.val = (D/2) • y) :
    glue hD m (.inl X) = glue hD m (.inr Y) ↔ y = m.σ x := by
  have hr := half_pos hD
  rw [glue_iff, hX, hY, cone_ray m hr.le hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, hx, mul_one, and_iff_right rfl]
  exact (smul_right_injective E hr.ne').eq_iff

#print axioms manifold
#print axioms quotient
#print axioms collapse_eq
#print axioms compact
#print axioms seam
#print axioms polar
#print axioms glue_quotient
#print axioms disk_injections
#print axioms glue_iff
#print axioms glue_mark
#print axioms Schedule.collar
#print axioms Angular.smooth_tensor
#print axioms Angular.tensor_pos
#print axioms Angular.match_collar
#print axioms Angular.meridian
#print axioms Mark.tangent
#print axioms changeDisk_derivative
#print axioms Angular.initial_cartesian
#print axioms Angular.final_cartesian

/-! ## Compatibility of Cartesian coefficients on the whole overlap -/

theorem split_cartesian {x : E} (hx : ‖x‖ = 1) (hs : 0 < s) (U : E) :
    ∃ (a : ℝ) (X : E), ⟪x,X⟫ = 0 ∧ U = a • x + s • X := by
  refine ⟨⟪x,U⟫, s⁻¹ • (U - ⟪x,U⟫ • x), ?_, ?_⟩
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, one_pow, mul_one, sub_self, mul_zero]
  · rw [smul_inv_smul₀ hs.ne', add_sub_cancel]

theorem changeDisk_ray (m : Mark E) (hs : s ∈ Ioo 0 D) {x : E} (hx : ‖x‖ = 1) :
    changeDisk D m (s • x) = (D-s) • m.σ x := by
  have hp := sub_pos.mpr hs.2
  rw [changeDisk, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hx, mul_one, smul_smul,
    cone_ray m (mul_pos hp hs.1).le hx, smul_smul, mul_comm (D-s), inv_mul_cancel_left₀ hs.1.ne']

namespace Angular
variable {m : Mark E} (g : Angular m) (b : Schedule)

def NorthFormula (N : E → Bilin E) : Prop :=
  ∀ s ∈ Ioo 0 b.L, ∀ x : E, ‖x‖ = 1 → ∀ (a d : ℝ) (X Y : E),
    ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 →
    N (s • x) (a • x + s • X) (d • x + s • Y) = g.tensor b (s,x) (a,X) (d,Y)

def SouthFormula (S : E → Bilin E) : Prop :=
  ∀ r ∈ Ioo 0 b.L, ∀ y : E, ‖y‖ = 1 → ∀ (a d : ℝ) (X Y : E),
    ⟪y,X⟫ = 0 → ⟪y,Y⟫ = 0 →
    S (r • y) (a • y + r • X) (d • y + r • Y) =
      g.tensor b (b.L-r,m.τ y) (-a,fderiv ℝ m.τ y X) (-d,fderiv ℝ m.τ y Y)

theorem cartesian_compatibility {N S : E → Bilin E}
    (hn : g.NorthFormula b N) (hs : g.SouthFormula b S)
    (z : E) (hz : ‖z‖ ∈ Ioo 0 b.L) (u v : E) :
    S z u v = N (changeDisk b.L m.symm z)
      (fderiv ℝ (changeDisk b.L m.symm) z u) (fderiv ℝ (changeDisk b.L m.symm) z v) := by
  let r := ‖z‖
  let y := dir z
  have hy : ‖y‖ = 1 := norm_dir (norm_pos_iff.mp hz.1)
  have he : z = r • y := (smul_inv_smul₀ hz.1.ne' z).symm
  have hr : r ∈ Ioo 0 b.L := hz
  have ht : b.L-r ∈ Ioo 0 b.L := ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  obtain ⟨a,X,hX,hU⟩ := split_cartesian hy hr.1 u
  obtain ⟨d,Y,hY,hV⟩ := split_cartesian hy hr.1 v
  rw [he, hU, hV, hs r hr y hy a d X Y hX hY, changeDisk_ray m.symm hr hy,
    changeDisk_derivative m.symm hy hX hr, changeDisk_derivative m.symm hy hY hr]
  exact (hn _ ht _ (m.norm_τ _ hy) _ _ _ _ (m.symm.tangent hy hX) (m.symm.tangent hy hY)).symm

end Angular

#print axioms Angular.cartesian_compatibility

end Diameter.MarkedDouble
