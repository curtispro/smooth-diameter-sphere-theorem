import Formal.MetricRealization
import Formal.PolePullback

/-!
# Explicit smooth disks from an angular path and a schedule

The north coefficients split Cartesian velocities into radial and angular
parts. The south coefficients are obtained by the marked transition. Near
the centers both simplify to the same smooth rotational pullback.
-/

open Set Filter Topology Real Bundle Manifold
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Diameter.ExplicitDisk
open MarkedDouble MetricRealization IntrinsicDiameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Mark E} (g : Angular m) (b : Schedule) {z x X : E} {s : ℝ}

def radial (z : E) : E →L[ℝ] ℝ := innerSL ℝ (dir z)

def angularPart (z : E) : E →L[ℝ] E :=
  ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E - (radial z).smulRight (dir z))

def pull (q : Bilin E) (A : E →L[ℝ] E) : Bilin E :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp (q.comp A)

lemma pull_apply (q : Bilin E) (A : E →L[ℝ] E) (u v : E) :
    pull q A u v = q (A u) (A v) := rfl

set_option maxHeartbeats 800000 in
lemma smooth_pull {q : E → Bilin E} {A : E → E →L[ℝ] E}
    (hq : ContDiffAt ℝ ∞ q z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y => pull (q y) (A y)) z :=
  by
    have hl : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ E E ℝ).flip (A y)) z :=
      contDiffAt_const.clm_apply hA
    exact hl.clm_comp (hq.clm_comp hA)

def N (z : E) : Bilin E :=
  if ‖z‖ = 0 then innerSL ℝ else
    (radial z).smulRight (radial z) +
      b.w ‖z‖ ^ 2 • pull (g.slice b (‖z‖,dir z)) (angularPart z)

def S (z : E) : Bilin E :=
  if ‖z‖ = 0 then innerSL ℝ else
    pull (N g b (changeDisk b.L m.symm z)) (fderiv ℝ (changeDisk b.L m.symm) z)

theorem split (hs : 0 < s) (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) (a : ℝ) :
    radial (s • x) (a • x + s • X) = a ∧
    angularPart (s • x) (a • x + s • X) = X := by
  have hd : dir (s • x) = x := by
    rw [dir, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hx, mul_one, inv_smul_smul₀ hs.ne']
  have hr : radial (s • x) (a • x + s • X) = a := by
    change ⟪dir (s • x), a • x + s • X⟫ = a
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hX,
      real_inner_self_eq_norm_sq, hx, one_pow, mul_one, mul_zero, add_zero]
  refine ⟨hr, ?_⟩
  rw [angularPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hr, hd,
    norm_smul, Real.norm_eq_abs, abs_of_pos hs, hx, mul_one, add_sub_cancel_left,
    inv_smul_smul₀ hs.ne']

theorem north_formula : g.NorthFormula b (N g b) := by
  intro s hs x hx a d X Y hX hY
  have hn : ‖s • x‖ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hx, mul_one]
  have hd : dir (s • x) = x := by rw [dir, hn, inv_smul_smul₀ hs.1.ne']
  obtain ⟨h₁,h₂⟩ := split hs.1 hx hX a
  obtain ⟨h₃,h₄⟩ := split hs.1 hx hY d
  rw [N, if_neg (hn.symm ▸ hs.1.ne'), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, pull_apply, h₁,h₂,h₃,h₄,hn,hd]
  rfl

theorem south_formula : g.SouthFormula b (S g b) := by
  intro r hr y hy a d X Y hX hY
  have hn : ‖r • y‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hy, mul_one]
  rw [S, if_neg (hn.symm ▸ hr.1.ne'), pull_apply, changeDisk_ray m.symm hr hy,
    changeDisk_derivative m.symm hy hX hr, changeDisk_derivative m.symm hy hY hr]
  exact north_formula g b _ ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩ _
    (m.norm_τ _ hy) _ _ _ _ (m.symm.tangent hy hX) (m.symm.tangent hy hY)

theorem north_regular (hz : ‖z‖ ∈ Ioo 0 b.L) : ContDiffAt ℝ ∞ (N g b) z := by
  have he := norm_pos_iff.mp hz.1
  have hr : ContDiffAt ℝ ∞ (fun w : E => ‖w‖) z := contDiffAt_id.norm ℝ he
  have hi := hr.inv hz.1.ne'
  have hd : ContDiffAt ℝ ∞ dir z := hi.smul contDiffAt_id
  have hr' : ContDiffAt ℝ ∞ radial z := (innerSL ℝ).contDiff.contDiffAt.comp z hd
  have ha : ContDiffAt ℝ ∞ angularPart z :=
    hi.smul (contDiffAt_const.sub (hr'.smulRight hd))
  have hw := (b.smooth_w.contDiffAt.comp z hr).pow 2
  have hq := (g.smooth_slice b hz (norm_dir he)).comp z (hr.prodMk hd)
  refine ((hr'.smulRight hr').add (hw.smul (smooth_pull hq ha))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds he] with y hy
  exact if_neg (norm_ne_zero_iff.mpr hy)

lemma norm_change (m : Mark E) (hz : ‖z‖ ∈ Ioo 0 b.L) :
    ‖changeDisk b.L m z‖ ∈ Ioo 0 b.L := by
  have hx := norm_dir (norm_pos_iff.mp hz.1)
  have he : ‖z‖ • dir z = z := smul_inv_smul₀ hz.1.ne' _
  have hn := changeDisk_ray m hz hx
  rw [he] at hn
  rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz.2), m.norm_σ _ hx, mul_one]
  exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩

theorem south_regular (hz : ‖z‖ ∈ Ioo 0 b.L) : ContDiffAt ℝ ∞ (S g b) z := by
  have hc := smooth_changeDisk m.symm hz.1 hz.2
  refine (smooth_pull ((north_regular g b (norm_change b m.symm hz)).comp z hc)
    (hc.fderiv_right (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (norm_pos_iff.mp hz.1)] with y hy
  exact if_neg (norm_ne_zero_iff.mpr hy)

/-- On tangent vectors, the two ambient derivatives are inverse. -/
lemma tangent_inverse (m : Mark E) (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) :
    fderiv ℝ m.σ (m.τ x) (fderiv ℝ m.τ x X) = X := by
  obtain ⟨f,he,hd,hn⟩ := tangent_curve hx hX
  have hτ := ((m.smooth_τ (f 0) (by rw [he,hx])).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hσ := ((m.smooth_σ ((m.τ ∘ f) 0) (m.norm_τ _ (by rw [he,hx]))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hτ
  have hh : f =ᶠ[𝓝 0] m.σ ∘ m.τ ∘ f := hn.mono fun _ ht => (m.right _ ht).symm
  simpa only [Function.comp_apply, he] using (hσ.congr_of_eventuallyEq hh).unique hd

lemma north_good (hz : ‖z‖ < b.L) (u v : E) :
    N g b z u v = N g b z v u ∧ (u ≠ 0 → 0 < N g b z u u) := by
  by_cases h : z = 0
  · subst z
    rw [N, if_pos norm_zero]
    exact ⟨real_inner_comm _ _, fun hu => real_inner_self_pos.mpr hu⟩
  have hr : ‖z‖ ∈ Ioo 0 b.L := ⟨norm_pos_iff.mpr h,hz⟩
  have hx := norm_dir h
  obtain ⟨a,X,hX,hu⟩ := split_cartesian hx hr.1 u
  obtain ⟨d,Y,hY,hv⟩ := split_cartesian hx hr.1 v
  have hn := north_formula g b _ hr _ hx
  rw [show ‖z‖ • dir z = z from smul_inv_smul₀ hr.1.ne' z] at hn
  rw [hu,hv,hn a d X Y hX hY,hn d a Y X hY hX, hn a a X X hX hX]
  refine ⟨g.tensor_symmetric b _ hx hX hY, fun hne => g.tensor_pos b hr hx hX ?_⟩
  intro h0
  have ha : a = 0 := congrArg Prod.fst h0
  have h' : X = 0 := congrArg Prod.snd h0
  exact hne (by simp [ha,h'])

lemma south_good (hz : ‖z‖ < b.L) (u v : E) :
    S g b z u v = S g b z v u ∧ (u ≠ 0 → 0 < S g b z u u) := by
  by_cases h : z = 0
  · subst z
    rw [S, if_pos norm_zero]
    exact ⟨real_inner_comm _ _, fun hu => real_inner_self_pos.mpr hu⟩
  have hr : ‖z‖ ∈ Ioo 0 b.L := ⟨norm_pos_iff.mpr h,hz⟩
  have ht : b.L - ‖z‖ ∈ Ioo 0 b.L := ⟨sub_pos.mpr hz,sub_lt_self _ hr.1⟩
  have hx := norm_dir h
  obtain ⟨a,X,hX,hu⟩ := split_cartesian hx hr.1 u
  obtain ⟨d,Y,hY,hv⟩ := split_cartesian hx hr.1 v
  have hn := south_formula g b _ hr _ hx
  rw [show ‖z‖ • dir z = z from smul_inv_smul₀ hr.1.ne' z] at hn
  rw [hu,hv,hn a d X Y hX hY,hn d a Y X hY hX, hn a a X X hX hX]
  have hy := m.norm_τ _ hx
  have hU := m.symm.tangent hx hX
  have hV := m.symm.tangent hx hY
  refine ⟨g.tensor_symmetric b _ hy hU hV, fun hne => g.tensor_pos b ht hy hU ?_⟩
  intro h0
  have ha : -a = 0 := congrArg Prod.fst h0
  have h' : fderiv ℝ m.τ (dir z) X = 0 := congrArg Prod.snd h0
  have hx' := tangent_inverse m hx hX
  rw [h',map_zero] at hx'
  exact hne (by simp [neg_eq_zero.mp ha,hx'.symm])

/-- In the last round region, pullback by the inverse marking cancels
the marked endpoint, including its differential. -/
lemma south_round (hr : s ∈ Ioo 0 b.L) (he : s ≤ b.L/2) (hx : ‖x‖ = 1)
    {Y : E} (hX : ⟪x,X⟫ = 0) (hY : ⟪x,Y⟫ = 0) (a d : ℝ) :
    S g b (s • x) (a • x + s • X) (d • x + s • Y) = a*d + b.w s ^ 2 * ⟪X,Y⟫ := by
  have ht : b.L - s ∈ b.finalRegion := b.second (by linarith)
  rw [south_formula g b s hr x hx a d X Y hX hY, Angular.tensor]
  simp only [Angular.slice, b.frozen ht, b.w_reverse, neg_mul_neg]
  rw [g.last (m.τ x) (fderiv ℝ m.τ x X) (fderiv ℝ m.τ x Y) (m.norm_τ _ hx)
    (m.symm.tangent hx hX) (m.symm.tangent hx hY), tangent_inverse m hx hX,
    tangent_inverse m hx hY]

lemma north_round (hr : s ∈ Ioo 0 b.L) (he : s ≤ b.L/2) (ht : b.t s ≤ b.start)
    (hx : ‖x‖ = 1) {Y : E} (hX : ⟪x,X⟫ = 0) (hY : ⟪x,Y⟫ = 0) (a d : ℝ) :
    N g b (s • x) (a • x + s • X) (d • x + s • Y) = a*d + b.w s ^ 2 * ⟪X,Y⟫ := by
  rw [north_formula g b s hr x hx a d X Y hX hY, g.initial b hr he ht hx hX hY]
  rfl

lemma centers {q : E → Bilin E} (h0 : q 0 = innerSL ℝ)
    (hq : ∀ s : ℝ, 0 < s → Real.cos (b.k*s) ≠ 0 →
      ∀ x X Y : E, ‖x‖ = 1 → ⟪x,X⟫ = 0 → ⟪x,Y⟫ = 0 → ∀ a d : ℝ,
        q (s • x) (a • x + s • X) (d • x + s • Y) = a*d + b.w s ^ 2 * ⟪X,Y⟫) :
    N g b =ᶠ[𝓝 0] q ∧ S g b =ᶠ[𝓝 0] q := by
  have h₁ : ∀ᶠ z : E in 𝓝 0, ‖z‖ < b.L/2 ∧ b.t ‖z‖ < b.start := by
    have h : Tendsto (fun z : E => ‖z‖) (𝓝 0) (𝓝 0) := by simpa using
      (continuous_norm.continuousAt (x := (0:E))).tendsto
    exact h.eventually b.start_region
  have hc' : Continuous (fun z : E => Real.cos (b.k * ‖z‖)) := by fun_prop
  have h₂ : ∀ᶠ z : E in 𝓝 0, Real.cos (b.k * ‖z‖) ≠ 0 :=
    hc'.continuousAt.eventually_ne (by simp)
  suffices h : ∀ᶠ z in 𝓝 (0:E), N g b z = q z ∧ S g b z = q z from
    ⟨h.mono fun _ e => e.1, h.mono fun _ e => e.2⟩
  filter_upwards [h₁,h₂] with z hz hc
  by_cases h : z = 0
  · subst z
    simp [N,S,h0]
  have hr : ‖z‖ ∈ Ioo 0 b.L := ⟨norm_pos_iff.mpr h,hz.1.trans (half_lt_self b.length_pos)⟩
  have hx := norm_dir h
  have he : ‖z‖ • dir z = z := smul_inv_smul₀ hr.1.ne' z
  have hh (u v : E) : N g b z u v = q z u v ∧ S g b z u v = q z u v := by
    obtain ⟨a,X,hX,hu⟩ := split_cartesian hx hr.1 u
    obtain ⟨d,Y,hY,hv⟩ := split_cartesian hx hr.1 v
    have hn := north_round g b hr hz.1.le hz.2.le hx hX hY a d
    have hs := south_round g b hr hz.1.le hx hX hY a d
    have hp := hq _ hr.1 hc _ _ _ hx hX hY a d
    rw [he,←hu,←hv] at hn hs hp
    exact ⟨hn.trans hp.symm,hs.trans hp.symm⟩
  constructor
  · ext u v; exact (hh u v).1
  · ext u v; exact (hh u v).2

/-- The entire metric germ at either pole, expressed in the inward
arclength chart, is the smooth pullback of the sine-coordinate metric. -/
theorem polar_germs :
    N g b =ᶠ[𝓝 0] PolePullback.form b ∧ S g b =ᶠ[𝓝 0] PolePullback.form b :=
  centers g b (PolePullback.zero b)
    (fun _ hs hc _ _ _ hx hX hY => PolePullback.polar b hs hc hx hX hY)

theorem north_smooth (z : E) (hz : ‖z‖ < b.L) : ContDiffAt ℝ ∞ (N g b) z := by
  by_cases h : z = 0
  · subst z
    exact (PolePullback.smooth b).congr_of_eventuallyEq (polar_germs g b).1
  · exact north_regular g b ⟨norm_pos_iff.mpr h,hz⟩

theorem south_smooth (z : E) (hz : ‖z‖ < b.L) : ContDiffAt ℝ ∞ (S g b) z := by
  by_cases h : z = 0
  · subst z
    exact (PolePullback.smooth b).congr_of_eventuallyEq (polar_germs g b).2
  · exact south_regular g b ⟨norm_pos_iff.mpr h,hz⟩

def northDisk : Disk E b.L where
  form := N g b
  cont z hz := (north_smooth g b z hz).continuousAt
  symm _ hz u v := (north_good g b hz u v).1
  pos _ hz u := (north_good g b hz u u).2

def southDisk : Disk E b.L where
  form := S g b
  cont z hz := (south_smooth g b z hz).continuousAt
  symm _ hz u v := (south_good g b hz u v).1
  pos _ hz u := (south_good g b hz u u).2

def pair : Pair m b.L :=
  assemble g b (northDisk g b) (southDisk g b) (north_formula g b) (south_formula g b)

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A global smooth metric on the marked double, constructed from the
angular path and schedule without additional metric data. -/
def metric :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E
      (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
  (pair g b).smoothMetric b.length_pos (north_smooth g b) (south_smooth g b)

/-- The constructed metric has the full prescribed tensor in polar
coordinates, evaluated on arbitrary actual tangent vectors. -/
theorem metric_polar (p : Double E b.L) (hp : level p ∈ Ioo 0 b.L) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    ∀ u v : TangentSpace 𝓘(ℝ,E) p,
      (metric g b).inner p u v = g.tensor b (level p, angular p)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p u)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p v) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  intro u v
  obtain ⟨hu,hu'⟩ := polar_derivatives m b.length_pos p hp u
  obtain ⟨hv,hv'⟩ := polar_derivatives m b.length_pos p hp v
  have hz := norm_fromNorth p hp.2
  have hx : ‖angular p‖ = 1 := norm_dir (norm_pos_iff.mp (hz.symm ▸ hp.1))
  have he : level p • angular p = fromNorth p := by
    unfold angular dir
    rw [hz, smul_inv_smul₀ hp.1.ne']
  have h := north_formula g b _ hp (angular p) hx
    (evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u))
    (evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p v)) _ _ hu hv
  rw [he, ← hu', ← hv'] at h
  have hw : (metric g b).inner p u v = N g b (fromNorth p) u v := by
    change (pair g b).preferred b.length_pos p u v = _
    rw [Pair.preferred, if_pos hp.2]
    rfl
  exact hw.trans h

/-- Intrinsic diameter in the smooth metric built above. -/
theorem realization :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI := MarkedDouble.compact (E := E) b.L
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
      ⟨(metric g b).toRiemannianMetric⟩
    ∃ G : Realizes 𝓘(ℝ,E) (polar E b.length_pos),
      letI := G.metric
      Metric.diam (Set.univ : Set (Double E b.L)) = Real.pi / b.k :=
  disk_diameter g b (northDisk g b) (southDisk g b) (north_formula g b) (south_formula g b)

/-- The actual metric space induced by the constructed Riemannian metric. -/
def geometry : MetricSpace (Double E b.L) :=
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := E) b.L
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨(metric g b).toRiemannianMetric⟩
  (realization g b).choose.metric

theorem intrinsic :
    letI := geometry g b
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
      ⟨(metric g b).toRiemannianMetric⟩
    IsRiemannianManifold 𝓘(ℝ,E) (Double E b.L) := by
  letI := geometry g b
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨(metric g b).toRiemannianMetric⟩
  exact ⟨fun _ _ => rfl⟩

theorem pole_distances (p : Double E b.L) :
    letI := geometry g b
    dist p (polar E b.length_pos).N = level p ∧
    dist p (polar E b.length_pos).S = b.L - level p := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := E) b.L
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨(metric g b).toRiemannianMetric⟩
  exact ⟨(realization g b).choose.north_dist p,(realization g b).choose.south_dist p⟩

/-- Diameter with no hypotheses on Cartesian coefficients, the metric,
its distance, or the class of curves used in the distance calculation. -/
theorem diameter :
    letI := geometry g b
    Metric.diam (Set.univ : Set (Double E b.L)) = Real.pi / b.k :=
  (realization g b).choose_spec

#print axioms metric_polar
#print axioms polar_germs
#print axioms intrinsic
#print axioms pole_distances
#print axioms metric
#print axioms diameter
end Diameter.ExplicitDisk
