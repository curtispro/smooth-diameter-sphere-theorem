import Formal.MarkedDouble
import Formal.Routes
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Diameter in the intrinsic Riemannian metric

Here the distance is Mathlib's infimum of lengths of all C¹ paths. The only
metric coefficient needed away from the poles is g(∂s,v) = ds(v). The
meridians are C¹ on the closed interval, while the radial coordinate need
only be continuous at the poles. No geodesic minimality is assumed.
-/
open Bundle Set MeasureTheory Manifold Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace Diameter.IntrinsicDiameter

/-- Extend an upper bound on an open interval to either endpoint. -/
private lemma bound_closed {a b x : ℝ} {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ u ∈ Ioo a b, f u ≤ C)
    (hx : x ∈ Icc a b) : f x ≤ C := by
  rw [← closure_Ioo hab.ne] at hf hx
  have hs : f '' Ioo a b ⊆ Iic C := by
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  exact closure_minimal hs isClosed_Iic (hf.image_closure (mem_image_of_mem _ hx))

/-- Only lengths on strictly interior intervals avoiding the poles are
needed to bound the endpoint displacement, even for infinitely many visits. -/
private lemma passage_bound {r : ℝ → ℝ} {L : ℝ} {C : ℝ≥0∞}
    (hc : ContinuousOn r (Icc 0 1)) (hr : ∀ t ∈ Icc (0:ℝ) 1, r t ∈ Icc 0 L)
    (h : ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      (∀ t ∈ Icc u v, r t ∈ Ioo 0 L) → ‖r v - r u‖ₑ ≤ C) :
    ENNReal.ofReal (r 1 - r 0) ≤ C := by
  obtain ⟨a,b,ha,hab,hb,hra,hrb,hoff⟩ := Routes.interior_passage hc hr
  refine (ENNReal.ofReal_le_ofReal (show r 1 - r 0 ≤ |r b - r a| from
    (sub_le_sub hrb hra).trans (le_abs_self _))).trans ?_
  rw [← Real.enorm_eq_ofReal_abs]
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hcab := hc.mono (Icc_subset_Icc ha hb)
  apply bound_closed (f := fun v => ‖r v - r a‖ₑ) hab
    (hcab.sub continuousOn_const).enorm _ (right_mem_Icc.mpr hab.le)
  intro v hv
  have hcav := hcab.mono (Icc_subset_Icc le_rfl hv.2.le)
  apply bound_closed (f := fun u => ‖r v - r u‖ₑ) hv.1
    (continuousOn_const.sub hcav).enorm _ (left_mem_Icc.mpr hv.1.le)
  intro u hu
  exact h u v (ha.trans_lt hu.1) hu.2 (hv.2.trans_le hb) fun t ht =>
    hoff t ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {P : Routes.Polar M}

/-- In a polar product metric ds² + gₛ, the last field is the row indexed by s.
No regularity of the choice of a meridian *as a function of x* is needed. -/
structure Realizes (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (P : Routes.Polar M) : Prop where
  radial : Continuous P.ρ
  regular : ∀ x, P.ρ x ∈ Ioo 0 P.L → ContMDiffAt I 𝓘(ℝ) 1 P.ρ x
  rays : ∀ x, ContMDiffOn 𝓘(ℝ) I 1 (P.ray x) (Icc 0 P.L)
  row : ∀ x s, s ∈ Ioo 0 P.L → ∀ v : TangentSpace I (P.ray x s),
    (mfderiv I 𝓘(ℝ) P.ρ (P.ray x s) v : ℝ) =
      inner ℝ (mfderiv 𝓘(ℝ) I (P.ray x) s 1) v

namespace Realizes

variable (G : Realizes I P)
include G

/-- Differentiate the identity s(ray(s)) = s in the open cylinder. -/
theorem unit_tangent (x : M) {s : ℝ} (hs : s ∈ Ioo 0 P.L) :
    ‖mfderiv 𝓘(ℝ) I (P.ray x) s 1‖ = 1 := by
  have he : P.ρ ∘ P.ray x =ᶠ[𝓝 s] id :=
    eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht => P.coordinate x t ht
  have hr := G.regular (P.ray x s) (by rw [P.coordinate x s ⟨hs.1.le,hs.2.le⟩]; exact hs)
  have hg := (G.rays x).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp s (hr.mdifferentiableAt le_rfl) (hg.mdifferentiableAt le_rfl),
    mfderiv_id] at hd
  have h1 : (mfderiv I 𝓘(ℝ) P.ρ (P.ray x s)
      (mfderiv 𝓘(ℝ) I (P.ray x) s 1) : ℝ) = 1 := congr($hd 1)
  rw [norm_eq_sqrt_real_inner, ← G.row x s hs, h1, Real.sqrt_one]

/-- The dual norm bound is a consequence of the coefficient identity. -/
theorem radial_norm (x : M) (hx : P.ρ x ∈ Ioo 0 P.L) (v : TangentSpace I x) :
    ENNReal.ofReal |(mfderiv I 𝓘(ℝ) P.ρ x v : ℝ)| ≤ ‖v‖ₑ := by
  suffices h : ∀ y : M, ∀ s ∈ Ioo 0 P.L, ∀ w : TangentSpace I (P.ray y s),
      ENNReal.ofReal |(mfderiv I 𝓘(ℝ) P.ρ (P.ray y s) w : ℝ)| ≤ ‖w‖ₑ by
    have hh := h x (P.ρ x) hx
    rw [P.through] at hh
    exact hh v
  intro y s hs w
  rw [G.row y s hs, ← ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [G.unit_tangent y hs, one_mul])

/-- The integral estimate on any compact subinterval in the regular region.
The two endpoints of the subinterval lie in the interior of the parameter
domain, so ordinary manifold differentials apply even at these endpoints. -/
theorem interior_length {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hoff : ∀ t ∈ Icc u v, P.ρ (γ t) ∈ Ioo 0 P.L) :
    ‖P.ρ (γ v) - P.ρ (γ u)‖ₑ ≤ pathELength I γ u v := by
  have hg (t : ℝ) (ht : t ∈ Icc u v) : ContMDiffAt 𝓘(ℝ) I 1 γ t :=
    hγ.contMDiffAt (Icc_mem_nhds (hu.trans_le ht.1) (ht.2.trans_lt hv))
  have hc : ContDiffOn ℝ 1 (P.ρ ∘ γ) (Icc u v) := fun t ht =>
    ((G.regular _ (hoff t ht)).comp t (hg t ht)).contDiffAt.contDiffWithinAt
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc huv.le).trans
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hc' := mfderiv_comp t ((G.regular _ (hoff t ht)).mdifferentiableAt le_rfl)
    ((hg t ht).mdifferentiableAt le_rfl)
  rw [mfderiv_eq_fderiv] at hc'
  rw [Real.enorm_eq_ofReal_abs, ← fderiv_deriv, hc']
  exact G.radial_norm _ (hoff t ht) _

/-- All C¹ paths are included. Their speeds are computed from the metric
on the tangent bundle, with no extension or splitting assumed. -/
theorem length_lower {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) :
    ENNReal.ofReal (P.ρ (γ 1) - P.ρ (γ 0)) ≤ pathELength I γ 0 1 := by
  apply passage_bound (r := P.ρ ∘ γ) (G.radial.comp_continuousOn hγ.continuousOn)
    (fun t _ => P.bounds (γ t))
  intro u v hu huv hv hoff
  exact (G.interior_length hγ hu huv hv hoff).trans (pathELength_mono hu.le hv.le)

/-- Lower bound on Mathlib's infimum of C¹ path lengths. -/
theorem signed_distance (x y : M) :
    ENNReal.ofReal (P.ρ y - P.ρ x) ≤ riemannianEDist I x y := by
  by_contra! hlt
  obtain ⟨γ,hx,hy,hγ,hshort⟩ := exists_lt_of_riemannianEDist_lt hlt
  have h := G.length_lower hγ
  rw [hx,hy] at h
  exact hshort.not_ge h

theorem distance_lower (x y : M) :
    ENNReal.ofReal |P.ρ x - P.ρ y| ≤ riemannianEDist I x y := by
  rcases le_total (P.ρ x) (P.ρ y) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact G.signed_distance x y
  · rw [abs_of_nonneg (sub_nonneg.mpr h), riemannianEDist_comm]
    exact G.signed_distance y x

/-- Displacement in either orientation, for every closed parameter interval. -/
theorem length_bound {a b : ℝ} {γ : ℝ → M} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ENNReal.ofReal |P.ρ (γ a) - P.ρ (γ b)| ≤ pathELength I γ a b :=
  (G.distance_lower _ _).trans (riemannianEDist_le_pathELength hγ rfl rfl hab)

/-- Integration on an open interval ignores velocities assigned by the
extension of a meridian past either pole. -/
theorem meridian_length (x : M) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ P.L) :
    pathELength I (P.ray x) a b = ENNReal.ofReal (b - a) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ = ∫⁻ _ : ℝ in Ioo a b, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [← ofReal_norm_eq_enorm, G.unit_tangent x ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩,
        ENNReal.ofReal_one]
    _ = _ := by simp [Real.volume_Ioo]

/-- Every subarc of every meridian is minimizing, including those whose
endpoints are poles. -/
theorem meridian_distance (x : M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P.L) :
    riemannianEDist I (P.ray x a) (P.ray x b) = ENNReal.ofReal (b - a) := by
  have hγ := (G.rays x).mono (Icc_subset_Icc ha hb)
  refine le_antisymm ((riemannianEDist_le_pathELength hγ rfl rfl hab).trans_eq
    (G.meridian_length x ha hb)) ?_
  have h := G.signed_distance (P.ray x a) (P.ray x b)
  rwa [P.coordinate x a ⟨ha,hab.trans hb⟩, P.coordinate x b ⟨ha.trans hab,hb⟩] at h

theorem north_distance (x : M) : riemannianEDist I x P.N = ENNReal.ofReal (P.ρ x) := by
  have h := G.meridian_distance x le_rfl (P.bounds x).1 (P.bounds x).2
  rwa [P.north, P.through, sub_zero, riemannianEDist_comm] at h

theorem south_distance (x : M) :
    riemannianEDist I x P.S = ENNReal.ofReal (P.L - P.ρ x) := by
  have h := G.meridian_distance x (P.bounds x).1 (P.bounds x).2 le_rfl
  rwa [P.south, P.through] at h

theorem finite (x y : M) : riemannianEDist I x y ≠ ⊤ := by
  have h : riemannianEDist I x y ≤ riemannianEDist I x P.N + riemannianEDist I P.N y :=
    riemannianEDist_triangle
  rw [G.north_distance, riemannianEDist_comm (x := P.N), G.north_distance] at h
  exact (h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)).ne

section Metric

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T3Space M]

/-- The continuous Riemannian metric induces a genuine, finite metric on M,
compatible with the original topology. -/
def metric : MetricSpace M :=
  letI := EmetricSpace.ofRiemannianMetric I M
  EMetricSpace.toMetricSpace G.finite

theorem dist_eq (x y : M) :
    letI := G.metric
    ENNReal.ofReal (dist x y) = riemannianEDist I x y := by
  letI := G.metric
  exact (edist_dist x y).symm

theorem north_dist (x : M) :
    letI := G.metric
    dist x P.N = P.ρ x := by
  letI := G.metric
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (P.bounds x).1).mp
    ((G.dist_eq x P.N).trans (G.north_distance x))

theorem south_dist (x : M) :
    letI := G.metric
    dist x P.S = P.L - P.ρ x := by
  letI := G.metric
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (sub_nonneg.mpr (P.bounds x).2)).mp
    ((G.dist_eq x P.S).trans (G.south_distance x))

theorem diameter :
    letI := G.metric
    Metric.diam (Set.univ : Set M) = P.L := by
  letI := G.metric
  have hL := (P.bounds P.N).1.trans (P.bounds P.N).2
  apply Assembly.diameter_from_poles P.N P.S P.ρ P.L
  · simpa [P.north] using P.coordinate P.N 0 ⟨le_rfl,hL⟩
  · simpa [P.south] using P.coordinate P.S P.L ⟨hL,le_rfl⟩
  · intro x y
    apply (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
    rw [G.dist_eq]
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (G.distance_lower x y)
  · exact fun x => (G.north_dist x).le
  · exact fun x => (G.south_dist x).le

end Metric
end Realizes

#print axioms Realizes.length_lower
#print axioms Realizes.meridian_distance
#print axioms Realizes.diameter


section Blocks
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A chart with coefficients ds² + Q(dθ,dθ). The angular coefficient
can incorporate any warping and can vary in both coordinates. The angular
map need only be defined correctly near the point in question. -/
def Block (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : M → ℝ) (x : M) (θ : M → W) : Prop :=
  ContMDiffAt I 𝓘(ℝ) 1 ρ x ∧ MDifferentiableAt I 𝓘(ℝ,W) θ x ∧
  ∃ Q : W →L[ℝ] W →L[ℝ] ℝ, ∀ u v : TangentSpace I x,
    inner ℝ u v =
      (HMul.hMul (α := ℝ) (β := ℝ) (mfderiv I 𝓘(ℝ) ρ x u) (mfderiv I 𝓘(ℝ) ρ x v)) +
      Q (mfderiv I 𝓘(ℝ,W) θ x u) (mfderiv I 𝓘(ℝ,W) θ x v)

theorem Block.row {ρ : M → ℝ} {θ : M → W} {γ : ℝ → M} {s : ℝ} {c : W}
    (B : Block I W ρ (γ s) θ) (hγ : ContMDiffAt 𝓘(ℝ) I 1 γ s)
    (hr : ρ ∘ γ =ᶠ[𝓝 s] id) (hθ : θ ∘ γ =ᶠ[𝓝 s] fun _ => c)
    (v : TangentSpace I (γ s)) :
    (mfderiv I 𝓘(ℝ) ρ (γ s) v : ℝ) = inner ℝ (mfderiv 𝓘(ℝ) I γ s 1) v := by
  obtain ⟨hr',hθ',Q,hQ⟩ := B
  have dr := hr.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp s (hr'.mdifferentiableAt le_rfl) (hγ.mdifferentiableAt le_rfl),
      mfderiv_id] at dr
  have dθ := hθ.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp s hθ' (hγ.mdifferentiableAt le_rfl), mfderiv_const] at dθ
  have h1 : (mfderiv I 𝓘(ℝ) ρ (γ s) (mfderiv 𝓘(ℝ) I γ s 1) : ℝ) = 1 :=
    congr($dr 1)
  have h0 : (mfderiv I 𝓘(ℝ,W) θ (γ s) (mfderiv 𝓘(ℝ) I γ s 1) : W) = 0 :=
    congr($dθ 1)
  rw [hQ, h1, h0, one_mul, map_zero, ContinuousLinearMap.zero_apply, add_zero]

/-- Local chart tests suffice even when no angular chart contains an
entire meridian or an entire latitude. -/
theorem of_blocks (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hc : Continuous P.ρ)
    (hg : ∀ x, ContMDiffOn 𝓘(ℝ) I 1 (P.ray x) (Icc 0 P.L))
    (hb : ∀ x s, s ∈ Ioo 0 P.L → ∃ (θ : M → W) (c : W),
      Block I W P.ρ (P.ray x s) θ ∧ θ ∘ P.ray x =ᶠ[𝓝 s] fun _ => c) :
    Realizes I P := by
  refine ⟨hc,?_,hg,?_⟩
  · intro x hx
    obtain ⟨θ,_,B,_⟩ := hb x (P.ρ x) hx
    rw [P.through] at B
    exact B.1
  · intro x s hs v
    obtain ⟨θ,c,B,hθ⟩ := hb x s hs
    exact B.row ((hg x).contMDiffAt (Icc_mem_nhds hs.1 hs.2))
      (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht => P.coordinate x t ht) hθ v
end Blocks

section Double
open MarkedDouble IsManifold
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
  {D : ℝ}

local notation "I₀" => 𝓘(ℝ,V)

/-- In the two charts each meridian is a straight line with the appropriate
label. The clipping in the definition outside the closed interval is harmless. -/
theorem ray_smooth (hD : 0 < D) (m : Mark V) (p : Double V D) :
    letI := charts hD m
    ContMDiffOn 𝓘(ℝ) I₀ 1 ((polar V hD).ray p) (Icc 0 D) := by
  letI := charts hD m
  letI := manifold hD m
  intro s hs
  let γ := (polar V hD).ray p
  have hγ (t : ℝ) (ht : t ∈ Icc 0 D) :
      γ t = collapse D (⟨t,ht⟩,label p) := by
    change collapse D (projIcc 0 D hD.le t, label p) = _
    rw [projIcc_of_mem hD.le ht]
  by_cases h : s < D
  · let e := north V hD
    have he : e ∈ atlas V (Double V D) := Or.inl rfl
    let l := fun t : ℝ => t • (label p).val
    have hl : ContDiff ℝ 1 l := by unfold l; fun_prop
    have hm : l s ∈ e.target := by
      change ‖s • (label p).val‖ < D
      rwa [norm_smul, unit_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hc : ContMDiffAt I₀ I₀ 1 e.symm (l s) :=
      contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) hm
    have heq (t : ℝ) (ht : t ∈ Icc 0 D) (ht' : t < D) : γ t = (e.symm ∘ l) t := by
      rw [hγ t ht, Function.comp_apply]
      change _ = e.symm (t • (label p).val)
      rw [← north_label hD ⟨t,ht⟩ ht' (label p)]
      exact (e.left_inv (show t < D from ht')).symm
    apply (hc.comp s hl.contDiffAt.contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h)] with t ht ht'
      exact heq t ht ht'
    · exact heq s hs h
  · have hs' := hD.trans_le (le_of_not_gt h)
    let e := south hD m
    have he : e ∈ atlas V (Double V D) := Or.inr rfl
    let l := fun t : ℝ => (D-t) • m.σ (label p).val
    have hl : ContDiff ℝ 1 l := by unfold l; fun_prop
    have hm : l s ∈ e.target := by
      change ‖(D-s) • m.σ (label p).val‖ < D
      rw [norm_smul, m.norm_σ _ (unit_norm _), mul_one, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact sub_lt_self _ hs'
    have hc : ContMDiffAt I₀ I₀ 1 e.symm (l s) :=
      contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) hm
    have heq (t : ℝ) (ht : t ∈ Icc 0 D) (ht' : 0 < t) : γ t = (e.symm ∘ l) t := by
      rw [hγ t ht, Function.comp_apply]
      change _ = e.symm ((D-t) • m.σ (label p).val)
      rw [← south_label hD m ⟨t,ht⟩ ht' (label p)]
      exact (e.left_inv ((south_mem hD m (collapse D (⟨t,ht⟩, label p))).mpr ht')).symm
    apply (hc.comp s hl.contDiffAt.contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hs')] with t ht ht'
      exact heq t ht ht'
    · exact heq s hs hs'

/-- The ambient unit vector in the first label. -/
def angular (p : Double V D) := dir (fromNorth p)

omit [Nontrivial V] in
theorem coordinates (hD : 0 < D) (m : Mark V) (p : Double V D) (hp : level p ∈ Ioo 0 D) :
    letI := charts hD m
    ContMDiffAt I₀ 𝓘(ℝ) 1 level p ∧ ContMDiffAt I₀ I₀ 1 angular p := by
  letI := charts hD m
  letI := manifold hD m
  have he : north V hD ∈ atlas V (Double V D) := Or.inl rfl
  have hc : ContMDiffAt I₀ I₀ 1 fromNorth p :=
    contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas he) hp.2
  have hn : 0 < ‖fromNorth p‖ := (norm_fromNorth p hp.2).symm ▸ hp.1
  have hs : ContDiffAt ℝ 1 (fun y : V => ‖y‖) (fromNorth p) :=
    contDiffAt_id.norm ℝ (norm_pos_iff.mp hn)
  have hd : ContDiffAt ℝ 1 dir (fromNorth p) := (hs.inv hn.ne').smul contDiffAt_id
  refine ⟨(hs.contMDiffAt.comp p hc).congr_of_eventuallyEq ?_, hd.contMDiffAt.comp p hc⟩
  exact (continuous_level.continuousAt.eventually (gt_mem_nhds hp.2)).mono
    fun q hq => (norm_fromNorth q hq).symm

omit [Nontrivial V] in
theorem angular_collapse (hD : 0 < D) {t : ℝ} (ht : t ∈ Ioo 0 D) (x : UnitSphere V) :
    angular (collapse D (⟨t,⟨ht.1.le,ht.2.le⟩⟩,x)) = x.val := by
  unfold angular dir
  rw [norm_fromNorth _ ht.2]
  change t⁻¹ • north V hD (collapse D (⟨t,⟨ht.1.le,ht.2.le⟩⟩,x)) = _
  rw [north_label hD _ ht.2]
  exact inv_smul_smul₀ ht.1.ne' _

theorem angular_ray (hD : 0 < D) (p : Double V D) {s : ℝ} (hs : s ∈ Ioo 0 D) :
    angular ∘ (polar V hD).ray p =ᶠ[𝓝 s] fun _ => (label p).val := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  change angular (collapse D (projIcc 0 D hD.le t, label p)) = _
  rw [projIcc_of_mem hD.le (show t ∈ Icc 0 D from ⟨ht.1.le,ht.2.le⟩)]
  exact angular_collapse hD ht (label p)

/-- On the marked double, the only geometric input is a continuous
Riemannian metric whose tensor on the punctured cylinder has the indicated
block form in the first label. Here Q may contain the entire angular
factor w(s)² h(s,x). In particular it can be written in the pulled-back
angular label on the second hemisphere. No pole formula is assumed. -/
theorem marked_diameter [FiniteDimensional ℝ V] (hD : 0 < D) (m : Mark V) :
    letI := charts hD m
    letI := manifold hD m
    letI := MarkedDouble.compact (E := V) D
    ∀ [_B : RiemannianBundle (fun x : Double V D => TangentSpace I₀ x)]
      [_C : IsContinuousRiemannianBundle V (fun x : Double V D => TangentSpace I₀ x)],
    (∀ p : Double V D, level p ∈ Ioo 0 D → ∃ Q : V →L[ℝ] V →L[ℝ] ℝ,
      ∀ u v : TangentSpace I₀ p, inner ℝ u v =
        (HMul.hMul (α := ℝ) (β := ℝ) (mfderiv I₀ 𝓘(ℝ) level p u)
          (mfderiv I₀ 𝓘(ℝ) level p v)) +
        Q (mfderiv I₀ I₀ angular p u) (mfderiv I₀ I₀ angular p v)) →
    ∃ G : Realizes I₀ (polar V hD),
      letI := G.metric
      Metric.diam (Set.univ : Set (Double V D)) = D := by
  letI := charts hD m
  letI := manifold hD m
  letI := MarkedDouble.compact (E := V) D
  intro B C h
  have G : Realizes I₀ (polar V hD) := by
    apply of_blocks V continuous_level (ray_smooth hD m)
    intro p s hs
    refine ⟨angular, (label p).val, ?_, angular_ray hD p hs⟩
    let q := (polar V hD).ray p s
    have hq : level q ∈ Ioo 0 D := by
      change (polar V hD).ρ ((polar V hD).ray p s) ∈ _
      rw [(polar V hD).coordinate p s ⟨hs.1.le, hs.2.le⟩]
      exact hs
    obtain ⟨hr,hθ⟩ := coordinates hD m q hq
    exact ⟨hr,hθ.mdifferentiableAt le_rfl,h q hq⟩
  exact ⟨G,G.diameter⟩

/-- Specialization to the tensor and the time schedule of Proposition 2.
It remains to endow the tangent bundle with this continuous metric. -/
theorem scheduled_diameter [FiniteDimensional ℝ V] (m : Mark V) (g : Angular m)
    (b : Schedule) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI := MarkedDouble.compact (E := V) b.L
    ∀ [_B : RiemannianBundle (fun x : Double V b.L => TangentSpace I₀ x)]
      [_C : IsContinuousRiemannianBundle V (fun x : Double V b.L => TangentSpace I₀ x)],
    (∀ p : Double V b.L, level p ∈ Ioo 0 b.L → ∀ u v : TangentSpace I₀ p,
      inner ℝ u v = g.tensor b (level p, angular p)
        (mfderiv I₀ 𝓘(ℝ) level p u, mfderiv I₀ I₀ angular p u)
        (mfderiv I₀ 𝓘(ℝ) level p v, mfderiv I₀ I₀ angular p v)) →
    ∃ G : Realizes I₀ (polar V b.length_pos),
      letI := G.metric
      Metric.diam (Set.univ : Set (Double V b.L)) = Real.pi / b.k := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := V) b.L
  intro B C h
  apply marked_diameter b.length_pos m
  intro p hp
  refine ⟨b.w (level p) ^ 2 • g.slice b (level p, angular p), ?_⟩
  intro u v
  rw [h p hp u v, Angular.tensor]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

#print axioms marked_diameter
#print axioms scheduled_diameter
end Double
end Diameter.IntrinsicDiameter
