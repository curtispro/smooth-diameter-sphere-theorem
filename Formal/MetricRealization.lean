import Formal.IntrinsicDiameter

/-!
# From disk coefficients to the intrinsic metric on the marked double

Tangent vectors in Mathlib are represented in the preferred chart at
their base point. We verify that the coefficients in a fixed nearby
chart are continuous, including across the change of preferred chart.
-/

open Set Filter Topology Bundle Bornology Manifold ContinuousLinearMap
open scoped ContDiff
noncomputable section
namespace Diameter.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- Positivity on a finite-dimensional unit sphere controls the open
unit ellipsoid in the original topology. -/
theorem bounded [FiniteDimensional ℝ E] [Nontrivial E] (q : Form E)
    (hp : ∀ v, v ≠ 0 → 0 < q v v) :
    IsVonNBounded ℝ {v : E | q v v < 1} := by
  have hc : Continuous (fun v : E => q v v) := by fun_prop
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hz' := mem_sphere_zero_iff_norm.mp hz
  have hpos := hp z (by intro h; simp [h] at hz')
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨Real.sqrt (1 / q z z), ?_⟩
  intro v hv
  by_cases h : v = 0
  · rw [h, norm_zero]; exact Real.sqrt_nonneg _
  have h1 := MarkedDouble.norm_dir h
  have he : q v v = ‖v‖^2 * q (MarkedDouble.dir v) (MarkedDouble.dir v) := by
    have h2 : ‖v‖ • MarkedDouble.dir v = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) v
    conv_lhs => rw [← h2]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left (hm (mem_sphere_zero_iff_norm.mpr h1))
    (sq_nonneg ‖v‖)).trans (he.ge.trans (le_of_lt hv))

section Coordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
local notation "T" => TangentSpace 𝓘(ℝ,E)

/-- Coefficients in the preferred chart give a continuous bilinear
section if in each fixed chart they agree locally with continuous data. -/
theorem continuous_inner (q : M → Form E)
    (hc : ∀ x, ∃ g : M → Form E, ContinuousAt g x ∧
      ∀ᶠ y in 𝓝 x, ∀ u v : E, g y u v =
        q y (tangentCoordChange 𝓘(ℝ,E) x y y u) (tangentCoordChange 𝓘(ℝ,E) x y y v)) :
    Continuous (fun x : M => TotalSpace.mk' (Form E) (E := fun y => T y →L[ℝ] T y →L[ℝ] ℝ)
      x (q x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g,hg,h⟩ := hc x
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, hg.congr ?_⟩
  filter_upwards [h, (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hxy
  have h' : y ∈ (trivializationAt E T x).baseSet := hxy
  ext u v
  rw [inCoordinates_apply_eq₂ h' h' (Set.mem_univ _)]
  have he (w : E) : (trivializationAt E T x).symm y w =
      tangentCoordChange 𝓘(ℝ,E) x y y w := by
    rw [← Trivialization.symmL_apply (R := ℝ), TangentBundle.symmL_trivializationAt_eq_core hxy]
    rfl
  simp [he,hy]
  rfl

lemma coord_formula (x y : M) : tangentCoordChange 𝓘(ℝ,E) x y y =
    fderiv ℝ (chartAt E y ∘ (chartAt E x).symm) (chartAt E x y) := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl
end Coordinates

open MarkedDouble
variable {D : ℝ} {m : Mark E}

/-- Cartesian coefficients, including the center of a disk. -/
structure Disk (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : ℝ) where
  form : E → Form E
  cont : ∀ z, ‖z‖ < D → ContinuousAt form z
  symm : ∀ z, ‖z‖ < D → ∀ u v, form z u v = form z v u
  pos : ∀ z, ‖z‖ < D → ∀ u, u ≠ 0 → 0 < form z u u

/-- The overlap is checked in just one direction, from south to north. -/
structure Pair (m : Mark E) (D : ℝ) where
  N : Disk E D
  S : Disk E D
  overlap : ∀ z, ‖z‖ ∈ Ioo 0 D → ∀ u v,
    S.form z u v = N.form (changeDisk D m.symm z)
      (fderiv ℝ (changeDisk D m.symm) z u) (fderiv ℝ (changeDisk D m.symm) z v)

namespace Pair
variable (A : Pair m D) (hD : 0 < D)

/-- Mathlib uses the north chart at every point but the south pole. -/
def preferred (p : Double E D) : Form E :=
  if level p < D then A.N.form (north E hD p) else A.S.form (south hD m p)

theorem symm (p : Double E D) (u v : E) : A.preferred hD p u v = A.preferred hD p v u := by
  unfold preferred
  split
  next hp => exact A.N.symm _ ((north E hD).map_source hp) u v
  next hp =>
    exact A.S.symm _ ((south hD m).map_source ((south_mem hD m p).mpr
      (hD.trans_le (le_of_not_gt hp)))) u v

theorem pos (p : Double E D) (u : E) (hu : u ≠ 0) : 0 < A.preferred hD p u u := by
  unfold preferred
  split
  next hp => exact A.N.pos _ ((north E hD).map_source hp) u hu
  next hp =>
    exact A.S.pos _ ((south hD m).map_source ((south_mem hD m p).mpr
      (hD.trans_le (le_of_not_gt hp)))) u hu

theorem fixed_chart (x : Double E D) :
    letI := charts hD m
    letI := manifold hD m
    ∃ g : Double E D → Form E,
      ((level x < D ∧ g = A.N.form ∘ north E hD) ∨
       (x ∈ (south hD m).source ∧ g = A.S.form ∘ south hD m)) ∧ ∀ᶠ y in 𝓝 x, ∀ u v : E, g y u v =
      A.preferred hD y (tangentCoordChange 𝓘(ℝ,E) x y y u)
        (tangentCoordChange 𝓘(ℝ,E) x y y v) := by
  letI := charts hD m
  letI := manifold hD m
  have same (y : Double E D) (he : chartAt E x = chartAt E y) (u : E) :
      tangentCoordChange 𝓘(ℝ,E) x y y u = u := by
    rw [coord_formula, he, ← coord_formula]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have nc (p : Double E D) (hp : level p < D) : chartAt E p = north E hD :=
    if_pos hp
  have sc (p : Double E D) (hp : ¬ level p < D) : chartAt E p = south hD m :=
    if_neg hp
  by_cases hx : level x < D
  · refine ⟨A.N.form ∘ north E hD,
      Or.inl ⟨hx,rfl⟩, ?_⟩
    filter_upwards [continuous_level.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    intro u v
    have he := same y ((nc x hx).trans (nc y hy).symm)
    rw [preferred, if_pos hy, he, he]
    rfl
  · have hs := (south_mem hD m x).mpr (hD.trans_le (le_of_not_gt hx))
    refine ⟨A.S.form ∘ south hD m,
      Or.inr ⟨hs,rfl⟩, ?_⟩
    filter_upwards [(south hD m).open_source.mem_nhds hs] with y hy
    intro u v
    by_cases h : level y < D
    · let z := south hD m y
      have hz : ‖z‖ < D := (south hD m).map_source hy
      have hn : ‖z‖ = D - level y := norm_fromNorth (flip m y) hy
      have hz' : 0 < ‖z‖ := by rw [hn]; exact sub_pos.mpr h
      have he : north E hD ∘ (south hD m).symm =ᶠ[𝓝 z] changeDisk D m.symm :=
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono
          fun w hw => cross_formula hD m.symm hw
      have hy' : north E hD y = changeDisk D m.symm z := by
        rw [← he.eq_of_nhds, Function.comp_apply, show z = south hD m y from rfl,
          (south hD m).left_inv hy]
      rw [preferred, if_pos h, coord_formula, sc x hx, nc y h, hy', he.fderiv_eq]
      exact A.overlap z ⟨hz',hz⟩ u v
    · have he := same y ((sc x hx).trans (sc y h).symm)
      rw [preferred, if_neg h, he, he]
      rfl

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The patched coefficient field is a Riemannian metric on the tangent bundle. -/
def metric :
    letI := charts hD m
    letI := manifold hD m
    ContinuousRiemannianMetric E (fun p : Double E D => TangentSpace 𝓘(ℝ,E) p) := by
  letI := charts hD m
  letI := manifold hD m
  exact {
    inner := A.preferred hD
    symm := A.symm hD
    pos := A.pos hD
    isVonNBounded := fun p => bounded (A.preferred hD p) (A.pos hD p)
    continuous := continuous_inner _ (by
      intro x
      obtain ⟨g,hg,h⟩ := A.fixed_chart hD x
      refine ⟨g,?_,h⟩
      rcases hg with ⟨hx,rfl⟩ | ⟨hs,rfl⟩
      · exact (A.N.cont _ ((north E hD).map_source hx)).comp ((north E hD).continuousAt hx)
      · exact (A.S.cont _ ((south hD m).map_source hs)).comp ((south hD m).continuousAt hs))
  }

/-- If the forms are smooth on both open disks, the same metric is smooth.
The proof works in a single fixed chart near each base point. -/
def smoothMetric
    (hn : ∀ z, ‖z‖ < D → ContDiffAt ℝ ∞ A.N.form z)
    (hs : ∀ z, ‖z‖ < D → ContDiffAt ℝ ∞ A.S.form z) :
    letI := charts hD m
    letI := manifold hD m
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun p : Double E D => TangentSpace 𝓘(ℝ,E) p) := by
  letI := charts hD m
  letI := manifold hD m
  refine { A.metric hD with contMDiff := ?_ }
  intro x
  change ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,Form E)) ∞
    (fun y : Double E D => TotalSpace.mk' (Form E)
      (E := fun p => TangentSpace 𝓘(ℝ,E) p →L[ℝ] TangentSpace 𝓘(ℝ,E) p →L[ℝ] ℝ)
      y (A.preferred hD y)) x
  rw [contMDiffAt_hom_bundle]
  obtain ⟨g,hg,h⟩ := A.fixed_chart hD x
  have hg' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Form E) ∞ g x := by
    rcases hg with ⟨hx,rfl⟩ | ⟨hx,rfl⟩
    · have he : north E hD ∈ atlas E (Double E D) := Or.inl rfl
      exact (hn _ ((north E hD).map_source hx)).contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx)
    · have he : south hD m ∈ atlas E (Double E D) := Or.inr rfl
      exact (hs _ ((south hD m).map_source hx)).contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx)
  refine ⟨contMDiffAt_id, hg'.congr_of_eventuallyEq ?_⟩
  filter_upwards [h, (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hxy
  have h' : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).baseSet := hxy
  ext u v
  rw [inCoordinates_apply_eq₂ h' h' (Set.mem_univ _)]
  have he (w : E) : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symm y w =
      tangentCoordChange 𝓘(ℝ,E) x y y w := by
    rw [← Trivialization.symmL_apply (R := ℝ), TangentBundle.symmL_trivializationAt_eq_core hxy]
    rfl
  simp [he,hy]
  rfl
#print axioms smoothMetric
end Pair

open IntrinsicDiameter
open scoped RealInnerProductSpace

theorem radial_derivatives (z u : E) (hz : z ≠ 0) :
    ⟪dir z,fderiv ℝ dir z u⟫ = 0 ∧
    u = fderiv ℝ (fun w : E => ‖w‖) z u • dir z + ‖z‖ • fderiv ℝ dir z u := by
  let l := fun t : ℝ => z + t • u
  have hl : HasDerivAt l u 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z)
  have he : l 0 = z := by simp [l]
  have hn : ContDiffAt ℝ 1 (fun w : E => ‖w‖) (l 0) :=
    contDiffAt_id.norm ℝ (by rwa [he])
  have hθ : ContDiffAt ℝ 1 dir (l 0) :=
    (hn.inv (norm_ne_zero_iff.mpr (by rwa [he]))).smul contDiffAt_id
  have dr := (hn.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hl
  have dθ := (hθ.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hl
  have ht : ∀ᶠ t in 𝓝 0, l t ≠ 0 :=
    hl.continuousAt.eventually (eventually_ne_nhds (by rwa [he]))
  have hc : (fun _ => (1 : ℝ)) =ᶠ[𝓝 (0:ℝ)] (fun t => ‖(dir ∘ l) t‖ ^ 2) := by
    filter_upwards [ht] with t h
    rw [Function.comp_apply, norm_dir h, one_pow]
  have hd : l =ᶠ[𝓝 (0:ℝ)] (fun t => ‖l t‖ • (dir ∘ l) t) :=
    ht.mono fun _ h => (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm
  have hh := (dθ.norm_sq.congr_of_eventuallyEq hc).unique (hasDerivAt_const _ _)
  have hl' := hl.unique ((dr.fun_smul dθ).congr_of_eventuallyEq hd)
  simp only [Function.comp_apply, he] at hh hl'
  exact ⟨(mul_eq_zero.mp hh).resolve_left two_ne_zero, hl'.trans (add_comm _ _)⟩

def evalR {t : ℝ} (v : TangentSpace 𝓘(ℝ) t) : ℝ := v

def evalE {x : E} (v : TangentSpace 𝓘(ℝ,E) x) : E := v

theorem polar_derivatives (m : Mark E) (hD : 0 < D) (p : Double E D)
    (hp : level p ∈ Ioo 0 D) :
    letI := charts hD m
    ∀ u : TangentSpace 𝓘(ℝ,E) p, ⟪angular p, evalE (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p u)⟫ = 0 ∧
      (u : E) = evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u) • angular p +
          level p • evalE (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p u) := by
  letI := charts hD m
  letI := manifold hD m
  have hn : chartAt E p = north E hD := if_pos hp.2
  have hfn : ⇑(extChartAt 𝓘(ℝ,E) p) = fromNorth := by
    change ⇑(chartAt E p) = fromNorth
    rw [hn]; rfl
  have hm : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) fromNorth p := by
    rw [← hfn]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
  intro u
  have hdu : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) fromNorth p u = (u : E) := by
    rw [← hfn, ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E p),
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source E p)]
    change tangentCoordChange 𝓘(ℝ,E) p p p u = u
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hnz : fromNorth p ≠ 0 := norm_pos_iff.mp (by rw [norm_fromNorth p hp.2]; exact hp.1)
  have hr : ContDiffAt ℝ 1 (fun w : E => ‖w‖) (fromNorth p) := contDiffAt_id.norm ℝ hnz
  have hθ : ContDiffAt ℝ 1 dir (fromNorth p) :=
    (hr.inv (norm_ne_zero_iff.mpr hnz)).smul contDiffAt_id
  have he : level =ᶠ[𝓝 p] ((fun w : E => ‖w‖) ∘ fromNorth) :=
    (continuous_level.continuousAt.eventually (gt_mem_nhds hp.2)).mono
      fun q hq => (norm_fromNorth q hq).symm
  have ds := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp p (hr.contMDiffAt.mdifferentiableAt le_rfl) hm, mfderiv_eq_fderiv] at ds
  have dt : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p =
      (fderiv ℝ dir (fromNorth p)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) fromNorth p) := by
    exact (mfderiv_comp p (hθ.contMDiffAt.mdifferentiableAt le_rfl) hm).trans
      (by rw [mfderiv_eq_fderiv])
  have d1 : evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u) =
      fderiv ℝ (fun w : E => ‖w‖) (fromNorth p) u := by
    rw [ds]
    exact congrArg (fderiv ℝ (fun w : E => ‖w‖) (fromNorth p)) hdu
  have d2 : evalE (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) angular p u) =
      fderiv ℝ dir (fromNorth p) u := by
    rw [dt]
    exact congrArg (fderiv ℝ dir (fromNorth p)) hdu
  rw [d1,d2]
  have h := radial_derivatives (fromNorth p) u hnz
  rw [norm_fromNorth p hp.2] at h
  exact h

section Scheduled
variable [FiniteDimensional ℝ E] [Nontrivial E] (g : Angular m) (b : Schedule)
  (N S : Disk E b.L) (hn : g.NorthFormula b N.form) (hs : g.SouthFormula b S.form)

include hn hs in
def assemble : Pair m b.L :=
  ⟨N,S,g.cartesian_compatibility b hn hs⟩

include hn hs in
/-- The prescribed angular formulas and positive continuous Cartesian
forms on the two disks suffice. Neither the transition compatibility nor
a global Riemannian structure nor any assertion about lengths is assumed. -/
theorem disk_diameter :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI := MarkedDouble.compact (E := E) b.L
    letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
      ⟨((assemble g b N S hn hs).metric b.length_pos).toRiemannianMetric⟩
    ∃ G : Realizes 𝓘(ℝ,E) (polar E b.length_pos),
      letI := G.metric
      Metric.diam (Set.univ : Set (Double E b.L)) = Real.pi / b.k := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := E) b.L
  letI : RiemannianBundle (fun x : Double E b.L => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨((assemble g b N S hn hs).metric b.length_pos).toRiemannianMetric⟩
  apply scheduled_diameter m g b
  intro p hp u v
  obtain ⟨hu,hu'⟩ := polar_derivatives m b.length_pos p hp u
  obtain ⟨hv,hv'⟩ := polar_derivatives m b.length_pos p hp v
  have hz := norm_fromNorth p hp.2
  have hx : ‖angular p‖ = 1 := norm_dir (norm_pos_iff.mp (hz.symm ▸ hp.1))
  have he : level p • angular p = fromNorth p := by
    unfold angular dir
    rw [hz, smul_inv_smul₀ hp.1.ne']
  have h := hn _ hp (angular p) hx (evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u))
    (evalR (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p v)) _ _ hu hv
  rw [he, ← hu', ← hv'] at h
  have hw : inner ℝ u v = N.form (fromNorth p) u v := by
    change (assemble g b N S hn hs).preferred b.length_pos p u v = _
    rw [Pair.preferred, if_pos hp.2]
    rfl
  exact hw.trans h

end Scheduled

#print axioms Pair.metric
#print axioms polar_derivatives
#print axioms disk_diameter
end Diameter.MetricRealization

