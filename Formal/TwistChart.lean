import Formal.TwistFiber
import Formal.QuotCheckApplication

/-!
# From the actual quotient lengths to the local submersion calculation

The first lemma converts minimum squared length to the cometric identity
by polarization, including when the quadratic form of the defect is singular.
The charts below parameterize the domain and target in ambient coordinates.
Only the domain chart needs a tangent-surjectivity hypothesis. On the target
the derivative is injective by positive definiteness of the pulled back metric.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Diameter.Blakers Diameter.Compression Diameter.Differential Diameter.TwistMark
open Filter
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace Diameter.TwistMetric
open QuotCheck
variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {g : T → SliceChart.Form T} {h : B → SliceChart.Form B} {F : T → B} {p : T}

private theorem vanishing (D : SliceChart.Form T)
    (hs : ∀ U V, D U V = D V U) (hn : ∀ U, 0 ≤ D U U)
    (U : T) (hz : D U U = 0) (V : T) : D U V = 0 := by
  have h (t : ℝ) : 0 ≤ D V V + t * (2 * D U V) := by
    have e := hn (V + t • U)
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hz,hs V U] at e
    linarith only [e]
  by_contra he
  have e := h (-(D V V + 1) / (2 * D U V))
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero he)] at e
  linarith

theorem cometric_from_lengths [FiniteDimensional ℝ T] [FiniteDimensional ℝ B]
    (a : MetricAt g p) (c : MetricAt h (F p))
    (q : Twisting.QuotientLength (fderiv ℝ F p) (fun U => g p U U) (fun X => h (F p) X X)) :
    CoMetricAt F g h p := by
  apply via_lift a c
  intro X
  obtain ⟨U,rfl,hu⟩ := q.2 X
  refine ⟨U,rfl,fun V => ?_⟩
  let d := fderiv ℝ F p
  let D := g p - (h (F p)).bilinearComp d d
  have hs (A B : T) : D A B = D B A := by
    change g p A B - h (F p) (d A) (d B) = g p B A - h (F p) (d B) (d A)
    rw [a.symm A B,c.symm (d A) (d B)]
  exact sub_eq_zero.mp
    (vanishing D hs (fun V => sub_nonneg.mpr (q.1 V)) U (sub_eq_zero.mpr hu) V)

private theorem tangent_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : T → E} (h : DifferentiableAt ℝ x p)
    (hn : ∀ᶠ q in 𝓝 p, ‖x q‖ = 1) (U : T) : ⟪x p,fderiv ℝ x p U⟫ = 0 := by
  let k (t : ℝ) := p + t • U
  have h₀ : k 0 = p := by simp [k]
  have hd : HasDerivAt k U 0 := by
    simpa [k] using (((hasDerivAt_id' (0:ℝ)).smul_const U).const_add p)
  have hr : DifferentiableAt ℝ x (k 0) := h₀.symm ▸ h
  have hh := hr.hasFDerivAt.comp_hasDerivAt 0 hd
  have hc : Tendsto k (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt,h₀] using hd.continuousAt
  have hq : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0] fun t => ‖x (k t)‖^2 := by
    filter_upwards [hc.eventually hn] with t ht
    rw [ht,one_pow]
  have ha := (hh.norm_sq.congr_of_eventuallyEq hq).unique (hasDerivAt_const _ _)
  simpa [k] using ha

variable {x : T → Space} {v : T → ℍ} {y : B → Space}

theorem chart_derivative (dx : DifferentiableAt ℝ x p) (dv : DifferentiableAt ℝ v p)
    (dy : DifferentiableAt ℝ y (F p)) (dF : DifferentiableAt ℝ F p)
    (comm : ∀ᶠ q in 𝓝 p, P (embed (x q),v q) = embed (y (F q))) (U : T) :
    fderiv ℝ P (embed (x p),v p) (embed (fderiv ℝ x p U),fderiv ℝ v p U) =
      embed (fderiv ℝ y (F p) (fderiv ℝ F p U)) := by
  have ha := ((embed.hasFDerivAt.comp p dx.hasFDerivAt).prodMk dv.hasFDerivAt)
  have hc := ((smooth_P.differentiable (by simp) _).hasFDerivAt.comp p ha)
  have hb := embed.hasFDerivAt.comp p (dy.hasFDerivAt.comp p dF.hasFDerivAt)
  have e := (hb.congr_of_eventuallyEq comm).unique hc
  exact (DFunLike.congr_fun e U).symm

private theorem tang_quat (dv : DifferentiableAt ℝ v p)
    (hv : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1) (U : T) :
    (star (v p) * fderiv ℝ v p U).re = 0 := by
  have e := tangent_at dv hv U
  simp [Quaternion.inner_def] at e ⊢
  linarith only [e]

theorem Base.chart_cometric [FiniteDimensional ℝ T] [FiniteDimensional ℝ B]
    (b : Base) (hi : b.Invariant) (u : ℝ) (a : MetricAt g p) (c : MetricAt h (F p))
    (dx : DifferentiableAt ℝ x p) (dv : DifferentiableAt ℝ v p)
    (dy : DifferentiableAt ℝ y (F p)) (dF : DifferentiableAt ℝ F p)
    (hx : ‖x p‖ = 1) (hv : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1)
    (hy : ∀ᶠ z in 𝓝 (F p), ‖y z‖ = 1)
    (comm : ∀ᶠ q in 𝓝 p, P (embed (x q),v q) = embed (y (F q)))
    (cover : ∀ X U, ⟪x p,X⟫ = 0 → (star (v p)*U).re = 0 →
      ∃ W : T, fderiv ℝ x p W = X ∧ fderiv ℝ v p W = U)
    (hg : ∀ W, g p W W =
      b.normSq u (x p) (fderiv ℝ x p W) (v p) (fderiv ℝ v p W))
    (hh : ∀ Z, h (F p) Z Z =
      b.tensor u (y (F p)) (fderiv ℝ y (F p) Z) (fderiv ℝ y (F p) Z)) :
    CoMetricAt F g h p := by
  have he : isom hv.self_of_nhds (x p) = y (F p) :=
    embedding ((embed_isom _ _).trans comm.self_of_nhds)
  have hiY : Function.Injective (fderiv ℝ y (F p)) := by
    intro X Y e
    by_contra hne
    have hpos := c.pos (X-Y) (sub_ne_zero.mpr hne)
    rw [hh,map_sub,e,sub_self,map_zero] at hpos
    exact lt_irrefl _ hpos
  have hd := chart_derivative dx dv dy dF comm
  apply cometric_from_lengths a c
  constructor
  · intro W
    dsimp only
    rw [hg,hh,← he]
    exact b.fiber_bound hi hx hv.self_of_nhds (tang_quat dv hv W) _ _ _ (hd W)
  · intro Z
    have ht := tangent_at dy hy Z
    rw [← he] at ht
    obtain ⟨X,U,hX,hU,hp,heq⟩ :=
      b.fiber_lift hi hx hv.self_of_nhds u (fderiv ℝ y (F p) Z) ht
    obtain ⟨W,h₁,h₂⟩ := cover X U hX hU
    have hs : fderiv ℝ F p W = Z := by
      have e := hd W
      rw [h₁,h₂,hp] at e
      exact hiY (embedding e.symm)
    refine ⟨W,hs,?_⟩
    dsimp only
    rw [hg,hh,← he,h₁,h₂,heq]


private theorem radial_coefficient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : E} {D : T →L[ℝ] E} (hn : ‖z‖ = 1) (hD : ∀ W, ⟪z,D W⟫ = 0) (W : T) (s : ℝ) :
    ⟪z,D W + s • z⟫ = s := by
  rw [inner_add_right,hD,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

private theorem product_range [FiniteDimensional ℝ T] (hdim : Module.finrank ℝ T = 9)
    {x : Space} {v : ℍ} {D : T →L[ℝ] Space} {R : T →L[ℝ] ℍ}
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hD : ∀ W, ⟪x,D W⟫ = 0) (hR : ∀ W, ⟪v,R W⟫ = 0)
    (hi : ∀ W, D W = 0 → R W = 0 → W = 0)
    (X : Space) (U : ℍ) (hX : ⟪x,X⟫ = 0) (hU : (star v*U).re = 0) :
    ∃ W, D W = X ∧ R W = U := by
  let A : T × ℝ × ℝ →ₗ[ℝ] Space × ℍ := {
    toFun := fun t => (D t.1 + t.2.1 • x,R t.1 + t.2.2 • v)
    map_add' := by
      intro m n
      simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,Prod.mk_add_mk]
      exact Prod.ext (by dsimp; abel) (by dsimp; abel)
    map_smul' := by
      intro s t
      simp [smul_add,mul_smul] }
  have inj : Function.Injective A := by
    intro a b h
    have he : A (a-b) = 0 := by rw [map_sub,h,sub_self]
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change D (a-b).1 + (a-b).2.1 • x = 0 at h₁
    change R (a-b).1 + (a-b).2.2 • v = 0 at h₂
    have h₃ := radial_coefficient hx hD (a-b).1 (a-b).2.1
    have h₄ := radial_coefficient hv hR (a-b).1 (a-b).2.2
    rw [h₁,inner_zero_right] at h₃
    rw [h₂,inner_zero_right] at h₄
    rw [← h₃,zero_smul,add_zero] at h₁
    rw [← h₄,zero_smul,add_zero] at h₂
    exact sub_eq_zero.mp (Prod.ext (hi _ h₁ h₂) (Prod.ext h₃.symm h₄.symm))
  have dim : Module.finrank ℝ (T × ℝ × ℝ) = Module.finrank ℝ (Space × ℍ) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,hdim,
      Module.finrank_self,real_dimension,Quaternion.finrank_eq_four]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨⟨W,s,t⟩,he⟩ := surj (X,U)
  have h₁ : D W + s • x = X := congrArg Prod.fst he
  have h₂ : R W + t • v = U := congrArg Prod.snd he
  have h₃ := radial_coefficient hx hD W s
  have h₄ := radial_coefficient hv hR W t
  have hU' : ⟪v,U⟫ = 0 := by
    simp [Quaternion.inner_def] at hU ⊢
    linarith only [hU]
  rw [h₁,hX] at h₃
  rw [h₂,hU'] at h₄
  rw [← h₃,zero_smul,add_zero] at h₁
  rw [← h₄,zero_smul,add_zero] at h₂
  exact ⟨W,h₁,h₂⟩

theorem Base.chart_submersion [FiniteDimensional ℝ T] [FiniteDimensional ℝ B]
    (b : Base) (hi : b.Invariant) (u : ℝ) (hdim : Module.finrank ℝ T = 9)
    (a : MetricNear g p) (c : MetricNear h (F p))
    (dx : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ x q)
    (dv : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ v q)
    (dy : ∀ᶠ z in 𝓝 (F p), DifferentiableAt ℝ y z)
    (dF : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q)
    (hx : ∀ᶠ q in 𝓝 p, ‖x q‖ = 1) (hv : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1)
    (hy : ∀ᶠ z in 𝓝 (F p), ‖y z‖ = 1)
    (comm : ∀ᶠ q in 𝓝 p, P (embed (x q),v q) = embed (y (F q)))
    (hg : ∀ᶠ q in 𝓝 p, ∀ W, g q W W =
      b.normSq u (x q) (fderiv ℝ x q W) (v q) (fderiv ℝ v q W))
    (hh : ∀ᶠ z in 𝓝 (F p), ∀ Z, h z Z Z =
      b.tensor u (y z) (fderiv ℝ y z Z) (fderiv ℝ y z Z)) :
    Submersion F g h p := by
  refine ⟨a,c,dF,?_⟩
  have hF : Tendsto F (𝓝 p) (𝓝 (F p)) := dF.self_of_nhds.continuousAt
  filter_upwards [a,hF.eventually c,dx,dv,hF.eventually dy,dF,
    eventually_eventually_nhds.mpr hx,eventually_eventually_nhds.mpr hv,
    hF.eventually (eventually_eventually_nhds.mpr hy), eventually_eventually_nhds.mpr comm,
    hg,hF.eventually hh] with q aq cq ex ev ey eF nx nv ny rel gs hs
  apply b.chart_cometric hi u aq cq ex ev ey (eF.differentiableAt (by simp))
    nx.self_of_nhds nv ny rel _ gs hs
  refine product_range hdim nx.self_of_nhds nv.self_of_nhds (tangent_at ex nx) (tangent_at ev nv) ?_
  intro W h₁ h₂
  by_contra hne
  have hpos := aq.pos W hne
  rw [gs,h₁,h₂] at hpos
  simp [normSq,Twisting.omega] at hpos

#print axioms cometric_from_lengths
#print axioms chart_derivative
#print axioms Base.chart_cometric
#print axioms Base.chart_submersion
end Diameter.TwistMetric
