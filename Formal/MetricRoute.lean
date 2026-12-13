import Formal.MetricPath
/-!
# Joining genuine fields of bilinear forms on the sphere

The route predicate tests the input path only on [0,1]. No assumptions
of closure under pullback or normalization, and no smoothness hypothesis
on the concatenation, are included.
-/
open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Diameter.MetricPath
open MarkedDouble SliceChart Twisting

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {g h j : Tensor E} {m : Mark E} {f d : ℝ → Tensor E} {t : ℝ}

structure Good (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ℝ → Tensor E) (t : ℝ) : Prop where
  at_time : Admissible V (f t)
  smooth : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ (Function.uncurry f) (t,x)

theorem Good.reparam {r : ℝ → ℝ} (a : Good V f (r t)) (hr : ContDiff ℝ ∞ r) :
    Good V (f ∘ r) t := by
  refine ⟨a.at_time, fun x hx => ?_⟩
  have hm : ContDiff ℝ ∞ (fun z : ℝ × E => (r z.1,z.2)) :=
    (hr.comp contDiff_fst).prodMk contDiff_snd
  exact (a.smooth x hx).comp (t,x) hm.contDiffAt

theorem Good.congr (a : Good V f t) (e : d =ᶠ[𝓝 t] f) : Good V d t := by
  refine ⟨e.eq_of_nhds.symm ▸ a.at_time,fun x hx => ?_⟩
  apply (a.smooth x hx).congr_of_eventuallyEq
  have ht : Tendsto (fun z : ℝ × E => z.1) (𝓝 (t,x)) (𝓝 t) := continuousAt_fst
  exact (ht.eventually e).mono fun z hz => congrFun hz z.2

set_option maxHeartbeats 600000 in
lemma pull_smooth {q : ℝ × E → Bilin E} {A : ℝ × E → E →L[ℝ] E} {z : ℝ × E}
    (hq : ContDiffAt ℝ ∞ q z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y => ExplicitDisk.pull (q y) (A y)) z := by
  have hl : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ E E ℝ).flip (A y)) z :=
    contDiffAt_const.clm_apply hA
  exact hl.clm_comp (hq.clm_comp hA)

theorem Good.pull (a : Good V f t) (m : Mark E) : Good V (pullback m ∘ f) t := by
  refine ⟨a.at_time.pull m,fun x hx => ?_⟩
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × E => (z.1,m.σ z.2)) (t,x) :=
    contDiffAt_fst.prodMk ((m.smooth_σ x hx).comp (t,x) contDiffAt_snd)
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × E => fderiv ℝ m.σ z.2) (t,x) :=
    ((m.smooth_σ x hx).fderiv_right (by simp)).comp (t,x) contDiffAt_snd
  have h := (a.smooth (m.σ x) (m.norm_σ _ hx)).comp (t,x) hu
  exact pull_smooth h hv

theorem Good.normalize (a : Good V f t) : Good V (normed ∘ f) t := by
  refine ⟨a.at_time.congr (same_normed _).symm,fun x hx => ?_⟩
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hr : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hn
  have hd : ContDiffAt ℝ ∞ dir x := (hr.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hm : ContDiffAt ℝ ∞ (fun z : ℝ × E => dir z.2) (t,x) :=
    hd.comp (t,x) contDiffAt_snd
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × E => project (dir z.2)) (t,x) :=
    contDiffAt_const.sub (((innerSL ℝ).contDiff.contDiffAt.comp (t,x) hm).smulRight hm)
  have hq := (a.smooth _ (norm_dir hn)).comp (t,x) (contDiffAt_fst.prodMk hm)
  apply (pull_smooth hq hp).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually_ne (show (t,x).2 ≠ 0 from hn)] with y hy
  exact if_neg hy

def Route (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g h : Tensor E) : Prop :=
  ∃ f : ℝ → Tensor E, Same (f 0) g ∧ Same (f 1) h ∧ ∀ t ∈ Icc (0:ℝ) 1, Good V f t

theorem Route.reverse (r : Route V g h) : Route V h g := by
  obtain ⟨f,hf,hf',ha⟩ := r
  refine ⟨f ∘ (fun t => 1-t),by simpa using hf',by simpa using hf,?_⟩
  rintro t ⟨ht,ht'⟩
  exact (ha (1-t) ⟨by linarith,by linarith⟩).reparam (by fun_prop)

theorem Route.pull (r : Route V g h) (m : Mark E) :
    Route V (pullback m g) (pullback m h) := by
  obtain ⟨f,hf,hf',ha⟩ := r
  exact ⟨pullback m ∘ f,hf.pullback_eq m,hf'.pullback_eq m,fun t ht => (ha t ht).pull m⟩

private theorem range_step (x : ℝ) : smoothTransition x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg x,smoothTransition.le_one x⟩

theorem Route.concat (r : Route V g h) (q : Route V h j) : Route V g j := by
  obtain ⟨f,hf,hf',a⟩ := r
  obtain ⟨d,hd,hd',b⟩ := q
  have e : (normed ∘ f) 1 = (normed ∘ d) 0 := normed_eq (hf'.trans hd.symm)
  refine ⟨splice (normed ∘ f) (normed ∘ d),?_,?_,?_⟩
  · rw [splice_left e (by norm_num : 3*(0:ℝ) < 2)]
    simpa using (same_normed _).trans hf
  · rw [splice_right e (by norm_num : 1 < 3*(1:ℝ))]
    norm_num
    exact (same_normed _).trans hd'
  intro t _
  have hcont : Continuous (fun u : ℝ => 3*u) := by fun_prop
  by_cases ht : 3*t < 2
  · have he := (isOpen_lt hcont (continuous_const (y := (2:ℝ)))).eventually_mem (x := t) ht
    have hl := (a _ (range_step (3*t))).normalize.reparam
      (r := fun u => smoothTransition (3*u)) (t := t) (by fun_prop)
    exact hl.congr (he.mono fun _ hw => splice_left e hw)
  · have he := (isOpen_lt (continuous_const (y := (1:ℝ))) hcont).eventually_mem
      (x := t) (show 1 < 3*t by linarith)
    have hr := (b _ (range_step (3*t-2))).normalize.reparam
      (r := fun u => smoothTransition (3*u-2)) (t := t) (by fun_prop)
    exact hr.congr (he.mono fun _ hw => splice_right e hw)

theorem Route.close (r : Route V (round : Tensor E) (pullback m round)) :
    ∃ a : Angular m, (∀ u : ℝ, Curved V (a.h u)) ∧
      (∀ u, u ≤ 1/4 → a.h u = a.h 0) ∧ (∀ u, 3/4 ≤ u → a.h u = a.h 1) := by
  obtain ⟨f,hf,hf',a⟩ := r
  let F := f ∘ JoinPaths.clock
  have hh : ∀ u, Good V F u := fun u =>
    (a _ (range_step (2*u-1/2))).reparam (r := JoinPaths.clock) JoinPaths.clock_smooth
  have h₀ : ∀ u, u ≤ 1/4 → F u = f 0 := fun _ hu => congrArg f (JoinPaths.clock_low hu)
  have h₁ : ∀ u, 3/4 ≤ u → F u = f 1 := fun _ hu => congrArg f (JoinPaths.clock_high hu)
  have hl : ∀ u, u ≤ 1/4 → F u = F 0 := fun u hu =>
    (h₀ u hu).trans (h₀ 0 (by norm_num)).symm
  have hr : ∀ u, 3/4 ≤ u → F u = F 1 := fun u hu =>
    (h₁ u hu).trans (h₁ 1 (by norm_num)).symm
  let A : Angular m :=
    { h := F
      smooth := fun u => (hh u).smooth
      before := fun u hu => hl u (by linarith)
      after := fun u hu => hr u (by linarith)
      first := by rw [h₀ 0 (by norm_num)]; exact hf
      last := by rw [h₁ 1 (by norm_num)]; exact hf'
      positive := fun u => (hh u).at_time.positive
      symmetric := fun u => (hh u).at_time.symmetric }
  exact ⟨A,fun u => (hh u).at_time.curved,hl,hr⟩

theorem marked (D : Route V g round) (k : Route V g (pullback m g)) :
    ∃ a : Angular m, (∀ u : ℝ, Curved V (a.h u)) ∧
      (∀ u, u ≤ 1/4 → a.h u = a.h 0) ∧ (∀ u, 3/4 ≤ u → a.h u = a.h 1) :=
  ((D.reverse.concat k).concat (D.pull m)).close

#print axioms Good.pull
#print axioms Route.concat
#print axioms marked
end Diameter.MetricPath
