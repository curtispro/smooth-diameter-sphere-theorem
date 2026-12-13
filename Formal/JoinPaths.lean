import Formal.Twisting

/-!
# Smooth positive paths with local coefficient tests

Only times in the closed unit interval are tested on the input paths. Each
coefficient is tested on its own chart domain, jointly in time and position.
There is no topology on the type of metrics. The output paths are defined,
positive and smooth for all real times, and constant on both end collars.
-/

namespace Diameter.JoinPaths

open Real Filter Topology Twisting
open scoped ContDiff

structure Tests (M X I : Type*) where
  domain : I → Set X
  coeff : I → M → X → ℝ
  positive : M → Prop

variable {M X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : Tests M X I} {a b c : M} {f g : ℝ → M} {t : ℝ} {pull : M → M}

def Good (P : Tests M X I) (f : ℝ → M) (t : ℝ) : Prop :=
  P.positive (f t) ∧ ∀ i x, x ∈ P.domain i →
    ContDiffAt ℝ ∞ (fun z : ℝ × X => P.coeff i (f z.1) z.2) (t,x)

def Join (P : Tests M X I) (a b : M) : Prop :=
  ∃ f : ℝ → M, f 0 = a ∧ f 1 = b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Good P f t

theorem Good.reparam {r : ℝ → ℝ} (h : Good P f (r t)) (hr : ContDiff ℝ ∞ r) :
    Good P (f ∘ r) t := by
  refine ⟨h.1, ?_⟩
  intro i x hx
  have hmap : ContDiff ℝ ∞ (fun z : ℝ × X => (r z.1,z.2)) :=
    (hr.comp contDiff_fst).prodMk contDiff_snd
  exact (h.2 i x hx).comp (t,x) hmap.contDiffAt

theorem Good.congr (h : Good P f t) (he : g =ᶠ[𝓝 t] f) : Good P g t := by
  refine ⟨by rw [he.eq_of_nhds]; exact h.1, ?_⟩
  intro i x hx
  apply (h.2 i x hx).congr_of_eventuallyEq
  have ht : Tendsto (fun z : ℝ × X => z.1) (𝓝 (t,x)) (𝓝 t) :=
    continuous_fst.continuousAt
  exact (ht.eventually he).mono fun z hz => congrArg (fun m => P.coeff i m z.2) hz

theorem Join.reverse (h : Join P a b) : Join P b a := by
  obtain ⟨f,h₀,h₁,hf⟩ := h
  refine ⟨f ∘ (fun t => 1 - t), by simpa using h₁, by simpa using h₀, ?_⟩
  rintro t ⟨ht,ht'⟩
  exact (hf (1 - t) ⟨by linarith, by linarith⟩).reparam (by fun_prop)

private theorem in_range (x : ℝ) : smoothTransition x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩

/-- On the middle third both reparametrized paths are identically b. -/
theorem Join.concat (hab : Join P a b) (hbc : Join P b c) : Join P a c := by
  obtain ⟨f,f₀,f₁,hf⟩ := hab
  obtain ⟨g,g₀,g₁,hg⟩ := hbc
  have h := f₁.trans g₀.symm
  refine ⟨splice f g, ?_, ?_, ?_⟩
  · rw [splice_left h (by norm_num : 3 * (0 : ℝ) < 2)]
    simpa using f₀
  · rw [splice_right h (by norm_num : 1 < 3 * (1 : ℝ))]
    norm_num [g₁]
  intro t _
  have hcont : Continuous (fun u : ℝ => 3 * u) := by fun_prop
  by_cases ht : 3 * t < 2
  · have he := (isOpen_lt hcont (continuous_const (y := (2 : ℝ)))).eventually_mem
      (x := t) ht
    have hl := (hf _ (in_range (3 * t))).reparam (r := fun u => smoothTransition (3 * u))
      (t := t) (by fun_prop)
    exact hl.congr (he.mono fun _ hw => splice_left h hw)
  · have he := (isOpen_lt (continuous_const (y := (1 : ℝ))) hcont).eventually_mem
      (x := t) (show 1 < 3 * t by linarith)
    have hr := (hg _ (in_range (3 * t - 2))).reparam
      (r := fun u => smoothTransition (3 * u - 2)) (t := t) (by fun_prop)
    exact hr.congr (he.mono fun _ hw => splice_right h hw)

noncomputable def clock (t : ℝ) := smoothTransition (2 * t - 1 / 2)

theorem clock_smooth : ContDiff ℝ ∞ clock := by unfold clock; fun_prop

theorem clock_low (h : t ≤ 1 / 4) : clock t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith : 2 * t - 1 / 2 ≤ 0)

theorem clock_high (h : 3 / 4 ≤ t) : clock t = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t - 1 / 2)

def Collared (P : Tests M X I) (a b : M) : Prop :=
  ∃ f : ℝ → M, f 0 = a ∧ f 1 = b ∧ (∀ t, Good P f t) ∧
    (∀ t, t ≤ 1 / 4 → f t = a) ∧ (∀ t, 3 / 4 ≤ t → f t = b)

theorem Join.collared (h : Join P a b) : Collared P a b := by
  obtain ⟨f,f₀,f₁,hf⟩ := h
  have left : ∀ t, t ≤ 1 / 4 → (f ∘ clock) t = a := fun t ht =>
    (congrArg f (clock_low ht)).trans f₀
  have right : ∀ t, 3 / 4 ≤ t → (f ∘ clock) t = b := fun t ht =>
    (congrArg f (clock_high ht)).trans f₁
  exact ⟨_, left _ (by norm_num), right _ (by norm_num),
    fun t => (hf (clock t) (in_range _)).reparam clock_smooth, left, right⟩

/-- Closure under a fixed pullback. The positive predicate can encode
positive sectional curvature in addition to positive definiteness. -/
def Preserves (P : Tests M X I) (pull : M → M) : Prop :=
  ∀ f t, Good P f t → Good P (pull ∘ f) t

/-- A sufficient condition when the tests include all squared lengths of
local vector families. Each pullback test may be represented on a smaller
neighborhood by a test of the original metric. -/
theorem preserves_of_probes (hp : ∀ m, P.positive m → P.positive (pull m))
    (hc : ∀ i x, x ∈ P.domain i → ∃ j, x ∈ P.domain j ∧
      ∀ᶠ y in 𝓝 x, ∀ m, P.coeff i (pull m) y = P.coeff j m y) :
    Preserves P pull := by
  intro f t hf
  refine ⟨hp _ hf.1, ?_⟩
  intro i x hx
  obtain ⟨j,hj,he⟩ := hc i x hx
  apply (hf.2 j x hj).congr_of_eventuallyEq
  have ht : Tendsto (fun z : ℝ × X => z.2) (𝓝 (t,x)) (𝓝 x) :=
    continuous_snd.continuousAt
  exact (ht.eventually he).mono fun z hz => hz (f z.1)

theorem Join.pullback (h : Join P a b) (hp : Preserves P pull) :
    Join P (pull a) (pull b) := by
  obtain ⟨f,f₀,f₁,hf⟩ := h
  exact ⟨pull ∘ f, congrArg pull f₀, congrArg pull f₁, fun t ht => hp f t (hf t ht)⟩

theorem Join.powers (h : Join P a (pull a)) (hp : Preserves P pull) (n : ℕ) :
    Join P a (pull^[n] a) := by
  induction n with
  | zero =>
    obtain ⟨f,f₀,_,hf⟩ := h
    refine ⟨f ∘ (fun _ => 0), f₀, f₀, ?_⟩
    intro t _
    exact (hf 0 ⟨le_rfl,zero_le_one⟩).reparam contDiff_const
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.concat (ih.pullback hp)

variable {k₀ round : M}

/-- Follow the deformation backwards, then the connection path, and then
the pullback of the original deformation. -/
theorem marked_join (D : Join P k₀ round) (k : Join P k₀ (pull k₀))
    (hp : Preserves P pull) : Join P round (pull round) :=
  (D.reverse.concat k).concat (D.pullback hp)

theorem marked (D : Join P k₀ round) (k : Join P k₀ (pull k₀))
    (hp : Preserves P pull) : Collared P round (pull round) :=
  (marked_join D k hp).collared

theorem marked_powers (D : Join P k₀ round) (k : Join P k₀ (pull k₀))
    (hp : Preserves P pull) (n : ℕ) : Collared P round (pull^[n] round) :=
  ((marked_join D k hp).powers hp n).collared

#print axioms preserves_of_probes
#print axioms marked
#print axioms marked_powers

end Diameter.JoinPaths
