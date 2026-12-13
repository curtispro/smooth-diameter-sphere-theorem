import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Path

/-!
# The attaching map and the marked quotient

The arguments apply to a left group action and a conjugation-equivariant
map to the group. In the six-sphere application the group is the unit
quaternions and the action is simultaneous conjugation. The geometric
inputs (including the Blakers–Massey class) are separate from these lemmas.
-/

namespace Diameter.Twisting

section Action

variable {G X : Type*} [Group G] [MulAction G X]

/-- Conjugation equivariance of the map into the acting group. -/
def IsEquivariant (c : X → G) : Prop :=
  ∀ q x, c (q • x) = q * c x * q⁻¹

/-- The attaching map with the inverse convention of Section 2. -/
def twist (c : X → G) (x : X) : X := (c x)⁻¹ • x

/-- The opposite twist, which undoes the attaching map. -/
def untwist (c : X → G) (x : X) : X := c x • x

variable {c : X → G}

theorem equivariant_precomp (hc : IsEquivariant c) {f : X → X}
    (hf : ∀ q : G, ∀ x, f (q • x) = q • f x) : IsEquivariant (c ∘ f) := by
  intro q x
  simp only [Function.comp_apply, hf, hc q]

theorem twist_off_support {x : X} (h : c x = 1) : twist c x = x := by
  simp [twist, h]

theorem value_twist (hc : IsEquivariant c) (x : X) : c (twist c x) = c x := by
  rw [twist, hc]
  simp

theorem value_untwist (hc : IsEquivariant c) (x : X) : c (untwist c x) = c x := by
  rw [untwist, hc]
  simp [mul_assoc]

theorem untwist_twist (hc : IsEquivariant c) (x : X) : untwist c (twist c x) = x := by
  rw [untwist, value_twist hc, twist, smul_inv_smul]

theorem twist_untwist (hc : IsEquivariant c) (x : X) : twist c (untwist c x) = x := by
  rw [twist, value_untwist hc, untwist, inv_smul_smul]

theorem twist_smul (hc : IsEquivariant c) (q : G) (x : X) :
    twist c (q • x) = q • twist c x := by
  simp [twist, hc q x, smul_smul, mul_assoc]

theorem twist_iterate (hc : IsEquivariant c) (n : ℕ) (x : X) :
    (twist c)^[n] x = ((c x)⁻¹ ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, twist_smul hc, twist, smul_smul, pow_succ]

/-- Left diagonal action on the product bundle. -/
def diagonal (q : G) (p : X × G) : X × G := (q • p.1, q * p.2)

/-- Principal right action on the same bundle. -/
def principal (a : G) (p : X × G) : X × G := (p.1, p.2 * a)

/-- The quotient coordinate on the diagonal orbits. -/
def mark (p : X × G) : X := p.2⁻¹ • p.1

/-- Change of gauge on the trivial principal bundle. -/
def gauge (c : X → G) (p : X × G) : X × G := (p.1, c p.1 * p.2)

theorem diagonal_one (p : X × G) : diagonal (1 : G) p = p := by
  simp [diagonal]

theorem diagonal_mul (q a : G) (p : X × G) :
    diagonal (q * a) p = diagonal q (diagonal a p) := by
  simp only [diagonal, mul_smul, mul_assoc]

theorem diagonal_free (q : G) (p : X × G) (h : diagonal q p = p) : q = 1 := by
  have hv : q * p.2 = p.2 := congrArg Prod.snd h
  exact mul_right_cancel (hv.trans (one_mul p.2).symm)

theorem commuting_actions (q a : G) (p : X × G) :
    diagonal q (principal a p) = principal a (diagonal q p) := by
  simp only [diagonal, principal, mul_assoc]

theorem mark_diagonal (q : G) (p : X × G) : mark (diagonal q p) = mark p := by
  simp [mark, diagonal, smul_smul, mul_assoc]

theorem mark_section (x : X) : mark (x, (1 : G)) = x := by
  simp [mark]

theorem mark_surjective : Function.Surjective (mark : X × G → X) :=
  fun x => ⟨(x, 1), mark_section x⟩

theorem mark_fibres (p p' : X × G) :
    mark p = mark p' ↔ ∃ q : G, diagonal q p = p' := by
  constructor
  · intro h
    refine ⟨p'.2 * p.2⁻¹, Prod.ext ?_ ?_⟩
    · change (p'.2 * p.2⁻¹) • p.1 = p'.1
      rw [mul_smul]
      change p'.2 • mark p = p'.1
      rw [h, mark, smul_inv_smul]
    · change p'.2 * p.2⁻¹ * p.2 = p'.2
      simp
  · rintro ⟨q, rfl⟩
    exact (mark_diagonal q p).symm

omit [MulAction G X] in
theorem gauge_base (p : X × G) : (gauge c p).1 = p.1 := rfl

omit [MulAction G X] in
theorem gauge_principal (a : G) (p : X × G) :
    gauge c (principal a p) = principal a (gauge c p) := by
  simp only [gauge, principal, mul_assoc]

theorem gauge_diagonal (hc : IsEquivariant c) (q : G) (p : X × G) :
    gauge c (diagonal q p) = diagonal q (gauge c p) := by
  simp [gauge, diagonal, hc q p.1, mul_assoc]

theorem mark_gauge (hc : IsEquivariant c) (p : X × G) :
    mark (gauge c p) = twist c (mark p) := by
  change (c p.1 * p.2)⁻¹ • p.1 = twist c (p.2⁻¹ • p.1)
  rw [twist_smul hc, twist, mul_inv_rev, mul_smul]

/-- The induced map on the fixed quotient is determined pointwise. -/
theorem induced_unique (hc : IsEquivariant c) {f : X → X}
    (hf : ∀ p : X × G, mark (gauge c p) = f (mark p)) : f = twist c := by
  funext x
  obtain ⟨p, rfl⟩ := (mark_surjective (G := G)) x
  exact (hf p).symm.trans (mark_gauge hc p)

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [ContinuousSMul G X]

/-- The total map of the isotopy preserves the parameter. Its inverse is
jointly continuous, even without compactness of either factor. -/
def twistFamily {T : Type*} [TopologicalSpace T] (C : T × X → G)
    (hC : Continuous C) (he : ∀ t, IsEquivariant (fun x => C (t, x))) :
    T × X ≃ₜ T × X where
  toFun z := (z.1, (C z)⁻¹ • z.2)
  invFun z := (z.1, C z • z.2)
  left_inv z := Prod.ext rfl (untwist_twist (he z.1) z.2)
  right_inv z := Prod.ext rfl (twist_untwist (he z.1) z.2)
  continuous_toFun := continuous_fst.prodMk (hC.inv.smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (hC.smul continuous_snd)

/-- The two given attaching maps are the end slices of one topological isotopy. -/
theorem twist_isotopy {a b : X → G} (C : unitInterval × X → G)
    (hC : Continuous C) (he : ∀ t, IsEquivariant (fun x => C (t, x)))
    (ha : ∀ x, C (0, x) = a x) (hb : ∀ x, C (1, x) = b x) :
    ∃ H : unitInterval × X ≃ₜ unitInterval × X, (∀ z, (H z).1 = z.1) ∧
      (∀ x, H (0, x) = (0, twist a x)) ∧ (∀ x, H (1, x) = (1, twist b x)) := by
  refine ⟨twistFamily C hC he, fun _ => rfl, ?_, ?_⟩
  · intro x
    change (0, (C (0, x))⁻¹ • x) = ((0 : unitInterval), (a x)⁻¹ • x)
    rw [ha]
  · intro x
    change (1, (C (1, x))⁻¹ • x) = ((1 : unitInterval), (b x)⁻¹ • x)
    rw [hb]

theorem mark_quotient : Topology.IsQuotientMap (mark : X × G → X) := by
  refine Topology.isQuotientMap_iff.mpr ⟨mark_surjective, ?_⟩
  intro s
  constructor
  · exact fun h => h.preimage (continuous_snd.inv.smul continuous_fst)
  · intro h
    have sec : Continuous (fun x : X => (x, (1 : G))) :=
      continuous_id.prodMk continuous_const
    simpa [Set.preimage_preimage, Function.comp_def, mark_section] using h.preimage sec

def gaugeHomeomorph (hc : Continuous c) : X × G ≃ₜ X × G where
  toFun := gauge c
  invFun p := (p.1, (c p.1)⁻¹ * p.2)
  left_inv p := by simp [gauge]
  right_inv p := by simp [gauge]
  continuous_toFun := continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((hc.comp continuous_fst).inv.mul continuous_snd)

end Topology
end Action

/-! ## Endpoint identities for the connection form -/

section Connection

variable {A : Type*} [DivisionRing A]

/-- Evaluate the connection form on a tangent vector whose fiber component is `dv`.
Here `a` is the base potential evaluated on the same vector. -/
def omega (a v dv : A) : A := v⁻¹ * a * v + v⁻¹ * dv

theorem omega_diagonal {q : A} (hq : q ≠ 0) (a v dv : A) :
    omega (q * a * q⁻¹) (q * v) (q * dv) = omega a v dv := by
  simp [omega, mul_assoc, hq]

/-- The fiber derivative of the gauge is `dc * v + c * dv` by the product rule. -/
theorem omega_gauge {c : A} (hc : c ≠ 0) (v dc dv : A) :
    omega 0 (c * v) (dc * v + c * dv) = omega (c⁻¹ * dc) v dv := by
  simp [omega, mul_add, mul_assoc, hc]

end Connection

/-! ## The induced squared lengths are pullbacks -/

/-- A quotient squared length is the minimum of the squared lengths of all
lifts of the vector. For a Riemannian submersion the minimizer is horizontal. -/
def QuotientLength {U V : Type*} (P : U → V) (g : U → ℝ) (k : V → ℝ) : Prop :=
  (∀ w, k (P w) ≤ g w) ∧ ∀ v, ∃ w, P w = v ∧ g w = k v

/-- Here `P`, `Ψ` and `σ` denote maps on tangent vectors. A surjective total
isometry covering an injective map induces the indicated pullback on lengths. -/
theorem quotient_pullback {U V : Type*} {P : U → V} {Ψ : U → U} {σ : V → V}
    {g₀ g₁ : U → ℝ} {k₀ k₁ : V → ℝ}
    (h₀ : QuotientLength P g₀ k₀) (h₁ : QuotientLength P g₁ k₁)
    (hΨ : Function.Surjective Ψ) (hσ : Function.Injective σ)
    (hcover : ∀ w, P (Ψ w) = σ (P w)) (hisom : ∀ w, g₀ (Ψ w) = g₁ w) :
    k₁ = k₀ ∘ σ := by
  funext v
  change k₁ v = k₀ (σ v)
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := h₀.2 (σ v)
    obtain ⟨w, rfl⟩ := hΨ z
    have hw := hσ ((hcover w).symm.trans hz)
    simpa only [hw, ← hisom w, he] using h₁.1 w
  · obtain ⟨w, hw, he⟩ := h₁.2 v
    simpa only [hcover w, hw, hisom w, he] using h₀.1 (Ψ w)

/-! ## Concatenation in a space of admissible metrics -/

section Paths

variable {M : Type*} [TopologicalSpace M] {pull : M → M} {k round : M}

/-- From the quotient path and the return path, get the required marked endpoints. -/
noncomputable def roundPath (hp : Continuous pull) (D : Path k round) (K : Path k (pull k)) :
    Path round (pull round) :=
  (D.symm.trans K).trans (D.map hp)

/-- Successive pullbacks give the required endpoints for every natural power. -/
noncomputable def powersPath (hp : Continuous pull) (p : Path round (pull round)) :
    (n : ℕ) → Path round (pull^[n] round)
  | 0 => Path.refl round
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact p.trans ((powersPath hp p n).map hp)

end Paths


/-! ## Smooth concatenation with constant ends

`M` can be the type of admissible metrics. A probe evaluates a metric on a
family of tangent vectors parametrized by `E`. Using all smooth vector
probes in charts allows us to test joint smoothness in the point and the
path parameter without a topology on an infinite-dimensional metric space.
-/

section Smooth
open scoped ContDiff
open Real

variable {M E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {probe : J → M → E → ℝ} {a b d : M} {pull : M → M}

/-- The curves here are defined for all real parameters and used on the unit interval. -/
def SmoothFamily (probe : J → M → E → ℝ) (f : ℝ → M) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun z : ℝ × E => probe i (f z.1) z.2)

/-- Only the endpoints are prescribed. Constant end intervals are obtained below. -/
def SmoothJoin (probe : J → M → E → ℝ) (a b : M) : Prop :=
  ∃ f : ℝ → M, SmoothFamily probe f ∧ f 0 = a ∧ f 1 = b

theorem SmoothFamily.reparam {f : ℝ → M} (h : SmoothFamily probe f)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : SmoothFamily probe (f ∘ r) :=
  fun i => (h i).comp ((hr.comp contDiff_fst).prodMk contDiff_snd)

theorem SmoothJoin.reverse (h : SmoothJoin probe a b) : SmoothJoin probe b a := by
  obtain ⟨f, hf, h₀, h₁⟩ := h
  refine ⟨_, hf.reparam (r := fun t => 1 - t) (by fun_prop), ?_, ?_⟩
  · simpa using h₁
  · simpa using h₀

/-- Under a pullback each squared-length probe becomes a probe applied to
the original metric, by applying the tangent map to the vector family. -/
def PreservesProbes (probe : J → M → E → ℝ) (pull : M → M) : Prop :=
  ∀ i, ∃ j, ∀ m x, probe i (pull m) x = probe j m x

theorem SmoothJoin.pullback (h : SmoothJoin probe a b) (hp : PreservesProbes probe pull) :
    SmoothJoin probe (pull a) (pull b) := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  refine ⟨pull ∘ f, ?_, rfl, rfl⟩
  intro i
  obtain ⟨j, hj⟩ := hp i
  simpa only [Function.comp_apply, hj] using
    (show ContDiff ℝ ∞ (fun z : ℝ × E => probe j (f z.1) z.2) from hf j)

/-- Both branches have the common value `f 1 = g 0` on the middle third. -/
noncomputable def splice (f g : ℝ → M) (t : ℝ) : M :=
  if 2 * t ≤ 1 then f (smoothTransition (3 * t)) else g (smoothTransition (3 * t - 2))

theorem splice_left {f g : ℝ → M} (h : f 1 = g 0) {t : ℝ} (ht : 3 * t < 2) :
    splice f g t = f (smoothTransition (3 * t)) := by
  unfold splice
  split
  · rfl
  · rw [smoothTransition.zero_of_nonpos (by linarith : 3 * t - 2 ≤ 0),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * t), h]

theorem splice_right {f g : ℝ → M} (h : f 1 = g 0) {t : ℝ} (ht : 1 < 3 * t) :
    splice f g t = g (smoothTransition (3 * t - 2)) := by
  unfold splice
  split
  · rw [smoothTransition.zero_of_nonpos (by linarith : 3 * t - 2 ≤ 0),
      smoothTransition.one_of_one_le ht.le, h]
  · rfl

theorem SmoothJoin.concat (hab : SmoothJoin probe a b) (hbd : SmoothJoin probe b d) :
    SmoothJoin probe a d := by
  obtain ⟨f, hf, f₀, f₁⟩ := hab
  obtain ⟨g, hg, g₀, g₁⟩ := hbd
  have h := f₁.trans g₀.symm
  refine ⟨splice f g, ?_, ?_, ?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro z
    have hcont : Continuous (fun w : ℝ × E => 3 * w.1) := by fun_prop
    by_cases hz : 3 * z.1 < 2
    · have he := (isOpen_lt hcont (continuous_const (y := (2 : ℝ)))).eventually_mem
        (x := z) hz
      have hl := hf.reparam (r := fun t => smoothTransition (3 * t)) (by fun_prop)
      apply (hl i).contDiffAt.congr_of_eventuallyEq
      exact he.mono fun w hw => congrArg (fun m => probe i m w.2) (splice_left h hw)
    · have he := (isOpen_lt (continuous_const (y := (1 : ℝ))) hcont).eventually_mem
        (x := z) (show 1 < 3 * z.1 by linarith)
      have hr := hg.reparam (r := fun t => smoothTransition (3 * t - 2)) (by fun_prop)
      apply (hr i).contDiffAt.congr_of_eventuallyEq
      exact he.mono fun w hw => congrArg (fun m => probe i m w.2) (splice_right h hw)
  · rw [splice_left h (by norm_num : 3 * (0 : ℝ) < 2)]
    simpa using f₀
  · rw [splice_right h (by norm_num : 1 < 3 * (1 : ℝ))]
    norm_num [g₁]

theorem SmoothJoin.collared (h : SmoothJoin probe a b) :
    ∃ f : ℝ → M, SmoothFamily probe f ∧
      (∀ t, t ≤ 1 / 4 → f t = a) ∧ (∀ t, 3 / 4 ≤ t → f t = b) := by
  obtain ⟨f, hf, f₀, f₁⟩ := h
  refine ⟨_, hf.reparam (r := fun t => smoothTransition (2 * t - 1 / 2)) (by fun_prop), ?_, ?_⟩
  · intro t ht
    rw [Function.comp_apply, smoothTransition.zero_of_nonpos (by linarith : 2 * t - 1 / 2 ≤ 0)]
    exact f₀
  · intro t ht
    rw [Function.comp_apply, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t - 1 / 2)]
    exact f₁

theorem SmoothJoin.powers (h : SmoothJoin probe a (pull a)) (hp : PreservesProbes probe pull)
    (n : ℕ) : SmoothJoin probe a (pull^[n] a) := by
  induction n with
  | zero =>
    obtain ⟨f, hf, h₀, _⟩ := h
    exact ⟨_, hf.reparam (r := fun _ => 0) contDiff_const, h₀, h₀⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.concat (ih.pullback hp)

/-- The reverse of the return path, then the connection path, then the
pullback of the return path. Iteration gives all powers with constant ends. -/
theorem smooth_round_powers {k round : M} (hp : PreservesProbes probe pull)
    (D : SmoothJoin probe k round) (K : SmoothJoin probe k (pull k)) (n : ℕ) :
    ∃ f : ℝ → M, SmoothFamily probe f ∧
      (∀ t, t ≤ 1 / 4 → f t = round) ∧ (∀ t, 3 / 4 ≤ t → f t = pull^[n] round) :=
  (((D.reverse.concat K).concat (D.pullback hp)).powers hp n).collared

end Smooth

#print axioms twist_isotopy
#print axioms twist_iterate
#print axioms mark_fibres
#print axioms mark_quotient
#print axioms mark_gauge
#print axioms omega_diagonal
#print axioms omega_gauge
#print axioms quotient_pullback
#print axioms powersPath
#print axioms smooth_round_powers

end Diameter.Twisting
