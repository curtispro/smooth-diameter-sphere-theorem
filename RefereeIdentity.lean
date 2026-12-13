import RefereeAlternation
import Formal.EndCheckRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A smooth identification of the identity double with the standard sphere.
The polar interval has length π. In each disk the inverse uses stereographic
radius and the smooth radial extension of 2 arctan(t)/t at zero. -/
noncomputable section
open Real Filter Topology Set Module WithLp IsManifold
open scoped Manifold ContDiff
namespace Diameter.Paper.RoundDouble
open TwistMark MarkedDouble EndCheck

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

abbrev E := TwistMark.Space
abbrev W := Extended E
abbrev A := EuclideanSpace ℝ (Fin 8)
local instance eight : Fact (finrank ℝ A = 7 + 1) := ⟨by simp [A]⟩
abbrev Z := Double E π
abbrev m := MetricPath.power dpr 0
local instance charted : ChartedSpace E Z := charts pi_pos m
local instance smoothZ : IsManifold 𝓘(ℝ,E) ∞ Z := manifold pi_pos m

def iso : W ≃ₗᵢ[ℝ] A := by
  have h : finrank ℝ (Extended E) = 8 := by
    rw [(prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,finrank_prod,
      finrank_self,TwistMark.real_dimension]
  exact ((stdOrthonormalBasis ℝ (Extended E)).reindex (finCongr h)).repr

def polarImage (p : Z) : W :=
  toLp 2 (cos (level p),sin (level p) • (label p).val)

lemma polar_label (r : Icc (0:ℝ) π) (y : UnitSphere E) :
    polarImage (collapse π (r,y)) = toLp 2 (cos r.val, sin r.val • y.val) := by
  let p := collapse π (r,y)
  have h : collapse π (r,label p) = collapse π (r,y) := collapse_label p
  obtain ⟨_,he⟩ := collapse_eq.mp h
  change r.val = 0 ∨ r.val = π ∨ label p = y at he
  change toLp 2 (cos r.val,sin r.val • (label p).val) = _
  rcases he with hh|hh|hh <;> simp [hh]

lemma polar_unit (p : Z) : ‖polarImage p‖ = 1 := by
  have h : ‖polarImage p‖ ^ 2 = 1 := by
    rw [norm_split]
    change cos (level p)^2 + ‖sin (level p) • (label p).val‖^2 = 1
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (polarImage p)]

lemma polar_inj : Function.Injective polarImage := by
  intro p q he
  have hl : level p = level q := injOn_cos p.property.1 q.property.1
    (congrArg (fun w : W => w.fst) he)
  have hs : sin (level p) • (label p).val = sin (level q) • (label q).val :=
    congrArg (fun w : W => w.snd) he
  rw [← hl] at hs
  refine (collapse_label p).symm.trans ((collapse_eq.mpr ⟨Subtype.ext hl,?_⟩).trans
    (collapse_label q))
  change level p = 0 ∨ level p = π ∨ label p = label q
  rcases (show 0 ≤ level p from p.property.1.1).eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases (show level p ≤ π from p.property.1.2).eq_or_lt with h'|h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (Subtype.ext (smul_right_injective E
    (sin_pos_of_pos_of_lt_pi h h').ne' hs)))

lemma polar_surj (w : W) (hw : ‖w‖ = 1) : ∃ p, polarImage p = w := by
  have he := norm_split w
  rw [hw,one_pow] at he
  have ht : -1 ≤ w.fst ∧ w.fst ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ‖w.snd‖]
  let r : Icc (0:ℝ) π := ⟨arccos w.fst,arccos_nonneg _,arccos_le_pi _⟩
  have hs : sin r.val = ‖w.snd‖ := by
    change sin (arccos w.fst) = _
    rw [sin_arccos,show 1 - w.fst^2 = ‖w.snd‖^2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨y,hy⟩ : ∃ y : UnitSphere E, ‖w.snd‖ • y.val = w.snd := by
    by_cases h : w.snd = 0
    · exact ⟨label (polar E pi_pos).N,by simp [h]⟩
    · exact ⟨⟨dir w.snd,mem_sphere_zero_iff_norm.mpr (norm_dir h)⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w.snd⟩
  refine ⟨collapse π (r,y),?_⟩
  rw [polar_label,hs,hy,show cos r.val = w.fst from cos_arccos ht.1 ht.2]
  rfl

def diskMap (a : ℝ) (z : E) : W :=
  toLp 2 (a * cos ‖z‖, quotient sin ‖z‖ • z)

lemma disk_smooth (a : ℝ) : ContDiff ℝ ∞ (diskMap a) := by
  have hc : EvenGerm cos := Eventually.of_forall cos_neg
  have hs : OddGerm sin := Eventually.of_forall sin_neg
  exact (prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
    ((contDiff_const.mul (hc.radial contDiff_cos)).prodMk
      ((hs.quot.radial (quotient_smooth contDiff_sin)).smul contDiff_id))

lemma disk_ray (a : ℝ) (y : UnitSphere E) {s : ℝ} (hs : 0 ≤ s) :
    diskMap a (s • y.val) = toLp 2 (a * cos s, sin s • y.val) := by
  rw [diskMap,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg hs,
    smul_smul,mul_comm (quotient _ _),cancel,sin_zero,sub_zero]

abbrev N := north E pi_pos
abbrev S := south pi_pos m

lemma polar_N (p : Z) (hp : p ∈ N.source) :
    polarImage p = diskMap 1 (N p) := by
  obtain ⟨⟨s,y⟩,rfl⟩ := collapse_surjective π p
  change s.val < π at hp
  rw [polar_label, N,north_label pi_pos s hp,disk_ray _ _ s.property.1,one_mul]

lemma polar_S (p : Z) (hp : p ∈ S.source) :
    polarImage p = diskMap (-1) (S p) := by
  obtain ⟨⟨s,y⟩,rfl⟩ := collapse_surjective π p
  have ht : 0 < s.val := (south_mem pi_pos m _).mp hp
  rw [polar_label,S,south_label pi_pos m s ht]
  change _ = diskMap (-1) ((π-s.val) • y.val)
  rw [disk_ray _ _ (sub_nonneg.mpr s.property.2),cos_pi_sub,sin_pi_sub,neg_one_mul,neg_neg]

lemma N_atlas : N ∈ atlas E Z := Or.inl rfl
lemma S_atlas : S ∈ atlas E Z := Or.inr rfl

lemma cover (p : Z) : p ∈ N.source ∨ p ∈ S.source := by
  rcases lt_or_ge (level p) π with h|h
  · exact Or.inl h
  · exact Or.inr ((south_mem pi_pos m _).mpr (pi_pos.trans_le h))

lemma polar_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ polarImage := by
  intro p
  rcases cover p with hp|hp
  · have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ N p :=
      contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas N_atlas) hp
    apply (((disk_smooth 1).contMDiff _).comp p h).congr_of_eventuallyEq
    exact (N.open_source.eventually_mem hp).mono fun y hy => polar_N y hy
  · have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ S p :=
      contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas S_atlas) hp
    apply (((disk_smooth (-1)).contMDiff _).comp p h).congr_of_eventuallyEq
    exact (S.open_source.eventually_mem hp).mono fun y hy => polar_S y hy

def point (p : Z) : S7 :=
  ⟨iso (polarImage p),mem_sphere_zero_iff_norm.mpr ((iso.norm_map _).trans (polar_unit p))⟩

lemma point_smooth : ContMDiff 𝓘(ℝ,E) (𝓡 7) ∞ point := by
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ (iso ∘ polarImage) :=
    iso.toContinuousLinearEquiv.contDiff.contMDiff.comp polar_smooth
  exact h.codRestrict_sphere (fun x => (point x).property)

lemma point_bij : Function.Bijective point := by
  constructor
  · intro p q h
    exact polar_inj (iso.injective (congrArg Subtype.val h))
  · intro z
    obtain ⟨p,hp⟩ := polar_surj (iso.symm z.val) ((iso.symm.norm_map _).trans (unit_norm z))
    refine ⟨p,Subtype.ext ?_⟩
    change iso (polarImage p) = z.val
    rw [hp,iso.apply_symm_apply]

def homeo : Z ≃ₜ S7 :=
  letI := MarkedDouble.compact (E:=E) π
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective point point_bij)
    point_smooth.continuous

def expand (z : E) := (2 * quotient arctan ‖z‖) • z

lemma expand_smooth : ContDiff ℝ ∞ expand := by
  have ha : OddGerm arctan := Eventually.of_forall arctan_neg
  exact (contDiff_const.mul (ha.quot.radial (quotient_smooth contDiff_arctan))).smul contDiff_id

lemma half_angle {s : ℝ} (h : 0 ≤ s) (hs : s < π) :
    0 < 1 + cos s ∧ (1 + cos s)⁻¹ * sin s = tan (s/2) := by
  have hc : 0 < cos (s/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have he : 1 + cos s = 2 * cos (s/2)^2 := by
    have ht := cos_two_mul (s/2)
    rw [mul_div_cancel₀ s (show (2:ℝ) ≠ 0 by norm_num)] at ht
    linarith
  have hh : sin s = 2 * sin (s/2) * cos (s/2) := by
    simpa only [mul_div_cancel₀ s (show (2:ℝ) ≠ 0 by norm_num)] using sin_two_mul (s/2)
  rw [he,hh,tan_eq_sin_div_cos]
  exact ⟨by positivity,by field_simp⟩

lemma expand_ray (y : UnitSphere E) {s : ℝ} (h : 0 ≤ s) (hs : s < π) :
    expand ((1 + cos s)⁻¹ • sin s • y.val) = s • y.val := by
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two
    (by linarith : 0 ≤ s/2) (by linarith : s/2 ≤ π/2)
  rw [smul_smul,(half_angle h hs).2,expand,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,
    abs_of_nonneg ht,smul_smul,mul_assoc,mul_comm (quotient _ _),cancel,arctan_zero,sub_zero,
    arctan_tan (by linarith [pi_pos]) (by linarith),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

def undo (a : ℝ) (w : W) := expand ((1+a*w.fst)⁻¹ • w.snd)

lemma undo_smooth (a : ℝ) {w : W} (hw : 0 < 1+a*w.fst) :
    ContDiffAt ℝ ∞ (undo a) w := by
  have h := (prodContinuousLinearEquiv 2 ℝ ℝ E).contDiff.contDiffAt (x:=w) (n:=∞)
  exact expand_smooth.contDiffAt.comp w
    (((contDiffAt_const.add (contDiffAt_const.mul h.fst)).inv hw.ne').smul h.snd)

lemma undo_N (p : Z) (hp : p ∈ N.source) :
    0 < 1 + 1*(polarImage p).fst ∧ undo 1 (polarImage p) = N p := by
  obtain ⟨⟨s,y⟩,rfl⟩ := collapse_surjective π p
  change s.val < π at hp
  rw [polar_label,N,north_label pi_pos s hp]
  change 0 < 1 + 1 * cos s.val ∧
    expand ((1+1*cos s.val)⁻¹ • sin s.val • y.val) = _
  rw [one_mul]
  exact ⟨(half_angle s.property.1 hp).1,expand_ray y s.property.1 hp⟩

lemma undo_S (p : Z) (hp : p ∈ S.source) :
    0 < 1 + (-1)*(polarImage p).fst ∧ undo (-1) (polarImage p) = S p := by
  obtain ⟨⟨s,y⟩,rfl⟩ := collapse_surjective π p
  have ht : 0 < s.val := (south_mem pi_pos m _).mp hp
  rw [polar_label,S,south_label pi_pos m s ht]
  change 0 < 1 + (-1) * cos s.val ∧
    expand ((1 + (-1)*cos s.val)⁻¹ • sin s.val • y.val) = (π-s.val) • y.val
  rw [neg_one_mul,← cos_pi_sub,← sin_pi_sub s.val]
  exact ⟨(half_angle (sub_nonneg.mpr s.property.2) (by linarith)).1,
    expand_ray y (sub_nonneg.mpr s.property.2) (by linarith)⟩

def unpack (z : S7) := iso.symm z.val

lemma unpack_smooth : ContMDiff (𝓡 7) 𝓘(ℝ,W) ∞ unpack :=
  iso.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere

lemma unpack_eq (z : S7) : unpack z = polarImage (homeo.symm z) := by
  have he : point (homeo.symm z) = z := homeo.apply_symm_apply z
  unfold unpack
  exact (congrArg (fun x : S7 => iso.symm x.val) he.symm).trans (iso.symm_apply_apply _)

lemma back_at (e : OpenPartialHomeomorph Z E) (he : e ∈ atlas E Z) (a : ℝ)
    (h : ∀ p : Z, p ∈ e.source → 0 < 1 + a*(polarImage p).fst ∧
      undo a (polarImage p) = e p) (z : S7) (hz : homeo.symm z ∈ e.source) :
    ContMDiffAt (𝓡 7) 𝓘(ℝ,E) ∞ homeo.symm z := by
  have hh : 0 < 1 + a*(unpack z).fst := by rw [unpack_eq]; exact (h _ hz).1
  have hand : undo a (unpack z) ∈ e.target := by
    rw [unpack_eq,(h _ hz).2]
    exact e.map_source hz
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (undo a (unpack z)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) hand
  have hi := (undo_smooth a hh).contMDiffAt.comp z (unpack_smooth z)
  apply (hs.comp z hi).congr_of_eventuallyEq
  filter_upwards [homeo.symm.continuous.continuousAt.eventually
    (e.open_source.eventually_mem hz)] with q hq
  change homeo.symm q = e.symm (undo a (unpack q))
  rw [unpack_eq,(h _ hq).2,e.left_inv hq]

lemma back_smooth : ContMDiff (𝓡 7) 𝓘(ℝ,E) ∞ homeo.symm := by
  intro z
  rcases cover (homeo.symm z) with h|h
  · exact back_at N N_atlas 1 undo_N z h
  · exact back_at S S_atlas (-1) undo_S z h

def roundDiffeo : Z ≃ₘ⟮𝓘(ℝ,E),𝓡 7⟯ S7 :=
  ⟨homeo.toEquiv,point_smooth,back_smooth⟩

end Diameter.Paper.RoundDouble

namespace Diameter.Paper
open MarkedDouble RoundDouble

theorem standard_identity : StandardIdentity := by
  let h₂ : (0:ℝ) < 2 := by norm_num
  letI := charts h₂ m
  letI := RoundDouble.charted
  exact ⟨(rescaleDiffeomorph h₂ pi_pos m).trans roundDiffeo⟩

theorem different_of_exoticDPR (h : ExoticDPR) : DifferentDoubles :=
  different_of_exotic h standard_identity

theorem alternation_of_exoticDPR (h : ExoticDPR) (b : ℕ → Schedule) :
    ¬ TailDiffeomorphic b := alternation_not_stable (different_of_exoticDPR h) b

#print axioms standard_identity
#print axioms different_of_exoticDPR
#print axioms alternation_of_exoticDPR
end Diameter.Paper
