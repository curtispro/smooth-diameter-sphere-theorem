import Formal.SuspensionBounds
import Formal.SuspensionVariation

/-!
# Separation for the infimum of polar costs

A short curve with its first endpoint two band widths from the tips stays
in the band, by the radial variation estimate. The angular variation then
gives a quantitative lower bound for the distance between directions.
The argument also treats routes through either tip and uses no minimizer.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble BandLimit
set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : Double E π} {c γ : ℝ}

theorem angle_le (c : ℝ) (x y : Double E π) : |level x - level y| ≤ D c x y := by
  apply le_csInf (costs_nonempty c x y)
  intro r hr
  have hx : level x ∈ Icc 0 π := x.property.1
  have hy : level y ∈ Icc 0 π := y.property.1
  rcases hr with h|h|⟨a,hx',hy',rfl⟩
  · rw [h,north,abs_sub_le_iff]
    constructor <;> linarith [hx.1,hy.1]
  · rw [h,south,abs_sub_le_iff]
    constructor <;> linarith [hx.2,hy.2]
  · rw [← hx',← hy',level_atAngle,level_atAngle,abs_sub_comm]
    exact displacement a c

theorem nonneg (c : ℝ) (x y : Double E π) : 0 ≤ D c x y :=
  (abs_nonneg _).trans (angle_le c x y)

theorem dir_atAngle (a : Arc E) (t : ℝ) : dir (atAngle a t).val.2 = a.Y t := by
  have hp := mul_pos (a.inside t).1 (sub_pos.mpr (a.inside t).2)
  change dir ((a.θ t * (π-a.θ t)) • a.Y t) = _
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos hp,a.unit,mul_one,inv_smul_smul₀ hp.ne']

theorem short_stays (a : Arc E) (c : ℝ) (hh : a.θ 0 ∈ band (2*γ))
    (hl : cost c a < γ) : InBand a γ := by
  intro t ht
  have h := (le_add_of_nonneg_right (abs_nonneg _)).trans_lt ((variation a c ht).trans_lt hl)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor <;> linarith [hh.1,hh.2]

theorem angular_le (hc : 0 < c) (hγ : 0 < γ)
    (hx : level x ∈ band (2*γ)) (y : Double E π) :
    min γ (link c γ * ‖dir y.val.2 - dir x.val.2‖) ≤ D c x y := by
  apply le_csInf (costs_nonempty c x y)
  intro r hr
  have hy : level y ∈ Icc 0 π := y.property.1
  rcases hr with h|h|⟨a,he,hf,rfl⟩
  · apply (min_le_left _ _).trans
    rw [h,north]
    linarith [hx.1,hy.1]
  · apply (min_le_left _ _).trans
    rw [h,south]
    linarith [hx.2,hy.2]
  · rcases le_or_gt γ (cost c a) with ht|ht
    · exact (min_le_left _ _).trans ht
    apply (min_le_right _ _).trans
    rw [← he,← hf,dir_atAngle,dir_atAngle]
    rw [← he,level_atAngle] at hx
    exact angular a hc hγ (short_stays a c hx ht)

private theorem reconstruct (x : Double E π) :
    (level x * (π-level x)) • dir x.val.2 = x.val.2 := by
  rw [level,← x.property.2]
  by_cases hx : x.val.2 = 0
  · simp [hx]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem separated (hc : 0 < c) {x y : Double E π} (h : D c x y = 0) : x = y := by
  have hl : level x = level y :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((angle_le c x y).trans_eq h))
  apply Subtype.ext
  refine Prod.ext hl ?_
  rw [← reconstruct x,← reconstruct y,← hl]
  by_cases hn : level x * (π-level x) = 0
  · rw [hn,zero_smul,zero_smul]
  have h₀ : 0 < level x := lt_of_le_of_ne x.property.1.1
    (fun hj => hn (by rw [← hj,zero_mul]))
  have hπ : 0 < π-level x := lt_of_le_of_ne (sub_nonneg.mpr x.property.1.2)
    (fun hj => hn (by rw [← hj,mul_zero]))
  let γ := min (level x) (π-level x) / 2
  have hγ : 0 < γ := half_pos (lt_min h₀ hπ)
  have hx : level x ∈ band (2*γ) := by
    unfold γ
    constructor <;> linarith [min_le_left (level x) (π-level x),
      min_le_right (level x) (π-level x)]
  have hp := mul_pos hc (sin_pos_of_pos_of_lt_pi hγ (by linarith [hx.1,hx.2]))
  have ha := (angular_le hc hγ hx y).trans_eq h
  rcases min_le_iff.mp ha with h₁|h₂
  · exact (hγ.not_ge h₁).elim
  have hd : dir y.val.2 = dir x.val.2 := by
    by_contra he
    exact (mul_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr he))).not_ge h₂
  rw [hd]

#print axioms angle_le
#print axioms nonneg
#print axioms angular_le
#print axioms separated
end Diameter.Suspension
