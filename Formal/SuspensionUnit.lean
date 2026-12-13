import Formal.SuspensionRescale
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! An exact unit-disk presentation of the marked manifold. Both disk
parametrizations extend smoothly across the boundary and on a two-sided
collar the radial sign reverses while the direction changes by the mark. -/
noncomputable section
open Set Filter Topology Manifold IsManifold
open scoped ContDiff
namespace Diameter.MarkedDouble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : ℝ} {x : E}

def unitSeam (m : Mark E) := glue (show (0:ℝ) < 2 by norm_num) m

theorem half_unit (E : Type*) [NormedAddCommGroup E] :
    (Metric.closedBall (0:E) ((2:ℝ)/2)) = Metric.closedBall (0:E) 1 := by norm_num

theorem unit_identification (m : Mark E) (X Y : HalfBall E 2) :
    unitSeam m (.inl X) = unitSeam m (.inr Y) ↔
      ‖X.val‖ = 1 ∧ Y.val = m.σ X.val := by
  rw [unitSeam,glue_iff,show (2:ℝ)/2=1 by norm_num]
  apply and_congr_right
  intro h
  simp [cone,dir,h]

theorem seam_collar (m : Mark E) (hx : ‖x‖ = 1) (hs : s ∈ Ioo (-1:ℝ) 1) :
    let h₂ : (0:ℝ) < 2 := by norm_num
    let X := (1+s) • x
    let Y := (1-s) • m.σ x
    X ∈ (north E h₂).target ∧ Y ∈ (south h₂ m).target ∧
    south h₂ m ((north E h₂).symm X) = Y ∧
    (north E h₂).symm X = (south h₂ m).symm Y := by
  intro h₂ X Y
  let r : Icc (0:ℝ) 2 := ⟨1+s,by constructor <;> linarith [hs.1,hs.2]⟩
  let p := collapse 2 (r,⟨x,mem_sphere_zero_iff_norm.mpr hx⟩)
  have hN : p ∈ (north E h₂).source :=
    show 1+s < 2 by linarith [hs.2]
  have hS : p ∈ (south h₂ m).source :=
    (south_mem h₂ m p).mpr (show 0 < 1+s by linarith [hs.1])
  have hX : north E h₂ p = X := north_label h₂ r hN ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hY : south h₂ m p = Y := by
    have h : 0 < r.val := (south_mem h₂ m p).mp hS
    unfold p
    rw [south_label h₂ m r h]
    change (2 - (1+s)) • m.σ x = _
    rw [show (2 - (1+s)) = 1-s by ring]
  rw [← hX,← hY,(north E h₂).left_inv hN,(south h₂ m).left_inv hS]
  exact ⟨(north E h₂).map_source hN,(south h₂ m).map_source hS,rfl,rfl⟩

theorem smooth_unit_disks (m : Mark E) :
    let h₂ : (0:ℝ) < 2 := by norm_num
    letI := charts h₂ m
    ∀ z : E, ‖z‖ ≤ 1 →
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (north E h₂).symm z ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (south h₂ m).symm z := by
  intro h₂
  letI := charts h₂ m
  letI := manifold h₂ m
  intro z hz
  have ht : ‖z‖ < 2 := by linarith
  have hn : north E h₂ ∈ atlas E (Double E 2) := Or.inl rfl
  have hs : south h₂ m ∈ atlas E (Double E 2) := Or.inr rfl
  exact ⟨contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas hn) ht,
    contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas hs) ht⟩

theorem unit_seam_quotient [FiniteDimensional ℝ E] (m : Mark E) :
    IsQuotientMap (unitSeam m) ∧ Function.Injective (unitSeam m ∘ Sum.inl) ∧
    Function.Injective (unitSeam m ∘ Sum.inr) :=
  ⟨glue_quotient (by norm_num) m,disk_injections (by norm_num) m⟩

theorem normalized_model {D : ℝ} (hD : 0 < D) (m : Mark E) :
    let h₂ : (0:ℝ) < 2 := by norm_num
    letI := charts hD m
    letI := charts h₂ m
    ∃ e : Double E D ≃ₜ Double E 2, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm :=
  smooth_rescaling hD (by norm_num) m

#print axioms seam_collar
#print axioms smooth_unit_disks
#print axioms unit_identification
#print axioms unit_seam_quotient
#print axioms normalized_model
end Diameter.MarkedDouble
