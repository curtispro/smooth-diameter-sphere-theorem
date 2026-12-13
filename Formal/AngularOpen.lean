import Formal.AngularTransport
import Formal.QuotCheckSlice

/-! # Direct Cartesian curvature of the open north disk -/

noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

def DiskPlanes (A : E → SliceChart.Form E) (z : E) : Prop :=
  ∀ P : Submodule ℝ E, finrank ℝ P = 2 →
    ∃ X Y : E, Submodule.span ℝ {X,Y} = P ∧
      QuotCheck.gram A z X Y = 1 ∧ 1 < QuotCheck.sec A z X Y

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem Panel.disk_curvature {p : SpherePath E} (t : Panel g V p)
    {s : ℝ} {u : ℝ → ℝ} (hs : s ∈ Ioo 0 b.L)
    (hg : t.Germ b s u)
    (hr : SliceChart.Regular (SliceChart.warp b.w u t.H)
      (SliceChart.pull u t.C) (SliceChart.shape b.w u t.B) (s,0))
    (ht : t.Planes b s u) : DiskPlanes (N g b) (s • position p) := by
  intro P hP
  obtain ⟨U,W,hspan,hgram,hcurv⟩ := t.preferred_planes hs hg ht P hP
  refine ⟨_,_,hspan,hgram,?_⟩
  let H := QuotCheck.block (SliceChart.warp b.w u t.H)
  have hh := t.disk_metric hs
  have hf := t.disk_smooth_near s
  have hd := t.disk_near hs.1
  have he : ∀ᶠ q in 𝓝 (s,(0:V)), ∀ X Y, H q X Y =
      N g b (t.disk q) (fderiv ℝ t.disk q X) (fderiv ℝ t.disk q Y) := t.disk_germ hs hg
  have hm := pulled_metric hh hf hd he
  have hq := pulled_sec hh hf hd he U W
  rw [t.disk_zero] at hq
  rwa [← hq, ← QuotCheck.slice_eq hr hm]

theorem open_disk {A : AngularC E V} {B : AngularB E V}
    (h : Everywhere g V A B b) {z : E} (hz : ‖z‖ ∈ Ioo 0 b.L) :
    DiskPlanes (N g b) z := by
  obtain ⟨u,_,_,hu,charts⟩ := h.1 _ hz
  let y : UnitSphere E := ⟨dir z,mem_sphere_zero_iff_norm.mpr
    (norm_dir (norm_pos_iff.mp hz.1))⟩
  obtain ⟨t,_,_,hg,hr,ht⟩ := charts y
  have he : ‖z‖ • position (⟨u ‖z‖,hu⟩,y) = z := smul_inv_smul₀ hz.1.ne' z
  have hd := t.disk_curvature hz hg hr ht
  rwa [he] at hd

#print axioms Panel.disk_curvature
#print axioms open_disk
end Diameter.AngularProof
