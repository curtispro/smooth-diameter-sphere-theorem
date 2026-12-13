import Formal.EndCheckPole

/-!
# Joint parameter smoothness through the two centers

The divided differences are linear in f. Hence the rounded Cartesian
base metric, and the fiber-radius deformation, are jointly smooth in
the deformation parameter and the Cartesian variable at either pole.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck
open Return
variable {f g : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quotient_path (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    quotient (path t f g) = path t (quotient f) (quotient g) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, quotient_zero, (path_derivatives hf hg t).1]
    simp only [path, quotient_zero]
  apply mul_left_cancel₀ hx
  rw [cancel]
  simp only [path,blend]
  linarith only [congrArg (fun y => (1-t)*y) (cancel f x), congrArg (fun y => t*y) (cancel g x)]

theorem even_path (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EvenGerm f) (he' : EvenGerm g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => path p.1 f g ‖p.2‖) := by
  have h₁ : ContDiff ℝ ∞ (fun p : ℝ × E => f ‖p.2‖) := (he.radial hf).comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ (fun p : ℝ × E => g ‖p.2‖) := (he'.radial hg).comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).mul h₁).add (contDiff_fst.mul h₂)

theorem joint_correction (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : Pole f) (hq : Pole g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => correction (path p.1 f g) ‖p.2‖) := by
  have h₁ : EvenGerm (quotient f) := OddGerm.quot hp.1
  have h₂ : EvenGerm (quotient g) := OddGerm.quot hq.1
  have h₃ := quotient_smooth hf
  have h₄ := quotient_smooth hg
  have h₅ := even_path (E := E) h₃ h₄ h₁ h₂
  have h₆ := even_path (E := E) (quotient_smooth (quotient_smooth h₃))
    (quotient_smooth (quotient_smooth h₄)) (h₁.quot h₃).quot (h₂.quot h₄).quot
  simp only [correction, quotient_path hf hg, quotient_path h₃ h₄,
    quotient_path (quotient_smooth h₃) (quotient_smooth h₄)]
  exact (contDiff_const.add h₅).neg.mul h₆

theorem joint_metric (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : Pole f) (hq : Pole g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => cart (path p.1 f g) p.2) := by
  have hh := joint_correction (E := E) hf hg hp hq
  have hi : ContDiff ℝ ∞ (fun z : ℝ × E => innerSL ℝ z.2) :=
    (innerSL ℝ).contDiff.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun _ : ℝ × E => (innerSL ℝ : Form E)) := contDiff_const
  have hn : ContDiff ℝ ∞ (fun z : ℝ × E => ⟪z.2,z.2⟫) := contDiff_snd.inner ℝ contDiff_snd
  unfold cart make
  exact (h0.add (hh.smul (hi.smulRight hi))).sub ((hh.mul hn).smul h0)

theorem joint_fiber (hf : ContDiff ℝ ∞ f) (he : EvenGerm f) (b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => path p.1 f (fun _ => b) ‖p.2‖) :=
  even_path hf contDiff_const he (Eventually.of_forall fun _ => rfl)

theorem smooth_return {L ε A : ℝ} (h : Splice.Good L ε A f g) (b : ℝ) :
    (ContDiff ℝ ∞ (fun p : ℝ × E => cart (path p.1 f (roundProfile L)) p.2)) ∧
    (ContDiff ℝ ∞ (fun p : ℝ × E => cart (fun r => path p.1 f (roundProfile L) (L-r)) p.2)) ∧
    (ContDiff ℝ ∞ (fun p : ℝ × E => path p.1 g (fun _ => b) ‖p.2‖)) ∧
    (ContDiff ℝ ∞ (fun p : ℝ × E => path p.1 g (fun _ => b) (L-‖p.2‖))) := by
  have hL : 0 < L := by linarith [Real.pi_pos,h.room]
  have hf : ContDiff ℝ ∞ (fun r => f (L-r)) :=
    h.smoothF.comp (contDiff_const.sub contDiff_id)
  have hg : ContDiff ℝ ∞ (fun r => g (L-r)) :=
    h.smoothW.comp (contDiff_const.sub contDiff_id)
  have hs : ContDiff ℝ ∞ (fun r => roundProfile L (L-r)) := by
    rw [round_reverse hL]; exact round_smooth L
  have hp : Pole (fun r => roundProfile L (L-r)) := by
    rw [round_reverse hL]; exact round_pole hL
  exact ⟨joint_metric h.smoothF (round_smooth L) h.northPole (round_pole hL),
    joint_metric hf hs h.southPole hp,joint_fiber h.smoothW h.northEven b,
    joint_fiber hg h.southEven b⟩

#print axioms smooth_return
end Diameter.EndCheck
