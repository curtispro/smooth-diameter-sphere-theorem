import Formal.Cap
import Formal.Planes

/-!
A single uniform choice of clock and starting radius works for every
rank-two plane, in arbitrary dimensions at least three. This theorem
specifies the local geometric interface explicitly. The input frames on
the angular part are expressed in h-units, before multiplication by f².
-/
open scoped RealInnerProductSpace
open CapProfile Module
namespace Diameter.Varying

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

theorem positive (hE : 1 < Module.rank ℝ E)
    {κ K t₀ α t : ℝ} (hk : 0 < κ) (ht₁ : 1 ≤ t₀) (ht₂ : 8/κ ≤ t₀) (ht : t₀ ≤ t)
    (ha : 0 < α) (hs : small α K) (hc : (2*K*α)^2 < κ/16)
    {B : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
    (hd : HasDerivAt B D (clock α t₀ t)) (hB : ‖B (clock α t₀ t)‖ ≤ K)
    (hD : ‖D‖ ≤ K) (hL : ‖L‖ ≤ K)
    (Q : E → E → ℝ) (lower : ∀ X Y : E, Orthonormal ℝ ![X,Y] → κ ≤ Q X Y)
    (curv : Submodule ℝ (ℝ × E) → ℝ)
    (R : E → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ)
    (symm : ∀ X Y, R X (1,0) (0,Y) = R X (0,Y) (1,0))
    (frame : ∀ (X Y : E) (a b : ℝ), Orthonormal ℝ ![X,Y] → a^2 + b^2 = 1 →
      curv (Submodule.span ℝ {((0 : ℝ),X), (a,b • Y)}) = R X (a,b • Y) (a,b • Y))
    (rad : ∀ X : E, ‖X‖ = 1 → R X (1,0) (1,0) = ⟪riccati α t₀ B t X,X⟫)
    (mix : ∀ X Y : E, Orthonormal ℝ ![X,Y] → R X (1,0) (0,Y) = codazzi α t L X Y)
    (tan : ∀ X Y : E, Orthonormal ℝ ![X,Y] → R X (0,Y) (0,Y) =
      Cap.tang (Q X Y) (f t) (shape α t₀ B t) X Y)
    (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) : 0 < curv P := by
  refine Planes.positive_on_planes hE curv R symm frame ?_ P hP
  intro X Y a b hXY hab _
  have hx : ‖X‖ = 1 := hXY.1 0
  have hy : ‖Y‖ = 1 := hXY.1 1
  rw [rad X hx, mix X Y hXY, tan X Y hXY]
  exact Cap.all_planes hk ht₁ ht₂ ht ha hs hc (lower X Y hXY) hd hB hD hL hx hy hab

#print axioms positive
end Diameter.Varying
