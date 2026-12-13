import Formal.PaperTheorem

/-! # The precise, uncompressed attaching map

Append the pullback of the round metric by the reverse compression
isotopy. This gives the geometric assertions on the doubles formed with
the original formula word for word on the unit sphere, bypassing any need
to extend an isotopy across the disks.
-/
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Paper
open TwistMark MarkedDouble MetricPath AngularProof
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

def dpr : Mark Space := mark a_pos (t := 0) (by simp)

theorem original_formula (x : Space) (hx : ‖x‖ = 1) :
    embed (dpr.σ x) = Blakers.attach (embed x) := (initial a_pos hx).1

def isotopyMetric (u : ℝ) (x : Space) : Bilin Space :=
  ExplicitDisk.pull (innerSL ℝ) (fderiv ℝ (pos TwistMetric.a u) x)

theorem isotopy_route (h : Admissible Six (MetricPath.round : Tensor Space)) :
    Route Six (pullback dpr MetricPath.round) (pullback generator MetricPath.round) := by
  refine ⟨isotopyMetric,Same.refl _,Same.refl _,?_⟩
  intro t ht
  refine ⟨h.pull (mark a_pos ht),?_⟩
  intro x hx
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (pos TwistMetric.a)) (t,x) :=
    (joint_twists a_pos ht hx).1
  exact pull_smooth (q := fun _ => innerSL ℝ) contDiffAt_const
    (smooth_partial (f := pos TwistMetric.a) hh)

theorem original_route :
    Route Six MetricPath.round (pullback dpr MetricPath.round) := by
  obtain ⟨g,D,k⟩ := construction
  have h : Admissible Six (MetricPath.round : Tensor Space) := by
    obtain ⟨f,_,h₁,hf⟩ := D
    exact (hf 1 (by simp)).at_time.congr h₁
  exact ((D.reverse.concat k).concat (D.pull generator)).concat (isotopy_route h).reverse

theorem original_path : ∃ g : Angular dpr, Positive g Six ∧
    (∀ u, u ≤ 1/4 → g.h u = g.h 0) ∧ (∀ u, 3/4 ≤ u → g.h u = g.h 1) := by
  obtain ⟨g,h,hl,hr⟩ := original_route.close
  exact ⟨g,MetricPath.positive g h,hl,hr⟩

theorem original_family : Family28 dpr Six := family28 dim7 dim2 original_route

theorem original_diameter :
    (∀ x : Space, ‖x‖ = 1 → embed (dpr.σ x) = Blakers.attach (embed x)) ∧
    ∃ (g : Angular dpr) (b : Schedule),
      π/2 < 2*π/3 ∧ Intrinsic g b (2*π/3) ∧
        (letI := charts b.length_pos dpr
         letI := manifold b.length_pos dpr
         AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨g,hg,_,_⟩ := original_path
  obtain ⟨b,h,hl⟩ := two_thirds g dim7 dim2 hg
  exact ⟨original_formula,g,b,hl,h.distance,all_independent h⟩

#print axioms original_formula
#print axioms original_path
#print axioms original_family
#print axioms original_diameter
end Diameter.Paper
