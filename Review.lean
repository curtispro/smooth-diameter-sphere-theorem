import RefereeConclusion

/-!
# What to read before opening the proofs

Curtis Pro, Almost maximal diameter and smooth stability in dimension seven.
These checks report the main statements and verify the explicit radius formula.
Compare the printed statements with Appendix B and the source links in README.md.
-/

-- 1. Read the explicit hypothesis alongside the combined conclusion.
#print Diameter.Paper.ExoticDPR
#check Diameter.Paper.both_of_exoticDPR
#print axioms Diameter.Paper.both_of_exoticDPR
#print Diameter.Paper.SmoothDiameterSeven
#print Diameter.Paper.TailDiffeomorphic

-- 2. Identify the map, collar and structure on the identity double.
#check Diameter.Paper.original_formula
#check Diameter.Paper.original_at_seam
#check Diameter.Paper.original_on_collar
#check Diameter.Paper.standard_identity

-- 3. The angular path and the general construction using it.
#check Diameter.Paper.original_path
#print axioms Diameter.Paper.original_path
#check Diameter.Paper.proposition_two
#print axioms Diameter.Paper.proposition_two
#check Diameter.Paper.refereed_generator

-- 4. Theorem A on the marked doubles and Theorem B for prescribed sequences.
#check Diameter.Paper.original_powers
#print axioms Diameter.Paper.original_powers
#print Diameter.Paper.linkBound
#check Diameter.Paper.linkBound_range

-- The endpoint displayed in the paper, including the factor 1/4.
example {t : ℝ} (ht : 0 < t) (α : ℝ) :
    Diameter.Paper.linkBound t α =
      Real.exp (-(1 / α)) / (4 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) := by
  rw [Diameter.Paper.linkBound, CapProfile.f, CapProfile.finish, Real.exp_neg]
  have hp : 0 < (1 + t ^ 2) ^ (1 / 4 : ℝ) := by positivity
  have he := Real.exp_pos (1 / α)
  field_simp

#check Diameter.Paper.simultaneous_small_links
#check Diameter.Paper.finite_small_links
#print axioms Diameter.Paper.finite_small_links
#check Diameter.Paper.prescription_small_links
#print axioms Diameter.Paper.prescription_small_links
#check Diameter.Paper.instability_small_links_of_exoticDPR
#print axioms Diameter.Paper.instability_small_links_of_exoticDPR
#check Diameter.Paper.refereed_prescription
#print axioms Diameter.Paper.refereed_prescription
#check Diameter.Paper.referee_same_limit

-- 5. Check the curvature convention and the measure and distance definitions.
#print Diameter.AngularProof.Positive
#print Diameter.AngularProof.AllIndependent
#print Diameter.AngularProof.sectionAt
#print Diameter.QuotCheck.sec
#print Diameter.QuotCheck.num
#print Diameter.QuotCheck.gram
#print Diameter.QuotCheck.curvature
#print Diameter.AngularProof.Intrinsic
#check Diameter.ExplicitDisk.intrinsic
#print Diameter.AngularProof.intrinsicMeasure
#check Diameter.AngularProof.Common.length_formula
