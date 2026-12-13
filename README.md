# Almost maximal diameter and smooth stability in dimension seven

**Curtis Pro · California State University, Stanislaus**  
Lean 4.24.0 · Mathlib v4.24.0 · Formal companion to the December 12, 2026 review manuscript

This project asks whether a smooth homotopy seven-sphere with sectional curvature greater than 1 and diameter greater than π/2 must be diffeomorphic to the standard sphere. It also studies noncollapsed Gromov–Hausdorff convergence of the marked doubles.

**Start with [the combined theorem](RefereeConclusion.lean#L17) and [its explicit hypothesis](Formal/SuspensionExotic.lean#L30).** Lean constructs the metrics on specified doubles. The step to a counterexample uses `ExoticDPR`, the assertion that one particular smooth double is not diffeomorphic to the standard 7-sphere. This is an argument to the theorem. An axiom list does not record theorem arguments.

[Review.lean](Review.lean) collects the commands to read the statements. [Sample Lean output](Review-output.txt) is available without installation. Use the original source links below to see the full syntax, including local instances suppressed by Lean's pretty printer.

The [interactive guide](docs/index.html) connects each main statement to its source. While signed in to GitHub, open the file, select **Download raw file**, then open the downloaded HTML in a browser. In a local checkout, open `docs/index.html` directly. Search, links to declarations and the Lean source viewer all work offline. No web server or sign-in is needed to read the saved copy, which contains all 244 proof modules. Treat the downloaded file with the same care as the source. It reads a static copy of the sources. Run `python3 tools/guide.py` to refresh the guide after edits, checking that the references still point to the intended declarations. The source files in the repository are authoritative.

## Where the paper meets the code

The following theorem names are in `Diameter.Paper`.

| Paper | Lean declaration | What to check |
| --- | --- | --- |
| Proposition 1 | [original_path](Formal/OriginalMark.lean#L47) | The round metric is joined to its pullback by the original attaching map, with constant end intervals. [proposition_one](Formal/PaperTheorem.lean#L33) uses the compressed representative. |
| Proposition 2 | [proposition_two](Formal/PaperTheorem.lean#L47) | Under the dimension and positive angular curvature conditions, the diameter is π/k for every k > 1. For finite families see [full_prescription](Formal/FullPrescription.lean#L36). |
| Joining the two | [refereed_generator](RefereeAssembly.lean#L30) | For the original map the path is chosen before the requested diameter D in (0,π). |
| Theorem A | [original_powers](Formal/CompletePaper.lean#L76) | Every natural power of the map works. Set k = π/D. Identifying the resulting smooth types uses topology outside Lean. |
| Theorem B | [refereed_prescription](RefereeAssembly.lean#L62) and [referee_same_limit](RefereeAssembly.lean#L52) | A common family, link parameter and measure lower bound precede the choice of diameter sequence. Compare the quantifiers over indices and the 28 powers. |
| The counterexamples | [both_of_exoticDPR](RefereeConclusion.lean#L17) | Under [ExoticDPR](Formal/SuspensionExotic.lean#L30), the restricted [diameter assertion](Formal/SuspensionStatement.lean#L38) fails and the alternating sequence has no [pairwise diffeomorphic tail](RefereeAlternation.lean#L69). |

## Requested mathematical checks

1. **Which two disks are glued?** Compare the [quaternionic formula](Formal/Blakers.lean#L24), [action](Formal/Blakers.lean#L159), [attaching map](Formal/Blakers.lean#L184) and [original_formula](Formal/OriginalMark.lean#L22) with Durán, Püttmann and Rigas, [An infinite family of Gromoll–Meyer spheres](https://arxiv.org/abs/math/0610349), §4, proof of Theorem 1. Inspect [the seam and collar](Formal/SuspensionAttaching.lean#L14), [the two charts](Formal/MarkedDouble.lean#L225) and [the identity double](RefereeIdentity.lean#L260). Are the action, overlap and smooth structures the intended ones?
2. **Which planes satisfy the bound?** Check [Angular](Formal/MarkedDouble.lean#L462), [Positive](Formal/AngularKoszul.lean#L50) and [frame existence](Formal/AngularFrame.lean#L66). On the double, follow [AllIndependent](Formal/AngularIndependent.lean#L24) through [sectionAt](Formal/AngularCoordinates.lean#L67), [the connection](Formal/QuotCheckMetric.lean#L42), [curvature](Formal/QuotCheck.lean#L32) and [the Gram denominator](Formal/QuotCheckMetric.lean#L186). These project definitions use local coordinates. Check the sign and the strict bound for every independent pair.
3. **Which metric gives the diameter?** [Intrinsic](Formal/AngularConclusion.lean#L216) asserts a diameter equality. [ExplicitDisk.intrinsic](Formal/ExplicitDisk.lean#L316) relates its distance to the [Riemannian metric](Formal/ExplicitDisk.lean#L259) that enters the curvature calculation.
4. **What converges?** Inspect [Certified](Formal/AngularFamily.lean#L64), [the measure](Formal/AngularHausdorff.lean#L19), [polar costs](Formal/SuspensionCost.lean#L41), [length_formula](Formal/CommonSuspension.lean#L52) and [alternation](RefereeAlternation.lean#L60). The formal lower bound is for Hausdorff measure. The paper separately discusses Riemannian volume, the round-link suspension interpretation, Alexandrov curvature and the singular points.

The classification by 28 oriented classes and 15 unoriented types uses the literature. The alternating argument needs only the distinction between the two indicated doubles. The accompanying research supplement is outside the scope of these proofs.

## Reproduce the checks

Use a clean checkout with [elan](https://lean-lang.org/install/), Git, Bash and access to the dependency repositories. Start in the directory containing `lakefile.toml`. The included manifest fixes Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and records its transitive dependencies. Leave the manifest in place to reproduce this revision.

```bash
set -e
lean --version
lake exe cache get
lake build
lake env lean -DwarningAsError=true Review.lean
lake env bash replay.sh .lake/build/lib/lean
```

The default targets include the 238 core modules, six supplementary proof modules, both dependency audits and the review commands. The cache command retrieves Mathlib artifacts. The final command uses Lean's own kernel and imports the external dependencies. It replays the project declarations from compiled objects, compares types and checks the axiom dependencies. See [KernelReplay.lean](KernelReplay.lean). It expects this revision's declaration counts. A changed proof can legitimately change those counts. Review any differences before updating the check.

An alternative for Unix systems with Python 3 is `lake env python3 verify_and_replay.py > fresh.log` after dependency setup. It compiles the 244 proof modules and both audits in a new temporary directory, with warnings treated as errors, then replays the declarations. Use `AUDIT_JOBS=1` for less parallelism. This route leaves no local compiled modules for the editor. Run the normal Lake build to use [Review.lean](Review.lean) interactively.

### Interpreting success

- [Audit.lean](Audit.lean) checks the core and [ReviewAudit.lean](ReviewAudit.lean) checks the six supplementary modules. The expected axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
- The reference replay checks 6,215 distinct declarations. Among the 6,231 records are 15 duplicates with matching types and values and one unsafe compiler helper outside logical replay. The recursive definition itself is checked.
- The [sample replay log](KernelReplay-output.txt) records a run using compiled objects. The sample review output was produced with the matching dependencies and previously built local proof objects. It is an example for comparison. A successful run on a clean checkout should be recorded separately.

## Reporting a problem

Identify the commit or release, link to the exact declaration, state the intended mathematical assertion and describe the discrepancy. For build failures include the Lean version, operating system, command and first error. A concern about a definition is worth reporting even when the build succeeds.

## Provenance

The manuscript source corresponding to this review has SHA-256 `3a5ee0ad17e1b5cc1b8e9baf36f4423a2fddd1dccd5ead6858538e0705910211`. The 244 mathematical modules are unchanged from the audit archive. OpenAI's ChatGPT assisted in developing the manuscript and Lean formalization and in preparing the review materials. The six files whose names start with `Referee` contain supplementary formal arguments. Their names do not imply an external referee's endorsement.
