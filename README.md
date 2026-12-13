# Almost maximal diameter and smooth stability in dimension seven

**Curtis Pro · California State University, Stanislaus**  
Lean 4.24.0 · Mathlib v4.24.0 · Formal companion to the December 13, 2026 manuscript

This project asks whether a smooth homotopy seven-sphere with sectional curvature greater than 1 and diameter greater than π/2 must be diffeomorphic to the standard sphere. It also studies noncollapsed Gromov–Hausdorff convergence of the marked doubles.

**Start with [the combined theorem](RefereeConclusion.lean#L17) and [its explicit hypothesis](Formal/SuspensionExotic.lean#L30).** Lean constructs the metrics on specified doubles. The step to a counterexample uses `ExoticDPR`, the assertion that one particular smooth double is not diffeomorphic to the standard 7-sphere. This is an argument to the theorem. An axiom list does not record theorem arguments.

**Theorem B now works for each sufficiently small fixed link radius.** The paths and a positive threshold are chosen first. For every radius up to and including that threshold, one positive lower bound for seven-dimensional Hausdorff measure works for all 28 markings and every index of every admissible sequence. The bound may depend on the radius.

[Review.lean](Review.lean) collects the commands to read the statements. [Sample Lean output](Review-output.txt) is available without installation. Use the original source links below to see the full syntax, including local instances suppressed by Lean's pretty printer.

The [interactive guide](docs/index.html) connects each main statement to its source. Use [Download raw file](https://raw.githubusercontent.com/curtispro/smooth-diameter-sphere-theorem/main/docs/index.html) to save the HTML and open the saved file in a browser. In a local checkout, open `docs/index.html` directly. Search, links to declarations and the Lean source viewer all work offline. The saved file contains all 244 proof modules and works without a web server or sign-in. Treat the downloaded file with the same care as the source. It reads a static copy of the sources. Run `python3 tools/guide.py` to refresh the guide after edits, checking that the references still point to the intended declarations. The source files in the repository are authoritative.

## Where the paper meets the code

The following theorem names are in `Diameter.Paper`.

| Paper | Lean declaration | What to check |
| --- | --- | --- |
| Proposition 1 | [original_path](Formal/OriginalMark.lean#L47) | The round metric is joined to its pullback by the original attaching map, with constant end intervals. [proposition_one](Formal/PaperTheorem.lean#L33) uses the compressed representative. |
| Proposition 2 | [proposition_two](Formal/PaperTheorem.lean#L47) | Under the dimension and positive angular curvature conditions, the diameter is π/k for every k > 1. For a finite family, [finite_small_links](RefereeAssembly.lean#L113) gives a choice for each fixed radius. |
| Joining the two | [refereed_generator](RefereeAssembly.lean#L30) | For the original map the path is chosen before the requested diameter D in (0,π). |
| Theorem A | [original_powers](Formal/CompletePaper.lean#L76) | Every natural power of the map works. Set k = π/D. Identifying the resulting smooth types uses topology outside Lean. |
| Theorem B | [prescription_small_links](RefereeAssembly.lean#L156) and [referee_same_limit](RefereeAssembly.lean#L52) | The fixed radius determines the limiting distance. Any sequence of diameters in (π/2, π) tending to π is allowed. The order of the markings can vary freely. |
| Alternation for each radius | [instability_small_links_of_exoticDPR](RefereeConclusion.lean#L48) | The alternating sequence fails to stabilize for every permitted fixed radius and diameter sequence, assuming the same topological hypothesis. |
| The counterexamples | [both_of_exoticDPR](RefereeConclusion.lean#L17) | Under [ExoticDPR](Formal/SuspensionExotic.lean#L30), the restricted [diameter assertion](Formal/SuspensionStatement.lean#L38) fails and the alternating sequence has no [pairwise diffeomorphic tail](RefereeAlternation.lean#L69). |

The [radius threshold](RefereeAssembly.lean#L64) is
`c* = f(t₀) / (4T)`, where `T = t₀ exp(1/α)`. The proof of
[simultaneous_small_links](RefereeAssembly.lean#L83) keeps the same starting point and rate throughout the interval 0 < c ≤ c* < 1/4. Each subsequent scale can be taken arbitrarily small. The [formula check](Review.lean#L37) verifies the equivalent endpoint
`exp(−1/α) / (4(1+t₀²)^(1/4))`. The [uniform band comparison](RefereeBand.lean#L12) includes the endpoint k = 2. Theorem B uses 1 < k < 2, corresponding to π/2 < D < π. [refereed_prescription](RefereeAssembly.lean#L230) retains the earlier one-radius conclusion as a corollary.

## Requested mathematical checks

1. **Which two disks are glued?** Compare the [quaternionic formula](Formal/Blakers.lean#L24), [action](Formal/Blakers.lean#L159), [attaching map](Formal/Blakers.lean#L184) and [original_formula](Formal/OriginalMark.lean#L22) with [Durán’s original construction](https://doi.org/10.1023/A:1013163427655) and the convention for the powers in Durán, Püttmann and Rigas, [An infinite family of Gromoll–Meyer spheres](https://arxiv.org/abs/math/0610349), §4, proof of Theorem 1. Inspect [the seam and collar](Formal/SuspensionAttaching.lean#L14), [the two charts](Formal/MarkedDouble.lean#L225) and [the identity double](RefereeIdentity.lean#L260). Are the action, overlap and smooth structures the intended ones?
2. **Which planes satisfy the bound?** Check [Angular](Formal/MarkedDouble.lean#L462), [Positive](Formal/AngularKoszul.lean#L50) and [frame existence](Formal/AngularFrame.lean#L66). On the double, follow [AllIndependent](Formal/AngularIndependent.lean#L24) through [sectionAt](Formal/AngularCoordinates.lean#L67), [the connection](Formal/QuotCheckMetric.lean#L42), [curvature](Formal/QuotCheck.lean#L32) and [the Gram denominator](Formal/QuotCheckMetric.lean#L186). These project definitions use local coordinates. Check the sign and the strict bound for every independent pair.
3. **Which metric gives the diameter?** [Intrinsic](Formal/AngularConclusion.lean#L216) asserts a diameter equality. [ExplicitDisk.intrinsic](Formal/ExplicitDisk.lean#L316) relates its distance to the [Riemannian metric](Formal/ExplicitDisk.lean#L259) that enters the curvature calculation.
4. **What converges?** Inspect [Certified](Formal/AngularFamily.lean#L64), [the measure](Formal/AngularHausdorff.lean#L19), [polar costs](Formal/SuspensionCost.lean#L41), [length_formula](Formal/CommonSuspension.lean#L52) and [alternation](RefereeAlternation.lean#L60). The formal lower bound is for Hausdorff measure. The paper separately discusses Riemannian volume, the round-link suspension interpretation, Alexandrov curvature and the singular points.

The classification by 28 oriented classes and 15 unoriented types uses the literature. The alternating argument needs only the distinction between the two indicated doubles.

## Reproduce the checks

See the [clean build record for the interval theorem](Checks/clean-build.txt), its [successful GitHub run](https://github.com/curtispro/smooth-diameter-sphere-theorem/actions/runs/49121370064), [all GitHub Actions runs](https://github.com/curtispro/smooth-diameter-sphere-theorem/actions/workflows/verify.yml) and [Appendix A instructions](Checks/README.md). The two symbolic calculations and 128 seeded tests run separately from Lean. The workflow also checks the source hashes and regenerates the guide.

Use a clean checkout with [elan](https://lean-lang.org/install/), Git, Bash and access to the dependency repositories. Start in the directory containing `lakefile.toml`. The included manifest fixes Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and records its transitive dependencies. Leave the manifest in place to reproduce this revision.

```bash
set -e
sha256sum --check --quiet SHA256SUMS
lean --version
lake exe cache get
lake build
lake env lean -DwarningAsError=true Review.lean
lake env bash replay.sh .lake/build/lib/lean
```

The default targets include the 238 core modules, six supplementary proof modules, both dependency audits and the review commands. The cache command retrieves Mathlib artifacts. The final command uses Lean's own kernel and imports the external dependencies. It replays the project declarations from compiled objects, compares types and checks the axiom dependencies. See [KernelReplay.lean](KernelReplay.lean). It expects this revision's declaration counts. A changed proof can legitimately change those counts. Review any differences before updating the check.

An alternative for Unix systems with Python 3 is `lake env python3 verify_and_replay.py > fresh.log` after dependency setup. It compiles all 244 proof modules, both audits and the review commands in a fresh temporary directory. Warnings are treated as errors. It then replays the declarations. Use `AUDIT_JOBS=1` for less parallelism. This route leaves no local compiled modules for the editor. Use the normal Lake build for interactive editing of [Review.lean](Review.lean).

### Interpreting success

- [Audit.lean](Audit.lean) checks the core and [ReviewAudit.lean](ReviewAudit.lean) checks the six supplementary modules. The expected axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
- The reference replay checks 6,223 distinct declarations, including 4,623 theorem declarations. Among the 6,239 records are 15 duplicates with matching types and values and one unsafe compiler helper outside logical replay. The recursive definition itself is checked.
- Compare the [kernel replay](KernelReplay-output.txt) and [sample statements](Review-output.txt) with fresh output from the commands above. Only external dependencies may be taken from cache. The replay requires 244 distinct module names. It checks the presence of the band comparison, the fixed-radius isometry and the strengthened conclusions, and rejects additional unsafe or partial declarations. The closed-form identity in `Review.lean` is an example checked during compilation, outside the replay inventory.

## Reporting a problem

Identify the commit or release, link to the exact declaration, state the intended mathematical assertion and describe the discrepancy. For build failures include the Lean version, operating system, command and first error. A concern about a definition is worth reporting even when the build succeeds.

## Provenance

The original draft has TeX SHA-256 `3a5ee0ad17e1b5cc1b8e9baf36f4423a2fddd1dccd5ead6858538e0705910211`. The subsequent draft, before the interval of radii was added, has TeX SHA-256 `a089b777867efd01eeb62e9c38ee8da381ab26dd4d409b48bf348ebb9dc4b707`.

[The interval theorem](https://github.com/curtispro/smooth-diameter-sphere-theorem/tree/d672f21866e2bdf274cd2e610c21aaeec4fe4c18) introduced the uniform choice of radius and measure bound. The archived clean build in `Checks/clean-build.txt` covers that revision. The current verification additionally checks the explicit formula for the threshold and extends the comparison lemma to k = 2.

The revised December 13 manuscript cites [proof commit `0cbcd88f51f0`](https://github.com/curtispro/smooth-diameter-sphere-theorem/tree/0cbcd88f51f00913a33941e393722eff788f5fed). Its TeX SHA-256 is `9fc156a5c1d889d816a5b5f89a5218149a54634358428fa8d34452cce1baf935` (UTF-8, LF, including the final newline). The follow-up commit records the digest in this README and the offline guide.

OpenAI's ChatGPT assisted in developing the manuscript, Lean formalization and symbolic calculations. The six files whose names start with `Referee` contain supplementary formal arguments. Their historical names imply no external endorsement.
