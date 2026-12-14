# The eighth moment of a quartic Weyl sum via projective incidence

The [eight-page review note](Quartic-Moments.pdf) (12 December 2026) gives an elementary proof of a power saving over Hua's lemma for the unweighted quartic Weyl sum over all integers from 1 to M. The proofs of both moment bounds are fully formalised in Lean and independent of Bombieri–Lang.

**Literature update (14 December 2026).** The word “conditional” on page 1 of the note refers to the original hypothesis of [3]. Combining [3] and [4] gives the stronger eighth-moment bound $I_8(M)\ll_\varepsilon M^{4+\varepsilon}$. Cauchy–Schwarz with the fourth-moment bound then gives $I_6(M)\ll_\varepsilon M^{3+\varepsilon}$.

AI systems contributed substantially to the proof design, implementation and exposition. External mathematical review and priority assessment remain open.

## Inspect the statement first

The [single-file edition](QuarticStandalone.lean) imports Mathlib only. Its final commands print both moment statements and the axiom sets for all four principal results. The right-hand side is a real power, the integration domain is the full unit interval, and the quantifiers put the same positive constant before all positive integer lengths.

| Result | Modular source | Name in Lean | Single-file line |
|---|---|---|---|
| Eighth moment, 44/9 + ε | [QuarticMoment](Lean/QuarticMoment.lean) | Quartic.Moment.eighth_moment | 5724 |
| Sixth moment, 31/9 + ε | [QuarticMoment](Lean/QuarticMoment.lean) | Quartic.Moment.sixth_moment | 5735 |
| Equation (4) | [UniformFour](Lean/UniformFour.lean) | Quartic.Moment.uniform_four | 5818 |
| Proposition 3 | [UniformCubic](Lean/UniformCubic.lean) | Quartic.PropThree.uniform_cubic | 5670 |

In (4), the prime scale satisfies P ≥ 32768 and P⁹ ≤ M. In Proposition 3, P ≥ 1 and P³ ≤ M suffice. The latter holds for any finite set of integer positions bounded by 2M in absolute value, any set of at most 64MP³ nonnegative shifts and any tuple satisfying the stated prime and sign conditions. The constants depend only on ε.

## Reproduce the checks

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The package includes the toolchain file, Lake configuration and dependency manifest. It omits compiled objects and binaries.

With those dependencies already available in a matching Mathlib project, run either of these from that project's root, substituting the absolute path where you unpacked the archive.

```sh
lake env lean -j2 -DautoImplicit=false -DwarningAsError=true /path/to/QuarticStandalone.lean
sh /path/to/Lean/replay.sh "$PWD" all
```

The first command needs only Lean and Mathlib. The second compiles all 62 modules into a new temporary directory, compiles the audit module, exports the 291 named results and their dependencies, and invokes `leanchecker --from-export` and `nanoda_bin`. Full replay requires `leanexport`, `leanchecker` and `nanoda_bin` on the Lake environment's PATH. The Nanoda configuration rejects axioms outside propext, Classical.choice and Quot.sound. Use `lean` instead of `all` for a strict source build and the axiom list alone.

For a fresh project with the stated Lean release, run these commands from the extracted directory. Dependency setup needs network access unless the pinned dependencies and cache are already available.

```sh
lake exe cache get
lake build Review
```

The standard Lake build may advise migrating individual imports to Lean's module system. The strict compilation and the exported proof checks are recorded separately. An archive integrity check is available with `shasum -a 256 -c SHA256SUMS` from the extracted directory.

## Proof map

- **Pages 1–2.** [Prime averaging](Lean/WeylShift.lean), [orthogonality](Lean/FourierIntegral.lean), [the mean and centred variance](Lean/ShiftIntegral.lean) and the [finite form of (4)](Lean/EquationFour.lean) use actual sums and integrals. [Fourth differences](Lean/FourthDiff.lean), [mixed energies](Lean/MixedEnergy.lean) and [exceptional tuples](Lean/Exceptional.lean) handle all sixteen sign choices. [TupleCount](Lean/TupleCount.lean) and [TupleInject](Lean/TupleInject.lean) keep the ordered inputs and the shift.
- **Pages 3–4.** [Integral basis](Lean/LatticeBase.lean), [Gram determinant](Lean/LatticeDet.lean), [basis reduction](Lean/LatticeReduce.lean) and [level coordinates](Lean/LatticeChart.lean) give the translated box. [NoLine](Lean/NoLine.lean), [Split](Lean/Split.lean) and [Secant](Lean/Secant.lean) give the intersection bound over the base field.
- **Pages 5–6.** [ConcretePlane](Lean/ConcretePlane.lean) constructs all the incidence data used by [Proposition](Lean/Proposition.lean). [Gram](Lean/Gram.lean), [Incidence](Lean/Incidence.lean), [Expansion](Lean/Expansion.lean) and [Rectangle](Lean/Rectangle.lean) establish two-sided domination and the translated-box estimate.
- **Page 7.** [Layer](Lean/Layer.lean) counts the zero slice once per index, retaining repeated moduli. [Assembly](Lean/Assembly.lean) bounds preimages of the good radical. [CubicBound](Lean/CubicBound.lean) supplies the finite Proposition 3. An auxiliary root bound named R in this file is unrelated to the paper's actual shift limit.
- **Page 8.** [FiniteMoment](Lean/FiniteMoment.lean) combines the two finite estimates. [DivisorGrowth](Lean/DivisorGrowth.lean), [DyadicPrimes](Lean/DyadicPrimes.lean), [ScaleLaws](Lean/ScaleLaws.lean) and [MomentLift](Lean/MomentLift.lean) cover the asymptotics and all lengths. Monotonicity is proved for the integrated moment by orthogonality. [Sixth](Lean/Sixth.lean) gives the corollary. The two uniform estimates above can be read separately. The main theorem uses the finite estimates directly.

The revised argument replaces the earlier prime-power analysis. It does not validate the superseded lemmas. No arbitrary-subset estimate with a density saving or Goldbach assertion is made here.

## Records and attribution

The [modular replay log](Verification/replay.log) includes hashes, axiom reports, the independent kernel's rendering of both statements and the result of checking 50,216 declarations including dependencies. The [single-file log](Verification/standalone.log) covers the four principal claims. A [statement-only extract](Verification/main-statements.txt) is available for convenient inspection of the two moment statements from an earlier, narrower export. Counts from different exports overlap and should never be added.

The modular and single-file editions contain the same underlying proofs. The latter collects the Mathlib imports and scopes each source file separately. The section on dyadic primes adapts the Bertrand argument by Patrick Stevens and Bolton Bailey in Mathlib, with the dyadic product retained and a quantitative rescaling. Its copyright notice appears in the source. The [Apache 2.0 license](Lean/LICENSE) accompanies the adapted material.

The PDF is the paginated review copy. The [text](Quartic-Moments.md) and [TeX](Quartic-Moments.tex) are editable sources. The review PDF was compiled from the included TeX source with Tectonic 0.17.0. Run `tectonic Quartic-Moments.tex` in this directory to rebuild it.

### References

1. T. D. Wooley, [Analytic Number Theory: The Circle Method](https://www.math.purdue.edu/~twooley/2023ant/2023antnotes.pdf#page=17), Lemma 4.1.
2. K. Hughes and T. D. Wooley, [Discrete restriction for (x, x³) and related topics](https://doi.org/10.1093/imrn/rnab113), Theorem 4.1.
3. M. Davidson and T. D. Wooley, [Bombieri–Lang, Hypothesis K*, and Waring's problem](https://hexagonmath.org/2612.01182v1), Theorem 1.2. Davidson and Wooley originally assumed weak Bombieri–Lang over $\mathbb{Q}$ (Conjecture 1.1). The proof of strong Bombieri–Lang presented in the preprint [4] supplies this hypothesis.
4. OpenAI, [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf#page=4), preprint dated 11 December 2026, §1.3, Theorem C(i) with $K=K'=\mathbb{Q}$ and $D=\varnothing$.
