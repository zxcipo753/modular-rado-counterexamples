# Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture

Peiwei Wu and Qian Peng, The University of Melbourne. Correspondence to Qian Peng, <qianpeng@student.unimelb.edu.au>.

**Cite this version.** Peiwei Wu and Qian Peng (2026), *Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture*, v1.1.0. [Zenodo version DOI](https://doi.org/10.5281/zenodo.24777210) · [First public version](https://doi.org/10.5281/zenodo.24776931).

For every fixed palette, the row `(q, 1, -1-2q)` forces a solution with pairwise distinct coordinates modulo `q²`. For all sufficiently large primes `q`, the variables can be taken in the unit group. For `q = 2^m` and all sufficiently large `m`, every coordinate can be taken outside the multiples of `2^(m-1)`, and the maximal subsum depth is exactly `m+1`. The row `(1+4q, -1-3q, 1, -1-2q)` gives both conclusions with four distinct unit coefficients and four pairwise distinct coordinates. See the [paper](paper/manuscript.pdf), [editable LaTeX](paper/manuscript.tex) and [Markdown](paper/manuscript.md).

The prime-power formulation appears in §6.3 of Fox's public author manuscript. Milićević's formulation appears in §11 of the 2023 problem collection. The source note distinguishes the journal record, the author manuscript, and Green's prime-field question. [Source verification](logs/source-check.md)

The earlier [dyadic Lean disproof by bufoproover](https://github.com/lefttosolve2/open-math-agents/pull/185601) uses two equal coefficients. Its four-point construction also gives a short prime-square unit counterexample. Section 1 spells out that deduction. The fibre theorem supplies the two explicit families above. Uygun’s [Theorem 1](https://doi.org/10.5281/zenodo.19781581) bounds the palette in terms of the subsum depth, which grows in these examples. Green’s prime-field question and the integer conjecture remain open.

## Formal statements

| Mathematical statement | Lean declarations |
| --- | --- |
| Orthogonality, inversion and Parseval on arbitrary finite cyclic groups | [Fourier.lean](formal/Fibers/Fourier.lean), [Transforms.lean](formal/Fibers/Transforms.lean) |
| Shift bound, finite arc partition and translation averaging | [Arcs.lean](formal/Fibers/Arcs.lean), [Counts.lean](formal/Fibers/Counts.lean), [Packing.lean](formal/Fibers/Packing.lean) |
| Fibre lemma on the specified domain with the kernel bound | [colored_fibres](formal/Fibers/Grid.lean) |
| Exact rows, nonzero subsums, unit coefficients and maximal dyadic depth | [Rows.lean](formal/Fibers/Rows.lean) |
| Three distinct coordinates and the four-coordinate word lift | [Digits.lean](formal/Fibers/Digits.lean), [Lifting.lean](formal/Fibers/Lifting.lean) |
| Uniform results for all sufficiently large parameters and explicit existential counterexamples | [Applications.lean](formal/Fibers/Applications.lean) |
| Original fixed-arity statements, reduction of depth to the finite ring, and their four literal negations | [Conjectures.lean](formal/Fibers/Conjectures.lean) |
| Finite Ramsey configuration and the prime-square deduction from the earlier four-point construction | [RamseyComparison.lean](formal/Fibers/RamseyComparison.lean) |

The names `not_fox_kleitman_three`, `not_milicevic_three`, `not_fox_kleitman_four` and `not_milicevic_four` all belong to the namespace `ModularFibers`. The stronger coordinate, coefficient and quantifier information is retained in `prime_three_eventually`, `dyadic_three_eventually`, `prime_four_eventually` and `dyadic_four_eventually`.

## Reproduction

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan installed, fetch the pinned dependencies and their compiled Mathlib cache on a fresh machine. Run from the extracted project directory.

```sh
cd formal
lake exe cache get
cd ..
python3 scripts/verify.py
```

The verification script cleans this project's build products, compiles its 13 modules, checks every entry from the 35-declaration axiom report, and runs the Lean kernel checker twice. The first replay covers the project declarations module by module. The second replays the umbrella module and imported declarations into a fresh environment. Source hashes identify the exact files checked. [Build log](logs/build.log) · [Axiom report](logs/axioms.log) · [Module replay](logs/kernel-replay.log) · [Fresh replay](logs/kernel-fresh.log) · [Verification and hashes](logs/verification.txt)

The independent finite checks use Python 3.10 or later. To replay the two archived three-colour refutations, supply a compiled `drat-trim`. The checker used for the recorded run was commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. Only regeneration of a new certificate with `--generate` requires the optional Python package `python-sat`. [Checker source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) · [Recorded outputs](logs/examples.log)

```sh
python3 check_fibers.py --checker /path/to/drat-trim
python3 scripts/check_units.py
python3 scripts/check_ramsey_faces.py
```

Build the editable LaTeX with Tectonic. The environment variable `TECTONIC` may specify its executable path.

```sh
python3 scripts/build_paper.py
```

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation towards the modular boundedness conjectures, requested distinct unit coefficients and pairwise distinct solution coordinates, and reviewed parts of the mathematical arguments and formal statements. Codex assisted with the constructions, source comparisons, computational checks, Lean 4 formalization and drafting. Google Gemini assisted with verification review and manuscript editing.
