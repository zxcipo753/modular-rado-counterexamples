# Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture

Peiwei Wu ([ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and Qian Peng ([ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)). Corresponding author: <qianpeng@student.unimelb.edu.au>.

**Cite this version.** Peiwei Wu and Qian Peng (2026), *Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture*, v1.3.0. [Zenodo version DOI (v1.3.0)](https://doi.org/10.5281/zenodo.24836643) · [Concept DOI (latest)](https://doi.org/10.5281/zenodo.24776930) · [First public version (v1.0.0)](https://doi.org/10.5281/zenodo.24776931).

Fox and Kleitman observed that three colours suffice in two variables; here we show that both the Fox–Kleitman prime-power conjecture and Milićević's dyadic conjecture fail at the smallest possible arity $k = 3$, even when all coefficients are pairwise distinct units and all solution coordinates are pairwise distinct.

For every fixed number of colours $R \ge 1$ and every sufficiently large prime $p$, the four-variable equation
$$(1+4p)x_1 - (1+3p)x_2 + x_3 - (1+2p)x_4 \equiv 0 \pmod{p^2}$$
has four pairwise distinct unit coefficients modulo $p^2$ and no vanishing nonempty coefficient subsum, yet every $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ forces a monochromatic solution with four pairwise distinct coordinates. This lifts a three-variable family $(q, 1, -1-2q)$ modulo $q^2$, derived via finite Fourier analysis from a difference-set theorem for coloured fibres over $\mathbb{Z}/q\mathbb{Z}$ outside a small exceptional set. Modifying only the high digit in `bufoproover`'s earlier four-face Ramsey construction further achieves three pairwise distinct unit coefficients and pairwise distinct coordinates already in three variables via $x + (1+p)y - (1+2p)z \equiv 0 \pmod{p^2}$ (Proposition 1.4). Over $\mathbb{Z}/2^{2m}\mathbb{Z}$, all three families force pairwise distinct monochromatic coordinates outside $2^{m-1}\mathbb{Z}/2^{2m}\mathbb{Z}$ at maximal subsum depth $d = m+1$. See the [compiled paper](paper/manuscript.pdf), [LaTeX source](paper/manuscript.tex), and [Markdown text](paper/manuscript.md).

**Relation to prior and concurrent work.** The prime-power formulation appears in §6.3 (p. 13) of Fox and Kleitman's public author manuscript, and Milićević recalls it immediately before Conjecture 11.1 in §11 (p. 23) of the 2023 problem collection ([source verification](logs/source-check.md)). An earlier public Lean proof by [`bufoproover`](https://github.com/lefttosolve2/open-math-agents/pull/185601) disproves Milićević's dyadic conjecture using the repeated-coefficient row $(1,1,-1-2^h)$; its four-point Ramsey identity yields a three-variable prime-square unit counterexample for $(1,1,-1-p)$ (Proposition 1.3 and `ramsey_prime_units`), and modifying its high digit to $b + e - 2a$ achieves pairwise distinct unit coefficients $(1, 1+q, -1-2q)$ in three variables (Proposition 1.4 and `RamseyThreeUnits.lean`). Independently, the Fourier-analytic coloured-fibre theorem (Theorem 2.1) applies to arbitrary admissible endomorphisms $K, J$ and exceptional fibre sets $E$, yielding Theorems 1.1 and 1.2. Uygun's [April 2026 Theorem 1](https://doi.org/10.5281/zenodo.19781581) establishes a dyadic bound $1 + (d+1)2^d$ depending on the subsum depth $d$, which grows unboundedly as $d = m+1$ at fixed arity. Green's prime-field question over $\mathbb{F}_p^\times$ (Problem 21) and Rado's integer boundedness conjecture for $k \ge 4$ remain open.

## Formal statements

| Mathematical statement | Lean declarations |
| --- | --- |
| Orthogonality, inversion and Parseval on arbitrary finite cyclic groups | [Fourier.lean](formal/Fibers/Fourier.lean), [Transforms.lean](formal/Fibers/Transforms.lean) |
| Shift bound, finite arc partition and translation averaging | [Arcs.lean](formal/Fibers/Arcs.lean), [Counts.lean](formal/Fibers/Counts.lean), [Packing.lean](formal/Fibers/Packing.lean) |
| Coloured-fibre theorem on $(G \setminus E) \times G$ with kernel bound | [colored_fibres](formal/Fibers/Grid.lean) |
| Exact rows, nonzero subsums, unit coefficients and maximal dyadic depth | [Rows.lean](formal/Fibers/Rows.lean) |
| Three distinct coordinates and the four-coordinate shift-word lift | [Digits.lean](formal/Fibers/Digits.lean), [Lifting.lean](formal/Fibers/Lifting.lean) |
| Uniform asymptotic theorems for prime squares and dyadic squares | [Applications.lean](formal/Fibers/Applications.lean) |
| Fixed-arity statements, residue-ring depth equivalence and literal negations | [Conjectures.lean](formal/Fibers/Conjectures.lean) |
| Finite Ramsey bound and prime-square deduction from the earlier construction | [RamseyComparison.lean](formal/Fibers/RamseyComparison.lean) |
| Three distinct unit coefficients at minimal arity $k = 3$ (prime-square and dyadic) | [RamseyThreeUnits.lean](formal/Fibers/RamseyThreeUnits.lean) |

The declarations `not_fox_kleitman_three`, `not_milicevic_three`, `not_fox_kleitman_four`, and `not_milicevic_four` reside in namespace `ModularFibers`, alongside the stronger coordinate-distinct and coefficient-distinct theorems `prime_three_eventually`, `dyadic_three_eventually`, `prime_four_eventually`, and `dyadic_four_eventually`. Proposition 1.4 is formalized in namespace `RamseyThreeUnits` (`row_conditions`, `dyadic_depth`, `prime_square`, `dyadic_square`).

## Reproduction

The formalization pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan installed, fetch the Mathlib cache and run the verification suite from the project root:

```sh
cd formal
lake exe cache get
cd ..
python3 scripts/verify.py
```

The verification script cleans build products, compiles all 14 modules, audits all 39 declarations in `Audit.lean` against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and runs `leanchecker` module-by-module as well as `--fresh` on the umbrella module ([build log](logs/build.log) · [axiom report](logs/axioms.log) · [module replay](logs/kernel-replay.log) · [fresh replay](logs/kernel-fresh.log) · [hashes](logs/verification.txt)).

The Python checks require Python 3.10+. Replaying the two archived 3-colour SAT/DRAT certificates uses [`drat-trim`](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) (only `--generate` requires `python-sat`; see [recorded outputs](logs/examples.log)):

```sh
python3 check_fibers.py --checker /path/to/drat-trim
python3 scripts/check_units.py
python3 scripts/check_ramsey_faces.py
```

Compile the manuscript to PDF with Tectonic:

```sh
tectonic paper/manuscript.tex
```

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation towards the modular boundedness conjectures, requested distinct unit coefficients and pairwise distinct solution coordinates, and reviewed parts of the mathematical arguments and formal statements. Codex assisted with the constructions, source comparisons, computational checks, Lean 4 formalization, and drafting. Google Gemini assisted with verification review and manuscript editing.
