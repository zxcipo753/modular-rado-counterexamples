# Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture

**Peiwei Wu** ([ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and **Qian Peng** ([ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

Corresponding author: <qianpeng@student.unimelb.edu.au> · Version 1.3.0 · 5 December 2026

## Abstract

Fox and Kleitman conjectured that a number of colours $K(k)$ depending only on the number of variables suffices to avoid monochromatic solutions in $(\mathbb{Z}/P\mathbb{Z})^\times$ to any $k$-variable homogeneous linear equation modulo a prime power $P$ whose nonempty coefficient subsums are all nonzero. Milićević posed an analogous dyadic threshold conjecture over $\mathbb{Z}/2^r\mathbb{Z}$. Fox and Kleitman observed that three colours suffice in two variables; here we show that both conjectures fail at the smallest possible arity $k = 3$, even when all coefficients are pairwise distinct units and all solution coordinates are pairwise distinct.

Using finite Fourier analysis, we prove a difference-set theorem for coloured fibres over $\mathbb{Z}/q\mathbb{Z}$ outside a small exceptional set. For every $R \ge 1$ and sufficiently large prime $p$, this gives a three-variable counterexample modulo $p^2$ and, by shift-word lifting, a four-variable equation with four pairwise distinct unit coefficients whose $R$-colourings of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ force pairwise distinct monochromatic solutions. Modifying the high digit in `bufoproover`'s earlier four-face Ramsey construction further achieves both distinctness conditions in three variables via $x + (1+p)y - (1+2p)z \equiv 0 \pmod{p^2}$ (together with the prime-square consequence of $(1,1,-1-p)$). Over $\mathbb{Z}/2^{2m}\mathbb{Z}$, all three families force pairwise distinct monochromatic coordinates outside $2^{m-1}\mathbb{Z}/2^{2m}\mathbb{Z}$ at maximal subsum depth $d = m+1$, consistent with Uygun's depth-dependent bound $1 + (d+1)2^d$. All main theorems are formally verified in Lean 4.

**Keywords:** Arithmetic Ramsey theory, Rado's boundedness conjecture, prime powers, monochromatic linear equations, finite Fourier analysis.

**MSC 2020:** Primary 05D10; Secondary 11B75, 43A25.

## 1. Introduction

A homogeneous linear equation $a_1 x_1 + \dots + a_k x_k = 0$ with nonzero integer coefficients is partition regular over $\mathbb{N}$—meaning that every finite colouring of $\mathbb{N}$ admits a monochromatic solution—if and only if some nonempty subset of the coefficients sums to zero [5]. Rado's boundedness conjecture asks for a uniform quantitative converse: does there exist $K(k)$, depending only on the number of variables $k$, such that every $k$-variable equation failing Rado's criterion is avoided by some $K(k)$-colouring of $\mathbb{N}$? While open for $k \ge 4$, the three-variable case was resolved by Fox and Kleitman [2] using $p$-adic valuations and colourings of prime-power unit groups.

Motivated by this reduction, two modular analogues of Rado's boundedness conjecture were proposed:

1. *Prime-power units (Fox and Kleitman [2, §6.3, Conjecture 5]).* Does there exist $K(k)$ such that for every prime power $P = p^j$ and every coefficient vector $(a_1,\dots,a_k) \in \mathbb{Z}^k$ whose nonempty subsums are all nonzero modulo $P$, the unit group $(\mathbb{Z}/P\mathbb{Z})^\times$ admits a $K(k)$-colouring with no monochromatic solution to $\sum_{i=1}^k a_i x_i \equiv 0 \pmod P$?
2. *Dyadic rings (Milićević [4, Conjecture 11.1]).* Given $r \ge 1$ and coefficients $a_1,\dots,a_k \in \mathbb{Z}/2^r\mathbb{Z}$, let $d \in [0,r]$ be the largest integer such that some nonempty subsum of $a_1,\dots,a_k$ vanishes modulo $2^d$. Does there exist $K(k)$ such that $\mathbb{Z}/2^r\mathbb{Z}$ admits a $K(k)$-colouring in which every coordinate of every monochromatic solution to $\sum_{i=1}^k a_i x_i = 0$ is divisible by $2^{r-d}$?

For $0 \le e \le r$, divisibility by $2^e$ is well defined on residue classes in $\mathbb{Z}/2^r\mathbb{Z}$. Fox and Kleitman [2, §6.3] observed that three colours suffice in two variables (whereas two colours fail already for $x \equiv 2y \pmod 7$, whose units $1,2,4$ form a $3$-cycle). The prime-square examples below therefore establish failure at the smallest possible arity $k = 3$.

An earlier public Lean proof by `bufoproover` [1] refutes Milićević's dyadic conjecture via the coefficient vector $(1,1,-1-2^h)$. As Proposition 1.3 shows, its four-point identity yields a three-variable prime-square counterexample with a repeated coefficient, and modifying only its high digit gives three pairwise distinct unit coefficients in three variables (Proposition 1.4). Independently, we establish a general Fourier-analytic difference-set theorem for coloured fibres over cyclic groups with arbitrary fibre-dependent target translates and exceptional sets (Theorem 2.1), yielding a three-variable counterexample with one base-divisible coefficient (Theorem 1.1) and a four-variable shift-word lift with four pairwise distinct unit coefficients (Theorem 1.2).

**Theorem 1.1.** Fix an integer $R \ge 1$ and set $a(q) = (q,\, 1,\, -1 - 2q)$.
1. For every sufficiently large prime $p$, all seven nonempty subsums of $a(p)$ are nonzero modulo $p^2$, yet every $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ contains pairwise distinct monochromatic $x,y,z$ satisfying $px + y - (1+2p)z \equiv 0 \pmod{p^2}$.
2. For every sufficiently large integer $m$ and $q = 2^m$, the maximal dyadic subsum depth of $a(q)$ modulo $2^{2m}$ is $d = m+1$, yet every $R$-colouring of $\mathbb{Z}/2^{2m}\mathbb{Z}$ contains a monochromatic solution $(x,y,z)$ to $qx + y - (1+2q)z \equiv 0 \pmod{2^{2m}}$ with pairwise distinct coordinates, none divisible by $2^{m-1}$.

In Theorem 1.1, the first entry of $a(q)$ is a zero-divisor modulo $q^2$, which is permissible since Fox and Kleitman's unit restriction applies only to the variables. Theorem 1.2 removes this feature as well: all four coefficients are pairwise distinct units modulo $q^2$ (hence also distinct integers), and the forced monochromatic solutions retain four pairwise distinct coordinates.

**Theorem 1.2.** Fix an integer $R \ge 1$ and set $a'(q) = (1 + 4q,\, -1 - 3q,\, 1,\, -1 - 2q)$. For every $q \ge 8$, the four entries of $a'(q)$ are pairwise distinct units modulo $q^2$, all fifteen nonempty subsums are nonzero modulo $q^2$, and when $q = 2^m$ ($m \ge 3$) the maximal dyadic subsum depth modulo $2^{2m}$ is $d = m+1$. Then:
1. For every sufficiently large prime $p$, every $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ yields a monochromatic solution $x = (x_1,x_2,x_3,x_4)$ to $a'(p) \cdot x \equiv 0 \pmod{p^2}$ with pairwise distinct coordinates.
2. For every sufficiently large integer $m$ and $q = 2^m$, every $R$-colouring of $\mathbb{Z}/2^{2m}\mathbb{Z}$ yields a monochromatic solution $x = (x_1,x_2,x_3,x_4)$ to $a'(q) \cdot x \equiv 0 \pmod{2^{2m}}$ with pairwise distinct coordinates, none divisible by $2^{m-1}$.

**Proposition 1.3 (Ramsey construction on prime-square units).** *For every integer $R \ge 1$ and every sufficiently large prime $p$, all seven nonempty subsums of $(1, 1, -1-p)$ are nonzero modulo $p^2$, yet every $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ contains pairwise distinct monochromatic $x,y,z$ satisfying $x + y - (1+p)z \equiv 0 \pmod{p^2}$.*

*Proof.* By hypergraph Ramsey's theorem, choose $N \ge 5$ so that every $R$-colouring of the $4$-element subsets of an $N$-element set admits a monochromatic $5$-element subset. Let $S = \{2^j : 0 \le j < N\}$ and take any prime $p > 2^N$. Given an $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$, assign to each increasing quadruple $a < b < c < e$ in $S$ the colour of $F(a,b,c,e) = c - b + p(e - a) \pmod{p^2}$; since $0 < c - b < p$, every such residue lies in $(\mathbb{Z}/p^2\mathbb{Z})^\times$. On a monochromatic $5$-tuple $a < b < m < c < e$ in $S$, set $x = F(a,b,m,c)$, $y = F(b,m,c,e)$, $z = F(a,b,c,e)$. Expanding gives $x + y - (1+p)z = -p^2(e - a) \equiv 0 \pmod{p^2}$. Since $c \ge 2m$, the low digits satisfy $0 < m - b < c - m < c - b < p$, so $x, y, z$ are pairwise distinct monochromatic units. The seven nonempty subsums of $(1,1,-1-p)$ are $1, 1, -1-p, 2, -p, -p, 1-p$, all nonzero modulo $p^2$ for $p \ge 3$. $\square$

**Proposition 1.4 (Three distinct unit coefficients at minimal arity).** *Fix an integer $R \ge 1$ and set $b(q) = (1,\, 1+q,\, -1-2q)$.*
1. *For every sufficiently large prime $p$, the entries of $b(p)$ are pairwise distinct units modulo $p^2$ with all seven nonempty subsums nonzero modulo $p^2$, yet every $R$-colouring of $(\mathbb{Z}/p^2\mathbb{Z})^\times$ contains pairwise distinct monochromatic units $x,y,z$ satisfying $x + (1+p)y - (1+2p)z \equiv 0 \pmod{p^2}$.*
2. *For every sufficiently large integer $m$ and $q = 2^m$, the entries of $b(q)$ are pairwise distinct units modulo $2^{2m}$ with maximal dyadic subsum depth $d = m+1$, yet every $R$-colouring of $\mathbb{Z}/2^{2m}\mathbb{Z}$ contains pairwise distinct monochromatic $x,y,z$ satisfying $x + (1+q)y - (1+2q)z \equiv 0 \pmod{2^{2m}}$, none divisible by $2^{m-1}$.*

*Proof.* Choose $N \ge 5$ by hypergraph Ramsey's theorem so that every $R$-colouring of the $4$-subsets of an $N$-element set yields a monochromatic $5$-subset, put $S = \{2^j : 0 \le j < N\}$, and take $q > 2^{N+1}$. Following the four-face indexing of [1], assign to each quadruple $a < b < c < e$ in $S$ the colour of $F(a,b,c,e) = c - b + q(b + e - 2a) \pmod{q^2}$. Its low digit $c - b$ lies strictly between $0$ and $q/2$, so every value lies in $(\mathbb{Z}/p^2\mathbb{Z})^\times$ when $q = p$ is prime, and avoids $2^{m-1}\mathbb{Z}/2^{2m}\mathbb{Z}$ when $q = 2^m$. On a monochromatic $5$-tuple $a < b < m' < c < e$ in $S$, put $x = F(a,b,m',c)$, $y = F(b,m',c,e)$, and $z = F(a,b,c,e)$. Expanding gives $x + (1+q)y - (1+2q)z = q^2(4a - 4b + m' - e) \equiv 0 \pmod{q^2}$, and since $c \ge 2m'$ and $b > 0$ we have $0 < m'-b < c-m' < c-b < q/2$, making $x,y,z$ pairwise distinct. For $q \ge 4$, the entries of $b(q)$ are pairwise distinct units modulo $q^2$, their seven nonempty subsums $1, 1+q, -1-2q, 2+q, -2q, -q, 1-q$ are all nonzero modulo $q^2$, and for $q = 2^m$ ($m \ge 2$) the maximal 2-adic valuation among them is $m+1$ (at $-2q$). $\square$

**Remark 1.5 (Scope and related work).** Conjecture 5 appears on p. 13 of Fox and Kleitman's public author manuscript [2], and Milićević recalls this unit-domain formulation immediately before his dyadic conjecture [4, p. 23]. Uygun's preprint [6, Theorem 1] establishes a dyadic colouring bound of $1 + (d+1)2^d$ for $d < r$; because this bound grows with the maximal subsum depth $d$ rather than depending solely on the arity $k$, it is consistent with Theorems 1.1–1.2 and Proposition 1.4, where $d = m+1$ grows with $m$ at fixed arity. Proposition 1.4 achieves distinct unit coefficients and distinct coordinates at the minimal arity $k = 3$ for its specific coefficient family, whereas the Fourier-analytic Theorem 2.1 applies to arbitrary admissible endomorphisms $K, J$ and exceptional fibre sets $E$. Finally, Green's prime-modulus problem over $\mathbb{F}_p^\times$ [3, Problem 21, pp. 13–14] and Rado's integer boundedness conjecture for $k \ge 4$ remain open: modulo $p$, the first entry of $a(p)$ vanishes, $a'(p)$ has $(1+4p)+(-1-3p) \equiv 0$, and both $(1,1,-1-p)$ and $b(p)$ have $1 + (-1) \equiv 0$.

## 2. A difference-set lemma for coloured fibres

Let $G = \mathbb{Z}/q\mathbb{Z}$. Writing each residue class modulo $q^2$ uniquely in base $q$ as $t + qu$ with $t, u \in \{0,1,\dots,q-1\}$ identifies $\mathbb{Z}/q^2\mathbb{Z}$ with the grid $G \times G$, whose $t$-th fibre consists of all residues with low digit $t$. Substituting $x = s + qb$, $y = t + qv$, $z = t + qu$ into $qx + y - (1+2q)z$ gives

$$qx + y - (1+2q)z = q(s + v - u - 2t) + q^2(b - 2u). \tag{1}$$

Modulo $q^2$, the high digit $b$ of $x$ drops out: once we find two distinct equal-coloured high digits $u, v$ in some fibre $t$ such that the target fibre $s \equiv 2t + u - v \pmod q$ also contains elements of that colour, every choice of $b$ of that colour in fibre $s$ completes a monochromatic solution. (See Figure 1 in the compiled PDF for a schematic illustration of the fibre geometry and the two-scale elimination argument.)

For $A \subseteq G$, write $\mu(A) = |A|/q$, and let $\mathbb{E}_x$ denote the uniform expectation over $x \in G$.

**Theorem 2.1 (Coloured fibres).** *For every pair of positive integers $R$ and $\Delta$, there exist $\varepsilon > 0$ and $Q \ge 1$ with the following property. Let $q \ge Q$, let $K, J \colon G \to G$ be additive endomorphisms of $G = \mathbb{Z}/q\mathbb{Z}$ with $|\ker K| \le \Delta$, and let $E \subseteq G$ satisfy $\mu(E) \le \varepsilon$. Then for every $R$-colouring $\chi \colon (G \setminus E) \times G \to \{1,\dots,R\}$, there exist $s, t \in G \setminus E$, distinct elements $u, v \in G$, and a colour $i \in \{1,\dots,R\}$ such that*

$$Ks = Jt + u - v, \qquad \chi(t,u) = \chi(t,v) = i, \qquad \bigl|\{b \in G : \chi(s,b) = i\}\bigr| \ge \frac{q}{R}. \tag{2}$$

For $A, B \subseteq G$ and $z \in G$, define $F_A(B; z) = q^{-2} \sum_{u,v \in B} \mathbf{1}_A(z + u - v)$. With $e_k(x) = \exp(2\pi i kx/q)$ and $\widehat{f}(k) = \mathbb{E}_x f(x)\overline{e_k(x)}$,

$$F_A(B; z) = \sum_{k \in G} \widehat{\mathbf{1}_A}(k)\, e_k(z)\, |\widehat{\mathbf{1}_B}(k)|^2, \qquad \sum_{k \in G} |\widehat{\mathbf{1}_B}(k)|^2 = \mu(B). \tag{3}$$

**Lemma 2.2 (Fourier shift stability).** *Let $A \subseteq G$, $z \in G$, and $0 < \eta \le 1$. Suppose that $|e_k(z) - 1| \le \eta$ for every frequency $k \in G$ satisfying $|\widehat{\mathbf{1}_A}(k)| > \eta/2$. Then, for every subset $B \subseteq G$, $|F_A(B; z) - F_A(B; 0)| \le \eta$.*

See Sections 2–5 of the [LaTeX manuscript](manuscript.tex) and [compiled PDF](manuscript.pdf) for the complete proofs of Lemma 2.2 and Theorems 2.1, 1.1, and 1.2, as well as the Lean 4 formalization and DRAT-verified finite refutations ($q = 5$ and $q = 8$).

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation towards the modular boundedness conjectures, requested distinct unit coefficients and pairwise distinct solution coordinates, and reviewed parts of the mathematical arguments and formal statements. Codex assisted with the constructions, source comparisons, computational checks, Lean 4 formalization, and drafting. Google Gemini assisted with verification review and manuscript editing.

## References

1. `bufoproover`, Lean disproof of Milićević's dyadic conjecture, *Open Math Agents*, [pull request 185601](https://github.com/lefttosolve2/open-math-agents/pull/185601), opened 2 December 2026 at 23:20 UTC. See the [coefficient row](https://github.com/bufoproover/open-math-agents/blob/e3a4bf6bfe02920959003444001d9f7e89b07a95/proofs/Green21.green_21.variants.milicevic.lean#L41) and [four-point identity](https://github.com/bufoproover/open-math-agents/blob/e3a4bf6bfe02920959003444001d9f7e89b07a95/proofs/Green21.green_21.variants.milicevic.lean#L102) at commit `e3a4bf6b`.
2. J. Fox and D. J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A **113** (2006), no. 1, 84–100, [doi:10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004). For Conjecture 5, see §6.3 (p. 13) of the [author manuscript](https://drive.google.com/file/d/1W2aKnYRcKeGfKI3dbDLoDglwdy4NSFYo/view) linked from [Fox's publications page](https://stanford.edu/~jacobfox/publications).
3. B. Green, *100 Open Problems*, Problem 21 and comments, pp. 13–14, [online manuscript](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14).
4. L. Milićević, *A modular version of Rado's boundedness conjecture*, §11 in R. Baber et al., *A collection of open problems in celebration of Imre Leader's 60th birthday* (2023), p. 23, [arXiv:2310.18163](https://arxiv.org/pdf/2310.18163#page=23).
5. R. Rado, *Studien zur Kombinatorik*, Math. Z. **36** (1933), 424–470, [doi:10.1007/BF01188632](https://doi.org/10.1007/BF01188632).
6. E. Uygun, *Resolution of Rado's Boundedness Conjecture via the 2-Adic Milićević Variant*, preprint, 26 April 2026, Theorem 1, [Zenodo 19781581](https://doi.org/10.5281/zenodo.19781581).
