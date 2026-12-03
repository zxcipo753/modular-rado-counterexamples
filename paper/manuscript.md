# Coloured fibres and counterexamples to the Fox–Kleitman prime-power conjecture

**Peiwei Wu and Qian Peng**

The University of Melbourne

Correspondence to Qian Peng, <qianpeng@student.unimelb.edu.au>

## Abstract

Fox and Kleitman asked whether a bounded number of colours, depending only on the arity of a homogeneous linear equation, suffices to avoid its monochromatic solutions among the units modulo a prime power whenever every nonempty coefficient subsum is nonzero. For every fixed palette and every sufficiently large prime $p$, we give an equation modulo $p^2$ with four pairwise distinct unit coefficients for which every colouring of the units contains a solution with four pairwise distinct coordinates. The construction also gives a three-variable example and forces solutions outside the divisibility threshold in Milićević's dyadic conjecture. Both families follow from a difference-set theorem for coloured fibres over a cyclic group with a small set of excluded fibres. We also give the prime-square consequence of an earlier dyadic Ramsey construction of `bufoproover`. Lean 4 proofs accompany the results.

**2020 Mathematics Subject Classification.** Primary 05D10. Secondary 11B75, 43A25.

**Keywords.** Arithmetic Ramsey theory, prime powers, monochromatic linear equations, finite Fourier analysis.

## 1. Two modular boundedness questions

A homogeneous integer equation is partition regular on the positive integers precisely when a nonempty subsum of its coefficients vanishes [1]. Rado's boundedness conjecture asks whether, for equations failing this criterion, a number of colours depending only on the number of variables suffices to avoid monochromatic solutions. Fox and Kleitman proved this in three variables. In their argument, passing to a suitable prime power lets one remove a variable. Their Conjecture 5 asks whether a bounded-colour avoidance statement holds directly on the units modulo a prime power [2].

We use the formulation in §6.3, p. 13, of the manuscript linked from Fox's publications page. It permits a modulus $P=p^j$, with $p$ prime, and requires every nonempty coefficient subsum to be nonzero modulo $P$. It asks for a colouring of $(\mathbb Z/P\mathbb Z)^\times$ with at most $K(k)$ colours avoiding all monochromatic solutions. The unit condition is on the variables. Milićević also describes this unit-domain formulation on p. 23 of [3], immediately before his Conjecture 11.1.

Milićević's question takes coefficients in $\mathbb Z/2^r\mathbb Z$. Let $d$ be the largest integer in $[0,r]$ such that some nonempty coefficient subsum vanishes modulo $2^d$. His conjecture asks for a $K(k)$-colouring of the whole ring in which every coordinate of every monochromatic solution is divisible by $2^{r-d}$. Divisibility by $2^e$ for $e\le r$ is well defined on residue classes. For a colouring of a set, a solution is monochromatic if all its coordinates have the same colour.

An earlier public Lean proof by `bufoproover` [5] disproves Milićević's conjecture with the row $(1,1,-1-2^h)$. Its construction gives a short prime-square consequence, recorded below. The common step for our two families is a difference-set theorem in which each fibre has its own dense set and target translate.

**Theorem 1.1.** Fix $R\ge1$ and write $a(q)=(q,1,-1-2q)$.

1. For every sufficiently large prime $p$, all seven nonempty subsums of $a(p)$ are nonzero modulo $p^2$. Every $R$-colouring of $(\mathbb Z/p^2\mathbb Z)^\times$ contains pairwise distinct $x,y,z$ of the same colour satisfying $px+y-(1+2p)z=0$ modulo $p^2$.
2. For $q=2^m$ and all sufficiently large $m$, the row $a(q)$ modulo $2^{2m}$ has $d=m+1$. Every $R$-colouring of this ring contains a monochromatic solution with pairwise distinct coordinates, each of which is indivisible by $2^{m-1}$.

**Theorem 1.2.** The two conclusions about forced, pairwise distinct monochromatic coordinates persist in four variables for the row
$$
a'(q)=(1+4q,\,-1-3q,\,1,\,-1-2q).
$$
Here all four coefficients are distinct units modulo $q^2$, every nonempty subsum is nonzero modulo $q^2$, and the dyadic value of $d$ is again $m+1$.

**The earlier Ramsey construction.** Fix $R$ and take $N$ so that every $R$-colouring of the four-subsets of an $N$-element set has a homogeneous five-subset. Let $S=\{2^j:0\le j<N\}$ and let $p>2^N$ be prime. Give each increasing quadruple $a<b<c<e$ in $S$ the colour of the unit $F(a,b,c,e)=c-b+p(e-a)$ modulo $p^2$. Take a homogeneous $a<b<m<c<e$. The elements $x=F(a,b,m,c)$, $y=F(b,m,c,e)$ and $z=F(a,b,c,e)$ are monochromatic, and as integers satisfy $x+y-(1+p)z=-p^2(e-a)$. Their low digits satisfy $0<m-b<c-m<c-b<p$ because $c\ge 2m$. The seven subsums of $(1,1,-1-p)$ are $1,1,-1-p,2,-p,-p,1-p$, all nonzero modulo $p^2$. This is the prime-square consequence of the four-point map in [5].

Uygun's Theorem 1 [6] states a dyadic colouring bound of $1+(d+1)2^d$ for $d<r$. In the present examples $d=m+1$ grows at fixed arity, so both results can hold.

The square modulus is essential to the digit calculation below. Green's discussion of Problem 21 [4, pp. 13–14] asks separately about $\mathbb F_p^\times$ with $p$ prime. The results here leave that question and the integer boundedness conjecture open. For example, the first coefficient of $a(p)$ vanishes on reduction modulo $p$, so the reduced row already fails the subsum hypothesis in the prime-field question.

## 2. A difference-set lemma for coloured fibres

Write $G=\mathbb Z/q\mathbb Z$. Represent each residue modulo $q^2$ by $t+qu$ with $0\le t,u<q$, and display its colour at position $(t,u)$. Try using
$$
x=s+qb,\qquad y=t+qv,\qquad z=t+qu .
$$
The lower digits of $y,z$ then cancel. Direct expansion gives
$$
qx+y-(1+2q)z=q(s+v-u-2t)+q^2(b-2u).
\tag{1}
$$
Thus we want two equal-coloured high digits $u,v$ in row $t$, whose difference selects a row $s=2t+u-v$ containing the same colour. The high digit $b$ can then be chosen freely within that colour. For example, with $q=5$, take $t=1$, $u=1$, and $v=0$. Then $s=3$, $y=1$, and $z=6$. Every $x=3+5b$ satisfies $5x+y-11z=0$ modulo $25$. A colouring can separate $1$ and $6$ or omit their colour throughout row $3$. The task is to find a row and a difference for which neither obstruction occurs.

Simply choosing the largest colour class in each row gives a dense set of high digits there. Its difference set is centred at zero, whereas the target is translated by $2t$. The following lemma handles this translation while the fibre itself varies with $t$.

For $A\subseteq G$ set $\mu(A)=|A|/q$. All expectations over $G$ are uniform. Write $K,J$ for endomorphisms of the additive group $G$.

**Theorem 2.1 (coloured fibres).** Given positive integers $R,\Delta$, there are $\epsilon>0$ and $Q$ with the following property. Suppose $q\ge Q$, $|\ker K|\le\Delta$, and $E\subset G$ has $\mu(E)\le\epsilon$. For every $R$-colouring $\chi$ of $(G\setminus E)\times G$, there are $s,t\notin E$, distinct $u,v\in G$, and a colour $i$ such that
$$
Ks=Jt+u-v,\qquad
\chi(t,u)=\chi(t,v)=i,\qquad
|\{b:\chi(s,b)=i\}|\ge q/R .
\tag{2}
$$
In particular, the modulus can be chosen before the colouring. The lemma allows $s=t$.

**Fourier estimate.** For $A,B\subseteq G$ set
$$
F_A(B;z)=q^{-2}\sum_{u,v\in B}1_A(z+u-v).
$$
For $k\in G$ write $e_k(x)=\exp(2\pi i kx/q)$ and $\widehat f(k)=\mathbb E_x f(x)\overline{e_k(x)}$. The geometric sum $\sum_k e_k(x)$ is $q$ for $x=0$ and zero for $x\ne0$. Substituting this identity into the definitions gives Fourier inversion $f(x)=\sum_k\widehat f(k)e_k(x)$, and summing $f(x)\overline{f(x)}$ gives Parseval's identity. In particular,
$$
F_A(B;z)=\sum_{k\in G}\widehat{1_A}(k)e_k(z)|\widehat{1_B}(k)|^2,
\qquad
\sum_{k\in G}|\widehat{1_B}(k)|^2=\mu(B).
\tag{3}
$$
The squared modulus in the first equality comes from summing $e_k(u-v)$ over $B\times B$.

Fix $0<\eta\le1$. If $|e_k(z)-1|\le\eta$ whenever $|\widehat{1_A}(k)|>\eta/2$, then, simultaneously for every $B$,
$$
|F_A(B;z)-F_A(B;0)|\le\eta .
\tag{4}
$$
Indeed $|\widehat{1_A}(k)|\le1$. At the remaining frequencies the product $|\widehat{1_A}(k)|\,|e_k(z)-1|$ is also at most $\eta$, since two unit complex numbers are at distance at most two. Sum against the nonnegative weights in (3), whose total is at most one.

**Proof of Theorem 2.1.** In each row $t\notin E$, choose a colour occurring at least $q/R$ times. Let $A_i$ consist of the rows assigned colour $i$, and let $B_t$ be the high digits having the assigned colour in row $t$. Thus $\mu(B_t)\ge1/R$. If (2) fails, then, for all $t\in A_i$,
$$
F_{KA_i}(B_t;Jt)\le 1/q .
\tag{5}
$$
Indeed, each contributing pair with $u\ne v$ would yield an $s\in A_i$ with $Ks=Jt+u-v$. The diagonal accounts for at most $q$ of $q^2$ pairs.

We give all parameter choices before selecting any rows. Set $\delta=1/R$ and $\beta_0=1$. For $0\le j\le R$ set $\kappa_j=\beta_j\delta^R/\Delta$. For $j<R$, set
$$
\eta_j=\kappa_j^2/(4R),\qquad
N_j=R\lceil4/\eta_j^2\rceil,
\qquad \beta_{j+1}=\beta_j M_j^{-N_j}.
\tag{6}
$$
Here $M_j$ is the size of a finite cover of the unit circle by open chordal balls of radius $\eta_j/2$. Compactness supplies such a cover independently of $q$. Assigning each point to its first containing ball gives classes of diameter at most $\eta_j$. Choose $\epsilon=\kappa_R^2/8$ and take $Q$ large enough that $R/q<\kappa_R^2/8$ whenever $q\ge Q$. The positive sequences $\beta_j,\kappa_j$ are nonincreasing.

At stage $j$ maintain a set $C\subseteq G$ and an index set $I$ of size $R-j$ satisfying
$$
\mu(C)\ge\beta_j,\qquad C-C\subseteq E\cup\bigcup_{i\in I}A_i .
\tag{7}
$$
Initially take $C=G$ and $I$ to consist of every colour. If $j<R$, collect all frequencies $k$ for which $|\widehat{1_{KA_i}}(k)|>\eta_j/2$ for some $i\in I$. By Parseval each individual spectrum has at most $\lceil4/\eta_j^2\rceil$ elements, so $|\Gamma|\le N_j$. In fact, the disjointness of the assigned rows gives the stronger energy estimate
$$
\sum_{i\in I}\sum_k|\widehat{1_{KA_i}}(k)|^2
=\sum_{i\in I}\mu(KA_i)\le 1 .
$$
Classify $x\in C$ by the selected arc for $e_k(Jx)$ at every $k\in\Gamma$. A largest class $C'$ has density at least $\beta_{j+1}$. Whenever $t=x-y$ with $x,y\in C'$, one has $|e_k(Jt)-1|=|e_k(Jx)-e_k(Jy)|\le\eta_j$ for every $k\in\Gamma$.

If $A_i$ misses $C'-C'$ for some $i\in I$, use $C'$ as the next $C$ and delete $i$. This preserves (7). In the other case choose $t_i\in A_i\cap(C'-C')$ for each $i\in I$. By (4) and (5),
$$
F_{KA_i}(B_{t_i};0)\le 1/q+\eta_j \qquad(i\in I).
\tag{8}
$$

Here it matters which of $C$ and $C'$ is used for the next count. Start with the larger set $KC$ and intersect it with independent uniform translates $B_{t_i}+g_i$. For each fixed point of $KC$, there are exactly $\prod_{i\in I}|B_{t_i}|$ choices of the shift tuple that retain it. Thus the sum of the intersection sizes over all $q^{|I|}$ choices is $|KC|\prod_{i\in I}|B_{t_i}|$. Some choice of translates therefore gives an intersection $D$ with
$$
\mu(D)\ge\mu(KC)\prod_{i\in I}\mu(B_{t_i})
\ge (\beta_j/\Delta)\delta^R=\kappa_j .
\tag{9}
$$
The fibre bound on $K$ gives the second inequality. The smaller set $C'$ served only to locate the points $t_i$ in (8), so (9) retains the density of $C$.

For any two points of $D$, their difference lies in $KE\cup\bigcup_{i\in I}KA_i$ by (7). The normalized number of ordered pairs of $D$ with difference in $KE$ is at most $\mu(KE)$, since each prescribed difference admits at most $q$ pairs. For each $i$, translating both points by $-g_i$ preserves their difference and places them in $B_{t_i}$. Consequently
$$
\begin{aligned}
\kappa_j^2
&\le \mu(D)^2
 \le \mu(E)+\sum_{i\in I}F_{KA_i}(D;0)\\
&\le \mu(E)+R/q+R\eta_j
 < \kappa_R^2/4+\kappa_j^2/4
 \le \kappa_j^2/2 .
\end{aligned}
$$
This is impossible. Under the assumption that (2) fails, a colour must therefore be deleted at each stage. Once all colours have been deleted, $C-C\subseteq E$ and $\mu(C)\ge\beta_R>0$. Translating $C$ by the negative of any member shows $\mu(E)\ge\beta_R$. But $\epsilon=\kappa_R^2/8<\beta_R$. This proves the lemma.

## 3. The three-variable counterexamples

Apply Theorem 2.1 with $K$ the identity and $Jt=2t$. Increase $Q$ so that $q/R>2$. With the notation of (1), select $b$ of colour $i$ in row $s$. The numbers $y$ and $z$ are distinct because their high digits differ. At most two choices of $b$ could make $x$ equal to $y$ or $z$, including when $s=t$. The chosen digits thus give three distinct residues satisfying the congruence.

The seven nonempty subsums, grouped by the number of terms, are
$$
\begin{array}{c|l}
1&q,\ 1,\ -1-2q\\
2&q+1,\ -1-q,\ -2q\\
3&-q .
\end{array}
\tag{10}
$$
For $q\ge3$ they have absolute values strictly between $0$ and $q^2$. If $q=p$ is prime, exclude the single low digit $0$. The other rows correspond exactly to the units modulo $p^2$. Since $1/p\to0$, Theorem 2.1 applies to every sufficiently large prime. This proves the first part of Theorem 1.1.

For $q=2^m$, $m\ge2$, the odd entries of (10) have depth zero, $\pm q$ have depth $m$, and $-2q$ has depth $m+1<2m$. The required divisibility in Conjecture 11.1 is therefore by $2^{2m-(m+1)}=2^{m-1}$. In the low digit, its multiples are exactly $0$ and $q/2$. These two excluded rows have density $2/q$. Every residue left in the table is indivisible by $2^{m-1}$, regardless of its high digit. This proves the second part.

## 4. Distinct unit coefficients

One might try to replace the coefficient $q$ by two units whose sum is $q$. Using the same variable twice would then give a four-variable solution with two equal coordinates. The following lifting argument separates those coordinates while keeping all four colours equal. It uses a larger, finite palette in Theorem 1.1.

For the proof it is convenient to use the same notation $X$ for either of the eligible sets of residues modulo $q^2$. In the prime case $X$ consists of the units. In the dyadic case it consists of residues indivisible by $q/2$. Both sets are stable under translation by $q$. Fix a colouring $\chi:X\to[R]$, put $L=5R$, and colour each $x\in X$ by the word
$$
\bigl(\chi(x+qj)\bigr)_{0\le j<L}.
$$
There are at most $R^L$ words. Take $q\ge L$ and sufficiently large for Theorem 1.1 with this palette. In the dyadic case a colouring of $X$ extends arbitrarily to the whole ring, and the forced solution still lies in $X$. Obtain pairwise distinct $x,y,z\in X$ of the same word colour with $qx+y-(1+2q)z=0$.

Some colour occurs in at least five positions of the common word. Fix one such position $e$ and choose another such position $f$. Use the ordered quadruple
$$
x+qe,\quad x+qf,\quad y+qf,\quad z+qe .
\tag{11}
$$
Its entries all have the chosen colour. Within the two positions carrying the same shift, distinctness follows from $x\ne y$ and $x\ne z$. For the four cross-shift comparisons, a fixed member of $\{x+qe,z+qe\}$ coincides with a fixed member of $\{x+qf,y+qf\}$ for at most one $f$. Indeed $f\mapsto qf\bmod q^2$ is injective on $[0,L)$. Removing at most four positions leaves an admissible $f$, proving pairwise distinctness.

For the row $a'(q)$, the constant part of the dot product with (11) is $qx+y-(1+2q)z$. The shift terms are
$$
qe\bigl((1+4q)+(-1-2q)\bigr)
+qf\bigl((-1-3q)+1\bigr)=q^2(2e-3f).
$$
This proves the required congruence. Each coefficient is congruent to $1$ or $-1$ modulo the prime dividing $q$. For $q\ge8$ the coefficients are distinct as integers and the absolute difference of any two is at most $7q+2<q^2$.

For completeness, the nonempty coefficient subsums of $a'(q)$ are
$$
\begin{array}{c|l}
1&1+4q,\ -1-3q,\ 1,\ -1-2q\\
2&q,\ 2+4q,\ 2q,\ -3q,\ -2-5q,\ -2q\\
3&1+q,\ -1-q,\ 1+2q,\ -1-5q\\
4&-q .
\end{array}
\tag{12}
$$
All have absolute value strictly between zero and $q^2$ for $q\ge8$. When $q=2^m$ with $m\ge3$, the two sums $2+4q$ and $-2-5q$ have depth one, and the odd subsums have depth zero. The remaining sums are $\pm q$, $-3q$, or $\pm 2q$ and have maximum depth $m+1$. This proves Theorem 1.2.

## 5. Formal verification and finite examples

The Lean development states both conjectures at a fixed arity. Its dyadic statement takes coefficients in the finite ring itself. For $j\le r$, reduction from modulus $2^r$ to modulus $2^j$ identifies divisibility of a residue representative with divisibility of any of its integer lifts. This supplies the link between the integer subsums in (10) and (12) and the maximal depth of a row of residues. For the other conjecture, the colouring is a function on the group of units. Injectivity of the solution tuple is part of each forcing theorem.

The analytic proof uses unnormalized Fourier sums in Lean. With this convention Parseval reads $\sum_k|\sum_x f(x)\overline{e_k(x)}|^2=q\sum_x|f(x)|^2$. Dividing a pair count by $q^2$ recovers (3). The induction is on the number of active colours, allowing its lower bound for $\mu(C)$ to vary. The development checks the exact sum over all shift tuples and obtains (9) by successive two-set intersections. The threshold witnesses are chosen inside the induction and are uniform in the modulus. The accompanying Lean 4.33.1 audit checks 35 declarations, including the four fixed-arity negations and the prime-square Ramsey comparison. Their axiom lists are contained in `propext`, `Classical.choice` and `Quot.sound`.

There are small finite instances for which three colours already fail. For $q=5$ the unit domain has 20 vertices. Enumerating the distinct-coordinate solutions of $5x+y-11z=0$ modulo $25$ gives 240 unordered supports. For $q=8$, excluding the multiples of four leaves 48 vertices modulo $64$ and gives 1,776 supports. In each case three-colour unsatisfiability has a replayable DRAT certificate. These examples illustrate the forcing at a fixed palette. The assertion for every $R$ follows from Theorem 2.1.

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation towards the modular boundedness conjectures, requested distinct unit coefficients and pairwise distinct solution coordinates, and reviewed parts of the mathematical arguments and formal statements. Codex assisted with the constructions, source comparisons, computational checks, Lean 4 formalization and drafting. Google Gemini assisted with verification review and manuscript editing.

## References

1. R. Rado, *Studien zur Kombinatorik*. Math. Z. **36** (1933), 424–470. [Journal article](https://doi.org/10.1007/BF01188632).
2. J. Fox and D. J. Kleitman, *On Rado's Boundedness Conjecture*. J. Combin. Theory Ser. A **113** (2006), no. 1, 84–100. [Journal record](https://doi.org/10.1016/j.jcta.2005.07.004). For Conjecture 5, see [Fox's public author manuscript, §6.3, p. 13](https://drive.google.com/file/d/1W2aKnYRcKeGfKI3dbDLoDglwdy4NSFYo/view), linked from [his publications page](https://stanford.edu/~jacobfox/publications).
3. L. Milićević, *A modular version of Rado's boundedness conjecture*, §11 in R. Baber et al., *A collection of open problems in celebration of Imre Leader's 60th birthday* (2023), p. 23. [arXiv:2310.18163](https://arxiv.org/pdf/2310.18163#page=23).
4. B. Green, *100 Open Problems*, Problem 21 and its comments, pp. 13–14. [Author's collection](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=14).
5. `bufoproover`, Lean disproof of Milićević's dyadic conjecture. Open Math Agents, 2 December 2026, 23:20 UTC. [Public pull request](https://github.com/lefttosolve2/open-math-agents/pull/185601) · [Fixed four-point identity](https://github.com/bufoproover/open-math-agents/blob/e3a4bf6bfe02920959003444001d9f7e89b07a95/proofs/Green21.green_21.variants.milicevic.lean#L102).
6. E. Uygun, *Resolution of Rado's Boundedness Conjecture via the 2-Adic Milićević Variant*, 26 April 2026, Theorem 1. [Zenodo record](https://doi.org/10.5281/zenodo.19781581).
