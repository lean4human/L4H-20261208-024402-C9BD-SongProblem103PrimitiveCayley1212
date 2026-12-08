# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Song’s Problem 10.3 on Primitive Cayley Permutations Avoiding 1212

## Original statement

    Determine $\operatorname{Prim}(1212)$ and deduce $\operatorname{Cay}(1212)$ via equation (25). Give a natural decomposition in every degree and exact rank, and use it to obtain the coefficients at every length.
    
    For the structural formulation, delete the $s>0$ copies of the minimum and lower every remaining rank by one. On a parent word $u$ of length $p$, set
    $$D_u(b)=\max\bigl(\{i:1\le i\le b,\ \exists j>b,\ u_i=u_j\}\cup\{0\}\bigr)$$
    at each gap $0\le b\le p$. The array is zero beyond the final gap. Establish the two branches of the recursion, with all old ranks raised by one on reconstruction.
    
    - In the gap branch, select $s$ distinct gaps with first gap $a$ and insert one minimum in each. Every later selected gap $b$ must satisfy $D_u(b)\le a$.
    - In the split branch, duplicate the letter at position $t$ and put the first minimum between the copies. Select $s-1$ distinct old gaps $b\ge t$ with $D_u(b)<t$ for the other minima. Gap $t$ lies immediately after the right copy.
    
    The source lengths are $n-s$ and $n-s-1$ respectively, with exact rank one less than the output rank. Prove the profile-fiber recurrence by sending each source weight once per permitted move to the updated profile. At a cut after insertion, take the maximum of the relocated old threshold at the corresponding old gap and the last inserted minimum to the left when a further minimum lies to the right. The sentinel $0$ stays fixed. Duplication keeps cuts before $t$, sets the internal cut to $t$, and at a later cut shifts the old threshold by one exactly when it is at least $t$. Sum over ranks and profiles to recover the primitive counts $p_n$, with $p_0=0$.
    
    For (25), adjoin a new first position to the derivative chain. The ordinary run starts form a subset of the original chain with its induced order. Together with the new first position they carry a primitive avoider. The complementary positions each extend the run whose start precedes them. Establish the natural equivalence under increasing relabeling and its coefficient identity $c_{n+1}=\sum_{j=0}^n\binom nj p_{j+1}$, where $c_0=1$. For the rational formal EGFs $P(x)=\sum_n p_n x^n/n!$ and $C(x)=\sum_n c_n x^n/n!$, this gives $C'=e^xP'$ and $C=1+\int_0^x e^tP'(t)\,dt$. A closed scalar EGF or a finite scalar functional system is a further question.

## Source or original work

    Sebastian Song, Length-four pattern avoidance in Cayley permutations via combinatorial species, arXiv:2612.04388v1 (2026), doi:10.48550/arXiv.2612.04388. arXiv:2612.04388v1, §10.2, p. 21, Problem 10.3, equation (25), and the 1212 part of Problem 10.2. Definitions 2.1–2.2 and Lemma 2.5 are on pp. 4–5.

## Definitions and assumptions

    On a finite linearly ordered set of $n$ positions, an exact-rank $k$ Cayley word uses every letter of $[k]=\{1,\ldots,k\}$. An occurrence of 1212 is a quadruple $i<j<r<s$ with $w_i=w_r<w_j=w_s$. A primitive word has positive length and unequal letters at adjacent positions. The zero-degree, rank-zero empty word is the recursion seed and belongs to $\operatorname{Cay}(1212)$.
