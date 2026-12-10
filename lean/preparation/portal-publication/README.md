# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Camargo–Nishida large-squeezing conjecture for genuine Gaussian multi-entropy

## Original statement

    Let $A,B,C$ contain $N_A,N_B,N_C$ bosonic modes of a fully symmetric pure Gaussian state, with $N=N_A+N_B+N_C$. For $a\ge 1$, its real precision matrix $W$ has diagonal $a$ and constant off-diagonal entry
    
    $$
    e^-(a,N)=
    \frac{(a^2-1)(N-2)-\sqrt{a^2-1}\sqrt{(a^2-1)N^2+4(N-1)}}{2a(N-1)} .
    $$
    
    For $x,y\in\mathbb R^N$, its density kernel is
    
    $$
    \rho_W(x,y)=\sqrt{\det(W/\pi)}
    \exp\!\left(-\frac{x^{\mathsf T}Wx+y^{\mathsf T}Wy}{2}\right).
    $$
    
    For an ordered grouping of the modes into $q=2$ or $q=3$ parties $P_1,\ldots,P_q$, use the replica set $R=(\mathbb Z/n\mathbb Z)^{q-1}$. For $1\le j<q$ let $g_j$ add $1$ in coordinate $j$ of $R$, and let $g_q$ be the identity. For each replica $r$, write $x_r=(x_{r,P_1},\ldots,x_{r,P_q})$ and set $(y_r)_{P_j}=x_{g_j(r),P_j}$. Define the replica contraction using product Lebesgue measure.
    
    $$
     Z_n^{(q)}(P_1:\cdots:P_q)=
     \int_{(\mathbb R^N)^R}\prod_{r\in R}\rho_W(x_r,y_r)
     \prod_{r\in R}dx_r .
    $$
    
    Use the same definition at $n=1$ for the normalization $Z_1^{(q)}$. For $n\ge2$ define
    
    $$
    S_n^{(q)}=\frac{1}{(1-n)n^{q-2}}
    \log\!\left(\frac{Z_n^{(q)}}{(Z_1^{(q)})^{n^{q-1}}}\right)
    \qquad (q=2,3).
    $$
    
    Here $AB$, $BC$ and $CA$ denote the parties obtained by merging the indicated pairs. The genuine tripartite Rényi multi-entropy is
    
    $$
    \mathrm{GM}^{(3)}_n(A:B:C)=S_n^{(3)}(A:B:C)
    -\frac12\bigl(S_n^{(2)}(AB:C)+S_n^{(2)}(BC:A)+S_n^{(2)}(CA:B)\bigr).
    $$
    
    Prove that for every integer $n\ge2$ and every fixed positive integer tripartition $(N_A,N_B,N_C)$,
    
    $$
    \mathrm{GM}^{(3)}_n(A:B:C)\sim \frac{2-n}{2n}\log a
    \qquad (a\to+\infty).
    $$
    
    For $n>2$ the ratio of the two sides tends to $1$. For $n=2$ the comparison function is zero, so asymptotic equivalence means that $\mathrm{GM}_2^{(3)}$ vanishes for all sufficiently large $a$.

## Source or original work

    Hugo A. Camargo and Mitsuhiro Nishida, Genuine Multi-Entropy of Fully Symmetric Gaussian States, arXiv:2609.30754v1 (25 September 2026), DOI 10.48550/arXiv.2609.30754. §3.2, printed p. 10 (PDF p. 11), Eq. (3.8) and the paragraph immediately following it. The conjecture is restated for every tripartition in §6, printed p. 17.

## Definitions and assumptions

    The replica order $n\ge 2$ and party sizes $N_A,N_B,N_C\ge 1$ are integers and are fixed when the real parameter $a\ge 1$ tends to infinity. All logarithms are natural.
