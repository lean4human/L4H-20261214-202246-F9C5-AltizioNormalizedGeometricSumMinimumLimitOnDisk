# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Altizio’s question on the limit of the minimum modulus of normalized geometric sums

## Original statement

    Does the following limit hold?
    $$
    \lim_{n\to\infty}\min_{z\in B}\left|\frac{\sum_{k=0}^{n-1}z^k}{z}\right|=2\pi
    $$

## Source or original work

    David Altizio, Zeros of Stern polynomials in the complex plane, arXiv:2511.03847v1 (2025). Section 4.3, Remark 4, p. 20, sentence on the numerical evidence.

## Definitions and assumptions

    Let $B=\{z\in\mathbb{C}:|z-2|\le 1\}$ be the closed disk. For each positive integer $n$ and $z\in\mathbb{C}$, write $G_n(z)=\sum_{k=0}^{n-1}z^k=1+z+\cdots+z^{n-1}$, denoted $(z)_n$ in the paper. In particular, $G_n(1)=n$. On $B$ we have $|z|\ge 1$, so the normalized sum $G_n(z)/z$ is well defined and continuous. Its modulus attains a minimum on $B$.
