# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo–Rahavandrainy’s polynomial length bound for binary polynomial Collatz sequences

## Original statement

    Work in $\mathbb{F}_2[x]$ and put $M_1=x^2+x+1$. For a nonzero polynomial $S$, write $v_x(S)$ and $v_{x+1}(S)$ for the multiplicities of the linear factors $x$ and $x+1$. Define the odd part by
    $$
    \operatorname{odd}(S)=\frac{S}{x^{v_x(S)}(x+1)^{v_{x+1}(S)}}.
    $$
    For a nonzero starting polynomial $A$, set $A_0=A$ and $A_1=\operatorname{odd}(A)$. For each $k\ge 1$, set
    $$
    A_{2k}=1+M_1A_{2k-1},\qquad
    A_{2k+1}=\operatorname{odd}(A_{2k}).
    $$
    Let $m$ be the least positive integer such that $A_{2k}=x(x+1)$ and $A_{2k+1}=1$ for every $k\ge m$, and set $r_A=m+1$ using the convention of Theorem 1.2.
    
    Does there exist a single polynomial $p\in\mathbb{N}[t]$ such that $r_A\le p(\deg A)$ for every $A\in\mathbb{F}_2[x]\setminus\{0\}$?

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, A variant of Collatz’s Conjecture over Binary Polynomials, arXiv:2510.07530v1 (8 October 2025), §1 p. 5 and §3 p. 8.

## Definitions and assumptions

    The starting polynomial $A$ is any nonzero element of $\mathbb{F}_2[x]$.
