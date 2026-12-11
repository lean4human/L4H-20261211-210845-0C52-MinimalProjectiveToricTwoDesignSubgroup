# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must a projective toric two-design that attains the size lower bound be a subgroup?

## Original statement

    For every positive integer $n$, if a finite projective toric two-design $X$ in $P(T^n)$ has exactly $n(n-1)+1$ points, must $X$ be a subgroup of the additive group $P(T^n)$?

## Source or original work

    Joseph T. Iosue, T. C. Mooney, Adam Ehrenberg, and Alexey V. Gorshkov. Projective toric designs, quantum state designs, and mutually unbiased bases. Quantum, volume 8, article 1546 (2024). Page sixteen, Section Five, final sentence of the second paragraph under Minimal projective toric designs.

## Definitions and assumptions

    Let $T=\mathbb R/(2\pi\mathbb Z)$ and let $P(T^n)=T^n/T$, with $T$ embedded diagonally. Represent every point $\varphi$ by its unique tuple with $\varphi_1=0$.
    
    A weight function $w\colon X\to\mathbb R_{\ge 0}$ makes the finite set $X$ a projective toric two-design if for every $a_1,a_2,b_1,b_2\in\{1,\ldots,n\}$ the following identity holds.
    
    $$
    \sum_{\varphi\in X} w(\varphi)\, e^{\mathrm{i}(\varphi_{a_1}+\varphi_{a_2}-\varphi_{b_1}-\varphi_{b_2})}
    =
    \begin{cases}
    1 & \text{if }\{\!\{a_1,a_2\}\!\}=\{\!\{b_1,b_2\}\!\},\\
    0 & \text{otherwise}.
    \end{cases}
    $$
    
    The paired braces denote multisets, so repeated indices are allowed. The identity with all four indices equal gives $\sum_{\varphi\in X}w(\varphi)=1$. The subgroup question applies to every such weighted design.
