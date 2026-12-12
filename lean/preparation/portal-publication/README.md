# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vasilev’s classification of induced-edge maximizers in powers of a cycle

## Original statement

    Let $C_n^s$ have vertex set $\mathbb{Z}/n\mathbb{Z}$. Two distinct vertices are adjacent when their distance in the cycle $C_n$ is at most $s$. For $U\subseteq\mathbb{Z}/n\mathbb{Z}$, write $e_s(U)$ for the number of undirected edges with both endpoints in $U$. Vasilev proved that every set of $k$ cyclically consecutive vertices maximizes $e_s$ among the $k$-element sets. His example $\{1,3,5\}$ for $(n,s,k)=(6,2,3)$ also attains the maximum.
    
    Classify all maximizers for every allowed triple $(n,s,k)$. For a $k$-element set $U$, let $W$ be the smaller of $U$ and its complement in the vertex set, with $W=U$ in a tie. Prove that $e_s(U)\ge e_s(V)$ for every $k$-element set $V$ if and only if the corresponding condition below holds.
    
    - If $n\le 2s+1$, every $k$-element set qualifies.
    - If $n>2s+1$ and $|W|\le s+1$, either $W=\varnothing$ or there are $a\in W$ and $P,Q\subseteq\{1,\ldots,s\}$ such that
      $$W=\{a\}\cup\{a+p:p\in P\}\cup\{a-q:q\in Q\},\qquad |P|+|Q|=|W|-1,$$
      and every $p\in P$ and $q\in Q$ satisfies $p+q\le s$ or $p+q\ge n-s$.
    - If $n>2s+1$ and $|W|>s+1$, the set $U$ consists of $k$ cyclically consecutive vertices, that is, $U=\{a,a+1,\ldots,a+k-1\}$ for some vertex $a$.

## Source or original work

    Kristiyan Vasilev, The Edge-Isoperimetric Inequality for Powers of Cycles, arXiv version one, 11 January 2026. Introduction, unnumbered question in the paragraph immediately after Theorem One.

## Definitions and assumptions

    The integers $n,s,k$ are positive, with $s<n$ and $k\le n$. The distance between vertices is the length of a shortest walk in $C_n$. Vertex addition and subtraction are taken modulo $n$. Offset magnitudes and the inequalities involving $p+q$ use ordinary integers.
