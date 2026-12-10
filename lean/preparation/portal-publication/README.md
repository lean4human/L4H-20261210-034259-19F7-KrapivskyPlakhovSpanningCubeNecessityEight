# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Krapivsky–Plakhov spanning-cube necessity conjecture on eight vertices

## Original statement

    Let $G$ be a connected simple graph on eight vertices. Suppose $G$ has no spanning subgraph isomorphic to the three-dimensional cube $Q_3$. For every initial assignment of real opinions in general position, the probability that the process ever reaches consensus after finitely many updates is zero.

## Source or original work

    P. L. Krapivsky and A. Yu. Plakhov, Finite-time consensus in a compromise process, arXiv:2509.01024v3 (25 November 2025). §VII, p. 8, Conjecture, second sentence, restricted to N = 2³ = 8. The next paragraph specifies connected graphs and general position. See §I, p. 1, Eq. (1) for the update, §I, p. 2, Eq. (3) for general position, and §VII, p. 7 for equal rates on unordered edges.

## Definitions and assumptions

    At each step, independently choose an unordered edge $\{i,j\}$ uniformly from $E(G)$. Replace both endpoint opinions simultaneously by $(x_i+x_j)/2$, computed from their values just before the update, and leave all other opinions unchanged. Consensus means that all eight opinions are equal. An initial opinion vector $x=(x_i)_{i\in V(G)}$ is in general position if, for every integer family $(z_i)_{i\in V(G)}$, the two equalities $\sum_{i\in V(G)} z_i=0$ and $\sum_{i\in V(G)} z_i x_i=0$ imply $z_i=0$ for all $i$. A spanning cube is given by a bijection from $\{0,1\}^3$ to $V(G)$ that maps every pair differing in one coordinate to an edge of $G$.
