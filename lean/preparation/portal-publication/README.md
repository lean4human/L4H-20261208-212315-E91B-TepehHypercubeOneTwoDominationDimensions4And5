# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The (1,2)-domination numbers of the four- and five-dimensional hypercubes

## Original statement

    Determine the minimum cardinality of a $(1,2)$-dominating set of $Q_d$ separately for $d=4$ and $d=5$. Establish the values $\gamma_{1,2}(Q_4)=\gamma^L_2(Q_4)=8$ and $\gamma_{1,2}(Q_5)=\gamma^L_3(Q_5)=8$ by exhibiting a feasible set of size $8$ in each cube and proving a lower bound of $8$ for every feasible set in each cube. These are two blank cells selected from the research direction in Tepeh’s conclusion.

## Source or original work

    Aleksandra Tepeh, On k-limited domination: complexity and Cartesian products, arXiv:2606.22428v2, 1 October 2026. DOI 10.48550/arXiv.2606.22428. §5, pp. 14–15, the unnumbered hypercube discussion after Problem 14 and Table 3, cells (d,k) = (4,2) and (5,3). See §2 for the definition and §4, Proposition 11, for the equivalence.

## Definitions and assumptions

    The vertices of $Q_d$ are binary $d$-tuples. Two vertices are adjacent exactly when they differ in one coordinate. A set $D$ is $(1,2)$-dominating if each vertex outside $D$ has at least one neighbor in $D$ and each vertex in $D$ has at least two neighbors in $D$. Because every vertex has degree $d$, the second condition is equivalent to having at most $d-2$ neighbors outside $D$.
