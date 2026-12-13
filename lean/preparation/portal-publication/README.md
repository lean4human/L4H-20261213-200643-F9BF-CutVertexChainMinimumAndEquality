# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Alghafri–Dossou-Olory chain conjecture for connected induced subgraph minima

## Original statement

    For each $n\ge 3$ and $1\le c\le n-2$, let $\mathcal H(n,c)$ be the finite simple connected graphs of order $n$ with exactly $c$ cut vertices. Write $N(G)$ for the number of nonempty vertex subsets inducing a connected subgraph of $G$.
    
    For $2\le a\le b$ with $a+b=n-c+2$, form the chain $\operatorname{Ch}(a,c,b)$ from a path on $c$ vertices by identifying its two endpoints with the roots of gadgets of orders $a$ and $b$, respectively. When $c=1$ both roots are identified with the sole path vertex. The gadget of order two is a rooted edge, the gadget of order three is a fork rooted at the common endpoint of its two edges, and a gadget of order at least four is a cycle rooted at one of its vertices. Let $M(n,c)$ be the least of the scores of these explicit chains. Their scores can be computed by
    $$N(\operatorname{Ch}(a,c,b))=\binom{c-1}{2}+2c-1+(c+1)(X_a+X_b)+X_aX_b-\delta_a-\delta_b,$$
    where $X_j=\binom{j}{2}$ and $\delta_j$ is one for $j=3$ and zero otherwise.
    
    Is $M(n,c)$ the minimum of $N(G)$ over $\mathcal H(n,c)$, with a graph in that class attaining the minimum if and only if it is isomorphic to one of the chains of score $M(n,c)$?

## Source or original work

    Ahmed Alghafri and Audace A. V. Dossou-Olory. Graphs with a given number of cut vertices and the fewest connected induced subgraphs. First arXiv version, 2026. Section One, subsection Two, Conjecture One and Equation One, pages three and four.

## Definitions and assumptions

    The graphs are finite, simple and undirected. The integer parameters satisfy $n\ge 3$ and $1\le c\le n-2$. A vertex is a cut vertex if deleting it and its incident edges disconnects the graph.
