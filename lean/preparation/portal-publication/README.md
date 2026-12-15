# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Distance regularity of Frasser’s expanded flag graphs

## Original statement

    For every design $\mathcal D$ satisfying the assumptions below and every $K\ge 1$, is the expanded flag graph $G_K(\mathcal D)$ distance-regular?

## Source or original work

    Carlos E. Frasser, From Projective Planes to Symmetric Designs, arXiv:2612.17499v1 (2026). Section 6.4, fourth item, printed and PDF page 20.

## Definitions and assumptions

    The design $\mathcal D$ is a finite nonempty symmetric $2$-$(v,k,1)$ balanced incomplete block design with $k\ge 3$. Each pair of distinct points lies in exactly one block, and every block contains $k$ points. Symmetry gives $v=b$ and hence $r=k$ and $v=k(k-1)+1$.
    
    Let $K\ge 1$ be an integer. Replace each point $p$ by a $K$-vertex clique $C_p$. A flag vertex is an incident pair $(p,B)$. Distinct vertices of a point clique are adjacent, every vertex of $C_p$ is adjacent to the flag $(p,B)$, and distinct flags in the same block are adjacent. These three rules give the full edge set.
    
    Distance regularity means that the graph is connected and, for all vertices $x,y$ and nonnegative integers $i,j$, $|\{z:d(x,z)=i,\ d(y,z)=j\}|$ depends only on $i,j$ and $d(x,y)$.
