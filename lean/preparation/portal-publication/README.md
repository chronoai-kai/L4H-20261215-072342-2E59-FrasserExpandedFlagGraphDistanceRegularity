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

## Source attribution

Authors: Carlos E. Frasser

Location: Section 6.4, fourth item, printed and PDF page 20.

Carlos E. Frasser gives the construction in Definition 3.1 and poses this classification question in Section 6.4.

Previous manuscript commit: `7e8f1db38780f8d0af4c7b8d05f9287d689d2128`

## 中文题名

Frasser 展开旗图的距离正则性

## 中文题面

对每个满足下列条件的设计 $\mathcal D$ 和每个 $K\ge 1$，其展开旗图 $G_K(\mathcal D)$ 是否都是距离正则图？

## 中文假设

设计 $\mathcal D$ 为有限非空的对称 $2$-$(v,k,1)$ 平衡不完全区组设计，$k\ge 3$。任意两个不同点恰有一个公共区组，每个区组含 $k$ 个点。对称性给出 $v=b$，从而 $r=k$、$v=k(k-1)+1$。

$K\ge 1$ 为整数。每个点 $p$ 被替换为有 $K$ 个顶点的团 $C_p$。旗顶点是关联对 $(p,B)$。同一点团的不同顶点相邻，$C_p$ 的每个顶点都与旗 $(p,B)$ 相邻，同一区组的不同旗相邻。边集由这三类组成。

距离正则性要求图连通，且对任意顶点 $x,y$ 和非负整数 $i,j$，$|\{z:d(x,z)=i,\ d(y,z)=j\}|$ 只依赖于 $i,j$ 及 $d(x,y)$。

## 中文来源说明

Carlos E. Frasser，《From Projective Planes to Symmetric Designs》，arXiv:2612.17499v1（2026）。印刷及 PDF 第 20 页，第 6.4 节第四条。
