# Lean verification of planar Lennard–Jones crystallization

The window project checks 206 public theorems in 27 modules.

The separate [RealProofs project](RealProofs/README.md) covers Appendix H and a conditional reduction of the main theorem. Its [audit](RealProofs/logs/all-axioms.txt) lists 1,145 named results. It proves `Packing11` over the reals and derives the rectangle comparison from a comparison kernel, bulk data and a cell law. The atomic and geometric estimates imply a net gap of at least $13T/288$. The [entry point](RealProofs/SelectionThree.lean) still requires `Comparison`, `PolygonTests18` and `ProfilesAvailable`. The rest of this report concerns the window project.

## What the counterexample tests

The [early marking rule](https://github.com/Knitua/LJ-Crystallization/blob/84a9c73713f6caa54d110c709691825557b56a61/main.tex#L324) excluded neighbourhoods of incomplete vertices and strained edges. Including the full length of every long edge can leave a region of positive area. The [endpoint correction](https://github.com/Knitua/LJ-Crystallization/commit/24ee7ebf8a3ee377bea6723207fb224717eed663) marks incomplete vertices and the endpoints of strained near-unit edges. [Section 3.2 of the public manuscript](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/4167d3d49e8abb6e40d8a0278a619f15985ee608/main.tex#L494-L504) uses the endpoint estimate. The counterexample concerns the earlier wording.

### Two separated blocks

Set $b=\sqrt{3}/2$. A row spacing of $3/2$ would give squared distance $1/4+9/4=5/2$ between corresponding neighbours. The exact radical gives unit spacing. For integers $0\le i,j<m$, take

$$
X^-_m=\{(i+j/2,-bj)\},\qquad X^+_m=\{(i+j/2,b(2m+j))\}.
$$

There are $N=2m^2$ sites at separation at least one, each coordinate bounded by $3m$ in absolute value. Scaling by $N^{-1/2}$ gives uniformly bounded support. For squared distance $q$ and $\alpha=a^{-6}$ the potential is $\alpha^2/q^6-2\alpha/q^3$. The energy is half the ordered double sum, with the diagonal set to zero.

* **Energy.** For each lattice displacement $u$, at most $m(|u_1|+|u_2|)$ starting sites per block miss the interaction. Two convergent one-dimensional series bound the absolute first moment. Including all cross-block pairs and taking $\alpha_*=Z_6/Z_{12}$ gives $|E(X_m)-Ne_*|\le Cm$ independently of $m$. This argument uses neither (5) nor the selection theorem.
* **Geometry.** The diameter circles of the $m$ vertical segments between facing rows meet the configuration only at their endpoints. Unit neighbourhoods of the segments cover $[0,m)\times[0,2bm)$, so the normalized area is at least $b$. This persists for fixed $H\ge1$, $0<\delta<0.02$ and any larger excluded region.
* **Minimality.** Fix an integer $k\ge\alpha_*+1$. If $m>k$, reduce the gap from $2bm$ to $2bk$. This preserves both internal energies and the particle count. Every cross-block distance decreases strictly within the increasing range of the potential. The energy therefore decreases. This excludes the example as a free minimizer for large $m$.

### Why the long edges are forced

Let $a,b$ be the endpoints of a long edge, $C$ a strictly empty circle through them and $D$ the circumcircle of a closed Delaunay triangle covering their midpoint. With $\mathrm{pow}_C(x)=|x-c|^2-r_C^2$, the function

$$
f(x)=\mathrm{pow}_C(x)-\mathrm{pow}_D(x)
$$

is affine. Its values at $a,b$ are nonpositive. At the triangle vertices they are nonnegative and strictly positive away from $a,b$. Expressing the midpoint as both an average of the endpoints and a convex combination of the vertices forces the value zero. Only $a,b$ can have positive coefficients, and both are needed. Thus changing a diagonal cannot remove the edge.

In [Delaunay.lean](WindowAudit/Delaunay.lean), `strict_forced` implements this argument. The `delaunayCover` hypothesis requires midpoint coverage by empty-circumcircle faces with pairwise edges between vertices used in the barycentric representation. Either edge direction is allowed. The results `delaunay_area_lower` and `delaunay_nonvanishing` apply to every edge set meeting the hypotheses. No triangulation algorithm is assumed.

## Marked vertices

Let $I=[0.98,1.02]$ and $S=\sum_{|e|\in I}(|e|-1)^2$. Mark the incomplete vertices $B$ and both endpoints of every edge in $I$ with strain greater than $\delta$. Each such edge contributes more than $\delta^2$ to $S$. The marked set and its excluded area satisfy

$$
\#B_\delta\le\#B+2\delta^{-2}S,\qquad
|D_\varepsilon|\le\pi(\varepsilon H)^2\#B_\delta.
$$

Given $\varepsilon(\#B+S)\le C$, fixed $H,\delta>0$ yield $|D_\varepsilon|\le\pi H^2(1+2/\delta^2)C\varepsilon\to0$. For $H>L+4$, any near-unit edge meeting the radius-$L+1$ disk around an unexcluded centre has unmarked endpoints and strain at most $\delta$.

The manuscript uses the explicit coefficient 500 in (5). The step from (4) to (5) relies on stated kernel bounds, allocation conditions and local triangulation counts. The fixed-window argument in Section 5 and the counts in Appendix D require a length bound only for near-unit edges.

### From triangles to an observation window

In (8a), take $n=\lceil2(L+2)\rceil$, $H=2n+4$ and $40n^2\delta\le\eta\le1/5$. [Windows.lean](WindowAudit/Windows.lean) places the first endpoint at the origin in the complex plane and rotates the initial direction to 1. Assume separation at least 0.855 and a window centre within 1.02 of the starting point. Within $H-2$ of the centre, each incident edge of length error at most $\delta$ must admit near-equilateral triangles on both sides with the same error bound on the remaining sides. See `triangleStars` and `two_sided_window`.

The three errors give a unit-vector error at most $6\delta$ per turn. Induction along the two basis directions and their negatives bounds the position error after $k$ steps by $(9k^2+10k)\delta$. Rounding row by row gives covering radius below 0.7. Separation then yields matching in both directions, allowing partners outside the window. Deriving the local assumptions from the Delaunay triangulation, complete stars and the marking rule remains an analytic and geometric task. Vacuum windows, the orientation field and compactness also need separate arguments.

## Results and assumptions

| Manuscript | Checked in Lean | Further inputs |
| --- | --- | --- |
| Sections 2–3 | Distance ranges, short-bond loss, finite sums of capacity four, coefficient 500 and endpoint area | Equation (3), kernel positivity, empty-circle points, sector separation and incident face and vertex counts |
| Section 4 | Polarization for symmetric finite kernels, row sums, rank-one polar norms and two incidence counts | Absolute moments, measure limits, BV chain rule and traces |
| Section 6 | Radial and angular terms, piecewise sine estimates and bounds below 17/200 and 1/8 | Equal-area parametrization of convex sectors, facet derivatives and radii |
| Section 7 | Extrema for given arrival branches, intersection contributions, cyclic sums, jumps along constant edges and the integrated inequality | Shortest paths, identification of branches, topology changes and evolution of area and perimeter |
| Section 8 | Net cost at least $T/24$ under the interior and exterior estimates, then $T=0$ given a matching upper bound | Full lower bound, recovery, orientation partition, Wulff rigidity and convergence of all particles |
| Appendices D–E | Symbol matrix bound, second-shell identity, projection and trial constants, reflection pairing, cone induction and completion of the square | Fourier inversion, trial limits, reflection geometry, row counts and shape convergence |
| Appendices F–G | Energy gap for splitting, strain column bounds, corner trial identities and mixture coefficients | Compactness, low-cost cuts, geometric construction, simultaneous fitting and passage to limiting distributions |
| Corollary F.4a | Odd cancellation on symmetric annuli, truncation and the $8/7$ series and $32/31$ weighted square estimates given local scale counts | Pair force errors, graph coordinates, overlap counts, perturbations and Fourier inversion |

The two-sided count in (19a) of Section 5.4 and the full trial configuration in (E7a) of Section E.4 remain outside this window project. The independent study of the earlier public manuscript has its own model and theorem count.

## Scope and reproduction

Other formal results include convergence and positivity of $Z_6,Z_{12}$, optimal bulk energy under uniform dilation, existence of free minimizers for every finite particle count and the upper bound $F_N-Ne_*\le C\sqrt N$. The existence argument takes the union of intervals of length $R$ to the right of each projected point. Cumulative length compresses gaps while preserving short distances. Shortened distances stay in the monotone range of the potential. A truncated repulsion term and minimization in a compact box exclude collisions.

**The single-crystal selection theorem remains a candidate proof.** The audit imports no numerical certificate as a Lean axiom. The theorem count includes auxiliary results, and each statement retains its hypotheses. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The project uses no placeholders, custom axioms or native evaluation as proof.

Start at [WindowAudit.lean](WindowAudit.lean). See the [instructions and theorem index](README.md) and the [audit log](checks.txt). The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) pinned in [lake-manifest.json](lake-manifest.json). The replay uses a fresh project build directory and can reuse third-party caches.

OpenAI Codex assisted with implementation, testing and translation of this report. Original models, notes and checking scripts are licensed under CC BY 4.0. Third-party dependencies retain their own licenses.
