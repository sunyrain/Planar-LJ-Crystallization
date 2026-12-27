# Refined triangular grids and surface relaxation for planar Lennard–Jones crystals

**Jiangjie Qiu · 27 December 2026 · Working revision** · [Archived version 4](https://doi.org/10.5281/zenodo.25635207) · [Version 3](https://doi.org/10.5281/zenodo.25633557) · [Version 2](https://doi.org/10.5281/zenodo.25632048) · [Version 1](https://doi.org/10.5281/zenodo.25628332)

[中文导读](Surface.zh-CN.md) · [PDF, 631 pages](Triangular-Grids.pdf) · [LaTeX](Triangular-Grids.tex) · [Exact inequalities](selection.py) · [Small sets](growth.py) · [Finite comparisons](finite.py) · [Dilation coefficient](strain.py)

## All forward paths at two percent

[Theorem DA, pp. 616–630](Triangular-Grids.pdf#page=616) treats **labelled** crystals with period $(P,\sqrt3 K/2)$ as in Section 503, including tilt. Take all sites on and below a forward path, summable displacements at depth, all occupied unit lengths in $[0.98,1.02]$ and positive triangle orientations. Separation at least $0.855$ can replace orientation. With the signs, no separation assumption is needed. The [local alternative](Triangular-Grids.pdf#page=617) tests only the two opposite vertices across each shared edge.

$$
E_T-PH_\infty\ge5.4\mathcal B+0.033M .
$$

Here $\mathcal B$ is the squared strain relative to the relaxed profile and $M$ counts missing horizontal neighbours on both sides. No run length, height or exposed chord test remains. Every nonunit distance exceeds $1.59$. At any horizontal period the infimum per length **within this class** is $H_\infty$. Each rise of the reduced path costs at least $0.066$ per repeat.

The [distance bound](Triangular-Grids.pdf#page=623) applies also to nonperiodic forward graphs. The affine interpolation has global distance factors between $0.34$ and $2.04$ on the closed solid. For [segments in the solid](Triangular-Grids.pdf#page=622) the lower factor is $0.75$. For gaps, the proof tracks the signed angle in ten intervals around the meeting point of two descending rays. The [four-interval proof](Triangular-Grids.pdf#page=627) keeps the changing radius in the angle test. Subtraction leaves a convex function, so only endpoint checks are needed. The [short-path estimate](Triangular-Grids.pdf#page=628) pairs the two angles of a common triangle.

[Theorem DB, p. 631](Triangular-Grids.pdf#page=631) starts from **particles without labels**. Assume a horizontal integer period $P\ge3$, either tail of Section 157, total gap $E_T-Pc(P)\le10^{-5}$, all distances up to $1.22$ in $[0.98,1.02]$, no pores, and a simple upper cycle with forward development. Then the contacts recover the complete triangular half-mesh, with $E_T\ge PH_\infty+13\mathcal B$. This removes all three additional alternatives of Section 600. For the unrestricted equality one must still handle violations of the short-distance rule, pores, and longer walks with repeated vertices or backward steps.

## Forward boundaries with no height or length limit

[Theorems CX–CZ, pp. 601–615](Triangular-Grids.pdf#page=601) treat forward paths at every period in Section 503, including tilted repeats. Keep the summable tail and orientation or the stated separation condition. Occupy the sites on and below the reduced path. Let $\mathcal B$ denote the strain sum and $M$ the number of horizontal failures on both sides per repeat.

| Result | Unit lengths | Additional condition | Lower bound for $E_T-PH_\infty$ |
| --- | --- | --- | --- |
| CX | $[0.985,1.015]$ | None | $4.4\mathcal B+0.027M$ |
| CY | $[0.98,1.02]$ | At most two consecutive rises and at most two consecutive falls | $3.6\mathcal B+0.008M$ |
| CZ | $[0.98,1.02]$ | Separation $0.855$ and the exposed-pair test on p. 601 | $1.5\mathcal B+0.016M$ |

The [boundary test](Triangular-Grids.pdf#page=608) in CZ checks only vertex pairs across a gap with nominal distance $r\ge5$ and physical distance $\ell<4096$. Require $\ell\ge0.45r$ if neither vertex has a unit edge pointing towards the other with physical direction cosine at least $0.84$. The [recursion](Triangular-Grids.pdf#page=609) assigns each blocked interaction in the right or left sector to the first missing site and keeps the highest recorded level and when it was first reached.

[Without prior labels](Triangular-Grids.pdf#page=602), use the tail, gap, short contact rule and no-pore hypotheses of CV. A simple upper cycle developing forwards then gives the complete half-mesh under any one of these three alternatives. There is no bound on the number of extra sides. General backward walks, repeated vertices and pores are still open, as is the unrestricted equality $c(P)=H_\infty$.

## Four extra sides at every horizontal period

[Theorem CV, pp. 585–600](Triangular-Grids.pdf#page=585) treats all integers $P\ge3$. Use either deep lattice tail of Section 157, a total gap $E_T-Pc(P)\le10^{-5}$ and no pores in the contact graph. Require each pair up to distance $1.22$ in the lift to have length in $[0.98,1.02]$. Count both sides of a bridge in the upper walk length $h$.

If $h\le P+4$, the contacts recover the complete triangular half-mesh and $E_T\ge PH_\infty+13\mathcal B$. This settles the short chord in CU and the remaining low-degree cases. The previous sufficient noncontact threshold at this length was $1.61$.

[Theorem CW](Triangular-Grids.pdf#page=586) retains a cost of at least $0.108$ per rise for any forward core satisfying CK with at most three incomplete levels. Three successive rises with no others cost at least $0.822$. The [angular estimate](Triangular-Grids.pdf#page=592) adds five zero sums around interior sites to cancel edge errors. For the pair of tips this gives $E_T-PH_\infty>0.046$ even when the four-step chord is allowed down to $1.22$. The [four cuts](Triangular-Grids.pdf#page=588) and the [attached blocks](Triangular-Grids.pdf#page=596) exhaust the new cases.

The distance test, pores and longer upper walks remain obstacles to the unrestricted equality $c(P)=H_\infty$.

## Short upper walks at all horizontal periods

[Part XLIX, pp. 572–584](Triangular-Grids.pdf#page=572) treats every integer $P\ge3$, with the lattice tail of Section 157 and $E_T-Pc(P)\le10^{-5}$. Assume no pores and require every pair at distance at most $1.22$ to be a contact, with length in $[0.98,1.02]$. Count sides $h$ on the upper face with both traversals of a bridge.

* [CT](Triangular-Grids.pdf#page=572) recovers the complete triangular half-mesh for $h\le P+3$ with no minimum degree assumption. It gives $E_T\ge PH_\infty+13\mathcal B$. This excludes both the single attachment and the backward excursion left by CS.
* [CU](Triangular-Grids.pdf#page=580) shows that $h=P+4$ at minimum degree three requires three consecutive concave corners. The endpoints of the four boundary steps through them must lie at distance strictly between $1.22$ and $1.59$. The [two-site comparison](Triangular-Grids.pdf#page=584) rules out every other case. Consequently if all noncontacts are at least $1.61$, the conclusion of CT holds through $P+4$ since [Section 566](Triangular-Grids.pdf#page=568) gives the degree bound.

The proof uses the complete lower rows after removing one or two sites to bound the list of possible neighbours independently of the period. It does not resolve the short distance assumption, holes, or arbitrarily long walks. The unrestricted identity $c(P)=H_\infty$ remains open.

## Six neighbours at every period

[Part XLVIII, pp. 556–571](Triangular-Grids.pdf#page=556) uses the total gap per repeat or per free cluster, at most $10^{-5}$. Lengths are in units of the optimal triangular spacing. For strips use the horizontal period and the tail of Section 157.

* [CP](Triangular-Grids.pdf#page=556) bounds the actual number of neighbours in a closed disk by six. The radius is $1.022$ for every integer period $P\ge1$ and $1.010$ for every free population. A trial removes one of seven neighbours and moves the two adjacent sites along tangents. Averaging all seven trials controls the short sides by their mean length.
* [CQ and CR](Triangular-Grids.pdf#page=563) retain all pairs at these radii and select longer edges to obtain a connected plane graph of maximum degree six. Its components at **every** distance cutoff agree with those for all particle pairs. The energy estimate keeps a positive cost for degrees above six in the original graph. This leaves open whether all edges below $1.147$ can be kept.
* [CS](Triangular-Grids.pdf#page=567) considers $P\ge3$. Assume all distances up to $1.22$ lie in $[0.98,1.02]$. With no pores and at most $P+2$ sides on the upper face the contacts recover the full triangular half-mesh and $E_T\ge PH_\infty+13\mathcal B$. The threshold increases to $P+3$ at minimum degree three, automatic if noncontacts are at least $1.61$. At $1.72$ the earlier CL reaches $P+4$. The short distance test itself, pores and long walks still obstruct an unconditional proof for all periods.

## Separation before labelling

[Theorems CM and CN, pp. 545–553](Triangular-Grids.pdf#page=545) use the original Lennard–Jones potential. The periodic statement covers every horizontal integer period $P\ge1$ with the tail of Section 157. The finite one covers all populations $n\ge2$. Both are independent of a contact rule. The tolerance is on the total energy gap per repeat or per cluster.

| Tolerance | Minimum distance if $E_T-Pc(P)$ is within tolerance | Minimum distance if $E(X)-F_n$ is within tolerance |
| --- | --- | --- |
| $10^{-5}$ | $>0.880$ | $>0.868$ |
| $10^{-7}$ | $>0.881$ | $>0.869$ |

Remove one endpoint of a closest pair and move the other 11% of the way towards it. [Average the two choices](Triangular-Grids.pdf#page=547) and include the force on the survivor. The resulting cancellation controls the far field. The two lists can share a charge for atoms close to both endpoints. A separate interval check counts the images that move together. The [final comparison](Triangular-Grids.pdf#page=553) also gives a lower bound on the energy gap in terms of the number of disjoint close pairs. The finite bounds put the original free minimizers above the $0.855$ threshold of the joint paper's kernel estimate.

[Theorem CO, pp. 554–555](Triangular-Grids.pdf#page=554) gives a connected plane graph on the periodic lift with degree at most seven and at most six neighbours in the repulsive range. At tolerance $10^{-7}$ the respective cutoffs are $r<1.140$ and $r\le1.015$ for the two degree bounds. The full distance condition of CL and the unrestricted equality $c(P)=H_\infty$ remain open.

## Two percent with shorter terraces

[Theorems CJ and CK, pp. 526–538](Triangular-Grids.pdf#page=526) apply at **all horizontal periods**. Use the downward closed triangular labelling of Section 503, orientation of the elementary faces, unit lengths in $[0.98,1.02]$ and the summable tail. There is no test on nonunit pairs. The path runs to the right in the nominal lattice. Reduce an immediate downward and upward detour to a horizontal edge before reading it.

| Result | Hypothesis on the reduced path | Lower bound on $E_T-PH_\infty$ |
| --- | --- | --- |
| CJ | No two consecutive steps in the same oblique direction, with no height bound | $1.36\mathcal B+0.013M$ |
| CK | All partial rows lie in the top four levels, with no spacing condition | $0.95\mathcal B+0.010M$ |

Here $M$ counts missing horizontal neighbours and $\mathcal B$ measures strain relative to the equilibrium gaps. CJ also allows tilted periods as in Section 524. CK permits any horizontal repeat and arbitrary relaxation below the four levels. A complete half-mesh has the stronger [strain coefficient 13](Triangular-Grids.pdf#page=530). On a horizontal repeat, a partial row costs at least $0.026$ in CJ and $0.020$ in CK.

The [finite graph for CK](Triangular-Grids.pdf#page=536) records nine consecutive column heights. A potential on eight-height states bounds every transition. It cancels along **every** periodic walk. The calculation has 25,213 states and 81,927 transitions. The [remaining interactions](Triangular-Grids.pdf#page=538) use a separate count at each detour depth and a summable tail.

[Theorem CL, pp. 539–544](Triangular-Grids.pdf#page=539) starts with particles. For $P\ge3$ assume $E_T\le Pc(P)+0.009$ and all distances in $[0.98,1.02]\cup[1.72,\infty)$. A surface below $PH_\infty$ must have a bounded nontriangular face or at least $P+5$ upper edges. An isolated pore has at least eleven sides. The key local comparison inserts a site near two concave corners and counts nine attractions. The unrestricted equality $c(P)=H_\infty$ remains open.

## Arbitrarily many incomplete layers

[Theorems CG and CH, pp. 505–519](Triangular-Grids.pdf#page=505) compare a surface with the relaxed flat one at **every horizontal period**. They also cover the tilted strips of Section 503. Assume the occupied labels lie on and below a triangular lattice path with steps $e,f,-g$, the occupied triangles preserve orientation, and the displacements are summable per repeat up to translation. There is no cap on the number of incomplete layers. We need neither a completion of the missing sites nor a test on any nonunit pair.

| Length of occupied unit edges | Extra condition on the path | Lower bound on $E_T-PH_\infty$ |
| --- | --- | --- |
| $[0.99,1.01]$ | None | $6\mathcal B+0.020M$ |
| $[0.98,1.02]$ | At least two horizontal edges between consecutive oblique edges | $0.38\mathcal B+0.006M$ |

Here $M$ counts missing horizontal neighbours on both sides, and $\mathcal B$ is the strain sum of Section 254. A partial row forces $M\ge2$ at a horizontal period. An [ellipse argument](Triangular-Grids.pdf#page=507) controls long chords across gaps using local inverses. [Paths inside the occupied set](Triangular-Grids.pdf#page=512) give the short-distance bounds. A forward development of a triangulated band gives the required labels under the hypotheses on [page 520](Triangular-Grids.pdf#page=520).

[Theorem CI, pp. 521–525](Triangular-Grids.pdf#page=521) starts from the particles with $P\ge3$, $E_T\le Pc(P)+0.009$ and all distances in $[0.99,1.01]\cup[1.72,\infty)$. If the energy is below $PH_\infty$, either a bounded nontriangular face occurs or the upper walk has at least $P+6$ edges. In the latter case with no pores, a simple upper walk has a backward step in its equilateral development. An isolated pore has at least 18 sides. For pores sharing a vertex with another exposed sector, the bound remains seven.

The unrestricted problem stays open. [Section 502](Triangular-Grids.pdf#page=504) now takes a near minimizer directly from the infimum. The argument applies even when the prescribed orientation has no known minimizer at that period.

## What holds at every horizontal period?

Let $H_\infty$ be the relaxed period-one tension, $P$ the horizontal repeat and $E_T$ the excess per repeat. All estimates below are uniform in $P$. They apply to specified classes of surfaces. **The unrestricted comparison $c(P)=H_\infty$ remains open.**

* [Theorem CC, pp. 487–494](Triangular-Grids.pdf#page=487) allows any finite set of deletions per repeat from a separated complete half-mesh with summable tail and unit-edge lengths in $[0.98,1.02]$. The extra boundary test of Section 305 is removed for every $P$. With ranks reset after deletion,
  $$E_T\ge PH_\infty+1.30\mathcal B+0.020M+0.11(N+N').$$
  Here $\mathcal B$ measures the squared strains, $M$ counts missing horizontal neighbours on both sides, and $N,N'$ count missing neighbours in the two descending directions.
* [Theorem CD](Triangular-Grids.pdf#page=487) uses just occupied labels. The additional distance test has physical radius 4096. On intact rectangles the test starts only at label distance 16. It also covers tilted strips with the constants on page 487.
* [Theorem CE, pp. 495–499](Triangular-Grids.pdf#page=495) starts with particles, without a prescribed indexing above the tail. Suppose all distances in the lift lie in $[0.98,1.02]\cup[1.72,\infty)$. If all particles left after recovering complete rows are tips of triangles on the last row, then $E_T\ge PH_\infty+1.30\mathcal B+0.005M$. There can be arbitrarily many runs of these tips. A partial row costs at least $0.010$ per repeat.
* [Theorem CF, pp. 500–504](Triangular-Grids.pdf#page=500) uses the same distance rule, $P\ge3$ and $E_T\le Pc(P)+0.009$. Every bounded nontriangular face has at least seven sides. A surface below $PH_\infty$ must have a particle beyond the first incomplete layer and either such a face or an upper face walk with at least $P+2$ sides. One step uses insertion at the centroid of a distorted empty hexagon, saving more than $0.30$ per repeat.

## How could period four lower the tension?

If $c(4)<H_\infty$, every realizing surface must pass all six of these necessary conditions. Use the optimal triangular spacing as the unit.

* The four highest orbits have a vertical span $0.10<d<1.10$. From highest to lowest, their three successive height gaps are strictly below $0.70$, $0.74$ and $0.84$, respectively.
* All distances in the planar lift are strictly above $0.88$.
* Some pair in the planar lift has distance $r<0.98$ or $1.02<r<1.72$. This pair need not lie at the top.
* On the original short graph of [Section 326](Triangular-Grids.pdf#page=328), the deficit and total edge weight satisfy $4\le m\le7$ and $U+0.445(m-4)<2.223$. At $m=4$ we need $U>1.12$ and one set of at most twelve vertices within two steps of one of them must carry more than $0.70$ of weight and contain a graph edge outside $[0.93,1.07]$. For $m=5,6,7$ we need $U\ge0.13$.
* Every placement of a rigid exterior half-crystal at cross distances at least $0.855$ has comparison sum $S<5.523$ at $m=4$, strengthened to $S<5.037$ on a complete mesh. For $m=5,6,7$ the respective strict bounds are $6.155,5.644,5.083$.
* The squared length errors in the upper fourteen spacings satisfy $Q_{14}>0.001$, as defined below.

The same conclusion holds below $4H_\infty$ within $10^{-5}$ of the free infimum per repeat. Whether a lower value can be attained remains open.

## Deficit four and the first change to a complete mesh

[Theorem CA, pp. 472–479](Triangular-Grids.pdf#page=472) applies on an embedded complete half-mesh with all nominal unit edges of length in $[0.88,1.31]$. In any four consecutive rows sum the weights of the 40 edges per repeat. If every such sum is at most $1.50$, then $E_T\ge4H_\infty+0.15B$, with equality at the primitive tension only for the primitive profile up to translation. This allows unbounded total weight across examples. The proof distinguishes expansion from contraction for long chords. Horizontal slip between two rows forces expansion in one direction when the mean vertical gap stays fixed.

[Theorem CB, pp. 480–485](Triangular-Grids.pdf#page=480) assumes $m=4$ and separation above $0.88$. **No mesh labelling is required.** A total weight $U\le1.12$ suffices for the same conclusion. Up to $U=1.50$, successively removing upper vertices with two incident triangles always yields a complete mesh. If any removal is needed, reversing the last one exhibits 17 original vertices carrying weight above $1.12$. The removals here change the triangulation for analysis. The price estimate applies to edges present in the original surface.

[Section 484, p. 486](Triangular-Grids.pdf#page=486) rules out $0.022\le U\le1.12$ at deficit four within $10^{-5}$ of the optimum per repeat. Any distinct optimizer, including one tied at the primitive tension, must have $U>1.12$. On a complete mesh some four-row sum must exceed $1.50$. All such intervals contain a common row and lie within depth 507. Large local weights, the remaining boundary geometries and deficits five through seven are still open.

## A finite test for the unrestricted period-four problem

[Theorem BW, pp. 451–458](Triangular-Grids.pdf#page=451) measures the upper fourteen spacings. Fix a highest atom at depth zero. Write $Q_{14}$ for the sum of $(r-1)^2$ on **all** unordered pairs of length $r\le1.31$ with both endpoints at depths in $[0,14]$, counted once per repeat, including blocked pairs. Within $10^{-5}$ of the minimum per repeat, $Q_{14}\le0.001$ forces $Q_{14}<0.00031$, $d<0.10$ and $E_T\ge4H_\infty$. Thus even a second optimizer tied at the primitive tension must have $Q_{14}>0.001$. The proof continues three recovered rows with a perfect crystal and transfers a comparison deleting up to six orbits back to the original surface.

[Theorem BX, pp. 459–464](Triangular-Grids.pdf#page=459) finds a horizontal cut before depth 500 for every such near minimizer. Below it the short graph is the complete triangular half-lattice with weight below $0.113$. Displacements may persist at every depth. [Theorems BY and BZ, pp. 465–470](Triangular-Grids.pdf#page=465) use this geometry to reduce the film heights in [BV](Triangular-Grids.pdf#page=448).

Fix a perfect lower half-crystal. Write $D^{14}_L$ for the minimum energy **per repeat** for films with all added atoms above that substrate at heights at most $L$ and $Q_{14}\ge0.001$. The allowance $\tau$ is four times the bound per length in BY. The final column gives an optional limit on added atoms per repeat.

| Height $L$ | Allowance $\tau$ per repeat | Added atoms |
|---:|---:|---:|
| 600 | $0.036$ | 2774 |
| 700 | $0.01$ | 3222 |
| 1000 | $1.6\cdot10^{-6}$ | 4566 |
| 1200 | $1.2\cdot10^{-8}$ | 5514 |
| 1500 | $2.4\cdot10^{-10}$ | 6526 |
| 1600 | $4\cdot10^{-11}$ | 7206 |
| 2000 | $4.8\cdot10^{-13}$ | 9146 |
| 2500 | $4\cdot10^{-14}$ | 11426 |
| $500+P$ for integers $P>18150$ | $10^8 P^{-7}$ | $2326+4P$ |

* If a single row gives $D^{14}_L>4H_\infty+\tau$, then $c(4)=H_\infty$ and the primitive profile is the unique optimizer up to translation. Conversely, this conclusion implies the test succeeds at all sufficiently large listed heights by [compactness](Triangular-Grids.pdf#page=449).
* A strict drop occurs exactly when some listed height gives $D^{14}_L<4H_\infty$. Coexistence at the primitive tension would keep $D^{14}_L$ in the closed interval between the two thresholds at every listed height.
* [Section 469, p. 471](Triangular-Grids.pdf#page=471) proves the test still works with the indicated count limits, separation at least $0.88$, $0.10\le d\le1.10$ and depth at least $14.05$ for the 76th highest orbit. The proof bounds the total area of triangles touching a chosen set of upper atoms. At most 75 orbits enter the observation under these restrictions.
* **Neither deciding inequality has been verified.** The continuous minimization includes the deeper layers, the full substrate and the periodic images.

[BS, pp. 426–433](Triangular-Grids.pdf#page=426) puts the exceptional length and the high weight in the **same region** at $m=4$. A strict improvement requires an interior fan of weight greater than $0.98$ or a complete mesh with a three-row sum above $0.70$, with an edge outside $[0.93,1.07]$ in that very fan or triple. If neither occurs then $E_T\ge4H_\infty+0.47B$. [Section 431](Triangular-Grids.pdf#page=433) excludes $0.022\le U\le0.70$ at $m=4$ within $10^{-5}$ of the optimum per repeat.

[Theorems BP and BQ, pp. 412–423](Triangular-Grids.pdf#page=412) give a **local** test at $m=4$. On the quotient by the period, take at most twelve vertices within two graph steps of one selected vertex in the set. Sum the weights of the edges induced by the set. Let $L_{12}$ be the supremum over these choices. If $L_{12}\le0.55$, then $E_T\ge4H_\infty+1.02B$, with equality only at the primitive profile up to translation. This includes $U\le0.55$ and also allows [arbitrarily large total weight](Triangular-Grids.pdf#page=422).

* [The mesh](Triangular-Grids.pdf#page=414) follows already from the weaker condition that each fan of up to seven consecutive triangles at an interior vertex has total edge weight at most $0.98$. On this mesh it suffices to bound all three-row sums by $0.55$.
* [Signed rotations](Triangular-Grids.pdf#page=416) keep the cancellations on shared edges. A [five-row inequality](Triangular-Grids.pdf#page=418) gives $A\le5.08B$ and a second estimate with a higher cost on the exposed row. Here $A,B$ sum the squared full and longitudinal displacement differences from the primitive equilibrium.
* [Section 421](Triangular-Grids.pdf#page=423) gives $U<0.022$ or $L_{12}>0.55$ when $m=4$ and $E_T\le4c(4)+10^{-5}$. In particular no such surface has $U\in[0.022,0.55]$.
* [Theorem BR, pp. 424–425](Triangular-Grids.pdf#page=424) gives $E_T\ge4H_\infty+0.31B$ under the separate hypothesis that every graph edge lies in $[0.93,1.07]$ at $m=4$. It also gives this bound for the given complete mesh in the theorem with the same interval on nominal unit edges.

[Theorems BN and BO, pp. 398–411](Triangular-Grids.pdf#page=398) settle the case $U<0.13$ for **every** deficit. Among finite reconstructions and summable relaxations at separation at least $0.855$ in Section 157, this one weight condition suffices for $E_T\ge4H_\infty$. Only the primitive profile up to translation attains equality. The excess over $4H_\infty$ is greater than $0.015$ per repeat if $m\ge5$ and greater than $0.055$ at $m=7$. There is no height or near-optimality assumption.

At seven, a [four-edge rim](Triangular-Grids.pdf#page=399) allows direct comparison with a copy. Every other case has a site with at most two contacts. [The chord estimate](Triangular-Grids.pdf#page=403) rules out the last pentagon with all degrees at least three. After deletion, the [mean translation of one complete row](Triangular-Grids.pdf#page=405) gives an origin for all position bounds. [The energy table](Triangular-Grids.pdf#page=409) includes all periodic images. From deficit eight upwards, [descent](Triangular-Grids.pdf#page=410) preserves $U<0.13$ and cannot skip all three deficits five through seven.

[BM, pp. 392–397](Triangular-Grids.pdf#page=392) rules out deficit eight within $10^{-5}$ of the infimum per repeat. The proof compares the surface with a reflected or half-turned copy. If the listed sites do not suffice, a [missing witness or insufficient attraction](Triangular-Grids.pdf#page=393) forces another orbit at bounded depth. The integer cover uses at most seven sites at once.

[BJ–BL, pp. 385–391](Triangular-Grids.pdf#page=385) compare two freely reconstructed surfaces by giving their atoms separate weights in the positive kernel. Write $R(X)=E_T(X)-0.445m-U$. For a separated exterior solid $Z$, the [two-slab argument](Triangular-Grids.pdf#page=386) gives $S(X,Z)^2\le4R(X)R(Z)$. A [half-turned copy](Triangular-Grids.pdf#page=387) then yields $R(X)>0.858$ near the infimum. The [finite cover for the four highest sites](Triangular-Grids.pdf#page=390) and two shared-site comparisons raise this to $R(X)>1.153295$. Before applying BM, the putative case of deficit eight requires that the separation exceed $0.916$, $U<0.443$ and $g_1+2g_2<0.855$. See the [condition on sums of two sites](Triangular-Grids.pdf#page=389) for a test of every pair of orbits.

[BI, pp. 373–384](Triangular-Grids.pdf#page=373) gives $E_T>4H_\infty+0.037$ for separation at least $0.855$, $m=6$ and $U<0.13$. A bound on the [angle split by a diagonal](Triangular-Grids.pdf#page=375) rules out quadrilaterals. A [pentagon](Triangular-Grids.pdf#page=379) leaves one site of degree two. A simple triangular band has only [five six-step boundaries](Triangular-Grids.pdf#page=380) up to cyclic shifts. The [energy comparison](Triangular-Grids.pdf#page=384) removes one or two orbits and then applies BH.

[BH, pp. 366–372](Triangular-Grids.pdf#page=366) works without any height or force condition at separation $0.855$. For $U<0.13$ the deficit $m=4$ gives a full mesh. At $m=5$ it gives a partial row whose deletion saves more than $0.015$ per repeat. The [five-step boundary](Triangular-Grids.pdf#page=368) determines the sites in the partial row. The [reflection symmetry of a local inverse](Triangular-Grids.pdf#page=369) controls the legs that join this row to the complete crystal. The [deletion bound](Triangular-Grids.pdf#page=372) includes every image and does not assume that the tips are physically the highest sites.

[BE and BF, pp. 351–359](Triangular-Grids.pdf#page=351) give the four new upper bounds. With separation at least $0.88$, a second gap of $0.74$ already permits a deletion saving more than $0.001$ per repeat. The two highest sites [share the same lower atoms](Triangular-Grids.pdf#page=354). The other three tests in BF use near optimality. Check the [joint translation of three sites](Triangular-Grids.pdf#page=356) and the [exclusion disks of two neighbours](Triangular-Grids.pdf#page=358).

[BG, pp. 360–365](Triangular-Grids.pdf#page=360) proves $E_T\ge4H_\infty$ when separation is at least $0.88$ and $d\le0.10$, at arbitrary forces. The [angle estimate](Triangular-Grids.pdf#page=363) includes the two sides shared with the quadrilateral. Keeping the [vertical stress on each edge](Triangular-Grids.pdf#page=364) then gives a bound on the sum of squared length changes for the recovered lattice.

[BC and BD, pp. 342–350](Triangular-Grids.pdf#page=342) provide the earlier height tests. BC controls the nearest pair at period four within $10^{-5}$ of the infimum per repeat. The [force estimate](Triangular-Grids.pdf#page=344) charges edges at both endpoints. BD applies at separation $0.88$ without any force or energy condition. At $g_1\ge0.72$, $g_2\ge0.80$, $g_3\ge0.855$ or $d\ge1.16$, deleting one, two or three orbits lowers the energy by more than $0.001$. The [overlapping bands](Triangular-Grids.pdf#page=347) require no information on the arrangement below the cut beyond separation.

[BA and BB, pp. 327–341](Triangular-Grids.pdf#page=327) use the separation and tail conditions alone to test the height span or the comparison sum. Either $d\le0.08$ or one placement with $S\ge6.627$ suffices for $E_T\ge4H_\infty$. No force measurements are needed. In the window $E_T\le4H_\infty+0.00004$ either test recovers the full indexing and the stability estimate of AJ. See the [cut inequality](Triangular-Grids.pdf#page=328), [shared vertices](Triangular-Grids.pdf#page=334), [path cancellation](Triangular-Grids.pdf#page=338) and [local inverse](Triangular-Grids.pdf#page=340). A finite partial sum can verify BB.

[AY, pp. 308–320](Triangular-Grids.pdf#page=308) recovers the indexing of AW at integer horizontal periods up to four. Assume the tail of Section 157 and distances in $[0.98,1.02]\cup[1.72,\infty)$, including periodic images. Either the contacts give the complete mesh and $E_T\ge PH_\infty+4.3\mathcal B$, or a finite change saves more than $0.03$ per period. Key steps are a [circular translation](Triangular-Grids.pdf#page=309), a [coupled insertion](Triangular-Grids.pdf#page=314) for two uncovered edges, and [a ninth missing edge](Triangular-Grids.pdf#page=318) for a group with one attachment. The energy window refers to $E_T-Pc(P)$.

[AZ, pp. 321–326](Triangular-Grids.pdf#page=321) works at period four with separation $0.855$ and no pair test. The lower bound $4H_\infty$ holds when $d\le0.00037$ for arbitrary forces, or $d\le0.007$ with the sum of the four force norms at most $0.25$. At equality the surface must be the primitive profile up to translation. The argument uses [surviving seam triangles](Triangular-Grids.pdf#page=322) to enlarge the energy window for level strips to $0.02$, then [vertical force balance](Triangular-Grids.pdf#page=326) to control the cost of levelling. See p. 321 for the quantitative stability statements.

## How far can the unit edges stretch?

[Theorem AW, p. 302](Triangular-Grids.pdf#page=302) doubles the unit length tolerance of AK. At any integer horizontal period a complete triangular half-lattice with all unit edges in $[0.98,1.02]$ satisfies $E_T\ge PH_\infty+4.3\mathcal B$ under the same separation and tail assumptions. It need not be near optimal. No tests on longer pairs are required. The [two variance estimates](Triangular-Grids.pdf#page=304) use the nominal lattice to bound the length of one chord and the equilibrium profile to bound the energy loss summed over starts.

* [Theorem AX](Triangular-Grids.pdf#page=306) allows vacancies with occupied labels alone. At horizontal periods the lower ratio in AR, test II, drops from $0.985$ to $0.9655$ for nonunit pairs of physical distance below $4096$.
* At **period four or less**, a full mesh in AW allows arbitrary deletion of finitely many sites per repeat without further distance checks. At longer periods it suffices to check the same lower ratio on chords of the [interpolated top boundary](Triangular-Grids.pdf#page=307) before deletion. The bound uses the ranks after deletion.

The [length difference on p. 147](Triangular-Grids.pdf#page=147) has been corrected to match the projected parallelogram identity. The subsequent absolute bound and its constants are unchanged.

## What must fail at a first period with lower tension?

[Theorem AV, p. 292](Triangular-Grids.pdf#page=292) uses only physical distances. Take a horizontal strip of integer period $P$, either realizing $c(P)$ with summable tail or a finite reconstruction with $E_T-Pc(P)<10^{-9}$. Include all periodic copies in the plane. If each pair distance belongs to

$$[0.9957,1.0043]\ \cup\ [1.64,\infty),$$

the contacts recover a complete triangular half-lattice and $E_T\ge PH_\infty+4\mathcal B$. Equality requires the period-one equilibrium up to translation. There is no assumption on holes, degrees or supplied labels. At period four combine this test with the [different distance and height tests](Triangular-Grids.pdf#page=230). Neither the period-four problem nor the free horizontal tension is settled.

[Check the rows starting at depth](Triangular-Grids.pdf#page=293). A single uncovered edge between covered ones admits an insertion or identifies a specific irregular pair. On a longer gap the tip just before the gap contributes enough outward force to rule it out. [The force bound](Triangular-Grids.pdf#page=296) uses only the verified rows and minimum separation $0.855$ elsewhere. In the inward half-disk there are 42 candidate steps beyond the contacts. All longer interactions are included via a disk integral.

## Can a circuit around a hole obstruct the assignment of labels?

[Theorem AS, p. 276](Triangular-Grids.pdf#page=276) works for general competitors. Assign nonzero lattice differences to ordered pairs at physical distances below 16,384. They must be periodic, standard at depth, antisymmetric and additive on triples in range. Use the two length rules of AR below for these differences. No global assignment is needed. The restricted horizontal tension equals $H_\infty$. At a saving of $\epsilon$ per length every proposed assignment has at least $\epsilon P/18$ failures disjoint in particle orbits [by AT](Triangular-Grids.pdf#page=277).

[Theorem AU](Triangular-Grids.pdf#page=279) gives a related bound with only named unit links and charges for unexplained attractions. [Two holes with opposite circulations](Triangular-Grids.pdf#page=290) give examples passing AS where even deleting $o(P)$ particles cannot recover AR. The examples concern admissibility only.

## Can large holes and large rotations act together?

[Theorems AO and AP, p. 254](Triangular-Grids.pdf#page=254) allow arbitrary vacancies at any integer horizontal period. The assignment must be one-to-one, periodic and agree with the bulk at depth as specified there. The energy is the full Lennard–Jones energy. The conclusions do not assume optimality of the competitor.

* **If a full mesh is available**, assume separation at least $0.855$ and all its unit edges in $[0.99,1.01]$. Any finite number of vertices per repeat can be removed, without restrictions on the diameters or areas of holes. The new lower bound charges their edges and measures strain from the first site of each surviving descending chain. The earlier result on [p. 252](Triangular-Grids.pdf#page=252) uses strain on the completed mesh instead.
* **With occupied labels alone**, write $r$ for label distance and $\ell$ for physical distance. Either row of the following table suffices. [Theorem AR, p. 271](Triangular-Grids.pdf#page=271) needs the second test only below a fixed physical radius. The coefficients are for the finite-radius result.

|Test|All $r=1$|Only $r>1$ with $\ell<4096$|$\gamma$|$\rho$|$\kappa$|
|---|---|---|---:|---:|---:|
|I|$0.99\le\ell\le1.01$|$\ell\ge0.95r$|0.048|0.05|6|
|II|$0.98\le\ell\le1.02$|$\ell\ge0.985r$|0.008|0.09|3|

Both give $E_T\ge PH_\infty+\gamma M+\rho(N+N')+\kappa\mathcal B$ with [counts and squared strains on p. 256](Triangular-Grids.pdf#page=256). In the square problem the restricted horizontal minimum is $H_\infty$, and the associated body has a horizontal facet of length at least $2\gamma/b$. Test II contains every competitor of [Theorem K](Triangular-Grids.pdf#page=45). An arbitrarily large interior rotation can pass these tests. We do not know how to construct such labels on every minimizing surface. The unrestricted tension and $c(4)$ remain open.

The [projection identity](Triangular-Grids.pdf#page=265) replaces angle sums at free ends by differences of bounded quantities. [Overlapping interior disks](Triangular-Grids.pdf#page=273) turn a possible approach of distant labels into an estimate on the direction of descent. The [remaining obstruction](Triangular-Grids.pdf#page=275) charges deletions and an explicit attractive energy deficit for short pairs. The radius 4096 is an upper bound on the range needed for this test. No interaction is truncated.

## What would have to change at period four?

[Theorem AM, p. 230](Triangular-Grids.pdf#page=230) gives a necessary condition involving **distances alone**. If $c(4)<H_\infty$, a realizing surface must contain a pair at distance below $0.99$ or strictly between $1.01$ and $1.72$. This adds to the [height requirement](Triangular-Grids.pdf#page=224). Positions, heights, coordination and holes are unrestricted in this implication. The unrestricted value of $c(4)$ remains open.

The [proof](Triangular-Grids.pdf#page=240) starts from the deep crystal. When only some edges of a row support an additional triangle, inserting one or two sites excludes gaps of one or two edges. At period four the only possible interruption then has an upper group [attached by one contact](Triangular-Grids.pdf#page=249). Removing that group saves more than $0.06$ per repeat even after including the entire interaction tail.

### Results at any integer period

* [Theorem AJ, pp. 229, 231–232](Triangular-Grids.pdf#page=229) gives the sharp constant $4+2\sqrt 2$ for the discrete half-plane inequality with full weight on surface edges. Theorem J extends to bond vector changes of $0.15$ with a smaller stability coefficient.
* [Theorem AK, pp. 229, 233–239](Triangular-Grids.pdf#page=233) uses a complete half-lattice indexing and physical separation at least $0.855$. If all unit edge lengths are in $[0.99,1.01]$, then $E_T\ge PH_\infty+4\sum t^2$, where $t$ is half the change of squared length from the relaxed profile. It allows large rotations in the interior. The proof bounds chord shortening through the variance of the directional derivative and retains the angular average in the mean strain.
* [Theorems AL and AM](Triangular-Grids.pdf#page=230) recover the indexing on a minimizing surface or within $10^{-9}$ of the infimum **per repeat** for finite reconstructions under the stated tests. For the wider distance ranges, at least four contacts suffice if $P\le5$ or every bounded nontriangular face has fewer than 18 sides. At any period with no such faces, the tighter ranges $[0.9959,1.0041]\cup[1.732,\infty)$ suffice without a coordination hypothesis.

[Theorem AN, pp. 252–253](Triangular-Grids.pdf#page=252) allows vacancies in an arbitrarily rotated mesh satisfying Theorem AK. It suffices, for example, that each horizontal run of vacancies have length at most 12. Alternatively, away from the top row, each connected component of vacancies can contain up to 1,444 vertices in the lifted mesh. The number of such components per repeat is unrestricted. This result assumes the existence of a completion and requires no optimality of the competitor.

The results in this working revision await independent mathematical review.

## Can doubling the period lower the tension?

**No.** [Theorem AE, p. 194](Triangular-Grids.pdf#page=194) gives $c(2)=c(1)=H_\infty$ for arbitrary reconstructions at horizontal period two. The only equilibrium attaining this value is the relaxed period-one profile up to translation. The comparison allows any number of displaced, missing or added atoms in a finite band and summable displacement tails. Even the minimum separation follows from the energy bound. A first strict decrease along $1,2,4,8,\ldots$ would have to occur at **four or later**.

The [half-turn construction](Triangular-Grids.pdf#page=198) shares the two highest atom orbits between a surface and its rotated copy. The bulk estimate leaves too little excess for even one missing edge. The [attraction across the common row](Triangular-Grids.pdf#page=202) and a [two-site rigidity estimate](Triangular-Grids.pdf#page=205) then control every bond vector. The conclusion holds within $10^{-4}$ of the optimum per repeat. The [closest-pair estimate](Triangular-Grids.pdf#page=216) also applies to finite planar sets.

* [Theorem AF, p. 195](Triangular-Grids.pdf#page=195) fixes the perfect substrate. At period two, every ceiling $R\ge1$ has exactly the period-one winners, including ties. With at most $N$ added atoms per repeat and no ceiling the optimum fills $\lfloor N/2\rfloor$ rows. Every odd count costs more than $H_\infty+0.00005$ per length.
* [Theorem AG, p. 211](Triangular-Grids.pdf#page=211) gives a single test for all horizontal periods. Translate each atom two spacings to the right and look for an atom within a fixed tolerance $\eta>0$. If all pass, the period-one equilibrium uniquely minimizes up to translation. A saving of $\epsilon$ per length requires at least $\epsilon P/C$ misses, with $\eta,C$ independent of period and depth. The proof [repeats a local improvement](Triangular-Grids.pdf#page=213) on long rectangles, controls both ends and [increases the coefficient](Triangular-Grids.pdf#page=215) of the total number of failed pairs until it is positive. The constants are qualitative. [Arbitrarily small spacings](Triangular-Grids.pdf#page=217) require separate density estimates.
  For example, shift just the top row horizontally by $0.15+0.04\sin(2\pi j/P)$ in column $j$. Every column fails the site and short-vector tests. The translation errors are at most $0.16\pi/P$. For sufficiently large periods Theorem AG forces a fixed positive cost per length.

* [Theorem AH, p. 220](Triangular-Grids.pdf#page=220) bounds the saving per repeat by $2\cdot10^7$ times the sum of the same distances truncated at one, for separation at least 0.855. For arbitrary distinct sites [p. 223](Triangular-Grids.pdf#page=223) gives $3\cdot10^{10}$. This explicit test charges even very small errors.

The unrestricted horizontal tension at larger periods and the unrestricted facet remain open. All new arguments await independent review. The joint paper and the archived version of this independent paper are unchanged.

## A first restriction at period four

[Theorem AI, pp. 224–228](Triangular-Grids.pdf#page=224) allows arbitrary horizontal phases at separation 0.855. At period four, if the four highest orbits span at most $10^{-9}$ vertically, the lower bound is $H_\infty$. When their forces vanish, the height span can be as large as **0.00004**. Equality in either case requires the period-one equilibrium. A minimizing surface beating that value at period four would have a greater height spread.

For four sites on a line, reflection across that line makes the missing-edge count even. The cost of irregular spacing pays for the line edges. Small height deviations are then treated by levelling, using the zero first variation for the stronger estimate. The function `period_four` in [cylinder.py](cylinder.py) covers 5,800 spacing intervals and the remaining scalar bounds. The geometry and limiting arguments await independent review.

## What would a cheaper surface look like?

[Theorem AA, p. 159](Triangular-Grids.pdf#page=159) starts with arbitrary reconstructions of a fixed lattice period. At horizontal periods $P=1,2,4,8,\ldots$ there is a minimizing equilibrium with infinitely many relaxed rows. One can recover the lattice at depth without assuming a bound on displacements. At periods compatible with more than one orientation there is a possible extra grain boundary cost. [The splitting argument](Triangular-Grids.pdf#page=167) accounts for that cost explicitly.

The attained values decrease to the free horizontal tension. If the latter is below the period-one value $H_\infty$, the [first strict decrease](Triangular-Grids.pdf#page=168) occurs at a finite power of two. Its minimizing surface has that least period and is connected to the deep crystal by steps shorter than 1.134. **Whether a strict decrease occurs remains open.**

* [Theorem AD, pp. 182–193](Triangular-Grids.pdf#page=182) requires a saving of $\epsilon$ per unit length to produce at least $\epsilon P/12$ disjoint failing pairs within **4.5** lattice spacings. Each such vector differs from every lattice vector $p$ by more than $0.0055|p|$. If all pairs in range pass, the horizontal tension equals $H_\infty$. The restricted facet length exceeds 0.023 at range 4.5 and 0.438 at range 8.1. These claims use the same tolerance as Theorem Z. The [directional count](Triangular-Grids.pdf#page=189) limits the loss from long interactions. [Two angular bounds](Triangular-Grids.pdf#page=192) lower the removal cost per atom to six.
* [Theorem AC, pp. 176–181](Triangular-Grids.pdf#page=176) gives a different obstruction using optimization. In a minimizing strip, a highest row end must fail the local vector check out to 2.625 or an adjacent length sum must exceed 2.0055. With no row ends, errors up to 0.10 from unit directions for all pairs within 1.20 suffice to recover the rows. There is no density assertion for these shorter tests.

## Finite films

[Theorem AB, p. 160](Triangular-Grids.pdf#page=160) gives the leading excess over the optimum at a fixed period whenever the equilibrium exists. For an added height at most $L$ or a budget of at most $N$ atoms per repeat with $L=bN/|T|$, it is asymptotic to $\kappa L^{-7}$, where $b=\sqrt3/2$ and $0.00047031362<\kappa<0.00047031364$. No lattice assignment is required for these atoms. The lower estimate is uniform in period and orientation. For a strip of allowed changes on both sides of the cut use the full width $2R$ in the square cell lower bound. The matching upper estimate uses a fixed realizing period. [Density at equality](Triangular-Grids.pdf#page=174) · [Price per mobile atom](Triangular-Grids.pdf#page=175).

These arguments in the independent paper await mathematical review. The joint paper and its Lean development retain their original scope.

## Local displacements and connected reconstructions

[Theorem Z, pp. 134–153](Triangular-Grids.pdf#page=134) uses no site assignment, no fixed number of mobile rows and no common bound on accumulated displacement. For each pair at physical distance at most 64, its vector must differ from some vector $p$ of the fixed triangular lattice by at most $0.0055|p|$. Distances are in units of optimal lattice spacing. This differs from [Theorem K](Triangular-Grids.pdf#page=45), which tests absolute positions but allows larger errors on short bonds. Neither test implies the other.

* The restricted horizontal tension is $H_\infty$, between $1.2888727119$ and $1.2888727121$. At every unit normal the lower bound is $H_\infty|\nu_y|+(0.19/b)|\nu_x|$, giving a facet longer than **0.438** for the restricted body. The [strip bound](Triangular-Grids.pdf#page=152) retains the costs of missing steps and squared changes of local lengths.
* In an unrestricted horizontal strip with period $P$, an improvement of $\epsilon$ per length requires at least $\epsilon P/64$ disjoint pair failures, counting periodic orbits. [Corollary Z.1](Triangular-Grids.pdf#page=154) gives a second test. It checks all pairs within two spacings and, out to 64, only those facing two specified empty disks. Its tolerance is $0.0047$ times the number of steps in a shortest lattice path. The change of tolerance matters.
* [Proposition Z.2, pp. 156–158](Triangular-Grids.pdf#page=156) needs only physical separation $0.855$. Join atoms less than five spacings apart. Keeping just the component connected to depth can only lower the strip energy, strictly if anything is removed. The proof uses the short graph estimate from Lemma 2 of the [joint paper](https://doi.org/10.5281/zenodo.25434874). Even after first deleting $s$ arbitrary atom orbits it suffices to test this component, with a loss of at most $32s$ per period.

The proof constructs directed matches and assigns ranks on descending chains. The [rank diagram](Triangular-Grids.pdf#page=142) explains how a single missing step controls many differences of rank. On each triangle squared lengths determine the linear terms in the chord comparison. The remaining cost of a varying rotation is bounded by the variance of the gradients across the crossed triangles.

**Open question.** Can a connected reconstruction with a positive density of short pair failures or failures across facing gaps beat $H_\infty$? The unrestricted horizontal tension and the existence of its facet remain open. [Rational checks and finite examples](metric.py) · [Selected algebraic proofs](SurfaceBounds.lean). Independent review of the geometric and analytic arguments is pending.

## Two free outer layers

[Part VIII, pp. 119–133](Triangular-Grids.pdf#page=119) gives a uniform stability estimate and applies it to a moving lower solid. The outer atoms have no assigned sites. Throughout, the period $P$ is any positive integer, physical separation is at least $0.855$ and the energy change deducts the bulk energy per atom.

* [Theorem W, p. 119](Triangular-Grids.pdf#page=119) fixes the perfect substrate. From the free double-row height $L_2\approx1.73729$ through **1.80** the free double row is uniquely optimal. The excess per period is at least $10^{-6}\sum D_j$ with the cell errors of [p. 115](Triangular-Grids.pdf#page=115). This result and the fixed-count estimates also hold above alternating substrates with each vertical gap in $[b,b+0.00014]$, starting at their own free double-row height.
* [Theorem X, p. 128](Triangular-Grids.pdf#page=128) allows $n$ mobile rows of an indexed solid below the unlabelled region. The minimum is $H_{n+2}$ and the infimum over depths is $H_\infty$. All substrate unit bonds must satisfy Theorem J. On finitely many upper substrate rows, horizontal bonds and one family of descending bonds must meet local tests. Their tolerances are qualitative and independent of period and depth. Accumulated displacements can be large.
* [Corollary Y and the strip test, pp. 132–133](Triangular-Grids.pdf#page=132) charge failed columns, missing substrate sites and extra atoms outside the free region. A fixed saving below $H_\infty$ requires a positive density of these errors for every candidate lower solid. It remains open whether this can happen. The argument does not resolve the fully unrestricted horizontal tension.

The proof transfers a signed cost between triples sharing a high or a low atom. The transfer sums to zero over a period, allowing individual atoms to rise above the reference double row. Freezing bounded portions of the lower solid then gives the moving-substrate comparison. [Scalar bounds](lift_bounds.py) · [Two-step interval check](lift.py) · [Selected Lean proofs](SurfaceBounds.lean). The mathematical proof and its correspondence to the programs await independent review.

## First transition at arbitrary integer periods

[Part VII, pp. 99–118](Triangular-Grids.pdf#page=99) proves the same first transition for every integer period on a fixed perfect substrate. The added atoms may form vertical pairs, occupy positions off the lattice and change their number. The equality cases are explicit. The paper uses analytic estimates and finite rational interval checks, pending independent review.

[Part VI starts on page 73](Triangular-Grids.pdf#page=73). Keep a perfect triangular half-plane fixed, with its top row at height zero. Add any number of atoms up to height $R\ge1$, subtracting the bulk energy per added atom. The length unit is the optimal spacing and the minimum separation is 0.855.

* At horizontal period one, successive layers become favorable one at a time. The first crossing satisfies $1.736440266347<T_2<1.736440266348$. Allowing two fully relaxed rows saves between 0.00002175037650 and 0.00002175037652 per unit length compared with one.
* [Theorem T](Triangular-Grids.pdf#page=99) gives $T_{\rm free}=T_2$. The only minimizer is the single row below the crossing. Exactly at the crossing both the single row and the alternating double row minimize. Above it through the free double-row height $L_2$ (about 1.73729), only the height-constrained double row minimizes.
* [Corollary U](Triangular-Grids.pdf#page=113) fixes the number $m$ in a period $P$. For $T_2\le R\le L_2$ the limiting cost per length is piecewise linear in $m/P$ from zero to two. At intermediate densities the excess above interpolation is at least $0.002$ and less than 12 **per period**. For $m>2P$ the cost exceeds the full double-row cost by at least $0.001(m-2P)$.
* [Theorem V](Triangular-Grids.pdf#page=115) gives a uniform stability interval **above** $L_2$. There are $\varepsilon,\kappa>0$ independent of period such that through height $L_2+\varepsilon$ the excess over the free double row controls $\kappa$ times a sum of local squared position errors. A cell with the wrong atom count contributes one to the sum. Theorem W gives an explicit height by a separate proof.
* Up to height 1.74, the exact period-one transition still holds for arbitrary periods if only atoms at height at most one have nearby partners after translation one unit both left and right. The tolerance is qualitative. Higher atoms have no such test.

| Location | Result |
|---|---|
| [T, pp. 99–112](Triangular-Grids.pdf#page=99) | Odd chords use projections exact at the alternating double row. Changes of direction cost at most 0.048 per boundary. A local estimate over two steps excludes an earlier reconstruction. |
| [U, pp. 113–114](Triangular-Grids.pdf#page=113) | Three affine lower bounds give the fixed-count result. For densities tending to $r$ strictly between one and two, single and double regions occupy limiting fractions $2-r$ and $r-1$. The number of changes stays bounded. |
| [V, pp. 115–118](Triangular-Grids.pdf#page=115) | Two tolerances separate regions in which a height cutoff is needed from regions controlled by the anchored two-row comparison. The cost of joining the regions scales with the number of coarse defects. |
| [O, pp. 73–78](Triangular-Grids.pdf#page=73) | The pressure method determines every transition at period one. If the free truncation error is asymptotic to $D n^{-7}$, the strictly decreasing saving from one further row is asymptotic to $7D n^{-8}$. The height corrections have orders $n^{-3}$ and $n^{-7/2}$. |
| [p. 79](Triangular-Grids.pdf#page=79) | The long-period comparison for a fully indexed solid survives pressure. The ceiling may be imposed on the mean of the top heights. |
| [P, pp. 80–83](Triangular-Grids.pdf#page=80) | A translation test with explicit tolerance $10^{-11}/N^2$ and error proportional to the number of failures. $N$ bounds the count of added atoms in any horizontal window of width two. The constants are conservative. |
| [Q, pp. 84–89](Triangular-Grids.pdf#page=84) | For a fixed number of lower graphs with steps close to the horizontal unit vector, all outer atoms may be chosen freely up to 1.50 above the highest graph, improved to 1.55 on p. 98. |
| [R, pp. 90–93](Triangular-Grids.pdf#page=90) | No graphs are prescribed. At each bounded height scale a fixed improvement per length requires a positive density of failed translations in the lower region. The tolerance may depend on the height bound. |
| [S, pp. 94–98](Triangular-Grids.pdf#page=94) | The empty or complete row conclusion of Theorem M holds through height 1.55 with no translation test. Grouping two consecutive horizontal gaps controls vertical pairs even at zero projected distance. |

The two-row crossing concerns a fixed substrate. Whether arbitrary reconstructions of arbitrary depth lower the true horizontal surface tension below $H_\infty$ remains open. The archived version 4 ends on page 57. All new arguments await independent review.

### Outer-row results in Part V

[Part V starts on page 58](Triangular-Grids.pdf#page=58). For a substrate of complete horizontal rows of period one, allow any number of extra atoms per integer period up to height 1.50 above its top row. The substrate rows can have arbitrary shifts and gaps. All atoms have separation at least 0.855. After subtracting the bulk energy of the added atoms, the only possible minimizing states are the empty cap and one complete row. The cap has no prescribed site labels.

| Location | Result |
|---|---|
| Theorem M, pp. 58–63 | A bound on the energy of each horizontal gap gives the exact empty/full comparison, including the tie cases. |
| p. 64 | Any fixed improvement over the period-one tension in the free strip forces a positive density of disjoint pairs meeting three geometric tests. Regular multilayer arrangements can also meet these tests. |
| p. 65 | At fixed partial coverage a single macroscopic empty interval forms as the number of missing atoms grows. The cost above linear interpolation is at least 0.002 per period and stays bounded. |
| p. 66 | Lifting just the top row of a perfect substrate by $g$ changes the optimal coverage at $0.00264463157<g_c<0.00264463159$. |
| Theorem N, pp. 67–70 | The optimal cost with $n$ mobile substrate rows and a free cap is $H_{n+1}$ under the stated bond and near-uniformity hypotheses. A slowly varying common deformation is allowed. The finite number of nearly uniform rows required and the tolerance are qualitative. |
| p. 71 | Holding the fully relaxed period-one substrate fixed gives a cost greater than 0.001012 per added atom in the cap class. |

On p. 72, a two-row trial of height below 1.7365 improves on the best single row over the perfect frozen substrate. It still obeys the period-one lower bound. The true tension with arbitrary reconstruction depth remains open. The estimates concern the surface after subtracting the triangular bulk energy. A fixed substrate and a substrate reoptimized together with the added atoms give different comparisons. The archived v4 DOI refers only to the earlier 57-page paper.

## Version 4. Steps, missing sites and large bond changes

[Part IV begins on page 45](Triangular-Grids.pdf#page=45). The optimal triangular spacing is one. The unrestricted horizontal tension still satisfies $h(0,1)\le H_\infty$. The new results identify two distinct settings with equality and give two necessary conditions for a strict improvement.

| Result | Hypotheses | Conclusion |
|---|---|---|
| J, pp. 45–47 | Full half-lattice, any integer period, each unit bond vector changes by at most 0.10 | The optimal tension is $H_\infty$ and the finite-cutoff minima are unchanged. The allowed local change is ten times the earlier bound. Accumulated displacements may be large. |
| K, pp. 48–54 | Each atom lies within 0.01 of a site. Arbitrary occupations, holes and steps are allowed. | The horizontal tension equals $H_\infty$. The Wulff body of this restricted cell has six symmetry-related facets of length greater than 0.346 before area normalization. |
| L, pp. 55–57 | Any separated horizontal periodic strip, with any partial periodic matching to a perfect half-lattice, fixed at depth | A fixed improvement requires unmatched counts or the sum of squares of bond changes exceeding 0.10 to be of at least linear order in the period. The constants are coarse. |

The two proximity conditions control different quantities. Theorem J controls differences of displacements. Theorem K controls absolute positions and permits missing sites. Its proof numbers atoms separately in each column and charges the errors to changes of occupation. Each horizontal edge whose endpoints have different occupation costs at least 0.15 in the strip estimate. Tilt forces such edges, producing a segment of the supporting line. The segment is proved only for the restricted body.

Deleting atoms outside the 0.01 neighbourhood in a general horizontal cell costs at most 32 each. Hence improving $H_\infty$ by a fixed amount per length requires a positive number of these atoms per length in the limit. Theorem L gives an independent test that also allows large cumulative drift. Whether more general surface reconstructions reduce $h(0,1)$ or remove the facet is open.

## Version 3. Surface relaxation at arbitrary depth

[Part III starts on page 28](Triangular-Grids.pdf#page=28). All lengths are in optimal lattice spacing units. The free planar problem, a prescribed repeat and a small-strain comparison have different admissible sets.

| Setting | Claim | Sections |
|---|---|---|
| Unrestricted planar cell | Inradius $m>0.521433$ and surface coefficient $\sigma>1.72015$. Confining all changes to depth $R$ on either side costs at least $c_0(1+R)^{-7}$ per length, uniformly in direction. | 26–29 |
| A surface parallel to a lattice vector | The true tension is the infimum over all lattice periods and all finite reconstruction depths. No finite-depth strip attains it. | 28–29 |
| Periodic surface in equilibrium at depth, with displacements tending to zero after translation | The displacement at depth $d$ equals $\pi\nu/(216 b Z_6 d^3)+O(d^{-4})$ for outer normal $\nu$. Section 42 computes the energy of a translated truncation. | 30–33, 42 |
| Horizontal surface of period one and minimum separation 0.855 | The optimal tension is between 1.2888727119 and 1.2888727121. Allowing horizontal shifts still gives alternating rows. Freezing all but the first $L$ gaps costs asymptotically $0.00128728036\,L^{-7}$ with the coefficient rounded. | 34–38 |
| Every horizontal integer period, with full half-lattice indexing and changes of each unit bond vector bounded by 0.01 | The same energies are optimal at each cutoff and in the limit. A quadratic penalty is uniform in the period. | 39–41 |

The value at period one is an **upper bound** on the unrestricted horizontal tension. The full directional tension and existence of facets in the unrestricted problem remain open. Theorem F and the periodic response analysis use inputs from [the joint paper](https://doi.org/10.5281/zenodo.25434874). The new arguments await independent review.

### Reproduce the new checks

Run from this directory with Python 3.12 and assertions enabled. The forty-four Python programs below use only the standard library. Parts XXII, XXVII and XXVIII also require a C11 compiler with assertions enabled. Typesetting the complete article takes two pdfLaTeX passes with the packages in the preamble.

~~~sh
python -B surface.py
python -B layers.py
python -B terraces.py
python -B cap.py
python -B layer_switch.py
python -B ceiling.py
python -B paired_gaps.py
python -B core.py
python -B zig_field.py
python -B zigzag.py
python -B lift_bounds.py
python -B lift.py
python -B metric.py
python -B films.py
python -B cylinder.py
python -B intrinsic.py
python -B holes.py
python -B charts.py
python -B stepforce.py
python -B wide.py
python -B rowcheck.py
python -B level.py
python -B seam.py
python -B crests.py
python -B coupling.py
python -B five.py
python -B six.py
python -B opposed.py
python -B summits.py
python -B seven.py
python -B elastic.py
python -B coupled.py
python -B depth.py
python -B probe.py
python -B rim.py
python -B periods.py
python -B roofs.py
python -B corners.py
python -B relocation.py
python -B coordination.py
python -B tips.py
python -B notch.py
python -B cones.py
python -B wedge.py
cc -std=c11 -O3 -UNDEBUG joint.c -o joint
./joint
cc -std=c11 -O3 -UNDEBUG deficit.c -o deficit
./deficit
./deficit rim
./deficit low
pdflatex -no-shell-escape -halt-on-error Triangular-Grids.tex
pdflatex -no-shell-escape -halt-on-error Triangular-Grids.tex
~~~

[wedge.py](wedge.py) checks Part LII. It tests the sector supports, the four-interval angular bound on p. 627, the short paths, the 3,480 recurrence states and both tails. The separate 1,800-interval calculation in the same program gives a slightly stronger distance bound and does not use the convexity of the difference. The 24 new [Lean lemmas](SurfaceBounds.lean) bring the total to 621.

[cones.py](cones.py) checks Part LI using integer and rational arithmetic. Run `python -B cones.py --audit` to also check the counting argument directly on short repeats. The 22 new [Lean lemmas](SurfaceBounds.lean) bring the total through Part LI to 597.

[notch.py](notch.py) checks Part L, including the window counts, angular linearization, chord bounds, upper words and attachment prices. The 22 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part L to 575.

[tips.py](tips.py) checks the path projections, leaf angles, force-adjusted single deletion and common angle boxes for the pair in Part XLIX. The 20 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XLIX to 553.

[coordination.py](coordination.py) checks the seven comparisons, exterior sums, detours, degree charges and boundary estimates of Part XLVIII. The 20 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XLVIII to 533.

[relocation.py](relocation.py) checks the orbit correction, radial credits, angular packing, deletion thresholds and degree bounds in Part XLVII. The 16 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XLVII to 513.

[corners.py](corners.py) checks the angular and stress estimates, both path counts, the finite graph and the nine-site insertion in Parts XLIV–XLVI. The 20 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XLVI to 497.

[roofs.py](roofs.py) checks the two cones, the chord lengths, variance and transfer sums, missing and blocked pairs, and the isolated pore count in Parts XLI–XLIII. The 18 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XLIII to 477.

[periods.py](periods.py) checks the prices for 6,525 directions, the long-range bounds, partial-row geometry and the hexagon inequalities in Parts XXXVIII–XL. The 19 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XL to 459.

[rim.py](rim.py) checks the six rotation certificates, triangle inequalities, shell estimates, two 94-pivot forms, clipped fan prices and the 17-site test in Parts XXXVI and XXXVII. Coefficients are included. Floating point proposes angle centres which are verified by rational cosine enclosures. The 17 new [Lean lemmas](SurfaceBounds.lean) bring the total through Part XXXVII to 440.

[probe.py](probe.py) checks the constants in Parts XXXIII to XXXV. It verifies 31 three-row forms, the 24-row and nine-row estimates, the cost of transferring each deletion, the slab and film recurrences and both triangle counts. The 24 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XXXV to 423.

[coupled.py](coupled.py) checks the six angle and length certificates and all 48 five-row combinations in Part XXX. Each matrix has 38 positive pivots. The angle centres proposed in floating point are enclosed by rational cosine bounds. [depth.py](depth.py) checks the slab, shell sums, replacement costs, film iteration and shallow test in Parts XXXI and XXXII using integers and rational arithmetic. Through Part XXXII there are 399 [Lean lemmas](SurfaceBounds.lean). These cover selected steps. The geometry, compactness argument and full theorems require independent review.

[elastic.py](elastic.py) checks Part XXIX with integers and rational numbers. Its four fan tests accept 8,848, 2,979, 57,779 and 1,120 boxes. The angle expansion needs 14 boxes. The four signed linear identities give upper bounds 337225, 235971, 223032 and 238450 in millionths. Four rigidity tests each have 38 positive pivots. The final test checks the multipliers and energy estimates for seven percent. The 19 additional [Lean lemmas](SurfaceBounds.lean) bring the total through Part XXIX to 372. They cover selected steps of BP and BQ. The geometric arguments and the full theorems still require independent review.

[seven.py](seven.py) checks the angle and chord bounds, the two rational inverses, the attraction estimates and the two recurrences for the height gaps. Run the new options of [deficit.c](deficit.c) for the four-edge rim and for the descent from deficits at least eight. Expected output in that order is

~~~
2319849 496325 663600 1159924
0 31 97741828 31223214 47191835 3358126 4 890610 9999152 5077961 926
~~~

The first line counts visits, discards, placements and splits. The second follows the default column order below. For a single interval use e.g. `./deficit low 21`. The 16 new [Lean lemmas](SurfaceBounds.lean) bring the total through Part XXVIII to 353. They check selected scalar steps. The covers, the geometric deductions and the analytic estimates require separate review.

[deficit.c](deficit.c) checks all 32 initial horizontal intervals by default. The optional argument is a single interval number, from 0 through 31. The first two output columns are the first and last indices. The rest count visits, discarded boxes, binary splits, extensions and successes using three through seven orbits. The full run should print

~~~
0 31 83666900 18344348 40364155 2938531 387 1799123 10381622 9769807 68927
~~~

The 32 separate runs must give the same totals in the last nine columns. There are no floating point operations. Every unresolved box at unit width exits with a failure. Part XXVII adds 10 [Lean lemmas](SurfaceBounds.lean) for a total of 337 through Part XXVII. The interval cover is a separate computation, and the geometric and analytic arguments require independent review.

[six.py](six.py) checks the geometry bounds, six-step walks, row estimates and all deletion margins in Part XXV. [opposed.py](opposed.py) checks the half-turn contacts, kernel bounds and shared-site comparisons of Part XXVI. [summits.py](summits.py) covers the allowed coordinates using closed boxes and integer square roots. It verifies a lower bound of $2.31$ for a half-turn placement under the two gap conditions of Section 388. These parts add 16 and 16 [Lean lemmas](SurfaceBounds.lean), respectively, bringing the total to 327 through Part XXVI. The Lean file includes the quadratic optimization for two slabs. The use of positive definiteness and the geometric arguments are in the paper.

[five.py](five.py) enumerates the five-step walks, checks the angle and vector bounds and sums the 105 longer offsets through radius eight. [seam.py](seam.py) also checks the vanishing base coefficient in Section 367 by exact row reduction. Part XXIV adds 10 [Lean lemmas](SurfaceBounds.lean) for a total of 295 through Part XXIV. Lean covers selected implications. The graph development and the geometric estimates require independent review.

[joint.c](joint.c) checks the integer recurrences of Part XXII. Expect 234 joint boxes, a three-site external bound of 2684263 in millionths per site, and 60 accepted leaves at level six. A failed bound at the last level stops the program. [coupling.py](coupling.py) checks the rational margins in both new parts, including the exterior field on two rectangles. It imports the weights and cosine bounds used in earlier checks. Parts XXII and XXIII add 20 selected [Lean lemmas](SurfaceBounds.lean) for a total of 285 through Part XXIII. The geometric arguments and the implementation of the scans still require independent review.

[crests.py](crests.py) checks the pressure bounds in angular bins and the deletion tests in horizontal bands, including all image tails. Part XXI adds 14 [Lean lemmas](SurfaceBounds.lean) for a total of 265 through Part XXI.

[seam.py](seam.py) checks field bounds by interpolation, estimates for the edge weights and angles, and the rational inverse on three rows. Part XX adds 15 [Lean lemmas](SurfaceBounds.lean) for a total of 251 through Part XX.

[rowcheck.py](rowcheck.py) checks the translation, insertion, sector and row estimates for AY. [level.py](level.py) checks the reflected energy, rotation, force and curvature estimates for AZ. There are 25 additional [Lean lemmas](SurfaceBounds.lean), bringing the total through Part XIX to 236. These check selected deductions. The geometric reductions and infinite sums require mathematical review.

[wide.py](wide.py) verifies the new global ratio, nominal jump, stress estimate, variance sum and horizontal vacancy count. It reuses [holes.py](holes.py). The 11 additional [Lean lemmas](SurfaceBounds.lean) include the oriented projection and the two energy deductions, bringing the total through Part XVII to 211. These are selected steps of the proof.

[charts.py](charts.py) checks the transfer of coefficients, the large-distance costs, both constant tables and sample circuits. [stepforce.py](stepforce.py) checks sector bounds, the 900 intervals for insertion and the two force budgets in rational arithmetic. [SurfaceBounds.lean](SurfaceBounds.lean) has 15 new lemmas for Part XV and 17 for Part XVI, bringing the total through Part XVI to 200 with axiom checks. They cover selected deductions including the strict energy decrease. The geometric and analytic arguments still require review.

Part XIV adds [holes.py](holes.py) with 6,525 directions, 556,464 crossings, signed sums for the first stress moment and the estimates with radius 4096. It imports [metric.py](metric.py) and [intrinsic.py](intrinsic.py). A separate set of 18,648 small occupancy examples tests flux, variation and blocked counts. The 17 further [Lean lemmas](SurfaceBounds.lean) include the algebra behind the projection, the three strip estimates from the rounded bounds, and the sum over physical shells. All 168 through Part XIV have explicit axiom checks. These checks do not formalize the full proofs.

Part XIII adds [intrinsic.py](intrinsic.py), which imports the lattice enumeration and tail formula from [metric.py](metric.py). It verifies the scalar estimates for the boundary symbol, 3,201 directions and 188,544 crossings, the exclusion disks for proposed insertions, the force enclosures and both parts of the period-four deletion bound. [SurfaceBounds.lean](SurfaceBounds.lean) adds 26 lemmas, bringing the total through Part XIII to 151. These checks cover selected inequalities. Mesh recovery, change of variables, infinite summation and the reduction to the finite bounds are analytic steps in the paper.

Part XII adds [cylinder.py](cylinder.py). It checks 267,160 boxes for deletion at the top, the attraction and angle estimates, 3,972 chord contributions with analytic tail bounds, the rigidity constants and the closest-pair gain. The 40,410 orbit segment tests, 2,048 small-spacing patterns and 24 window identities for a finite kernel are examples. The 25 additional [Lean lemmas](SurfaceBounds.lean) include the energy calculation at the shared row, the two-mode identities, the small root and the increase of the coefficient on failed pairs. All 125 lemmas through Part XII have explicit axiom checks. The geometric and analytic reductions, including compactness, are outside the formal verification.

Parts X and XI add [films.py](films.py). It checks scalar bounds for the film law, the 24 row-end cases, force and insertion margins, and the two angular estimates using 216 terminal rectangles. It also checks the lists for 5,088 oriented lattice vectors up to length 53, with 403,467 vertices counted with multiplicity. The 33 new [Lean lemmas](SurfaceBounds.lean) include the parity argument, the finite row-end classification, scalar variational identities and the final cost bounds. These checks do not formalize the compactness, geometry, infinite sums or reduction to finite estimates.

Part IX adds [metric.py](metric.py). It bounds the first moment of the relaxed gaps, the horizontal stress, chord variances, missing steps, the cost of unpaired interactions, and the interaction across a gap of five. It also checks 13,960 horizontal and tilted strip examples with holes. These finite examples test the proof on special inputs. Fourteen additional Lean lemmas cover parts of the chord, trace, displacement, lattice distance and deletion arguments. The full analysis and the Python certificates are outside this formalization.

Part VIII uses two additional checks.

* [lift_bounds.py](lift_bounds.py) encloses the expanded reference gaps, field variations, cell charges and angular packing in the repair estimate. The three central inequalities use a common cover of 256 boxes in scaled variables.
* [lift.py](lift.py) uses a height grid of 1,108 nodes and evaluates 472,607 exterior bounds, including parents. Each accepted exterior box retains at least $0.004$. Positive phase wraps are tested separately. Twelve more Lean lemmas cover selected implications, including the signed height bound, completing the vertical squares, cancellation at a shared high site, cell charges and repair.

Part VII uses three separate checks.

* [core.py](core.py) encloses the reference for all three supporting lines, the cost of changing direction, the two vertical field remainders and the Taylor losses. Scaling the nearest interaction by the largest displacement gives 127 interval boxes across eight half-faces. This covers arbitrarily small errors at the double row.
* [zig_field.py](zig_field.py) bounds the substrate by affine interpolation on 1,046 mesh points, including a second derivative allowance. Minima on pairs of heights respect the vertical separation.
* [zigzag.py](zigzag.py) uses those bounds in closed boxes for two consecutive steps. It evaluates 2,042,868 lower bounds including parents before subdivision. Ordinary pairs and the innermost alternating region use the separate analytic arguments on pp. 103 and 107–111. Eleven Lean lemmas check parts of the algebra and finite summation for Part VII, including the final two-row displacement estimate and the absorption of both cutting and clamping errors. The analytic and geometric reduction requires independent mathematical review.

[The pressure and height checks](ceiling.py) enclose the free two-row saving, bracket the constrained transition and verify the bounds on pressures, translation errors and seams. [The paired-gap check](paired_gaps.py) verifies the three-atom width constraints, the tilted low and high field bounds and the short-gap estimate on 790 accepted rectangles. The scripts use rational inputs and outward rounding. Ten further Lean lemmas check scalar or finite-sum steps in Part VI, including both the pressure residual and the cyclic two-gap comparison.

[The interval code](surface.py) checks the sign of the kernel upper bound, the geometric constants, the nearest-row derivatives, the phase bound on 1,610 intervals and the comparison constants for arbitrary integer periods. [The energy calculation](layers.py) uses the same interval operations, evaluates the lattice sums and covers the infinite energy by a trial with a residual bound for all gaps. Its trial values are inputs to the proof. No floating-point optimizer is needed.

[The cap estimates](cap.py) check closed intervals for the nearest row and the gap lower bounds, including the constants for all deeper rows. [The switch calculation](layer_switch.py) encloses the addition cost on both sides of the switch, on the perfect substrate, and on two stacks bracketing the infinitely relaxed substrate. These programs import the interval operations from the earlier sections. The Lean file also checks the clipped phase estimate, summation around a period, the excess for a crowded cap, the pair count and the residual implication.

[The terrace checks](terraces.py) verify the rational constants of Part IV and test the bookkeeping on 65,536 ordered pairs of columns and 1,752 strips with zero or signed drift. These examples do not replace the proofs.

[SurfaceBounds.lean](SurfaceBounds.lean) checks the new scalar implications for the strip estimate, the guaranteed facet, the marked endpoints and the exceptional bonds. It also checks scalar implications from the exterior tests, the half-plane trace algebra, the path coefficient, the energy comparison and the row residual. With Lean and mathlib v4.24.0 prepared in the repository, run

~~~sh
cd ../../lean
lake env lean --trust=0 -DwarningAsError=true ../research/2026-12-25/SurfaceBounds.lean
~~~

With the standalone archive, run the second command in a project using the same mathlib version with the extracted path. The expected dependencies are propext, Classical.choice and Quot.sound. The geometric, infinite-dimensional and analytic arguments are not formalized by this file.

## Results from version 2

A triangular grid can contain several translates of a lattice at the preferred spacing. At grid spacings $1/\sqrt3$ and $1/2$, **every minimizing finite cluster chooses just one translate**. This holds for every particle count, including sets with arbitrary vacancies. Previously the surface energy was identified asymptotically for the first grid.

Lengths are in optimal triangular spacing units. Write $a=\alpha\lambda^{-6}$ with $\alpha=Z_6/Z_{12}$ as in Section 1. Let $H_N(h)$ be the minimum on one triangular lattice of spacing $h$. Sections 12–22 prove the following comparisons for any $N\ge1$.

| Index and lattice in fine-grid coordinates | Interval for $a$ | Effective spacing $h$ |
|---|---|---|
| 3, sites with $i-j$ divisible by 3 | $[2.8,28.646]$ | $\sqrt3\lambda$ |
| 4, sites with $i,j$ even | $[56,87]$ | $2\lambda$ |

If $m$ particles lie outside a most populated class, the excess above $H_N(h)$ is at least $c\sqrt m$ with a positive uniform constant. The order is attained up to constants by two separated clusters. Equation (17) also gives the explicit lower bound $10^{-4}$ times the sum of inverse eighth powers of distances across classes, measured in fine-grid coordinates. The proof translates entire classes together, accounts for any projection collisions and repairs the one shell that can lose attraction.

When the spacing is variable with $\lambda\ge0.48$, the infimum $G_N(0.48)$ satisfies

$$
 G_N(0.48)=Ne_*+\sigma_{\rm fr}\sqrt N+O(1).
$$

For large $N$ a minimizing cluster has effective spacing $h=1+t_*/\sqrt N+O(N^{-3/4})$, with $0.01314670<t_*<0.01314679$. The total saving $H_N(1)-G_N(0.48)$ approaches a constant between 0.02104388 and 0.02104415. Allowing local surface motion in the free plane saves at least order $\sqrt N$. These statements concern different constraints.

The results through Section 24 use no lower bound for free configurations. Section 25 invokes the separate separation and defect estimates of the four-author paper to reach every fixed lower cutoff strictly above $1/\sqrt7$ and at most one for sufficiently large $N$. The endpoint $1/\sqrt7$ admits two inequivalent orientations of the unit lattice. Its selection problem is open here.

## Reproduce version 2

Use Python 3.9 or later with assertions enabled. The seven programs for Parts I and II use only the standard library. Run from this directory. No network, optimizer or files outside this directory are needed.

~~~sh
python -B selection.py
python -B local_checks.py
python -B growth.py
python -B finite.py
python -B strain.py
python -B verify.py
python -B audit.py
~~~

- [selection.py](selection.py) checks the 214 and 242 symmetry representatives below squared distance 1024, verifies the triangle certificate and reconstructs the local removal bounds. The omitted tail is handled in Sections 14 and 16.
- [triangles.json](triangles.json) contains sparse nonnegative multipliers in units of $10^{-9}$ at parameters 31, 40 and 56. Within a key, each two-digit block encodes the two smallest of the three absolute coordinates in Section 15. The checker rebuilds all 57 admissible rows over 30 orbits and verifies the three weighted inequalities with exact arithmetic. Finding these weights used linear programming. Verification needs only the listed rational numbers.
- [local_checks.py](local_checks.py) checks 42,048 retained neighbourhoods including 144 that attain the local allocation of $19/6$. It projects all 524 independent subsets of a four-by-four rhombus, computing energies after duplicate removal.
- [growth.py](growth.py) enumerates all 21,400 connected sets of sizes one through eight modulo translation. It tests the filled-hull property in the absence of a vacancy with three neighbours and checks the small insertion margins. Section 17 gives the argument for arbitrary size.
- [finite.py](finite.py) directly compares mixed configurations with explicit single-class competitors at the interval endpoints. The test domain contains 13,322 independent subsets of a five-by-five rhombus. This calculation uses a separate energy implementation and no projection argument.
- [strain.py](strain.py) encloses the area and its derivative using integer prefix sums over 118,860 representatives, followed by rational tail bounds. The displayed decimal endpoints are rounded outwards.

The scripts verify arithmetic or finite examples. The analytic, geometric and combinatorial arguments require independent review. The separate Lean file covers selected scalar and finite summation steps in Parts III to LII.

## Results retained from version 1

Let $F_N$ be the free energy infimum in the plane, and $G_N$ the infimum on one triangular grid of any spacing $\lambda\ge0.57$. Vacancies and disconnected sets are allowed. The grid and its spacing may depend on $N$. The bulk energy per site is $e_*$ and the frozen coefficient is $\sigma_{\rm fr}$, both defined in Section 1.

**Theorem A** gives

$$
Ne_*+\sigma_{\rm fr}\sqrt N-O(N^{1/4})
\le G_N\le Ne_*+\sigma_{\rm fr}\sqrt N+O(1).
$$

Sections 2–5 match the attraction between different classes of sites to outgoing and incoming missing bonds of the same direction. Each list retains at least one twentieth of its original weight. Smoothing after projection permits cancellation of the matched contributions. This is the step recovering the full surface coefficient.

**Theorem B** uses four projected depths and three choices of vector displacements. The arithmetic certificate keeps the same slope when adding frozen tension and relaxation, then sums the savings with the side lengths of the frozen body.

| Quantity | Certified bound |
| --- | ---: |
| Saving per unit length at every normal | $>0.00132511$ |
| Supremum of the relaxed cell cost | $<1.43380434$ |
| Upper limit of $(F_N-Ne_*)/\sqrt N$ | $<4.45162$ |
| Lower limit of $(G_N-F_N)/\sqrt N$ | $>0.0047679$ |

The proof of these statements uses the classical Wulff inequality and elementary lattice estimates. It does not require a single-crystal selection theorem for the free system. These statements refer to the original cutoff. Theorem D above strengthens the lower bound and widens the spacing range.

### Earlier reproduction details

The next two commands check Sections 1–11. From this directory, use Python 3.9 or later with assertions enabled. Both commands run in one process with the standard library and need no network access or parent repository.

~~~sh
python -B verify.py
python -B audit.py
~~~

The first command reconstructs the interval bounds and compares every returned field with [certificate.json](certificate.json). The coefficient bounds use integer arithmetic at scale $10^{24}$, rational inequalities and integer square roots. The frozen sum uses 118,860 opposite pairs of length below 256. The trials use 1,845 pairs of length below 32. Sections 8–10 bound both omitted tails.

The 32,768 closed slope intervals are refined at all changes of the affine width formulas, producing 32,957 closed subintervals. For each one, the script chooses the smallest successful upper bound from the three trials. The largest combined bound occurs in bin 3139, counting from zero. The digest in the reference file covers the ordered ASCII rows `index,frozen_upper,trial_change`, each terminated by one LF byte. The last two entries are integers in units of $10^{-24}$. The digest checks reproducibility, while the interval argument establishes coverage between endpoints.

The second command adds finite consistency tests.

- It checks 2,454 one-step and 7,020 two-step assignments on a bounded displacement set.
- It enumerates all 524 independent subsets of a $4\times4$ triangular grid rhombus and checks the matched lists and their signed projections at the test value $a=31$.
- It reconstructs depth intervals directly at both endpoints and the midpoint of 6,066 local pieces, testing both half-open conventions.
- It recomputes finite support sums and moved squared distances at five slopes using the midpoint of the enclosure of $\alpha$. This diagnostic supplements the enclosing arithmetic in the first command.

Neither script proves the analytic matching, smoothing or perimeter arguments. Those arguments require mathematical review. The results have no Lean certification.

To rebuild the PDF, run the two commands below with a TeX distribution including Latin Modern, AMS packages, TikZ, microtype, fancyhdr, geometry and hyperref.

~~~sh
pdflatex -halt-on-error Triangular-Grids.tex
pdflatex -halt-on-error Triangular-Grids.tex
~~~

### Relation to earlier work

The four-author paper by Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen, [version 4](https://doi.org/10.5281/zenodo.25434874), defines the cell in equation (16). Appendix E.5 treats spacings above the threshold for nonpositive interactions and gives a sharper bounded remainder in that range. Appendix H gives a radius bound of $1.43435433$ and a coefficient difference above $0.00441930$. The present note builds on the strip count and polygonal trials in that paper. See also [version 2](https://doi.org/10.5281/zenodo.25315000) and the [independent revision, version 3](https://doi.org/10.5281/zenodo.25403983).

Section 11 gives a conditional application of version 4, equation (35), and [Sharp orientation costs for planar crystals](https://doi.org/10.5281/zenodo.25407623). Under their hypotheses the linear margin exceeds $0.0535932$ per unit of internal variation, and the net bound at a $30^\circ$ jump exceeds $0.1540604$ per unit length. These are macroscopic lower bounds. They leave the microscopic grain-boundary tension undetermined.

This independent note is pending review. OpenAI Codex assisted with mathematical derivations, verification code, writing and typesetting. The earlier papers retain their own attribution. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
