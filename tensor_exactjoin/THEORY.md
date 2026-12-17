# TensorExactJoin: exact bushy contraction on tree tensor networks

For a dense tree tensor network (TTN), the cost of the last contraction is the size of the **output times the dimension of the last bond**. The second factor matters even when one asks only for the order of preference between plans. On five tensors it rules out every additive support-only objective. Keeping the last bond restores exact dynamic programming, exchange along a spine, and lower bounds indexed by the number of leaf pairs.

We seek an operation-number-minimum contraction sequence (OMS) using binary contractions **without outer products**. Sections 1–5 give the model, structural reductions, bounds and certificate. Section 6 proves an XP result under expansion. Section 7 proves W[1]-hardness with an **explicit output-cherry cap** on subcubic TTNs. The latter is not a hardness result for unrestricted bushy OMS or for the budget-derived parameter alone.

## 1. Cost dictionary and an ordinal obstruction

Let $G=(V,E)$ be a nonempty simple tree. Tensor $v$ has open-leg product $o_v\ge1$ (empty product 1); a bond $e$ carries an index of dimension $d_e\ge1$. All inputs are binary integers. A dimension-one bond still supplies adjacency. Each plan is a full binary tree on the tensors, each used once. At every join the two disjoint connected child supports $L,R$ must be adjacent; the crossing bond $e$ is unique since two would close a cycle. Thus every intermediate support is connected.

For $X\subseteq V$, write $E(X)$ for its internal bonds and $\partial X$ for its boundary. Define

$$
S(X)=\prod_{v\in X}o_v\prod_{e\in\partial X}d_e
= \prod_{v\in X}b_v\prod_{e\in E(X)}d_e^{-2},
\qquad b_v=o_v\prod_{e\ni v}d_e.
$$

Each internal index occurs twice in the singleton product and disappears on contraction. If $X=L\cup R$, the summed index has $d_e$ values for each output entry. The scalar multiplication count and the output size are therefore

$$
W(L,R)=d_e S(X)=\frac{S(L)S(R)}{d_e},\qquad
S(X)=\frac{S(L)S(R)}{d_e^2}.
$$

Write $\mathcal W(P)$ for the sum of step costs, including the root and charging zero for leaves. This is neither a maximum-intermediate objective nor the sum of tensor sizes. Sizes have a pairwise-factor representation; work generally does not reduce to summing any function of supports. The dictionary specializes the contraction identity of [Stoian, Milbradt and Mendl](https://arxiv.org/abs/2209.12332) to a single crossing index.

**Lemma 1 (edge trace and oracle).** The internal nodes of a plan on $X$ biject with $E(X)$ by the bond they contract. Consequently

$$
W^*(\{v\})=0,\qquad W^*(X)=\min_{e\in E(X)}
\bigl[W^*(L_e)+W^*(R_e)+d_e S(X)\bigr],
$$

where $L_e,R_e$ are the components of $G[X]-e$. External bonds of $X$ remain boundary legs throughout the subproblem.

*Proof.* The two child edge sets and the root bond partition $E(X)$. Induct downwards; conversely any indicated cut joins two connected children. Their sizes depend only on their supports, so either can be replaced by its own optimum. ∎

**Theorem 2 (ordinal no-go).** Even on paths there need not exist any real-valued table $C(X)$ for which every strict OMS preference between full plans is preserved by $\sum_{u\ \mathrm{internal}} C(X_u)$. The table may depend on the entire instance.

*Proof.* Take the path `A-2-B-2-C-3-D-2-E` with open products $(2,2,1,2,5)$. Juxtaposition denotes a binary contraction. In each row cancel identical supports in the two additive scores.

| Plan $P$ | Plan $Q$ | OMS $P,Q$ | $\Delta=P-Q$ | Additive difference |
|:---|:---|---:|---:|:---|
| `A((B(CD))E)` | `A(B((CD)E))` | 216, 224 | −8 | $C(BCD)-C(CDE)$ |
| `((A(BC))D)E` | `(A((BC)D))E` | 176, 184 | −8 | $C(ABC)-C(BCD)$ |
| `((AB)C)(DE)` | `(AB)(C(DE))` | 220, 216 | +4 | $C(ABC)-C(CDE)$ |

The first two differences must be negative, but their sum is the third, which must be positive. No tie convention can satisfy the strict inequalities. This does not preclude a surrogate sharing a particular minimizer. ∎

## 2. Linear orders, bushy exchange and release times

A **cherry** joins two original leaves. A **junction** joins two non-leaves. Denote the cherry count by $h(P)$. Deleting the original leaves of a nonsingleton plan produces a rooted tree with outdegrees 0, 1, 2, where the leaves are cherries and the binary nodes are junctions. Counting edges gives $h=1+\#\mathrm{junctions}$. Hence $h=1$ means a linear plan: start at a tensor and append one adjacent singleton at a time. Cherries are disjoint bonds, so they form a matching.

**Theorem 3 (TTN bushy ASI exchange).** Along a path towards the plan root, regard each fixed sibling subtree $Y$ as an operand attached across a bond of dimension $d$. For incoming size $x$ its size multiplier and incremental cost coefficient are

$$
(T,C)=\left(\frac{S(Y)}{d^2},\frac{S(Y)}{d}\right),\qquad
\rho=\frac{T-1}{C}=\frac1d-\frac{d}{S(Y)}.
$$

The action sends $(x,w)$ to $(Tx,w+Cx)$, excluding the fixed internal work of $Y$. Sequential composition is $(T_A T_B,C_A+T_A C_B)$ with identity $(1,0)$. For two nonempty blocks that can legally occur in either order with unchanged attachment bonds, ascending $\rho$ minimizes their combined charge.

*Proof.* Both orders produce the same outgoing size. Their cost difference, first $AB$ minus $BA$, is $x C_A C_B(\rho_A-\rho_B)$. All fixed internal and subsequent charges cancel. Composition follows by substitution. ∎

**Linear specialization.** With the starting vertex fixed, legal orders are exactly the ancestor-first extensions of the tree rooted there. TensorIKKBZ processes each branch bottom-up. Merge its child block lists by increasing rank, prepend the branch head, and fuse the head with the next block while the head ranks higher. Recompute the rank after each fusion. Expand blocks only after ordering them.

To see why normalization works, consider interleaving a branch with independent external work. Child lists may be normalized recursively, keeping the relative order of that external work. For a projected inversion $A\,R\,B$ between independent, already released blocks, $R$ denotes any intervening external sequence. If $\rho_R\le\rho_A$, move $A$ past $R$ and then past $B$; otherwise move $B$ before $R$ and then before $A$. Neither step increases work. An empty $R$ needs only the adjacent exchange. This merges the child lists without changing any within-child order. For a constrained inversion $H\,R\,B$ with $H$ required before the first remaining child block $B$, the same argument stops after moving $R$ outside the pair: either $RHB$ or $HBR$ is no worse. Thus one may fuse $HB$. Induction proves optimality with the given start; taking all starts proves optimality for $h=1$. The argument applies also to fixed contracted operands. All ranks are rational; a zero rank needs no special case.

TensorLinDP optimizes parenthesizations of each such permutation with an interval recurrence, skipping disconnected intervals. The first tensor in a connected right interval has the unique earlier parent across the split: every other vertex in that interval already has its parent inside it. Thus the split dimension is available in constant time. The DP costs $O(n^3)$ **per order** and $O(n^4)$ over all roots, as in [Stoian et al., “Linearized Dynamic Programming”](https://arxiv.org/abs/2209.12332). It contains the linear solution, but need not contain the bushy optimum.

**Proposition 4 (closed release obstruction).** On `a-8-b-5-m-4-r-8-s` with `b-2-A`, `m-3-B` and every $o_v=1$, the unique optimum up to child swaps is

$$
\bigl(( ((ab)A)m ) (rs)\bigr) B,
\qquad 80+10+60+32+12+3=197.
$$

It places $A$ below the $mr$ junction and $B$ above, although $\rho_B=-2/3<-1/2=\rho_A$.

*Proof by finite recurrence.* In Lemma 1 keep a separate minimum and multiplicity for each $h=h_L+h_R+\mathbf1[|X|=2]$. At a cut multiply child multiplicities; add multiplicities on equal minima. Replacing minimum by sum over the cut alternatives counts all plans. No child-order factor is needed. The resulting exact table is

| $h$ | Plans | Minimum | Minimizers |
|---:|---:|---:|---:|
| 1 | 158 | 202 | 1 |
| 2 | 112 | 197 | 1 |
| 3 | 10 | 204 | 1 |

With cherries $ab,rs$ and junction $mr$ fixed (and no third cherry), the minimum for the optional subset below the junction is $264,266,197,198$ for $\varnothing,\{B\},\{A\},\{A,B\}$ respectively (allowing a third cherry $mB$ lowers $\{B\}$ to $222$ without changing the global minimum $197$). The prefix rule on $[B,A]$ loses the optimum: $A$ can reduce the cost of appending $m$, but $B$ is released only by $m$. The exchange theorem never permits an unavailable action. ∎

## 3. Two exact state reductions

### 3.1. Contracting a pure wing

Fix a plan with $h\ge2$. The **maximal wing** of a cherry is the highest subtree containing that cherry and no other. Its sibling contains at least one cherry. The parent joins the wing to this sibling across a unique bridge. A wing is **pure** if deleting that bridge in the original TTN puts all other cherries on the opposite side. The wing need not fill its side.

**Theorem 5 (pure-wing contraction, $h\to h-1$).** At least two maximal wings are pure. Contracting one such wing $P_L$ to a tensor $\star$ preserves the tree model. With $\star$ forbidden from participating in a cherry of the minor, expansion adds exactly one cherry and the fixed work $\mathcal W(P_L)$.

*Proof.* Maximal wings are connected and pairwise disjoint. Root the input tree anywhere. Pick a wing farthest from the root, measuring distance to its nearest vertex. Its sibling contains another wing. If the root lay on the selected wing’s side of its bridge, the path to the sibling wing would cross the selected wing first, a contradiction. So the root lies on the opposite side. Any other wing on the selected side would then be strictly farther, again a contradiction. Reroot inside this pure wing and repeat to find a different one.

Give $\star$ open product $\prod_{v\in L}o_v$ and keep every boundary bond and its dimension. Contracting a connected subtree of a tree creates neither cycles nor parallel edges. Every minor support has exactly the size of its expanded support, with the same bridge dimensions, so all external step costs are unchanged. The maximal wing’s sibling is not a leaf; replacement creates no cherry. Conversely a minor plan with no cherry touching $\star$ expands by adding just the original wing cherry. ∎

Thus for fixed cherry matching $M$ one may minimize over one-cherry operands $L$ containing a seed $e\in M$, disjoint from the other seeds and separated from them by a boundary edge, plus clean minor plans on $M\setminus\{e\}$. Each expansion is valid, and at least one such decomposition exists for every plan. This is an exact recurrence, **not** a polynomial bound on the number of wings. At $h=2$ either seed works. After choosing $L$, fix the opposite seed as the initial pair in a linear minor optimization: $\star$ is then an ordinary later operand and cannot create an extra cherry. Contracting both wings and fixing an unrelated start is not justified.

### 3.2. A two-coordinate pendant inventory

Let $H$ be an independent family of pendant vertices with connected nonempty core $K=V\setminus H$. Each $v\in H$ has anchor $a(v)\in K$ and color $\gamma(v)=(q_v,d_v)$ where $q_v=o_v/d_v$ and $d_v$ is its bond dimension. A connected support other than a lone pendant has nonempty core $A$ and contains the anchor of each included pendant. Let $m_\gamma$ count included pendants of each color.

**Theorem 6 (exact inventory).** Keep $(A,m)$, optionally refined by cherry count. The size is

$$
S(A,m)=S(A)\prod_\gamma q_\gamma^{m_\gamma}.
$$

Start with core singletons. Append color $\gamma$ whenever its count is below the number of such leaves anchored in $A$, charging $d_\gamma S(A,m+\mathbf e_\gamma)$. Or join adjacent disjoint cores, adding inventories and charging the core bridge dimension times the resulting size. Increment the cherry count exactly when both children are singletons; an append supplies one singleton child.

*Proof.* Each append replaces a boundary dimension by an open product. Splitting a pendant edge isolates its leaf; any other split partitions the anchors. Thus each plan projects to these transitions. For lifting, at an append choose any unused eligible leaf; the capacity test guarantees one. Disjoint child cores imply disjoint eligible leaf sets, so their lifts never collide. The two coordinates fix both the size change and the step cost. Induction gives equality of all attainable full costs and profiles. ∎

**Why $q$ alone fails.** A unit-open center with two leaves $(d,o)=(2,4),(3,6)$ starts at size 6. Both leaves have $q=2$; sizes progress through 12 to 24 in either order. The costs are $2\cdot12+3\cdot24=96$ and $3\cdot12+2\cdot24=84$. After one append, a count by $q$ alone forgets which dimension remains. This rules out exact arbitrary lifting by that count, not every possible dominance rule.

## 4. Lower bounds that retain the last bond

### 4.1. Cherry budgets and prices

For a nonsingleton $X$, put $r_0(X)=S(X)\min_{e\in E(X)}d_e$; set $r_0(\{v\})=0$. Let $p_e=d_e S(e)$ be the cost of contracting the two endpoints. For $|X|\ge3$ the root is not a cherry, so every plan of work strictly below $U$ satisfies

$$
\sum_{e\in M} p_e < D:=U-r_0(X),\qquad
h\le h_D(X,U):=\max\{|M|:M\text{ matching in }G[X],\ \sum_{e\in M}p_e<D\}.
$$

Take zero if no matching qualifies. This is a necessary budget, not an imposed cap. The exact $h_D$ is polynomial-time computable by minimum-weight tree matching indexed by cardinality: process children in order, keep the parent vertex free or matched, and convolve counts, using an edge only when both incident vertices are free. The cheapest weight at each cardinality decides strict affordability.

For an oriented edge $uv$ define a message on the $u$ side, excluding the boundary dimension of $uv$:

$$
m_{u\mid v}=o_u\prod_{w\sim u,\ w\ne v}\min(d_{uw},m_{w\mid u}),\qquad
\lambda_{uv}=d_{uv}m_{u\mid v}m_{v\mid u}.
$$

Each branch either stays outside, contributing its bond dimension, or contributes a connected set containing its first vertex. Independence of branches proves $m$ is the exact minimum side factor and $\lambda_e$ the minimum possible step work on bond $e$ over all connected supports containing it. These whole-tree minima remain lower bounds inside a restricted support, not necessarily its exact minima.

**Lemma 7 (edge and first-touch certificate).** Choose nonnegative vertex prices $a_v$ satisfying, on every oriented edge $vu$,

$$
a_v\le b_v m_{u\mid v}-\lambda_{vu},\qquad
a_v+a_u\le p_{vu}-\lambda_{vu}.
$$

Such prices exist: start at zero and in any vertex order increase one price to its current maximum. Define $a(Y)=a_v$ for a singleton $Y=\{v\}$ and 0 otherwise. Put

$$
\begin{aligned}
\gamma_{uv}&=p_{uv}-\lambda_{uv}-a_u-a_v,\\
\eta(X)&=\min_{e\in E(X)}[d_e S(X)-\lambda_e-a(L_e)-a(R_e)] \quad (|X|\ge3),\\
B(X)&=\sum_{e\in E(X)}\lambda_e+\sum_{v\in X}a_v+\eta(X),
\end{aligned}
$$

with $\eta(X)=0$ for a pair. Then every nonsingleton plan $P$ on $X$ satisfies

$$
\mathcal W(P)\ \ge\ B(X)+\sum_{e\in M(P)}\gamma_e \ \ge\ B(X)+\min_{e\in E(X)}\gamma_e.
$$

*Proof.* Subtract the bond price at each step and each original tensor’s price when it first joins. A step without singleton children covers its bond price. A single singleton $v$ costs at least $b_v m_{u\mid v}$; two singleton children cost exactly $p_{uv}$. Hence all residuals are nonnegative. By the edge trace and the unique first touch of each vertex, the subtracted prices sum to the first two terms of $B$. Retain each cherry residual and, when distinct, the root residual. ∎

Under strict cap $U$, only bonds with $\gamma_e<U-B(X)$ can be cherries. A pair of disjoint candidates is active only if its two surcharges sum to less than the same slack. If none exists, the best linear plan settles the cap. This test can work even when $h_D>1$.

### 4.2. Signed edge-repriced colored cherry charts

Root the TTN arbitrarily. For any connected support $X$, the unique shallowest vertex is $z_X$. Given possibly overlapping color sets $C_j$, define

$$
\sigma(X)=(z_X,|X|,(|X\cap C_j|)_j),\qquad
\beta(P)=(\sigma(X),\min(H,h(P))).
$$

The top bucket means **at least** $H$. Let $s_i\in[0,1]$ be rational with $s_n=1$, and let $\pi_e$ be arbitrary signed rational edge prices. Use the potential

$$
\psi(X)=-s_{|X|}r_0(X)+\sum_{e\in E(X)}\pi_e.
$$

It vanishes on singletons. A cut across $e$ has local reweighted work

$$
\begin{aligned}
\Delta&=W(L,R)+\psi(X)-\psi(L)-\psi(R)\\
&=s_{|L|}r_0(L)+s_{|R|}r_0(R)+(1-s_{|X|})r_0(X)
+\underbrace{d_e S(X)-r_0(X)}_{\text{bond-specific surplus}}+\pi_e.
\end{aligned}
$$

The surplus is nonnegative and may be dropped to obtain a weaker bound. A chart row links the two child states to the parent state, adds color inventories, and combines cherry counts by saturated addition with the pair indicator. Its weight must understate $\Delta$ for the concrete cuts it represents. Every concrete cut needs a covering row. Children need not be jointly realizable across successive rows.

**Theorem 8 (signed chart bound).** Initialize singleton states at zero; in increasing support size minimize the sum of child values and row weight over all incoming rows. Write $b_h$ for the result at $(\sigma(V),h)$. Every plan in bucket $h$ has

$$
\mathcal W(P)\ge r_0(V)+b_h-\sum_{e\in E}\pi_e.
$$

*Proof.* Induct on the concrete plan using covering rows. Its reweighted cost dominates the chart entry. Summing the local potentials cancels all proper internal terms, leaving $\mathcal W(P)+\psi(V)$. Undo the root potential. Negative row weights cause no cycle because child sizes strictly decrease. ∎

**Polynomial row construction for fixed colors.** For each oriented cut $uv$ compute a table of connected sets on the $u$ side containing $u$, recording $\sigma$, minimum internal bond dimension ($+\infty$ for singletons), and the minimum size per key, including the boundary bond $uv$. Start with $\{u\}$ and process each child branch once. Either skip it or combine with its analogous rooted table, multiplying sizes and dividing by the joining dimension squared. The new minimum dimension includes that bond. These updates are monotone in both input sizes, so retaining only the minimum size at each key is exact for this enumeration. Combine the two side tables across $uv$ to generate rows. For fixed dimensions and keys, every nonsigned term above is a nonnegative coefficient times a side size or their product; using the minima therefore gives valid lower weights. Forget the auxiliary dimension in the chart itself. Its state count is at most $n^2(H+1)\prod_j(|C_j|+1)$; the auxiliary table uses at most $n$ dimension choices per key. Rows and transitions are polynomial for a fixed number of colors. Bounds for independent price choices can be maximized. For $H\ge2$, if every bucket $2,\ldots,H$ has lower bound at least the incumbent, only a linear plan can improve it strictly.

## 5. What the prototype certifies

`solver.py` implements the unpruned oracle, exact-count DP, TensorIKKBZ, all-root TensorLinDP and a certifying search. It uses Lemma 7, not a full colored chart. The code counts exact integer work and uses rational block ranks; time limits affect termination only.

1. **Seed.** Keep the best linear order and reusable subplans. If no active disjoint pair exists, return that linear optimum. Otherwise also try all interval DPs and width-1 rerooting. The latter builds completed neighboring components recursively at each pivot, then folds them in ascending attachment rank. Every intermediate has all boundary bonds at one vertex; open legs do not count as boundary bonds. It supplies a feasible upper bound, not a restriction on the search.
2. **Close small active cores.** If the price budget excludes three cherries and admits at most three candidate pairs on at most ten vertices, try the linear solution and each candidate pair. For seeds $a,b$, enumerate all connected supersets of $a$ avoiding $b$ by including or excluding a frontier vertex. Each maximal wing of $a$ in a two-cherry plan occurs in this enumeration. Optimize that wing linearly starting with $a$; optimize the remaining minor starting with $b$ and allowing the contracted wing as a later operand. Theorem 5 proves coverage. The wing lower bound plus the cost of $b$ is safe because their paid nodes are disjoint. The numerical limits select a search method, not an admissibility condition.
3. **Branch.** Otherwise enumerate Lemma 1 cuts, ordered by step plus both child lower bounds. To beat $U$ at a cut of cost $w$, solve the first child below $U-w-\mathrm{LB}(R)$. On success its returned cost $c_L$ is exact; solve the second below $U-w-c_L$. Tighten the incumbent on success. A failure at cap $U$ is cached only as $W^*(X)\ge U$, never as equality. Cached feasible subplans provide upper bounds only.

Induction on support size gives the search contract: return an optimum strictly below the cap if one exists, otherwise certify failure. At the top, failure at the seeded cost proves the seed optimal. A cooperative deadline raises `TimeoutError` instead of returning an uncertified answer. `TTN.verify` recomputes crossing bonds and all charges from child sizes, independently of the search recurrence. Verification alone proves feasibility and cost, not optimality. Worst-case search remains exponential.

## 6. Expansion yields XP in the affordable budget

**Theorem 9.** Suppose every oriented singleton attachment satisfies $q_{v\to u}=b_v/d_{uv}^2\ge1$. Given a strict cap $U$, finding an optimum below it or certifying none exists takes $n^{O(h_D+1)}\operatorname{poly}(\mathrm{bitlength})$ time.

*Proof.* Handle $n\le2$ directly. Connected inclusion is size-monotone because one can grow any connected subset to its connected superset by singleton appends. Thus each bond $e$ costs at least $p_e$ wherever contracted. For any matching $M$ and a plan below $U$ with root bridge $e^*$, the edge trace gives $\sum_{e\in M\setminus\{e^*\}}p_e < U-r_0(V)$. Hence the maximum matching size $\nu$ is at most $h_D+1$, or we can reject.

The $2\nu$ endpoints of a maximum matching form a vertex cover. Non-leaves outside this cover are independent, each with at least two neighbors in it. The forest induced by the cover and those $m$ vertices has at least $2m$ and at most $2\nu+m-1$ edges, so at most $4\nu-1$ vertices in the entire tree are non-leaves. Guess a cherry matching $M$ of size at most $h_D$ and put its endpoints and all non-leaves in a connected backbone of size at most $6h_D+3$.

Every remaining vertex is an unseeded pendant. At each anchor its pendants appear on a single path up the plan, released together. Sort them by rank, treating intervening foreign operands as one block in the projected inversion argument of Section 2. Either exchange keeps foreign operands in their original relative order and never changes the seed: the anchor component was already nonsingleton at the first unseeded append. Fix ties deterministically. Sorting each anchor in turn therefore gives simultaneous prefix orders.

For this guess index the DP by a connected backbone subset and one prefix length per included anchor. Start with backbone singletons, allow the next pendant append, or combine adjacent disjoint backbone states. Enforce the guessed seeds by requiring each matched endpoint’s first join to be with its mate and forbidding all other cherries. Every normalized plan is represented; every transition is a valid contraction with directly computable cost. There are $n^{O(h_D+1)}$ guesses, states and transition attempts even by pairwise enumeration. Sizes, ranks, sums and products have polynomial bit length. ∎

Expansion is essential to this proof: $S(X)$ need not dominate $S(e)$ on a general TTN. No unrestricted XP guarantee follows.

## 7. Explicit-cherry hardness on subcubic integer TTNs

**Theorem 10.** Given a TTN of maximum degree three, a threshold $U$ and a cap $k$, deciding whether some legal plan has **both** $\mathcal W(P)<U$ and $h(P)\le k$ is W[1]-hard parameterized by $k=h_{\mathrm{out}}$. All dimensions and open products, and even $U$, are positive binary integers. The construction permits open legs. The decision problem is in NP by exact plan evaluation.

The proof uses a choice of **prefix length** in each of $k$ paths. A forced cherry starts each path. One large gate contraction reads the product of the selected prefix sizes, while the path contractions charge a linear function of the selected sum. Crucially, a further cherry could compute an expensive path segment outside that linear schedule.

### 7.1. Source and scales

Reduce from multiple-choice sum with $k$ lists: choose one entry of each list with sum $T$. For completeness, from a multicolored clique instance with $c$ colors and at most $m$ vertices of each color, use one list per color and one per unordered color pair, so $k=c+\binom c2$. Use radix $2m+1$ and one digit for each ordered pair $(i,j)$, $i\ne j$. Vertex $p$ of color $i$ writes $p$ at each $(i,j)$. An edge between vertices $q_i,q_j$ writes $m-q_i,m-q_j$ at $(i,j),(j,i)$ respectively. Other digits are zero. Target every digit at $m$. No carry is possible; equality is exactly incidence consistency. This is a parameterized reduction from the standard W[1]-hard multicolored clique problem.

Sort and deduplicate, then subtract each list minimum from its entries and from the target. Deal directly with empty lists and targets outside the nontrivial range (one fixed two-tensor example with step 1 and threshold 1 or 2 suffices). Write $L_i=(0= \ell_{i,0}<\cdots<\ell_{i,m_i})$, $W=\sum_i\max L_i$, $1\le T\le W$. Here $W$ without arguments denotes the integer sum bound. For each gap $\delta=\ell_{i,j}-\ell_{i,j-1}$ form one block. Set

$$
\begin{aligned}
n&=2+3k+2\sum_i m_i, & E&=1000(1+W)^3, & \varepsilon&=1/E, & \alpha&=(E-T)/E^2,\\
L&=10^6(n+1)E^3, & X&=10L(2E^2)^n, & K&=X^k, & R&=4K,\\
d&=LK^2, & t&=Ld.
\end{aligned}
$$

Use $q(x)=1-x+x^2/2$ in this section only. Set $X_{i,0}=X$ and $X_{i,j}=X_{i,j-1} q(\varepsilon\delta)$. In a block write $X_-=X_{i,j-1}$ and $X_+=X_{i,j}$. Finally choose

$$
\begin{aligned}
F&=L t^2 E^2 d\prod_{i,j}(X_-+X_+), & Z&=F t K,\\
B&=F K/X=Z/(L d X), & M_{i,j}&=\frac{Z\alpha\delta}{d(X_-+X_+)},\\
U&=Z\left(1-\frac{\varepsilon^2T^2}{2}+\frac{\varepsilon^2}{4}\right).
\end{aligned}
$$

**Arithmetic checks.** Each prefix uses at most $n$ factors with denominator dividing $2E^2$, which $X$ clears with multiplicity. For any collection of blocks the product of its factors is between $1-\varepsilon W>1/2$ and 1, by $q(x)\ge1-x$ on our range and the product inequality for $1-x$. Thus $X/2<X_{i,j}\le X$. The factors of $F$ clear every denominator in $M$; $K/X$ is integral and $4E^2$ divides $Z$. Since $1/(2E)\le\alpha\le1/E$ and $\alpha\delta<1$,

$$
\frac{M_{i,j}}B=\frac{LX\alpha\delta}{X_-+X_+}\ge\frac L{4E}>4,
\qquad B\ge F, \qquad M_{i,j}\le\frac Z{dX}.
$$

In particular $d,t,F,M_{i,j}>2K$. All products have polynomial bit length: $\log X=O(\log L+n\log E)$, $\log K=k\log X$, and $F$ uses at most $n$ terms of at most $2X$ in addition to the displayed powers. These are binary, not unary, bounds.

### 7.2. Tree and work accounting

The spine is $r\xleftrightarrow{F}G\xleftrightarrow{t}y_1\xleftrightarrow{t}\cdots\xleftrightarrow{t}y_k$. At $y_i$ attach $y_i\xleftrightarrow{d}z_i\xleftrightarrow{B}s_i$. Starting at $z_i$, append each block as $\mathrm{end}\xleftrightarrow{X_-}a_{i,j}\xleftrightarrow{M_{i,j}}b_{i,j}$ and make $b_{i,j}$ the new end. Give the final end open product $X_{i,m_i}$ (at $z_i$ when the list is a singleton); give $r$ open product $R$. All other open products are 1. This is a tree of $n$ vertices with maximum degree three.

**Forced seeds.** In any plan below $U<Z$, each $z_i$ first joins $s_i$. Indeed $S(\{z_i\})=dBX$. If it first crosses the tail bond $X$, the other operand has size at least $X\cdot X/2$: it retains the incoming bond and either a later boundary or the terminal open leg. If it first crosses $d$, the other operand contains $y_i$ and has size at least $dX$: in addition to $d$ it exposes a bond $t$ or $F$ towards $r$, or contains the open product $R$. Either step costs at least $dBX^2/2=ZX/(2L)>2Z$. The remaining option crosses $B$ to a private leaf. These $k$ forced cherries exhaust the explicit cap. Every nonsingleton subtree contains a cherry; hence no group of tail vertices can be preassembled and each selector grows along its path one vertex at a time until reaching the spine.

**Gate.** The first join of $G$ must cross $t$ to a support containing $y_1$: pairing with $r$ would create another cherry. Let $J$ be the resulting support. It has boundary $F$ and the charge is $t S(J)$. A missing $y_i$ would expose another $t$, a missing $z_i$ a $d$, and an unfinished block an $M_{i,j}$. Each would cost more than $2FtK=2Z$. Thus $J$ contains the entire selector spine and a whole-block prefix from each selector.

No such block can have been executed on the spine. Before the gate, a spine component containing $y_i$ has a boundary $t$ towards $G$. Appending the first block vertex there would cost at least $t X_- M_{i,j}>2Z$, since $tXB=Z$ and $M_{i,j}>4B$. Bringing a selector to $y_i$ with a block half finished would cost at least $dtM_{i,j}>2Z$. These exhaust the ways a selected block could straddle the spine attachment, because there are no spare cherries.

**Selected work.** For the chosen prefix endpoints $s_i^*\in L_i$, put $A=\sum_i s_i^*$ and $P=\prod_{\text{chosen blocks}} q(\varepsilon\delta)$. A local block changes the selector size from $dX_-$ through $dM_{i,j}$ to $dX_+$, charging exactly

$$
d M_{i,j}(X_-+X_+) = Z \alpha\delta.
$$

The gate pays $t F\prod_i X_{i,j_i}=ZP$. Hence every acceptable plan costs at least $Z(\alpha A+P)$.

**Converse construction.** For any choices, build all seeds and their selected local prefixes, then attach each to its own $y_i$. Merge the resulting spine pieces in order, append $G$, append $r$, and finish each path one whole block at a time. This uses exactly $k$ cherries. Beyond the selected work and gate, each step costs at most $Z/L$:

- A forced seed costs $dXB=Z/L$. Joining to its spine vertex costs at most $dt^2 X$; combining consecutive spine pieces costs at most $t^3 K$ (at most two external $t$ bonds). Both bounds are at most $Z/L$ by the choice of $F$.
- Appending $r$ costs at most $FRK$, and $R/t\le1/L$.
- With $r$ present, immediately before and after each remaining whole block the size is at most $RK$. The first step charges its incoming size times $M_{i,j}$, the second its output size times that same dimension. Both cost at most $RK Z/(dX)\le Z/L$.

The extra total is therefore less than $nZ/L<Z\varepsilon^2/1000$.

### 7.3. The separating gap and the role of the cap

For $0\le x\le\varepsilon W$, Taylor’s theorem gives $0\le q(x)-e^{-x}\le x^3/6$. The factors lie in $[0,1]$, so telescope the product difference, use $\sum\delta^3\le W^3$, and apply the same bound at $\varepsilon A$. This yields

$$
\left|\alpha A+P-\left(1-\frac{\varepsilon^2T^2}2
+\frac{\varepsilon^2(A-T)^2}2\right)\right|
\le \frac{\varepsilon^3W^3}3 < \frac{\varepsilon^2}{1000}.
$$

When $A=T$ the converse plan lies strictly below $U$. Otherwise $(A-T)^2\ge1$ by integrality, and even the lower bound exceeds $U$. This proves both directions with parameter exactly the number of lists. ∎

**Finite check and scope.** With $L_1=\{0,1\}$, $L_2=\{0,3\}$ the construction gives 12 tensors. Exact cherry-stratified DP yields:

| Target | 1 | 2 | 3 | 4 |
|:---|:---:|:---:|:---:|:---:|
| Work below $U$ with $h\le2$ | yes | no | yes | yes |
| Work below $U$ with $h=3$ | yes | yes | yes | yes |

At $T=2$ a third cherry can precontract the second selector’s block. Writing $a_i,b_i$ for the single block on path $i$, form $P_2=((z_2s_2)(a_2b_2))$, then $J=((y_1(y_2P_2))(z_1s_1))$ and finish as $(((r(GJ))a_1)b_1)$. This plan passes the cost threshold on a NO instance of the source problem. The explicit cap cannot be dropped from this reduction.

In fact $h_D$ is unbounded on this family even for fixed $k$. The seed edges together with **all** the internal block edges $a_{i,j}b_{i,j}$ form a matching. The seeds cost $kZ/L$ in total, while the block pairs cost

$$
\sum_{i,j}X_- M_{i,j} X_+ \le \frac{Z X}{d}\alpha W < Z/L.
$$

Also $r_0(V)\le d R K=4dK^2\le Z/L$ and $U>Z/2$. Hence all $k+\sum_i m_i$ edges are strictly affordable together. Arbitrarily long lists increase this number without increasing the explicit cap.

[Xu et al., *NP-Hardness of Tensor Network Contraction Ordering*, Theorem 7 and Appendix VII](https://arxiv.org/abs/2310.06140) use a star: their preferred sequence contracts the leaves together before meeting the center. Those leaf–leaf operations are outer products. In our model a star permits only linear plans and TensorIKKBZ is exact there. The two hardness statements therefore address different feasible sets.

## Reproduction and provenance

`python3 -m unittest discover -s tensor_exactjoin -p 'test_*.py'` evaluates the four witnesses and compares the optimized algorithms to the unpruned recurrences. `python3 tensor_exactjoin/bench.py` runs the separate comparison described in `BENCHMARK.md`. The tests certify the finite instances, not the general mathematical proofs.

The linear baseline and interval heuristic follow M. Stoian, R. M. Milbradt and C. B. Mendl, [*On the Optimal Linear Contraction Order of Tree Tensor Networks, and Beyond*](https://arxiv.org/abs/2209.12332). The cherry, pure-wing, chart and selector arguments adapt the corresponding join-order constructions in the companion manuscript, Sections 2–5. Here the bond-specific charge is retained at every step; the selector gadget uses integer dimensions rather than arbitrary join selectivities.
