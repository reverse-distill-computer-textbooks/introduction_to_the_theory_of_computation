# Chapter 7 — Time Complexity (P, NP, and NP-Completeness)

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch07.rs](../src/ch07.rs) (Rust) · [python/ch07.py](../python/ch07.py) (Python)

> **Big Picture:** Even if a problem is decidable, an algorithm taking $2^n$ steps is useless for $n = 100$. Chapter 7 classifies decidable problems by **worst-case running time**, introduces the two most famous classes in computer science (**P** and **NP**), proves the **Cook–Levin Theorem** ($SAT$ is NP-complete), and builds a web of polynomial-time reductions across graph, logic, and number problems.

### Learning outcomes
After working through this chapter you should be able to:
- use $O$ and $o$ notation precisely and analyse the running time of a Turing machine or high-level algorithm, measuring input size correctly (binary numbers!);
- prove the polynomial relationships between models (multitape vs single-tape, nondeterministic vs deterministic) and explain why they make P model-independent;
- show a language is in P (PATH, RELPRIME, CFLs via CYK, 2SAT) or in NP (via a verifier or an NTM), and prove the two definitions of NP equivalent;
- define $\le_P$, NP-hardness and NP-completeness, and use them correctly (direction of reductions!);
- reproduce the Cook–Levin proof: tableau, the four sub-formulas, why $2 \times 3$ windows suffice, and the size count; convert to 3CNF;
- carry out 3SAT $\to$ CLIQUE, 3SAT $\to$ VERTEX-COVER, CLIQUE $\to$ VERTEX-COVER, 3SAT $\to$ SUBSET-SUM on a concrete formula, and explain the HAMPATH gadget;
- write a complete NP-completeness proof for a new problem.

---

## 7.1 Measuring Complexity

### Why this exists and when to use it

- **Problem:** Decidable is useless if it takes longer than the universe lasts.
- **Trade-off:** Worst-case, asymptotic analysis hides constants and typical behavior.
- **When:** Use it to compare growth; measure when constants matter. State what $n$ is, in bits.


- **Time complexity** $f(n)$ of a decider $M$: the maximum number of steps $M$ takes on any input of length $n$.
- **Asymptotic notation:**
  - $f(n) = O(g(n))$: $\exists c > 0, n_0$ such that $f(n) \le c \cdot g(n)$ for all $n \ge n_0$.
  - $f(n) = o(g(n))$: $\lim_{n \to \infty} f(n)/g(n) = 0$ (strictly smaller order).
- **Time complexity class:** $\text{TIME}(t(n)) = \{L \mid L \text{ is decided by a } O(t(n))\text{-time deterministic single-tape TM}\}$.
- **Model-dependence vs. Polynomial Robustness:**
  - Theorem 7.8: Every $t(n)$-time **multitape** TM has an equivalent **$O(t(n)^2)$-time** single-tape TM.
  - Theorem 7.11: Every $t(n)$-time **nondeterministic** single-tape TM has an equivalent **$2^{O(t(n))}$-time** deterministic single-tape TM.
  - Because deterministic models differ by at most a **polynomial** factor, the class **P** is **model-independent**!

**Reading the notation.** Time is a *worst case* over all inputs of length $n$; we only care about large $n$, and constant factors are ignored. Useful facts:
- Polynomials: $a_k n^k + \dots + a_0 = O(n^k)$. Logarithms: $\log_a n = O(\log_b n)$ for any bases (they differ by the constant $\log_a b$), so the base is usually omitted.
- A **polynomial bound** is $n^c$ for a constant $c$; an **exponential bound** is $2^{n^\delta}$ for some $\delta > 0$. Note $n^{\log n} = 2^{(\log n)^2}$ is neither: it grows faster than every polynomial.
- $o$ is strict: $n \log n = o(n^2)$, $\sqrt{n} = o(n)$, but $n \ne o(n)$. $O$ is not: $n = O(n)$.
- For nondeterministic machines, running time $f(n)$ means the longest branch on any input of length $n$ (all branches must halt). $\text{NTIME}(t(n))$ is the class of languages decided by $O(t(n))$-time NTMs.

#### Worked example 1 — the model changes the exact time, not the polynomial class
Let $EQ_{ab} = \{w \in \{a,b\}^* \mid w \text{ has as many } a\text{'s as } b\text{'s}\}$.
- *Single tape, $O(n^2)$:* repeat: scan for the leftmost unmarked symbol; if none, accept. Mark it and remember its letter; scan right for an unmarked symbol of the other letter; if none, reject; mark it and return to the left end. Each round is $O(n)$ moves and marks two symbols, so at most $n/2$ rounds: $O(n^2)$ total. So $EQ_{ab} \in \text{TIME}(n^2)$.
- *Two tapes, $O(n)$:* use tape 2 as a counter: put a marker in the middle, move right on each $a$ and left on each $b$ (writing as needed), and accept iff the head ends on the marker. One pass: $O(n)$.

Different models give different exponents, but Theorem 7.8 guarantees the gap is at most squaring — which never takes a polynomial outside the polynomials.

#### Proof of Theorem 7.8 (multitape → single tape in $O(t(n)^2)$)
Let $M$ have $k$ tapes and run in time $t(n) \ge n$. The single-tape $S$ stores all $k$ tapes on one tape, separated by $\#$, with a "dotted" copy of each symbol marking where each head is: $\#\,\dot{a}\,b\,\#\,c\,\dot{d}\,\#\,\dots$
1. *Size of the stored data.* In $t(n)$ steps each tape of $M$ uses at most $t(n)$ cells, so the stored contents have length $O(k\,t(n)) = O(t(n))$.
2. *One step of $M$.* $S$ sweeps once left to right to read the $k$ dotted symbols, then sweeps again to write new symbols and move the dots. If a dot moves onto a $\#$ (a tape of $M$ grows), $S$ shifts the rest of its tape one cell right — $O(t(n))$ work, at most $k$ times per step. So each step costs $O(t(n))$.
3. *Total.* $O(n)$ to set up the initial format, plus $t(n)$ steps at $O(t(n))$ each: $O(t(n)^2)$. $\square$

#### Proof of Theorem 7.11 (NTM → deterministic in $2^{O(t(n))}$)
Let NTM $N$ run in time $t(n)$, and let $b$ be the maximum number of choices in its transition function. Its computation on $w$ is a tree of depth at most $t(n)$ with at most $b^{t(n)}$ leaves, hence at most $2b^{t(n)}$ nodes (geometric series).
1. A deterministic 3-tape $D$ explores the tree breadth-first: tape 3 holds an *address* (a string over $\{1, \dots, b\}$) naming a node; for each address in shortlex order, $D$ copies $w$ to tape 2 and replays $N$'s choices from the root — $O(t(n))$ steps per node.
2. $D$ accepts if it reaches an accepting configuration; it rejects once all nodes at depth $t(n)$ are done (all branches halt). Time: $O(t(n) \cdot b^{t(n)}) = 2^{O(t(n))}$.
3. Converting $D$ to one tape squares the time (Theorem 7.8): $(2^{O(t(n))})^2 = 2^{O(t(n))}$. $\square$

So nondeterminism costs at most an exponential — and nobody knows how to do better in general; that is the P vs NP question.

---

## 7.2 The Class P

### Why this exists and when to use it

- **Problem:** We need a machine-independent meaning of "feasible".
- **Trade-off:** $n^{100}$ counts as polynomial, and the class says nothing about constants.
- **When:** If there is structure (graph search, Euclid, dynamic programming), expect P. The wrong choice is unary thinking: looping up to a number is exponential in its length.


$$\text{P} = \bigcup_{k \ge 1} \text{TIME}(n^k)$$
**Intuition:** Problems **solvable** in polynomial time on a deterministic computer.

Why polynomial? (1) P is the same for every reasonable deterministic model (Theorem 7.8 and its analogues for RAM-style machines). (2) P is closed under composition: a polynomial-time algorithm calling a polynomial-time subroutine polynomially often stays polynomial. (3) In practice, problems shown to be in P usually have reasonably efficient algorithms.

**Encodings matter.** Inputs must be encoded "reasonably": graphs by adjacency lists or matrices, numbers in **binary** (or any base $\ge 2$). Unary encoding of a number $x$ has length $x$, exponentially longer than its $\approx \log_2 x$ binary digits, and makes slow algorithms look fast. When analysing a high-level algorithm, count stages, check each stage is polynomial in the input *length*, and check the number of stages is polynomial too.

### Classic Problems in P (Know These for Exams!)
1. **$PATH = \{\langle G, s, t \rangle \mid G \text{ has a directed path from } s \text{ to } t\}$:** BFS/DFS in $O(|V| + |E|)$.  
   *Marking algorithm:* mark $s$; repeat until no new vertex is marked: mark every vertex that has an edge from a marked vertex; accept iff $t$ is marked. At most $|V|$ rounds, each scanning all edges: polynomial. (Brute force over all paths would be exponential: there can be about $|V|!$ of them.)
2. **$RELPRIME = \{\langle x, y \rangle \mid \gcd(x, y) = 1\}$:** Euclidean algorithm in $O(\log(\max(x, y)))$ iterations — **Crucial:** input size is $\log x + \log y$ (binary encoding), NOT $x + y$! Trial division (testing every possible common divisor) takes about $\min(x, y)$ steps, which is $2^{\Theta(n)}$ — **exponential** in input length.  
   *Euclid:* repeat { $x \leftarrow x \bmod y$; swap $x$ and $y$ } until $y = 0$; then $x = \gcd$. Accept iff the result is $1$.  
   *Why few iterations:* after one step $x > y$; then $x \bmod y < x/2$ (if $y \le x/2$ the remainder is $< y \le x/2$; if $y > x/2$ the remainder is $x - y < x/2$). So every two iterations halve both numbers: at most $2\log_2 x + 2$ iterations, i.e. $O(n)$, each a polynomial-time division.
3. **Every CFL is in P (Theorem 7.16):** Convert fixed CFG $G$ to CNF and run **CYK** in $O(n^3)$ time!  
   *CYK:* $\text{table}[i][j]$ = set of variables that generate $w_i \cdots w_j$. Length-1 entries come from rules $A \to a$; for longer substrings, $A \in \text{table}[i][j]$ iff some rule $A \to BC$ and split $i \le m < j$ have $B \in \text{table}[i][m]$ and $C \in \text{table}[m+1][j]$. Accept iff the start variable is in $\text{table}[1][n]$. There are $O(n^2)$ entries, each tried with $O(n)$ splits and a constant number of rules (the grammar is fixed): $O(n^3)$.
4. **$2\text{SAT} \in \text{P}$:** Build the **implication graph** (each clause $(a \lor b)$ adds edges $\neg a \to b$ and $\neg b \to a$), find Strongly Connected Components (Tarjan's algorithm) in $O(|V| + |E|)$ time; satisfiable iff no variable $x$ shares an SCC with $\neg x$!  
   *Code:* `two_sat_solve` in [ch07.rs](../src/ch07.rs) and [ch07.py](../python/ch07.py).

#### Worked example 2 — Euclid and CYK, step by step
*Euclid on $\langle 252, 105 \rangle$:*

| $x$ | $y$ | $x \bmod y$ |
|---|---|---|
| 252 | 105 | 42 |
| 105 | 42 | 21 |
| 42 | 21 | 0 |

$\gcd = 21 \ne 1$, so $\langle 252, 105 \rangle \notin RELPRIME$. Three iterations for 8-bit and 7-bit inputs, as the halving argument predicts.

*CYK* for the CNF grammar $S \to AB \mid AC$, $C \to SB$, $A \to a$, $B \to b$ (it generates $a^n b^n$, $n \ge 1$) on $w = aabb$. Row $L$ lists the entries for substrings of length $L$ starting at positions 1, 2, …:

| length | start 1 | start 2 | start 3 | start 4 |
|---|---|---|---|---|
| 1 | $\{A\}$ | $\{A\}$ | $\{B\}$ | $\{B\}$ |
| 2 | $\emptyset$ | $\{S\}$ ($ab$: $A\,B$) | $\emptyset$ | |
| 3 | $\emptyset$ | $\{C\}$ ($abb$: $S\,B$) | | |
| 4 | $\{S\}$ ($a \cdot abb$: $A\,C$) | | | |

$S \in \text{table}[1][4]$, so $aabb$ is accepted. (Running the same table on $aab$ and $abab$ leaves the top cell without $S$: both rejected.)

*2SAT* for $(x_1 \lor x_2) \land (\neg x_1 \lor x_3) \land (\neg x_2 \lor \neg x_3) \land (\neg x_3 \lor \neg x_1)$: `two_sat_solve(3, [(1, 2), (-1, 3), (-2, -3), (-3, -1)])` returns `[False, True, False]`, and indeed $x_1 = F, x_2 = T, x_3 = F$ satisfies all four clauses. For $(x_1 \lor x_2) \land (x_1 \lor \neg x_2) \land (\neg x_1 \lor x_2) \land (\neg x_1 \lor \neg x_2)$ the graph has paths $x_1 \to x_2 \to \neg x_1$ and $\neg x_1 \to \neg x_2 \to x_1$, so $x_1$ and $\neg x_1$ share an SCC and the function returns `None` (unsatisfiable).

---

## 7.3 The Class NP

### Why this exists and when to use it

- **Problem:** Many problems are easy to check and apparently hard to solve; NP names that shape.
- **Trade-off:** Certificates show *yes* answers only.
- **When:** Ask what a short proof of *yes* looks like. If the natural proof is of *no*, you are probably in coNP.


### Two Equivalent Definitions of NP (Theorem 7.20 — KNOW BOTH!)
1. **Verifier Definition (Def 7.18):** $A \in \text{NP}$ iff there exists a **polynomial-time deterministic verifier** $V$ such that:
   $$A = \{w \mid \exists c \text{ with } |c| \le \text{poly}(|w|) \text{ such that } V \text{ accepts } \langle w, c \rangle\}$$
   Here $c$ is a **certificate (witness)** — a short proof of membership!
2. **Nondeterministic TM Definition:** $\text{NP} = \bigcup_{k \ge 1} \text{NTIME}(n^k)$ — languages decided in polynomial time by a **nondeterministic TM** (guess certificate $c$ in poly time, then run deterministic verifier $V$!).

A verifier's running time is measured in $|w|$ only; since it runs in polynomial time it can read only a polynomial-length part of $c$, which is why certificates are polynomially bounded. Note the asymmetry: for $w \notin A$, *no* certificate makes $V$ accept; nothing is promised about a short proof of non-membership.

**Proof that the definitions agree.**
- *(NTM ⇒ verifier).* Let NTM $N$ decide $A$ in time $n^k$. Define $V$ = "On $\langle w, c \rangle$: treat $c$ as a list of choices (one number in $\{1, \dots, b\}$ per step); simulate $N$ on $w$, using $c_i$ to resolve the $i$-th nondeterministic choice; accept iff this branch accepts." $V$ runs in $O(n^k)$ time, certificates have length $O(n^k)$, and some $c$ makes $V$ accept iff some branch of $N$ accepts iff $w \in A$.
- *(Verifier ⇒ NTM).* Let $V$ run in time $n^k$. Define $N$ = "On $w$: nondeterministically write a string $c$ of length at most $n^k$; run $V$ on $\langle w, c \rangle$; accept iff $V$ accepts." Each branch takes $O(n^k)$ steps, and some branch accepts iff some certificate works. $\square$

**Examples of NP verifiers (implemented in code!):**
- **$CLIQUE$:** Certificate = set of $k$ vertices; verify all $\binom{k}{2}$ edges exist (`verifies_clique`).
- **$VERTEX\text{-}COVER$:** Certificate = set of $k$ vertices; verify every edge has an endpoint in the set (`verifies_vertex_cover`).
- **$HAMPATH$:** Certificate = permutation of $n$ vertices starting at $s$ and ending at $t$; verify all consecutive edges exist (`verifies_hampath`).
- **$SUBSET\text{-}SUM$:** Certificate = subset of numbers; verify sum equals $t$.
  - **HUGE EXAM TRAP:** Why doesn't our $O(n \cdot t)$ DP (`subset_sum_nonnegative`) prove $\text{P} = \text{NP}$? Because the input is encoded in **binary** (length $L \approx \log_2 t$), so $t \approx 2^L$! Thus $O(n \cdot t)$ is **pseudo-polynomial** (exponential in input bit-length $L$)!

Every verifier above checks a certificate of polynomial length in polynomial time: for CLIQUE the certificate is $k \le |V|$ vertex names and the check is $O(k^2)$ adjacency tests; for HAMPATH it is $|V|$ names, checked for distinctness and $|V| - 1$ edges.

### $\text{P}$ vs. $\text{NP}$ and $\text{coNP}$
- Clearly $\text{P} \subseteq \text{NP}$ (ignore certificate, run P decider) and $\text{P} \subseteq \text{coNP}$ ($\text{coNP} = \{\overline{A} \mid A \in \text{NP}\}$).
- Open Millennium Prize questions: Is $\text{P} = \text{NP}$? Is $\text{NP} = \text{coNP}$? (If $\text{P} = \text{NP}$, then $\text{NP} = \text{coNP}$ since P is closed under complement.)
- **Upper bound:** $\text{NP} \subseteq \text{EXPTIME} = \bigcup_k \text{TIME}(2^{n^k})$, by Theorem 7.11 (try all branches / all certificates). Together: $\text{P} \subseteq \text{NP} \subseteq \text{EXPTIME}$, and $\text{P} \ne \text{EXPTIME}$ is known (time hierarchy, Ch. 9), so at least one of the two inclusions is strict — nobody knows which.
- *coNP examples:* $\overline{HAMPATH}$ (no Hamiltonian path), $UNSAT$ / tautology checking. A coNP language has short, checkable *disproofs* of membership.

---

## 7.4 NP-Completeness & The Cook–Levin Theorem

### Why this exists and when to use it

- **Problem:** Thousands of hard problems turn out to be one problem, so failing on yours is not just lack of cleverness.
- **Trade-off:** NP-completeness is worst case and about decision versions.
- **When:** Before optimizing an exponential search, try a reduction from a known NP-complete problem. Reducing your problem *to* SAT proves nothing about hardness, though it may solve it.


### Polynomial-Time Mapping Reducibility ($\le_P$)
$A \le_P B$ if there is a **polynomial-time computable** function $f : \Sigma^* \to \Sigma^*$ such that $w \in A \iff f(w) \in B$.
- **Theorem 7.31:** If $A \le_P B$ and $B \in \text{P}$, then $A \in \text{P}$.  
  *Proof.* Let $f$ run in time $O(n^c)$ and let $B$'s decider run in time $O(n^d)$. On input $w$ of length $n$: compute $f(w)$; since a machine writes at most one symbol per step, $|f(w)| = O(n^c)$. Then run $B$'s decider on $f(w)$: time $O((n^c)^d) = O(n^{cd})$. Total $O(n^c + n^{cd})$, a polynomial, and the answer is correct because $w \in A \iff f(w) \in B$. $\square$
- **Transitivity:** if $A \le_P B$ via $f$ and $B \le_P C$ via $g$, then $A \le_P C$ via $g \circ f$, which is polynomial by the same size argument.
- **NP is closed downward:** if $A \le_P B$ and $B \in \text{NP}$, then $A \in \text{NP}$ (verify $w$ by running $B$'s verifier on $f(w)$).

### Definition of NP-Complete (Def 7.34)
A language $B$ is **NP-complete** if:
1. **$B \in \text{NP}$** (don't forget this step on exams — show a polynomial-time verifier!), AND
2. **$B$ is NP-hard:** every $A \in \text{NP}$ satisfies $A \le_P B$ (in practice, prove $C \le_P B$ for some *already known* NP-complete problem $C$, by transitivity of $\le_P$!).

Two consequences used constantly:
- If some NP-complete $B$ is in P, then $\text{P} = \text{NP}$ (every $A \in \text{NP}$ reduces to $B$; apply Theorem 7.31).
- If $B$ is NP-complete, $B \le_P C$ and $C \in \text{NP}$, then $C$ is NP-complete (transitivity).

**Template for an NP-completeness proof** (every step is graded):
1. *Membership:* describe the certificate, its polynomial length, and the polynomial-time check.
2. *Choice of source:* name a known NP-complete problem $C$ and the direction $C \le_P B$.
3. *Construction:* say exactly how an instance of $C$ becomes an instance of $B$ (including any parameter such as $k$).
4. *Correctness, both directions:* yes-instance $\Rightarrow$ yes-instance, and yes-instance of $B$ $\Rightarrow$ yes-instance of $C$ (or the contrapositive).
5. *Polynomial time:* bound the size of the output and the time to build it.

### Theorem 7.37 (Cook–Levin Theorem): $SAT$ and $3SAT$ are NP-Complete!
Here $SAT = \{\langle \phi \rangle \mid \phi \text{ is a satisfiable Boolean formula}\}$ and $3SAT$ restricts to **3CNF** formulas: ANDs of clauses, each clause an OR of exactly three literals. $SAT \in \text{NP}$: the certificate is a satisfying assignment, checked by evaluating $\phi$ in linear time.

**Proof Blueprint (Tableau Method — Understand the 4 Constraints!):**
Given any $A \in \text{NP}$ decided by NTM $N$ in $n^k$ steps, build a CNF formula $\phi$ simulating an $n^k \times n^k$ **tableau** (grid of cells, where row $i$ is configuration $C_i$ of $N$ on $w$). Boolean variable $x_{i, j, s}$ means "cell $(i, j)$ holds symbol $s$".
$$\phi = \phi_{\text{cell}} \land \phi_{\text{start}} \land \phi_{\text{move}} \land \phi_{\text{accept}}$$
1. **$\phi_{\text{cell}}$:** Every cell $(i, j)$ contains **at least one** and **at most one** symbol.
2. **$\phi_{\text{start}}$:** Row 1 equals the start configuration $\# q_0 w_1 \dots w_n \sqcup \dots \sqcup \#$.
3. **$\phi_{\text{move}}$:** Every $2 \times 3$ window of adjacent cells across rows $i$ and $i+1$ is **legal** according to $\delta$ of $N$! (Why $2 \times 3$? A tape head moves at most 1 cell left or right per step, so legality is completely local!)
4. **$\phi_{\text{accept}}$:** At least one cell in the tableau contains $q_{\text{accept}}$.
- Total size of $\phi$ is $O(n^{2k})$ (polynomial!), and $\phi$ is satisfiable $\iff N$ accepts $w$.
- Converting arbitrary CNF clauses to 3-literal clauses (splitting $(a \lor b \lor c \lor d)$ into $(a \lor b \lor z) \land (\neg z \lor c \lor d)$) gives **$3SAT$ is NP-complete**!

#### The proof in full
*Set-up.* Fix $A \in \text{NP}$ and an NTM $N$ deciding $A$ in time $n^k - 3$ (adjust $k$ so the bound holds; the "$-3$" leaves room for the markers). A configuration is written as a row of $n^k$ cells: $\#$, the tape contents with the state symbol written just left of the head's cell, blanks, $\#$. Let $C = Q \cup \Gamma \cup \{\#\}$ be the cell alphabet. A **tableau** for $N$ on $w$ is an $n^k \times n^k$ grid whose rows are configurations, the first being the start configuration and each next row following from the previous by one move of $N$. If $N$ halts early, the halting configuration is simply repeated in the remaining rows (the legal-window rules allow this). $N$ accepts $w$ iff some tableau contains $q_{\text{accept}}$. The reduction maps $w$ to a formula $\phi$ with variables $x_{i,j,s}$ for $1 \le i, j \le n^k$ and $s \in C$.

*The four parts, written out:*
```text
phi_cell   = AND over (i,j) of [ (OR_{s in C} x[i,j,s])  AND  AND_{s != t} (¬x[i,j,s] OR ¬x[i,j,t]) ]
phi_start  = x[1,1,#] AND x[1,2,q0] AND x[1,3,w1] AND ... AND x[1,n+2,wn]
             AND x[1,n+3,blank] AND ... AND x[1,n^k-1,blank] AND x[1,n^k,#]
phi_accept = OR over (i,j) of x[i,j,q_accept]
phi_move   = AND over 1 <= i < n^k, 1 < j < n^k of  "window (i,j) is legal"
"window (i,j) is legal" = OR over legal 6-tuples (a1..a6) of
             ( x[i,j-1,a1] AND x[i,j,a2] AND x[i,j+1,a3]
               AND x[i+1,j-1,a4] AND x[i+1,j,a5] AND x[i+1,j+1,a6] )
```
A satisfying assignment of $\phi_{\text{cell}}$ is exactly a filling of the grid with one symbol per cell, so it makes sense to speak of "the tableau the assignment describes".

*Why legal windows suffice (the key claim).* If row $i$ is a configuration and every window between rows $i$ and $i+1$ is legal, then row $i+1$ is a configuration that follows from row $i$ in one move. Reason: a cell of row $i+1$ whose $2 \times 3$ neighbourhood contains no state symbol in row $i$ must equal the cell above it (a window that changes a symbol far from the head is illegal). The cells around the state symbol are covered by windows whose upper row contains the state and its neighbours, and legality there means they change exactly as one transition in $\delta$ prescribes (write, move left or right, new state). Overlapping windows agree on shared cells, so they all describe the *same* transition. By induction from $\phi_{\text{start}}$, every row is a configuration reachable from the start, and $\phi_{\text{accept}}$ demands that $q_{\text{accept}}$ appears.

*Correctness.* If $N$ accepts $w$, the tableau of an accepting branch gives a satisfying assignment. If $\phi$ is satisfiable, the assignment describes a tableau that, by the claim, is a valid computation of $N$ on $w$ containing $q_{\text{accept}}$, so $N$ accepts $w$.

*Size (polynomial).* There are $n^{2k}$ cells and $|C|$ symbols, where $|C|$ depends only on $N$, not on $w$:

| Part | Size |
|---|---|
| variables | $n^{2k} \cdot \lvert C \rvert$ |
| $\phi_{\text{cell}}$ | $n^{2k}$ cells $\times$ $(1 + \binom{\lvert C \rvert}{2})$ clauses $= O(n^{2k})$ |
| $\phi_{\text{start}}$ | $n^k$ unit clauses $= O(n^k)$ |
| $\phi_{\text{accept}}$ | one clause with $n^{2k}$ literals $= O(n^{2k})$ |
| $\phi_{\text{move}}$ | $(n^k - 1)(n^k - 2)$ windows, each a formula of constant size $= O(n^{2k})$ |

Writing each variable index takes $O(\log n)$ symbols, so the formula has length $O(n^{2k} \log n)$ and is produced by simple nested loops in polynomial time. $\blacksquare$

*From SAT to 3SAT.* $\phi_{\text{cell}}$, $\phi_{\text{start}}$ and $\phi_{\text{accept}}$ are already in CNF. Each window formula is an OR of ANDs of six literals with a *constant* number of terms (at most $|C|^6$), so the distributive law turns it into an equivalent CNF formula of constant size; hence $\phi_{\text{move}}$ becomes CNF with only a constant-factor blow-up. Finally convert every clause to exactly three literals:
- $(a) \mapsto (a \lor a \lor a)$, $(a \lor b) \mapsto (a \lor a \lor b)$;
- $(a_1 \lor \dots \lor a_\ell)$ with $\ell \ge 4$ $\mapsto (a_1 \lor a_2 \lor z_1) \land (\neg z_1 \lor a_3 \lor z_2) \land \dots \land (\neg z_{\ell-3} \lor a_{\ell-1} \lor a_\ell)$ with fresh variables $z_1, \dots, z_{\ell-3}$.

*Why splitting preserves satisfiability:* if some $a_i$ is true, set $z_j$ true for $j \le i - 2$ and false for $j \ge i - 1$; then every new clause has a true literal. If every $a_i$ is false, the first clause forces $z_1$ true, the next forces $z_2$ true, …, and the last clause $(\neg z_{\ell-3} \lor a_{\ell-1} \lor a_\ell)$ is false. So the original clause is satisfiable (with its old variables) exactly when the chain is. The result is a 3CNF formula, satisfiable iff $\phi$ is, so every NP language reduces to 3SAT. $\blacksquare$

#### Worked example 3 — tableau sizes and windows
*Sizes.* Suppose $N$ runs in $n^2$ steps ($k = 2$), the input has $n = 10$ symbols and $|C| = 12$. The tableau is $100 \times 100 = 10{,}000$ cells; there are $120{,}000$ variables; $\phi_{\text{cell}}$ has $10{,}000 \times (1 + 66) = 670{,}000$ clauses; $\phi_{\text{start}}$ has $100$ unit clauses; $\phi_{\text{accept}}$ is one clause of $10{,}000$ literals; and $\phi_{\text{move}}$ constrains $99 \times 98 = 9{,}702$ windows. Large, but a fixed polynomial in $n$.

*Windows.* Take an NTM with $\delta(q_1, a) = \{(q_1, b, R)\}$ and $\delta(q_1, b) = \{(q_2, c, L), (q_2, a, R)\}$. Write a window as top row / bottom row:

| Top | Bottom | Legal? | Reason |
|---|---|---|---|
| a q1 b | q2 a c | yes | in $q_1$ reading $b$: write $c$, move left |
| a q1 b | a a q2 | yes | the other choice: write $a$, move right |
| q1 a b | b q1 b | yes | in $q_1$ reading $a$: write $b$, move right |
| a a a | a a a | yes | head elsewhere, nothing changes |
| a b a | a b q2 | yes | head just right of the window moved left into it |
| a b a | a c a | **no** | a symbol changed with no head nearby |
| q1 a b | q1 b b | **no** | $\delta(q_1, a)$ moves right, not "stay" |
| b b b | q1 b q2 | **no** | two state symbols cannot appear this close in one configuration |

---

## 7.5 Additional NP-Complete Problems (The Classic Reduction Web!)

### Why this exists and when to use it

- **Problem:** Real problems rarely look like formulas; gadgets carry hardness to graphs and numbers.
- **Trade-off:** Gadget proofs are fiddly and both directions must be shown.
- **When:** Pick the source closest in shape. Then respond with a solver, an approximation, a special case, or honest exponential search.


Learn this reduction tree — almost every final exam asks you to reproduce or adapt one of these!

```text
SAT ──► 3SAT ──┬──► CLIQUE ──► VERTEX-COVER
               ├──► HAMPATH ──► UHAMPATH
               └──► SUBSET-SUM
```

1. **$3SAT \le_P CLIQUE$ (Thm 7.32):**  
   Each of the $k$ clauses becomes a group of 3 vertices (one per literal). Connect every pair of vertices in **different** groups EXCEPT contradictory literals ($x_i$ and $\neg x_i$).  
   $\phi$ is satisfiable $\iff G$ has a $k$-clique!  
   *Code:* `three_sat_to_clique` in [ch05.rs](../src/ch05.rs) and [ch05.py](../python/ch05.py).  
   *Proof.* ($\Rightarrow$) Fix a satisfying assignment and choose one true literal in each clause. The $k$ chosen vertices lie in different groups, and no two are contradictory (both are true), so every pair is joined: a $k$-clique. ($\Leftarrow$) Vertices in the same group are never joined, so a $k$-clique has exactly one vertex per group. No two of its literals are contradictory, so we can set all of them true at once (other variables arbitrary); then each clause contains a true literal. The graph has $3k$ vertices and $O(k^2)$ edges, built in polynomial time. $\blacksquare$
2. **$CLIQUE \le_P VERTEX\text{-}COVER$ (via Complement Graph):**  
   $S$ is a $k$-clique in $G$ $\iff$ $S$ is an independent set of size $k$ in $\overline{G}$ $\iff$ $V \setminus S$ is a **vertex cover of size $|V| - k$ in $\overline{G}$**!  
   *Code:* `clique_to_vertex_cover` in [ch07.rs](../src/ch07.rs) and [ch07.py](../python/ch07.py).  
   *Why the last step holds:* $S$ is independent iff no edge has both ends in $S$ iff every edge has at least one end in $V \setminus S$. Computing $\overline{G}$ takes $O(|V|^2)$ time. ($VERTEX\text{-}COVER = \{\langle G, k \rangle \mid G \text{ has a vertex cover of at most } k \text{ vertices}\}$; "at most" and "exactly" are interchangeable here because a cover stays a cover when vertices are added.)
3. **$3SAT \le_P SUBSET\text{-}SUM$ (Thm 7.56):**  
   Create a table of base-10 integers with $l$ variable columns and $k$ clause columns (no carries because each column sums to $\le 6 < 10$!).
   - For each variable $x_i$, add $y_i$ (1 in col $i$, and 1 in each clause col where $x_i$ appears) and $z_i$ (1 in col $i$, and 1 in each clause col where $\neg x_i$ appears).
   - For each clause $c_j$, add two slack numbers $g_j = h_j = 1$ in col $c_j$.
   - Target $t$: `1` in every variable column (forces picking *either* $y_i$ or $z_i$, never both!) and `3` in every clause column (achievable using slack $\in \{0, 1, 2\}$ iff at least 1 true literal hits $c_j$!).  
   *Code:* `three_sat_to_subset_sum` in [ch07.rs](../src/ch07.rs) and [ch07.py](../python/ch07.py).  
   *Proof.* ($\Rightarrow$) Given a satisfying assignment, take $y_i$ if $x_i$ is true and $z_i$ otherwise. Each variable column then sums to 1; each clause column sums to the number of true literals in that clause, between 1 and 3; add 2, 1 or 0 of that clause's slack numbers to reach 3. ($\Leftarrow$) No column can produce a carry, so the target must be met digit by digit. A variable column contains 1s only in $y_i$ and $z_i$, so exactly one of them is chosen: this defines an assignment. A clause column reaches 3 while the slacks give at most 2, so at least one chosen $y_i$/$z_i$ contributes there, i.e. some literal of the clause is true. The numbers have $l + k$ digits and there are $2l + 2k$ of them: polynomial. $\blacksquare$
4. **$3SAT \le_P HAMPATH$ (Thm 7.46):**  
   Build a diamond chain gadget for each variable $x_i$ (traverse left-to-right = True, right-to-left = False) and a clause node $c_j$ that can be detoured into iff a literal in $c_j$ is traversed in the satisfying direction.  
   *More detail.* Each variable gadget is a diamond: a top vertex, a bottom vertex, and between them a horizontal row of vertices joined by edges in both directions, which the path can sweep either left-to-right or right-to-left. The row contains, for each clause $c_j$, a pair of adjacent vertices, with separator vertices between pairs. The bottom vertex of diamond $i$ is the top vertex of diamond $i+1$; $s$ is the top of the first diamond and $t$ the bottom of the last. If $x_i$ occurs in $c_j$, add edges from the left vertex of pair $j$ in row $i$ to $c_j$ and from $c_j$ back to the right vertex (a detour usable only when sweeping left-to-right); if $\neg x_i$ occurs, add the edges the other way round (usable only right-to-left).  
   *Correctness idea.* ($\Rightarrow$) Sweep row $i$ in the direction of $x_i$'s value and, for each clause, detour once through $c_j$ from one row whose literal is true. ($\Leftarrow$) The separators force any Hamiltonian path to return from $c_j$ to the *same* row it left (otherwise some row vertex is stranded), so the path sweeps each row in one direction; read the assignment from the directions; each $c_j$ is visited, via a row whose direction makes its literal true.
5. **$HAMPATH \le_P UHAMPATH$ (undirected version).** Replace each vertex $u$ other than $s, t$ by a path $u_{\text{in}} - u_{\text{mid}} - u_{\text{out}}$; keep only $s_{\text{out}}$ and $t_{\text{in}}$; turn each directed edge $(u, v)$ into the undirected edge $u_{\text{out}} - v_{\text{in}}$. Because each $u_{\text{mid}}$ has degree 2, a Hamiltonian path must pass $in \to mid \to out$ in a fixed order, which recovers a directed path.

#### Worked example 4 — one formula, three reductions
Let
$$\phi = (x_1 \lor x_2 \lor \neg x_3) \land (\neg x_1 \lor x_2 \lor x_3) \land (\neg x_1 \lor \neg x_2 \lor \neg x_3).$$
Brute force over the 8 assignments finds 5 satisfying ones, among them $x_1 = T, x_2 = T, x_3 = F$, which we use throughout.

**(a) CLIQUE.** Vertices $0..8$: group 1 = $\{0{:}\,x_1,\; 1{:}\,x_2,\; 2{:}\,\neg x_3\}$, group 2 = $\{3{:}\,\neg x_1,\; 4{:}\,x_2,\; 5{:}\,x_3\}$, group 3 = $\{6{:}\,\neg x_1,\; 7{:}\,\neg x_2,\; 8{:}\,\neg x_3\}$. Of the $3 \cdot 9 = 27$ cross-group pairs, 6 are contradictory and get no edge: $(0,3), (0,6), (1,7), (2,5), (4,7), (5,8)$. So $G$ has 21 edges and $k = 3$. The assignment $T, T, F$ makes $x_1$ true in clause 1, $x_2$ true in clause 2 and $\neg x_3$ true in clause 3: vertices $\{0, 4, 8\}$, pairwise non-contradictory, hence a triangle. Running `three_sat_to_clique` on the clause list `[(1, 2, -3), (-1, 2, 3), (-1, -2, -3)]` gives exactly 9 vertices, 21 edges and $k = 3$, and `verifies_clique` accepts $\{0, 4, 8\}$. (The graph has 12 triangles in all; each corresponds to a consistent choice of one true literal per clause.)

**(b) VERTEX-COVER, directly from 3SAT** (companion construction, standard). For each variable, an edge between vertices $x_i$ and $\neg x_i$; for each clause, a triangle of three new vertices labelled with its literals; join each triangle vertex to the variable vertex with the same label. Set $k = l + 2m$ ($l$ variables, $m$ clauses).
- *Here:* $2 \cdot 3 + 3 \cdot 3 = 15$ vertices, $3 + 9 + 9 = 21$ edges, $k = 3 + 6 = 9$.
- *Cover from the assignment:* the true literal vertices $x_1, x_2, \neg x_3$ (3 vertices), plus in each triangle the two vertices *other than* one true literal (clause 1 drops $x_1$, clause 2 drops $x_2$, clause 3 drops $\neg x_3$): $3 + 2 + 2 + 2 = 9$ vertices. The dropped triangle vertex's connecting edge is covered by its true literal vertex; all other edges have a chosen end. A brute-force check confirms this is a cover and that no cover with 8 vertices exists.
- *Proof of correctness.* ($\Rightarrow$) as just shown, in general. ($\Leftarrow$) Any cover needs at least one vertex per variable edge and at least two per triangle, so a cover of size $l + 2m$ has exactly one and exactly two. Set true the literal chosen on each variable edge. In each triangle the unchosen vertex's connecting edge must be covered at the variable end, so that literal is true: every clause is satisfied. Sanity check on an unsatisfiable input: $(x_1 \lor x_1 \lor x_1) \land (\neg x_1 \lor \neg x_1 \lor \neg x_1)$ gives 8 vertices, $k = 5$, and the minimum cover has 6 vertices, as the theorem predicts.

**(c) SUBSET-SUM.** Columns $x_1\, x_2\, x_3 \mid c_1\, c_2\, c_3$:

| number | $x_1$ | $x_2$ | $x_3$ | $c_1$ | $c_2$ | $c_3$ | value |
|---|---|---|---|---|---|---|---|
| $y_1$ | 1 | 0 | 0 | 1 | 0 | 0 | 100100 |
| $z_1$ | 1 | 0 | 0 | 0 | 1 | 1 | 100011 |
| $y_2$ | 0 | 1 | 0 | 1 | 1 | 0 | 10110 |
| $z_2$ | 0 | 1 | 0 | 0 | 0 | 1 | 10001 |
| $y_3$ | 0 | 0 | 1 | 0 | 1 | 0 | 1010 |
| $z_3$ | 0 | 0 | 1 | 1 | 0 | 1 | 1101 |
| $g_1, h_1$ | 0 | 0 | 0 | 1 | 0 | 0 | 100 each |
| $g_2, h_2$ | 0 | 0 | 0 | 0 | 1 | 0 | 10 each |
| $g_3, h_3$ | 0 | 0 | 0 | 0 | 0 | 1 | 1 each |
| target $t$ | 1 | 1 | 1 | 3 | 3 | 3 | 111333 |

For $T, T, F$ pick $y_1 + y_2 + z_3 = 100100 + 10110 + 1101 = 111311$: clause digits $3, 1, 1$ (clause 1 has three true literals, the others one each). Add $g_2 + h_2 + g_3 + h_3 = 22$ to reach $111333$. The repo function `three_sat_to_subset_sum(3, [(1, 2, -3), (-1, 2, 3), (-1, -2, -3)])` produces exactly these twelve numbers and this target, and `subset_sum_nonnegative` confirms a subset exists. On the unsatisfiable $(x_1 \lor x_1 \lor x_1) \land (\neg x_1 \lor \neg x_1 \lor \neg x_1)$ it reports no subset.

```python
# Run from the repo root (uses the repo modules read-only).
import sys; sys.path.insert(0, ".")
from python.ch05 import three_sat_to_clique
from python.ch07 import three_sat_to_subset_sum, subset_sum_nonnegative, verifies_clique

phi = [(1, 2, -3), (-1, 2, 3), (-1, -2, -3)]
n, edges, k = three_sat_to_clique(phi)
print(n, len(edges), k, verifies_clique(n, edges, [0, 4, 8], k))   # 9 21 3 True
nums, t = three_sat_to_subset_sum(3, phi)
print(nums, t, subset_sum_nonnegative(nums, t))                    # [...] 111333 True
```

---

## Exam traps (whole chapter)
1. **Backwards reductions.** To show $B$ is NP-hard, reduce a known NP-complete problem *to* $B$. Reducing $B$ to SAT only shows $B \in \text{NP}$.
2. **Forgetting membership.** NP-hard is not NP-complete; you must also give the verifier.
3. **Unary thinking.** An algorithm polynomial in the *value* of a number (SUBSET-SUM DP, trial division) is usually exponential in the input *length*.
4. **Exponential reductions.** The reduction itself must run in polynomial time; a "reduction" that tries all assignments is not allowed.
5. **One direction only.** Correctness needs both "yes maps to yes" and "no maps to no" (equivalently, yes-instance of the target implies yes-instance of the source).
6. **Cook–Levin details.** The tableau is $n^k \times n^k$ (time bounds both height and width); windows are $2 \times 3$; $\phi_{\text{accept}}$ needs $q_{\text{accept}}$ *somewhere*, not in the last row (unless halting rows repeat); the formula size is polynomial because $|C|$ is a constant.
7. **"NP = not polynomial".** NP means *nondeterministic* polynomial time. Every problem in P is in NP.
8. **Unproven claims.** Do not assert $\text{P} \ne \text{NP}$ or that NP-complete problems "cannot" be solved in polynomial time; say "no polynomial algorithm is known, and one would imply P = NP".

## Chapter 7 cheat sheet

| Fact | Statement | One-line reason |
|---|---|---|
| Thm 7.8 | $k$-tape $t(n)$ ⇒ 1-tape $O(t(n)^2)$ | $O(t)$ work per simulated step |
| Thm 7.11 | NTM $t(n)$ ⇒ DTM $2^{O(t(n))}$ | search a tree with $\le b^{t(n)}$ leaves |
| P | $\bigcup_k \text{TIME}(n^k)$ | model-independent |
| PATH, RELPRIME, CFLs, 2SAT | in P | marking; Euclid halves; CYK $O(n^3)$; SCCs |
| Thm 7.20 | verifier ⇔ NTM | certificate = branch choices |
| Inclusions | $\text{P} \subseteq \text{NP} \subseteq \text{EXPTIME}$ | Thm 7.11 |
| Thm 7.31 | $A \le_P B \in \text{P}$ ⇒ $A \in \text{P}$ | $\lvert f(w) \rvert$ is polynomial |
| NP-complete | in NP and NP-hard | reduce *from* a known one |
| Cook–Levin | SAT, 3SAT NP-complete | tableau, $\phi_{\text{cell}} \land \phi_{\text{start}} \land \phi_{\text{move}} \land \phi_{\text{accept}}$, size $O(n^{2k})$ |
| 3SAT → CLIQUE | groups of 3, no contradictory edges, $k$ = #clauses | one true literal per clause |
| 3SAT → VC | variable edges + clause triangles, $k = l + 2m$ | 1 per edge, 2 per triangle |
| CLIQUE → VC | $\langle \overline{G}, \lvert V \rvert - k \rangle$ | complement of independent set is a cover |
| 3SAT → SUBSET-SUM | digits: 1 per variable column, 3 per clause column | no carries |

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Encode Sudoku as CNF and solve it." Predict the number of variables and clauses.
2. "Time brute force and dynamic-programming subset sum as n grows and as the numbers grow." Predict which parameter hurts which.
3. "My scheduling problem reduces to 3SAT, so it is NP-hard. Right?" Predict the answer.

## Practice Exam Questions (with Solution Outlines)

1. **Q:** Prove $INDEPENDENT\text{-}SET = \{\langle G, k \rangle \mid G \text{ has } k \text{ pairwise non-adjacent vertices}\}$ is NP-complete.  
   *Outline:* (1) In NP: certificate = $k$ vertices; check no edge between any pair in $O(k^2)$ time. (2) NP-hard: reduce $CLIQUE \le_P INDEPENDENT\text{-}SET$ via $f(\langle G, k \rangle) = \langle \overline{G}, k \rangle$ (poly time).  
   **Solution.** *Membership:* the certificate is a list of $k$ distinct vertices; the verifier checks distinctness and that none of the $\binom{k}{2}$ pairs is an edge — $O(k^2)$ adjacency lookups, polynomial in $|\langle G \rangle|$. *Hardness:* CLIQUE is NP-complete (Theorem 7.32 with Cook–Levin). Define $f(\langle G, k \rangle) = \langle \overline{G}, k \rangle$, where $\overline{G}$ has the same vertices and an edge exactly where $G$ has none. *Correctness:* a set $S$ is a clique in $G$ iff every pair in $S$ is an edge of $G$ iff no pair in $S$ is an edge of $\overline{G}$ iff $S$ is independent in $\overline{G}$; so $G$ has a $k$-clique iff $\overline{G}$ has an independent set of size $k$. *Time:* building $\overline{G}$ takes $O(|V|^2)$. Hence INDEPENDENT-SET is NP-complete. $\blacksquare$

2. **Q:** Why does the reduction $3SAT \le_P 2SAT$ fail?  
   *Outline:* Because $2SAT \in \text{P}$ (solvable via Tarjan's SCC on the implication graph), so if $3SAT \le_P 2SAT$ existed, it would prove $\text{P} = \text{NP}$!  
   **Solution.** Precisely: no such reduction is *known*, and finding one would settle P vs NP. If $f$ were a polynomial-time reduction from 3SAT to 2SAT, then since $2SAT \in \text{P}$, Theorem 7.31 gives $3SAT \in \text{P}$, and since 3SAT is NP-complete, every NP language would be in P. Natural attempts fail concretely. For example, replacing each clause $(a \lor b \lor c)$ by $(a \lor b) \land (b \lor c) \land (a \lor c)$ demands *two* true literals per clause: the satisfiable formula $(x \lor y \lor z) \land (\neg x \lor \neg y \lor \neg y) \land (\neg y \lor \neg z \lor \neg z) \land (\neg x \lor \neg z \lor \neg z)$ (exactly one of $x, y, z$ true) becomes unsatisfiable: the replacements of the other clauses contain $(\neg y \lor \neg y)$ and $(\neg z \lor \neg z)$, forcing $y$ and $z$ false, and then the clause $(y \lor z)$ from the first replacement fails. (A brute-force check confirms 3 satisfying assignments before the replacement and none after.)

3. **Q:** Suppose you prove $A \le_P B$ where $B$ is NP-complete. Does that prove $A$ is NP-complete?  
   *Outline:* **NO!** That only proves $A \in \text{NP}$ (if $B \in \text{NP}$). To prove $A$ is NP-hard, you must reduce **FROM** an NP-complete problem **TO** $A$: $B \le_P A$!  
   **Solution.** $A \le_P B$ says "$A$ is no harder than $B$". Since $B \in \text{NP}$ and NP is closed under $\le_P$ (run $B$'s verifier on $f(w)$), we learn $A \in \text{NP}$, nothing more. Counterexample: $A = \{0\}$ is in P and $A \le_P SAT$ (map $0$ to a satisfiable formula and everything else to an unsatisfiable one), but $A$ is NP-complete only if $\text{P} = \text{NP}$. To show hardness one needs $C \le_P A$ for an NP-complete $C$.

4. **Q:** Decide and justify: (a) $3n^3 + 5n\log_2 n + 7 = O(n^3)$; (b) $n^2 = o(n^2)$; (c) $2^{n+1} = O(2^n)$; (d) $4^n = O(2^n)$; (e) is $n^{\log_2 n}$ polynomially bounded?  
   **Solution.** (a) True: for $n \ge 1$, $n \log_2 n \le n^3$ and $7 \le 7n^3$, so the sum is at most $(3 + 5 + 7)n^3 = 15n^3$; take $c = 15$, $n_0 = 1$. (b) False: $n^2/n^2 = 1 \not\to 0$. (c) True: $2^{n+1} = 2 \cdot 2^n$, take $c = 2$. (d) False: $4^n / 2^n = 2^n$ is unbounded, so no constant $c$ works. (e) No: $n^{\log_2 n} = 2^{(\log_2 n)^2}$, and for any constant $c$, $(\log_2 n)^2 > c \log_2 n$ once $\log_2 n > c$, so it eventually exceeds $n^c$. It is still smaller than $2^{n^\delta}$ for every $\delta > 0$ ("quasi-polynomial").

5. **Q:** $SQUARE = \{\langle m \rangle \mid m \text{ is a perfect square}\}$ with $m$ in binary. A student's algorithm tries $j = 0, 1, \dots, m$ and checks $j^2 = m$. Is it polynomial? Give a polynomial algorithm.  
   **Solution.** The input length is $L \approx \log_2 m$, and the loop may run $\sqrt{m} \approx 2^{L/2}$ times (it can stop once $j^2 > m$): exponential in $L$. Polynomial algorithm: binary search for $j$ in $[0, m]$: keep $lo = 0$, $hi = m$; while $lo \le hi$, let $mid = \lfloor (lo + hi)/2 \rfloor$; if $mid^2 = m$ accept, if $mid^2 < m$ set $lo = mid + 1$, else $hi = mid - 1$; reject when the interval is empty. The interval halves each round, so there are $O(L)$ rounds; each squares an $O(L)$-bit number in $O(L^2)$ time. Total $O(L^3)$, so $SQUARE \in \text{P}$.

6. **Q:** An NTM $N$ decides $A$ in time $n^3$ and has cell alphabet size $|C| = 16$. For an input of length $n = 5$, how large is the Cook–Levin tableau, how many variables are there, and how many clauses do $\phi_{\text{cell}}$, $\phi_{\text{start}}$ and $\phi_{\text{accept}}$ have? How many windows does $\phi_{\text{move}}$ constrain?  
   **Solution.** $n^k = 5^3 = 125$, so the tableau is $125 \times 125 = 15{,}625$ cells. Variables: $15{,}625 \times 16 = 250{,}000$. $\phi_{\text{cell}}$: per cell one "at least one" clause and $\binom{16}{2} = 120$ "at most one" clauses, so $121 \times 15{,}625 = 1{,}890{,}625$ clauses. $\phi_{\text{start}}$: 125 unit clauses (one per cell of row 1). $\phi_{\text{accept}}$: a single clause with $15{,}625$ literals. Windows: $(125 - 1)(125 - 2) = 124 \times 123 = 15{,}252$. All are $O(n^{2k}) = O(n^6)$ — polynomial, as the proof requires.

7. **Q:** Convert to 3CNF and check equisatisfiability on one assignment: $(x_1 \lor \neg x_2 \lor x_3 \lor x_4 \lor \neg x_5) \land (x_1)$.  
   **Solution.** The 5-literal clause ($\ell = 5$) needs $\ell - 3 = 2$ fresh variables: $(x_1 \lor \neg x_2 \lor z_1) \land (\neg z_1 \lor x_3 \lor z_2) \land (\neg z_2 \lor x_4 \lor \neg x_5)$. The unit clause becomes $(x_1 \lor x_1 \lor x_1)$. *Check on the long clause alone:* suppose $x_4$ is its only true literal ($x_1 = F, x_2 = T, x_3 = F, x_4 = T, x_5 = T$), so $i = 4$. The rule sets $z_j$ true for $j \le i - 2 = 2$: $z_1 = z_2 = T$. Then clause 1 is true via $z_1$, clause 2 via $z_2$, clause 3 via $x_4$. If instead $x_1$ were the only true literal ($i = 1$), set $z_1 = z_2 = F$: clause 1 via $x_1$, clauses 2 and 3 via $\neg z_1$ and $\neg z_2$. If all five literals are false, clause 1 forces $z_1 = T$, clause 2 then forces $z_2 = T$, and clause 3 is false — so the chain is satisfiable exactly when the original clause is. For the whole formula, the unit clause additionally forces $x_1 = T$ in both versions.

8. **Q:** Let $HITTING\text{-}SET = \{\langle S, C_1, \dots, C_m, k \rangle \mid \text{some } H \subseteq S \text{ with } |H| \le k \text{ meets every } C_i\}$. Prove it is NP-complete.  
   **Solution.** *Membership:* the certificate is $H$; check $|H| \le k$ and, for each $C_i$, that $H \cap C_i \ne \emptyset$ — polynomial in the input size. *Hardness:* reduce from VERTEX-COVER. Given $\langle G, k \rangle$ with $G = (V, E)$, output $S = V$, one set $C_e = \{u, v\}$ for each edge $e = \{u, v\}$, and the same $k$. *Correctness:* $H \subseteq V$ meets every $C_e$ iff every edge has an endpoint in $H$ iff $H$ is a vertex cover; so a cover of size $\le k$ exists iff a hitting set of size $\le k$ exists. *Time:* $O(|V| + |E|)$ to write the output. Since VERTEX-COVER is NP-complete, so is HITTING-SET. $\blacksquare$

9. **Q:** Let $4SAT$ be the satisfiable CNF formulas with exactly four literals per clause. Prove $4SAT$ is NP-complete.  
   **Solution.** *Membership:* a satisfying assignment is checked in linear time. *Hardness:* reduce from 3SAT. Replace each clause $c_j = (a \lor b \lor c)$ by $(a \lor b \lor c \lor y_j) \land (a \lor b \lor c \lor \neg y_j)$ with a fresh variable $y_j$. *Correctness:* if an assignment satisfies $c_j$, both new clauses are true whatever $y_j$ is. If an assignment of the new formula satisfies both new clauses but made $a, b, c$ all false, then $y_j$ and $\neg y_j$ would both be true — impossible; so $c_j$ is satisfied. Hence the 4CNF formula is satisfiable iff $\phi$ is. *Time:* the output has $2m$ clauses and $m$ new variables: linear. $\blacksquare$

10. **Q:** Let $UNSAT = \{\langle \phi \rangle \mid \phi \text{ is an unsatisfiable Boolean formula}\}$. Show $UNSAT \in \text{coNP}$, and show that if $UNSAT \in \text{NP}$ then $\text{NP} = \text{coNP}$.  
    **Solution.** $\overline{UNSAT}$ consists of the satisfiable formulas together with strings that are not formulas; it is in NP (a certificate is a satisfying assignment, and malformed strings are recognized in polynomial time without one). So $UNSAT \in \text{coNP}$. Now assume $UNSAT \in \text{NP}$. Take any $A \in \text{coNP}$; then $\overline{A} \in \text{NP}$, so $\overline{A} \le_P SAT$ via some $f$ (Cook–Levin). The same $f$ satisfies $w \in A \iff f(w) \notin SAT$; we may assume $f$ always outputs a well-formed formula (a malformed output means $w \in A$, so replace it by the fixed unsatisfiable formula $(x \land \neg x)$), so $w \in A \iff f(w) \in UNSAT$. As NP is closed under $\le_P$, $A \in \text{NP}$. So $\text{coNP} \subseteq \text{NP}$. For the other inclusion: if $L \in \text{NP}$ then $\overline{L} \in \text{coNP} \subseteq \text{NP}$, so $L \in \text{coNP}$. Hence $\text{NP} = \text{coNP}$. $\blacksquare$

11. **Q:** Run Euclid's algorithm on $\langle 89, 55 \rangle$, decide membership in $RELPRIME$, and explain why consecutive Fibonacci numbers are the slowest case for their size.  
    **Solution.** Remainders: $89 \bmod 55 = 34$, $55 \bmod 34 = 21$, $34 \bmod 21 = 13$, $21 \bmod 13 = 8$, $13 \bmod 8 = 5$, $8 \bmod 5 = 3$, $5 \bmod 3 = 2$, $3 \bmod 2 = 1$, $2 \bmod 1 = 0$: nine divisions, $\gcd = 1$, so $\langle 89, 55 \rangle \in RELPRIME$. Each quotient is 1, so each remainder is the difference $F_{k+1} - F_k = F_{k-1}$: the numbers shrink as slowly as possible (one step down the Fibonacci sequence per division). Since $F_k$ grows like $\varphi^k$ with $\varphi \approx 1.618$, even this worst case uses only about $\log_\varphi x \approx 1.44 \log_2 x$ divisions — linear in the bit length, consistent with the $2\log_2 x + 2$ bound.
