# Chapter 8 — Space Complexity

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch08.rs](../src/ch08.rs) (Rust) · [python/ch08.py](../python/ch08.py) (Python)

> **Big Picture:** Unlike time, **memory (space) is reusable**. You can erase a work tape and use the same cells over and over. This single physical fact makes space complexity behave very differently from time complexity:
> - **Savitch's Theorem:** Nondeterminism only costs a **quadratic** factor in space ($\text{PSPACE} = \text{NPSPACE}$), not an exponential one.
> - **Immerman–Szelepcsényi Theorem:** Nondeterministic space *is* closed under complement ($\text{NL} = \text{coNL}$).
> - **Completeness:** $TQBF$ (and two-player games such as Generalized Geography) are PSPACE-complete; $PATH$ is NL-complete.

## Learning Outcomes

After this chapter you should be able to:
1. Define deterministic and nondeterministic space complexity, including the read-only-input model used for sublinear space, and count the configurations of a space-bounded machine.
2. State and prove Savitch's theorem, including the recursion-depth and bits-per-frame accounting, and derive $\text{PSPACE} = \text{NPSPACE}$.
3. Decide $TQBF$ in polynomial space and prove it PSPACE-hard with the "one recursive copy" quantifier trick; relate $TQBF$ to two-player games and reduce $FORMULA\text{-}GAME$ to Generalized Geography.
4. Write log-space algorithms and log-space reductions, prove that $\le_L$ composes, and prove $PATH$ is NL-complete.
5. Run the Immerman–Szelepcsényi inductive-counting algorithm on a small graph and explain why no accepting branch can miscount.
6. Place L, NL, P, NP, PSPACE, EXPTIME in the inclusion chain and say which separations are known.

---

## 8.1 Space Complexity & Savitch's Theorem

### Why this exists and when to use it

- **Problem:** Exploring all nondeterministic choices seems to need exponential memory.
- **Trade-off:** Savitch saves memory by recomputing, at a large cost in time.
- **When:** Use the recompute idea when memory is the binding limit. If memory is plentiful, breadth-first search is far faster.


### Formal Definitions (Sipser Def 8.1–8.2)
- Let $M$ be a **deterministic** TM that halts on every input. Its **space complexity** is the function $f : \mathbb{N} \to \mathbb{N}$ where $f(n)$ is the maximum number of tape cells $M$ scans on any input of length $n$.
- Let $N$ be a **nondeterministic** TM all of whose branches halt on every input. Its space complexity $f(n)$ is the maximum number of cells scanned on **any branch** of its computation, over all inputs of length $n$.
- $\text{SPACE}(f(n))$: languages decided by a deterministic TM scanning at most $O(f(n))$ tape cells.
- $\text{NSPACE}(f(n))$: languages decided by a nondeterministic TM scanning at most $O(f(n))$ cells on every branch.
- **Configuration count bound:** A TM using $f(n)$ space has at most $2^{O(f(n))}$ distinct configurations (assuming $f(n) \ge \log n$). Therefore, any halting $f(n)$-space TM runs in at most $2^{O(f(n))}$ time.

**Deriving the configuration bound.** A configuration of a single-tape TM is (state, head position, tape contents). With $q$ states, a tape alphabet $\Gamma$ of size $g$, and $f(n)$ usable cells:
$$\#\text{configs} \le q \cdot f(n) \cdot g^{f(n)} = 2^{\log_2 q + \log_2 f(n) + f(n)\log_2 g} = 2^{O(f(n))}.$$
A deterministic decider never repeats a configuration (if it did, it would loop forever), so its running time is at most the number of configurations. In the two-tape model of §8.4 the configuration also records the input-head position ($\le n+2$ choices, counting endmarkers), giving $q\,(n+2)\,f(n)\,g^{f(n)}$. That is still $2^{O(f(n))}$ precisely when $f(n) \ge \log_2 n$, because then $n = 2^{\log_2 n} \le 2^{f(n)}$.

**Worked example (counting).** A log-space machine has $q = 6$ states, binary work alphabet ($g = 2$), and uses $f(n) = 2\log_2 n$ work cells. For $n = 1024$: $f = 20$, and ignoring the two endmarker positions the count is
$$6 \cdot 1024 \cdot 20 \cdot 2^{20} = 120 \cdot 1024^3 \approx 1.29 \times 10^{11}.$$
In general it is $6 \cdot n \cdot 2\log_2 n \cdot n^2 = 12\, n^3 \log_2 n$: **polynomial** in $n$. That one calculation is why $\text{NL} \subseteq \text{P}$ (Corollary 8.26 below).

**A space-efficient algorithm (companion example).** $CLIQUE \in \text{SPACE}(n)$: loop through all $2^{|V|}$ subsets of vertices, writing the current subset as a $|V|$-bit mask; for each, check that it has $k$ members and that every pair is joined by an edge (two $O(\log n)$-bit pointers). The same $|V|$ cells are overwritten for the next subset. Exponential *time*, linear *space* — the typical shape of a PSPACE algorithm for an NP problem.

**How time and space relate.** $\text{TIME}(t) \subseteq \text{SPACE}(t)$ (in $t$ steps a head visits at most $t+1$ cells); $\text{SPACE}(f) \subseteq \text{TIME}(2^{O(f)})$ for $f \ge \log n$ (configuration bound); and $\text{NTIME}(t) \subseteq \text{SPACE}(t)$ (try every length-$t$ sequence of nondeterministic choices, reusing the simulation tape).

### Theorem 8.5 (Savitch's Theorem — a frequent exam topic)
For any function $f : \mathbb{N} \to \mathbb{R}^+$ with $f(n) \ge n$ (in fact even $f(n) \ge \log n$, see below):
$$\text{NSPACE}(f(n)) \subseteq \text{SPACE}\bigl(f(n)^2\bigr)$$

**Proof Blueprint (`CAN-YIELD` Divide-and-Conquer):**
Given NTM $N$ using $f(n)$ space, we want to test if $c_{\text{start}}$ can reach $c_{\text{accept}}$ in at most $t = 2^{d f(n)}$ steps. Define recursive procedure $\text{CANYIELD}(c_1, c_2, t)$:
1. If $t = 1$: accept iff $c_1 = c_2$ or $c_1$ directly yields $c_2$ in 1 step of $N$.
2. If $t > 1$: loop over **every** possible midpoint configuration $c_m$ of size $f(n)$:
   - Recursively test $\text{CANYIELD}(c_1, c_m, \lfloor t/2 \rfloor)$.
   - **Reuse the same stack space.** If true, recursively test $\text{CANYIELD}(c_m, c_2, \lceil t/2 \rceil)$.
   - If both return true, accept.
   - If no midpoint works, reject.
3. **Space analysis:** Recursion depth is $\log_2(2^{d f(n)}) = O(f(n))$. Each stack frame stores one configuration $c_m$ of size $O(f(n))$. Total space = $O(f(n)) \times O(f(n)) = O(f(n)^2)$. $\blacksquare$

**Full proof.**
1. *Normalise $N$.* Modify $N$ so that before accepting it erases its tape and moves its head to the left end. Now there is exactly one accepting configuration $c_{\text{accept}}$, and $c_{\text{start}} = q_0 w$.
2. *Path-length bound.* Every configuration of $N$ on $w$ fits in $f(n)$ cells, so there are at most $2^{d f(n)}$ of them for a constant $d$ depending on $N$. If $N$ accepts $w$, a **shortest** accepting branch repeats no configuration, so it has at most $2^{d f(n)}$ steps. Hence $w \in L(N) \iff \text{CANYIELD}(c_{\text{start}}, c_{\text{accept}}, 2^{d f(n)})$ accepts. (Taking $t$ a power of two makes every halving exact.)
3. *Correctness of CANYIELD, by induction on $t$.* For $t = 1$ the check is direct. For $t > 1$: if a path of length $\le t$ exists, let $c_m$ be the configuration at its middle; both halves have length $\le t/2$, so by induction both recursive calls accept when the loop reaches $c_m$. Conversely, if some $c_m$ makes both calls accept, gluing the two paths gives a path of length $\le t$.
4. *The deterministic machine.* $M$ = "On input $w$: output the result of $\text{CANYIELD}(c_{\text{start}}, c_{\text{accept}}, 2^{d f(n)})$." Enumerating midpoints is deterministic: write each string of length $f(n)$ over the configuration alphabet in turn, skipping strings that are not valid configurations.
5. *Space.* A frame holds $c_1, c_2$, the current $c_m$, and $t$ (in binary: $d f(n)$ bits) — $O(f(n))$ cells. Each call halves $t$, so the depth is $\log_2 2^{d f(n)} = d f(n) = O(f(n))$. When a call returns, its frame is erased and the cells are reused. Total: $O(f(n)) \cdot O(f(n)) = O(f(n)^2)$.

**What if $f$ is hard to compute?** The proof needs the value $f(n)$, to know how long configurations are and to write $t$. Assuming $f$ is space constructible is a *sufficient* simplification: $M$ just computes it. Without that assumption, $M$ can try budgets $b = 1, 2, 3, \dots$: for each $b$, use CANYIELD to test whether $c_{\text{accept}}$ is reachable through configurations of length $\le b$ (accept if so), and also test whether **any** configuration of length exactly $b+1$ is reachable from $c_{\text{start}}$. If none is, $N$ never uses more than $b$ cells, so $M$ can safely reject; otherwise increase $b$. The budget never exceeds $f(n) + 1$, so the space stays $O(f(n)^2)$.

**Extension to $f(n) \ge \log n$.** Use the two-tape model of §8.4. A configuration no longer contains the input (it is read from the read-only tape when checking "$c_1$ yields $c_2$"); it contains the state, the input-head position ($\log_2 n$ bits), the work-head position and the work contents. That is $O(f(n))$ bits as long as $f(n) \ge \log n$, and the proof goes through unchanged. In particular $\text{NL} \subseteq \text{SPACE}(\log^2 n)$.

**Worked example 1 (CANYIELD on a graph).** Let the configuration graph be the directed path $0 \to 1 \to 2 \to 3 \to 4$ and ask $\text{CANYIELD}(0, 4, 4)$:
```text
CANYIELD(0,4,4)            depth 1: try midpoints m = 0,1,2,...
  m=2: CANYIELD(0,2,2)     depth 2: try m' ... m'=1:
         CANYIELD(0,1,1) = yes (edge)   depth 3
         CANYIELD(1,2,1) = yes (edge)   depth 3
       CANYIELD(2,4,2)     depth 2: m'=3:
         CANYIELD(2,3,1) = yes, CANYIELD(3,4,1) = yes
  => yes
```
(Midpoints $m = 0, 1$ are tried first and fail, because $\text{CANYIELD}(m, 4, 2)$ is false for them.) The deepest frame is at depth $3 = 1 + \log_2 4$; with $t = 8$ it is $4$. With $t = 3$ the answer is "no" (the only path has 4 edges). Running an instrumented copy of the repo's `reach_within` confirms: $t = 4$ gives *true* with maximum depth 3; $t = 8$ gives *true* with depth 4; $t = 3$ and $t = 2$ give *false*. At most one root-to-leaf chain of calls is ever stored, even though many calls are made in total (33 for $t = 4$).

**Worked example 2 (bit accounting).** Suppose an NTM's configurations on inputs of length $n$ are encoded in $b = 30$ bits. Then $t = 2^{30}$, the depth is $30$, and each frame stores $c_1, c_2, c_m$ (30 bits each) and $t$ (30 bits): $120$ bits. Savitch uses about $30 \times 120 = 3600$ bits. A breadth-first search of the same configuration graph would need a visited bitmap of $2^{30} \approx 10^9$ bits. Savitch trades enormous running time ($2^{O(b^2)}$ steps) for tiny space.

**Corollaries.** $\text{PSPACE} = \text{NPSPACE}$ (since $(n^k)^2 = n^{2k}$); $\text{NL} \subseteq \text{SPACE}(\log^2 n)$; and $\text{NSPACE}(2^{n^k}) \subseteq \text{SPACE}(2^{2n^k})$, so $\text{NEXPSPACE} = \text{EXPSPACE}$.

*Code:* `reach_within` in [ch08.rs](../src/ch08.rs) and [ch08.py](../python/ch08.py). (Preconditions: a finite indexed graph, valid vertex indices, and a nonnegative step bound. In a real TM simulation the bound $t$ is stored in each frame, costing $\log_2 t$ bits.)

---

## 8.2 The Class PSPACE

### Why this exists and when to use it

- **Problem:** Memory can be reused, so this class captures exhaustive search over exponential possibilities.
- **Trade-off:** Polynomial space still allows exponential time.
- **When:** If each candidate can be checked and then forgotten, the problem is in PSPACE. That says nothing about being practical.


$$\text{PSPACE} = \bigcup_{k \ge 1} \text{SPACE}(n^k) = \bigcup_{k \ge 1} \text{NSPACE}(n^k) = \text{NPSPACE}$$
and $\text{EXPTIME} = \bigcup_{k \ge 1} \text{TIME}(2^{n^k})$.
- **Master inclusion chain (worth knowing by heart):**
  $$\text{L} \subseteq \text{NL} = \text{coNL} \subseteq \text{P} \subseteq \text{NP} \subseteq \text{PSPACE} = \text{NPSPACE} \subseteq \text{EXPTIME}$$
- **Why $\text{NP} \subseteq \text{PSPACE}$?** Given an NP verifier, iterate over all $2^{n^k}$ certificates one by one, **reusing the same $O(n^k)$ space** for each certificate. (Alternatively: $\text{NP} \subseteq \text{NPSPACE} = \text{PSPACE}$ by Savitch.)
- **Why $\text{coNP} \subseteq \text{PSPACE}$?** PSPACE is a deterministic class, so it is closed under complement (swap the accept and reject states of the decider), and $\text{NP} \subseteq \text{PSPACE}$.
- **Why $\text{PSPACE} \subseteq \text{EXPTIME}$?** A polynomial-space TM has at most $2^{O(n^k)}$ configurations, so any decider must halt in exponential time.
- **Note:** We know $\text{NL} \subsetneq \text{PSPACE}$ and $\text{P} \subsetneq \text{EXPTIME}$ (by the Hierarchy Theorems in Ch 9), so at least one inclusion between NL and PSPACE is strict, and at least one between P and EXPTIME is strict — we just don't know *which* ones. Every individual inclusion in the chain is an open problem.

---

## 8.3 PSPACE-Completeness

### Why this exists and when to use it

- **Problem:** Games and planning against an opponent have no short certificate; they need their own notion of hardest.
- **Trade-off:** Harder than NP as far as we know, so SAT solvers are not enough.
- **When:** Suspect PSPACE-hardness when the question alternates *there is a move* with *for every reply*. A single winning line is not a winning strategy.


A language $B$ is **PSPACE-complete** if:
1. $B \in \text{PSPACE}$, AND
2. Every $A \in \text{PSPACE}$ is polynomial-time reducible to $B$ ($A \le_P B$). *(Why $\le_P$ and not $\le_{\text{PSPACE}}$? Because a PSPACE reduction would be too powerful — the reduction could solve the problem itself and output a fixed yes- or no-instance, so every nontrivial language in PSPACE would become PSPACE-complete.)*

If $B$ satisfies only condition 2 it is **PSPACE-hard**. Consequences: if some PSPACE-complete $B$ is in P then $\text{P} = \text{PSPACE}$; if it is in NP then $\text{NP} = \text{PSPACE}$.

### Theorem 8.9: $TQBF$ is PSPACE-Complete
**Definitions.** A *quantified Boolean formula* uses $\forall$ and $\exists$ over Boolean variables. A variable inside the scope of a quantifier for it is *bound*; otherwise it is *free*. A formula is *fully quantified* (a *sentence*) when every variable is bound, so it is simply true or false. In *prenex normal form* all quantifiers come first, followed by a quantifier-free part.
$$TQBF = \{\langle \phi \rangle \mid \phi \text{ is a true fully quantified Boolean formula}\}$$
Example: $\forall x \exists y [(x \lor y) \land (\neg x \lor \neg y)] \in TQBF$ (choose $y = \neg x$). Swapping the quantifiers gives $\exists y \forall x [(x \lor y) \land (\neg x \lor \neg y)]$, which is **false**: no single $y$ works for both values of $x$. Quantifier order matters.

- **In PSPACE:** Recursively strip quantifiers: for $\exists x\, \psi$, try $x=0$ then $x=1$ (reusing space); for $\forall x\, \psi$, verify both $x=0$ and $x=1$. Recursion depth = number of variables $m \le n$.  
  *Code:* `eval_tqbf` in [ch08.rs](../src/ch08.rs) and [ch08.py](../python/ch08.py).
- **PSPACE-hard (Savitch-style formula):** Express $\phi_{c_1, c_2, t}$ ("$c_1$ yields $c_2$ in $\le t$ steps") recursively.
  - Naive doubling $\exists c_m (\phi_{c_1, c_m, t/2} \land \phi_{c_m, c_2, t/2})$ blows up formula size exponentially.
  - **The $\forall$-trick (keeps formula size $O(f(n)^2)$):**
    $$\phi_{c_1, c_2, t} \equiv \exists c_m\, \forall c_3\, \forall c_4\, \Bigl[\bigl((c_3 = c_1 \land c_4 = c_m) \lor (c_3 = c_m \land c_4 = c_2)\bigr) \to \phi_{c_3, c_4, t/2}\Bigr]$$
    Only **one** recursive copy per level $\implies$ polynomial formula size. $\blacksquare$

**Algorithm T for TQBF, precisely.** T = "On input $\langle\phi\rangle$:
1. If $\phi$ has no quantifiers, it is a constant expression: evaluate it; accept iff true.
2. If $\phi = \exists x\, \psi$: run T on $\psi[x := 0]$ and then on $\psi[x := 1]$; accept iff at least one accepts.
3. If $\phi = \forall x\, \psi$: run T on both; accept iff both accept."

*Space:* the recursion depth is at most $m$ (one level per variable). If each level copies the substituted formula, each frame is $O(n)$ and the total is $O(n^2)$; if all levels share one assignment table, as `eval_tqbf` does, each level adds $O(1)$ and the total is $O(n)$. Either way, polynomial. *Time:* up to $2^m$ leaves — exponential.

**Worked example (evaluating a QBF).** Let $\phi = \exists x\, \forall y\, \exists z\, [(x \lor y) \land (\neg y \lor z) \land (y \lor \neg z)]$. Evaluate the quantifier-free part for each $(x, y)$ and list the values of $z$ that make it true:

| $x$ | $y$ | good $z$ | $\exists z$ |
|---|---|---|---|
| 0 | 0 | none (clause $x \lor y$ fails) | false |
| 0 | 1 | $z = 1$ | true |
| 1 | 0 | $z = 0$ | true |
| 1 | 1 | $z = 1$ | true |

$\forall y$ at $x = 0$: false (fails at $y = 0$). $\forall y$ at $x = 1$: true. $\exists x$: true (choose $x = 1$). So $\phi \in TQBF$. The last two clauses together say $z = y$, and the first forces $x = 1$ once A may pick $y = 0$. The repo's `eval_tqbf` returns `True` on $\phi$, and `False` on $\psi = \forall x\, \exists y\, [(x \lor y) \land (\neg x \lor \neg y) \land y]$ (at $x = 1$ the formula needs $y = 0$ and $y = 1$ at once).
```python
# Uses the repo module: run from the repository root with python3 -I.
import sys; sys.path.insert(0, ".")
from python.ch08 import QVar, QNot, QAnd, QOr, QForAll, QExists, eval_tqbf
x, y, z = QVar("x"), QVar("y"), QVar("z")
body = QAnd(QAnd(QOr(x, y), QOr(QNot(y), z)), QOr(y, QNot(z)))
phi = QExists("x", QForAll("y", QExists("z", body)))
psi = QForAll("x", QExists("y", QAnd(QAnd(QOr(x, y), QOr(QNot(x), QNot(y))), y)))
print(eval_tqbf(phi), eval_tqbf(psi))   # True False
```

**Full hardness proof.** Let $A$ be decided by a deterministic TM $M$ in space $n^k$ (the proof works equally for a nondeterministic $M$). Given $w$, the reduction outputs a QBF $\phi$ that is true iff $M$ accepts $w$.
1. *Configurations as variables.* A configuration of $M$ on $w$ is a string of $n^k$ cells; encode it with $m = O(n^k)$ Boolean variables (one per cell–symbol pair, as in a Cook–Levin tableau row). Writing "$\exists c$" means "$\exists$ each of the $m$ variables of $c$".
2. *Building blocks.* "$c_3 = c_1$" is the conjunction of $m$ biconditionals, size $O(m)$. The base case $\phi_{c_1, c_2, 1}$ says "$c_1 = c_2$, or $c_1$ yields $c_2$ in one step"; the second disjunct is a conjunction of local window checks exactly as in Cook–Levin, size $O(m)$.
3. *Recursion.* For $t > 1$ use the $\forall$-trick formula above with $t/2$. Read it as: "there is a midpoint $c_m$ such that for **every** pair $(c_3, c_4)$ in the two-element set $\{(c_1, c_m), (c_m, c_2)\}$, $c_3$ reaches $c_4$ in $t/2$ steps." The left side of the implication restricts the universally quantified pair to those two choices; for any other pair the implication is vacuously true.
4. *Output.* $\phi = \phi_{c_{\text{start}}, c_{\text{accept}}, h}$ with $h = 2^{d n^k}$ (the configuration count), where $c_{\text{start}}$ and $c_{\text{accept}}$ are fixed constants. The inner quantifiers can be pulled to the front (their variables do not occur in the left side of the implication), so prenex form is available if wanted.
5. *Size.* Let $S(t)$ be the size of $\phi_{\cdot,\cdot,t}$. The trick gives $S(t) = S(t/2) + O(m)$, so $S(h) = O(m \log_2 h) = O(n^k \cdot d n^k) = O(n^{2k})$: polynomial, and the formula can be written out in polynomial time. The naive version gives $S(t) = 2 S(t/2) + O(m)$, i.e. $S(h) = O(m\, h)$: exponential.

**Worked size comparison.** Take $m = 100$ and charge $m$ symbols per level. Naive: $S(1) = 100$ and $S(t) = 2S(t/2) + 100$, so $S(t) = (2t - 1)\cdot 100$; already $S(2^{10}) = 204{,}700$, and $S(2^{100}) \approx 2^{107.6}$. Trick: $S(2^{100}) = 100 \cdot 101 = 10{,}100$.

### Games & Automata in PSPACE
- **$FORMULA\text{-}GAME$ (Thm 8.11):** Two players (E and A) alternate picking truth values for $\exists x_1 \forall x_2 \dots \psi$; Player E has a winning strategy $\iff \phi \in TQBF$ (**PSPACE-complete**).
- **$GG$ (Generalized Geography, Thm 8.14):** Two players alternate extending a simple path in a directed graph; first player stuck loses (**PSPACE-complete** via reduction from $FORMULA\text{-}GAME$).
- **$ALL_{\text{NFA}} = \{\langle N \rangle \mid L(N) = \Sigma^*\}$:** **PSPACE-complete** (whereas $ALL_{\text{DFA}} \in \text{P}$ and $ALL_{\text{CFG}}$ is undecidable). Membership: a rejected string can be guessed one symbol at a time while storing only the *set* of NFA states reachable so far, so the complement is in NPSPACE $=$ PSPACE. The hardness proof uses computation histories, like $EQ_{\text{REX}\uparrow}$ in Ch 9, and is not reproduced here.

**Strategy vs. play.** A *play* is one sequence of moves. A *winning strategy* for a player tells that player what to move in **every** position that can arise, such that the player wins against **every** sequence of opponent moves. Exhibiting one play that E wins proves nothing.

**Why FORMULA-GAME = TQBF.** In the formula game on $\phi = \exists x_1 \forall x_2 \exists x_3 \cdots [\psi]$, E sets the $\exists$ variables and A sets the $\forall$ variables, in quantifier order; E wins if $\psi$ ends up true. By induction on the number of quantifiers: E has a winning strategy for $\exists x\, \rho$ iff some value $v$ of $x$ leaves a position E wins, iff (induction) $\rho[x := v]$ is true for some $v$; E wins $\forall x\, \rho$ iff E wins after **both** of A's choices, iff $\rho[x := v]$ is true for both $v$. That is exactly the truth definition of a QBF, so the two languages are the same set.

**Worked example (game tree).** For $\phi$ from the TQBF example above, E's winning strategy is "**set $x = 1$; then set $z$ equal to whatever A chose for $y$**." Check against both A moves: $y = 0, z = 0$ makes all three clauses true ($x \lor y$ by $x$; $\neg y \lor z$ by $\neg y$; $y \lor \neg z$ by $\neg z$); $y = 1, z = 1$ also does. If E opened with $x = 0$, A would answer $y = 0$ and the clause $x \lor y$ would already be false. For $\psi$ above, A wins by choosing $x = 1$.

**Generalized Geography, precisely (companion convention).** An instance is $\langle G, b \rangle$: a directed graph and a start node. A token starts on $b$, which counts as used. Player I moves first; players alternately move the token along an edge to a node **not used before**. A player who cannot move loses. $GG = \{\langle G, b\rangle \mid \text{Player I has a winning strategy}\}$. (Some presentations phrase the start as "Player I selects $b$", which shifts who makes which move by one; check your course's convention.)

*$GG \in$ PSPACE:* recursively, "the player to move from $v$, with set $U$ of used nodes, wins iff some unused successor $u$ of $v$ is a position from which the opponent, moving next, loses." The recursion depth is at most $|V|$ and the used set is just the current path (the stack), so the space is $O(|V| \log |V|)$.

**Worked example (who wins?).** Edges: $b \to p,\ b \to q,\ p \to r,\ q \to r,\ q \to t,\ r \to s,\ r \to u,\ s \to u$ (nodes $t$ and $u$ have no out-edges).
- If I moves $b \to q$, II answers $q \to t$ and I is stuck: **I loses**.
- If I moves $b \to p$, II is forced to $p \to r$. Now I moves $r \to u$ and II is stuck: **I wins**. (Had I played $r \to s$, II would play $s \to u$ and I would be stuck.)

So I's winning strategy is "$b \to p$, then $r \to u$", and $\langle G, b\rangle \in GG$. A brute-force minimax over all plays, run while preparing these notes, agrees.

**FORMULA-GAME $\le_P$ GG (proof).** Given $\phi = \exists x_1 \forall x_2 \cdots \exists x_k\, \psi$ with $\psi$ in CNF (insert dummy variables so the quantifiers alternate, starting and ending with $\exists$; then $k$ is odd):
1. *Variable diamonds.* For each $x_i$ create nodes $T_i, L_i, R_i, B_i$ with edges $T_i \to L_i$, $T_i \to R_i$, $L_i \to B_i$, $R_i \to B_i$, and $B_i \to T_{i+1}$. Passing through $L_i$ means "$x_i = $ true", through $R_i$ means "false". The start node is $b = T_1$.
2. *Who chooses.* The move out of $T_i$ is move number $3i - 2$, which is odd (Player I's) exactly when $i$ is odd — the $\exists$ variables. So I plays the role of E and II plays A.
3. *Clause stage.* Add $B_k \to c$ (move $3k$, made by I since $k$ is odd), then $c \to C_j$ for every clause $C_j$: **II picks a clause**. From $C_j$ add an edge to a fresh node for each literal of the clause: **I picks a literal**. A node for literal $x_i$ has one out-edge, to $L_i$; a node for $\neg x_i$ has one out-edge, to $R_i$.
4. *Why it works.* If I's literal is true, the side node it points to was already used in the diamond, so II cannot move and **loses**. If it is false, II moves to the unused side node, whose only exit $B_i$ is used, so **I is stuck and loses**. Hence I wins the clause stage iff the clause II picked contains a true literal, and II will pick a false clause if one exists. Therefore I has a winning strategy in $G$ iff E has one in the formula game.
5. The graph has $4k + 1 + (\#\text{clauses}) + (\#\text{literal occurrences})$ nodes and is built in polynomial time (indeed log space).

The construction was checked by brute force while preparing these notes: on 300 random 3-variable formulas, "Player I wins GG" agreed with "$\phi$ is true" every time.

---

## 8.4–8.6 The Classes L, NL, and $\text{NL} = \text{coNL}$

### Why this exists and when to use it

- **Problem:** Some inputs are far larger than memory, and only a few pointers can be kept.
- **Trade-off:** Saving memory often means recomputing, and intermediate results cannot be stored.
- **When:** Ask for a constant number of counters for streaming checks. NL = coNL means certifying *no path* is as cheap as certifying *path*; no such result is known for time.


### Sublinear Space Model (Read-Only Input Tape)
To measure space $< n$ (like $O(\log n)$), we use a **2-tape TM**:
- Tape 1: **read-only input tape** (does NOT count toward space).
- Tape 2: **read/write work tape** (ONLY cells used here count).
- $\text{L} = \text{SPACE}(\log n)$ (deterministic log-space — enough to store $O(1)$ pointers/counters of size $\log n$).
- $\text{NL} = \text{NSPACE}(\log n)$ (nondeterministic log-space).
- **Examples:** $\{0^k 1^k\} \in \text{L}$ (two $\log n$-bit counters). $PATH \in \text{NL}$ (guess next vertex along path using $O(\log n)$ bits for current vertex + step counter).

For $f(n) \ge n$ the two models (single tape vs. read-only input plus work tape) define the same classes up to constant factors, so nothing in §8.1–8.3 changes. A configuration of $M$ on $w$ in this model is (state, work-tape contents, work-head position, **input-head position**); the input itself is not part of it.

**$\{0^k1^k \mid k \ge 0\} \in \text{L}$, in full.** On input $w$:
1. Scan left to right; reject if a 0 appears after a 1. (This uses only the finite control — no work cells.)
2. Scan again, incrementing a binary counter $a$ for each 0 and a counter $b$ for each 1. Each counter is at most $n$, so it has $\lfloor\log_2 n\rfloor + 1$ bits.
3. Accept iff $a = b$ (compare bit by bit).

Total work space $O(\log n)$. Writing the counters in **binary** is essential; unary counters would take $n$ cells.

**$PATH \in \text{NL}$, in full.** On input $\langle G, s, t\rangle$ with $m$ nodes:
1. Write $v := s$ and a step counter $i := 0$ on the work tape.
2. Repeat: if $v = t$, accept. If $i = m$, reject. Otherwise nondeterministically choose a node $u$, check (by scanning the input) that $(v, u)$ is an edge — reject this branch if not — and set $v := u$, $i := i + 1$.

Only $v$, $u$, $i$ are stored: $O(\log m)$ bits. Some branch accepts iff a path exists (a shortest path has $< m$ edges), and the counter guarantees that every branch halts.

### Log-Space Reducibility ($\le_L$) & NL-Completeness
- $A \le_L B$ if a **log-space transducer** (read-only input, $O(\log n)$ work tape, write-only output tape) computes $f(w)$ with $w \in A \iff f(w) \in B$. The output head only moves right and the output tape is never read, so the (possibly polynomially long) output does not count as space.
- $B$ is **NL-complete** if $B \in \text{NL}$ and $A \le_L B$ for every $A \in \text{NL}$.
- **Theorem 8.23:** If $A \le_L B$ and $B \in \text{L}$, then $A \in \text{L}$. *(Subtlety: you cannot store $f(w)$ on the work tape. Instead, whenever the L-decider for $B$ asks for the $i$-th symbol of $f(w)$, re-run the transducer from scratch and discard the first $i-1$ output symbols.)*
- **Theorem 8.25:** **$PATH$ is NL-complete.** (And $2SAT$ is also NL-complete; that proof is not given here.)
- **Corollary 8.26:** $\text{NL} \subseteq \text{P}$ (an NL machine has only $n^{O(1)}$ configurations, so its configuration graph has polynomial size and BFS decides reachability in poly time).

**Proof of Theorem 8.23 (with the accounting).** Let $T$ be the transducer and $M_B$ the log-space decider for $B$. Build $M_A$, which runs $M_B$ on the virtual input $f(w)$. $M_A$ stores $M_B$'s work tape ($O(\log |f(w)|)$ cells) and the position $i$ of $M_B$'s input head on $f(w)$. Because $T$ runs in log space it runs in polynomial time (configuration bound), so $|f(w)| \le n^c$ and $i$ needs $O(\log n)$ bits. Each time $M_B$ reads an input symbol, $M_A$ runs $T$ on $w$ from the beginning with an output counter, ignores output symbols $1, \dots, i-1$, and hands over symbol $i$. The space is $T$'s work tape + $M_B$'s work tape + two counters: $O(\log n)$. The same argument shows **$\le_L$ is transitive** (compose two transducers), and it gives: *if any NL-complete language is in L, then $\text{L} = \text{NL}$.*

**Proof of Theorem 8.25.** $PATH \in \text{NL}$ was shown above. For hardness, let $A \in \text{NL}$ be decided by an NTM $M$ in space $O(\log n)$; normalise $M$ so it has a unique accepting configuration (clear the work tape and park both heads at the left before accepting). The reduction maps $w$ to $\langle G_{M,w}, c_{\text{start}}, c_{\text{accept}}\rangle$, where the nodes of $G_{M,w}$ are the configurations of $M$ on $w$ and $(c_1, c_2)$ is an edge iff $c_1$ yields $c_2$ in one step. Then $w \in A \iff$ there is a path from $c_{\text{start}}$ to $c_{\text{accept}}$. The transducer:
1. Loops over every string $c$ of length $O(\log n)$ in lexicographic order, and outputs it as a node if it is a valid configuration.
2. Loops over every pair $(c_1, c_2)$, reads the input symbol at $c_1$'s input-head position directly from its own input tape, and outputs $(c_1, c_2)$ as an edge if $M$'s transition function allows $c_1 \to c_2$.

It stores at most two configurations and a few pointers at a time: $O(\log n)$ space.

**Proof of Corollary 8.26.** For $A \in \text{NL}$, construct $G_{M,w}$ (polynomially many nodes: see the counting example in §8.1) and run BFS from $c_{\text{start}}$ in polynomial time. Equivalently: $A \le_L PATH$, a log-space reduction runs in polynomial time, and $PATH \in \text{P}$.

### Theorem 8.27 (Immerman–Szelepcsényi Theorem): $\text{NL} = \text{coNL}$
**Goal:** Show $\overline{PATH} = \{\langle G, s, t \rangle \mid \text{NO path from } s \text{ to } t\} \in \text{NL}$. That suffices: for any $A \in \text{NL}$, the reduction $A \le_L PATH$ is also a reduction $\overline{A} \le_L \overline{PATH}$, so $\overline{A} \in \text{NL}$; thus $\text{coNL} \subseteq \text{NL}$, and taking complements again gives $\text{NL} \subseteq \text{coNL}$.

**Intuition (Inductive Counting):** You only have $O(\log n)$ memory — you **cannot** store a `visited[]` array of $n$ bits. Instead, you compute the exact **count** $c_i$ = number of vertices reachable from $s$ in $\le i$ steps.
1. Start with $c_0 = 1$ (only $s$).
2. **Inductive step (compute $c_i$ from $c_{i-1}$):** Initialize $c_i = 0$. Loop over every candidate vertex $v \in V$:
   - To check whether $v$ is reachable in $\le i$ steps without missing any predecessor, loop over all $u \in V$ and nondeterministically guess a path of length $\le i-1$ from $s$ to $u$.
   - Count how many distinct $u$'s you successfully verified (`seen_prev`). If `seen_prev < c_{i-1}`, **reject this branch** (you missed a reachable vertex).
   - If any verified $u$ equals $v$ or has an edge $(u, v)$, increment $c_i$.
3. **Final check (using $c_{n-1}$):** Loop over all $u \in V$, verify paths of length $\le n-1$ to $c_{n-1}$ distinct vertices; if any equals $t$, reject; if all $c_{n-1}$ verified vertices are $\neq t$, **accept**.
- Total space: a handful of $O(\log n)$-bit counters (`i`, `v`, `u`, `c_prev`, `c_cur`, `seen_prev`). $\blacksquare$

**The nondeterministic algorithm written out.** Nodes are $1..m$. "Verify a path of length $\le j$ from $s$ to $u$" means: keep a current node and a step counter, repeatedly guess a next node and check the edge, and succeed if $u$ is reached within $j$ steps; if not, **that whole branch rejects**.
```text
c_prev := 1                                   # c_0
for i := 1 to m-1:
    c_cur := 0
    for v := 1 to m:
        seen := 0 ; hit := false
        for u := 1 to m:
            guess: is u reachable in <= i-1 steps?
            if guess = yes:
                verify a path s ~> u of length <= i-1   (else REJECT)
                seen := seen + 1
                if u = v or (u,v) is an edge: hit := true
        if seen != c_prev: REJECT                 # missed someone
        if hit: c_cur := c_cur + 1
    c_prev := c_cur
# now c_prev = c_{m-1} = number of nodes reachable from s at all
seen := 0
for u := 1 to m:
    guess: is u reachable?
    if yes: verify a path s ~> u of length <= m-1 (else REJECT)
            if u = t: REJECT
            seen := seen + 1
if seen = c_prev: ACCEPT else REJECT
```
**Why no surviving branch can miscount.** A branch can never *over*-count: it only increments `seen` after actually verifying a path, and the loop considers each $u$ once, so nothing is counted twice. A branch can never *under*-count: it is forced to verify exactly $c_{i-1}$ nodes, and $c_{i-1}$ is the true number, so the verified set is exactly the set $R_{i-1}$ of nodes reachable in $\le i-1$ steps. Since $v \in R_i$ iff $v \in R_{i-1}$ or $v$ has a predecessor in $R_{i-1}$, `hit` is computed correctly, and by induction every surviving branch holds the true $c_i$. At least one branch (the one that always guesses correctly) survives every stage. In the final loop a surviving branch has listed **all** of $R_{m-1}$, and it accepts iff $t$ is not among them. So some branch accepts iff $t$ is unreachable, and **no** branch accepts when $t$ is reachable.

**Worked example (inductive counts).** Graph on nodes $0..4$ with edges $0\to1,\ 1\to2,\ 2\to0,\ 3\to4,\ 4\to3,\ 3\to0$; $s = 0$, $t = 4$.

| $i$ | $R_i$ (reachable in $\le i$ steps) | $c_i$ |
|---|---|---|
| 0 | $\{0\}$ | 1 |
| 1 | $\{0, 1\}$ | 2 |
| 2 | $\{0, 1, 2\}$ | 3 |
| 3 | $\{0, 1, 2\}$ | 3 |
| 4 | $\{0, 1, 2\}$ | 3 |

In the final loop a surviving branch verifies nodes $0, 1, 2$ (three nodes, $= c_4$); none of them is $4$, so it accepts: there is no path $0 \leadsto 4$. The edge $3 \to 0$ points *into* the reachable set and correctly changes nothing. The repo function agrees:
```python
# Uses the repo module: run from the repository root with python3 -I.
import sys; sys.path.insert(0, ".")
from python.ch08 import immerman_szelepcsenyi_non_reach
G = [[1], [2], [0], [4, 0], [3]]
print(immerman_szelepcsenyi_non_reach(G, 0, 4))  # True  (4 unreachable from 0)
print(immerman_szelepcsenyi_non_reach(G, 3, 0))  # False (3 -> 0 is an edge)
```
(The repo version replaces each nondeterministic guess-and-verify by the deterministic `reach_within`, so it demonstrates the counting logic, not the space bound.)

**Generalisation.** The same argument run on configuration graphs gives $\text{NSPACE}(f(n)) = \text{coNSPACE}(f(n))$ for every space-constructible $f(n) \ge \log n$. For example, $\text{NSPACE}(n)$ (the context-sensitive languages) is closed under complement.

*Code:* `immerman_szelepcsenyi_non_reach` in [ch08.rs](../src/ch08.rs) and [ch08.py](../python/ch08.py).

---

## Common Final Exam Pitfalls
1. **Confusing $\text{NL} = \text{coNL}$ with $\text{NP} = \text{coNP}$:** Immerman–Szelepcsényi works for **space** (and implies $\text{NSPACE}(f(n)) = \text{coNSPACE}(f(n))$ for $f(n) \ge \log n$), NOT for time. $\text{NP} \stackrel{?}{=} \text{coNP}$ remains wide open.
2. **Forgetting the read-only input tape** when defining $\text{L}$ and $\text{NL}$. Without it, any machine that reads its whole input already uses $n$ cells.
3. **Using $\le_P$ for NL-completeness:** Never. Because $\text{NL} \subseteq \text{P}$, polynomial-time reductions would make every nontrivial problem in $\text{NL}$ NL-complete. Always use **log-space reductions ($\le_L$)** for NL-completeness.
4. **Claiming Savitch gives $\text{L} = \text{NL}$ or $\text{P} = \text{NP}$.** Savitch squares the space, and $\log^2 n$ is not $O(\log n)$. It also says nothing useful about time: its simulation takes $2^{O(f^2)}$ steps.
5. **Storing a visited set in a log-space algorithm.** An $n$-bit array is linear space. Log-space algorithms store a constant number of node names and counters.
6. **Forgetting the step counter in NL algorithms.** Without it a guessing branch can walk around a cycle forever, and the machine is not a decider.
7. **Writing the naive doubling formula in the TQBF hardness proof.** It is correct but exponentially long, so it is not a polynomial-time reduction. The $\forall$-trick is the whole point.
8. **Confusing a winning play with a winning strategy** in game problems.
9. **Forgetting the membership half of completeness:** show $B \in \text{PSPACE}$ (or NL) as well as hardness.
10. **Saying "$\text{PSPACE} \subseteq \text{NP}$ because the machine uses polynomial space".** A PSPACE computation can take exponential time, and no short certificate for $TQBF$ is known.

---

## Cheat Sheet

| Fact | Statement | Key idea |
|---|---|---|
| Config bound | $f$-space TM has $2^{O(f(n))}$ configs ($f \ge \log n$) | $q \cdot n \cdot f \cdot g^f$ |
| Savitch (8.5) | $\text{NSPACE}(f) \subseteq \text{SPACE}(f^2)$, $f \ge \log n$ | CANYIELD: depth $O(f)$, frame $O(f)$ |
| PSPACE | $= \text{NPSPACE}$, closed under complement | Savitch |
| Chain | $\text{L} \subseteq \text{NL} \subseteq \text{P} \subseteq \text{NP} \subseteq \text{PSPACE} \subseteq \text{EXPTIME}$ | known: $\text{NL} \ne \text{PSPACE}$, $\text{P} \ne \text{EXPTIME}$ |
| TQBF (8.9) | PSPACE-complete | recursive eval; $\forall$-trick formula of size $O(n^{2k})$ |
| Games (8.11, 8.14) | FORMULA-GAME, GG PSPACE-complete | E wins iff $\phi$ true; diamonds + clause gadget |
| $\le_L$ (8.23) | composes; $A \le_L B \in \text{L} \Rightarrow A \in \text{L}$ | recompute output symbols on demand |
| PATH (8.25) | NL-complete | configuration graph of the log-space NTM |
| 8.26 | $\text{NL} \subseteq \text{P}$ | poly-size configuration graph + BFS |
| I–S (8.27) | $\text{NL} = \text{coNL}$ | inductive counting $c_0, c_1, \dots$ |

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Compare BFS and Savitch reachability on a 30-node path: peak memory and calls."
2. "Evaluate a QBF and return the winning strategy." Predict its size for 10 alternations.
3. "Find a request id with no response in a huge log using constant memory." Predict what needs more memory or passes.

## Practice Exam Questions (with Full Solutions)

**1. Q:** Does Savitch's Theorem imply $\text{L} = \text{NL}$?  
**Solution.** **No.** Savitch's theorem with $f(n) = \log n$ (valid because $f(n) \ge \log n$ in the read-only-input model) gives $\text{NL} = \text{NSPACE}(\log n) \subseteq \text{SPACE}(\log^2 n)$. To conclude $\text{NL} \subseteq \text{L}$ we would need $\text{SPACE}(\log n)$, but $\log^2 n$ is not $O(\log n)$: $\log^2 n / \log n = \log n \to \infty$. In fact, by the Space Hierarchy Theorem (Ch 9), $\text{SPACE}(\log n) \subsetneq \text{SPACE}(\log^2 n)$, so the right-hand class is genuinely bigger. Whether $\text{L} = \text{NL}$ is open.

**2. Q:** Why does `eval_tqbf` use only polynomial space even though it may take exponential time?  
**Solution.** The algorithm explores a binary tree of partial assignments of depth $m$ (the number of quantified variables), which has up to $2^m$ leaves — hence exponential time. But it explores the tree depth-first: at any moment the call stack holds only the path from the root to the current node, at most $m \le n$ frames, each holding one variable's current value and a constant amount of bookkeeping (a pointer into the formula). When the $x = \text{false}$ subtree finishes, its frames are popped and the very same memory is reused for the $x = \text{true}$ subtree. Evaluating the quantifier-free part at a leaf needs recursion only as deep as the formula's nesting, $O(n)$. Total: $O(n)$ (or $O(n^2)$ if each frame copies the formula) — polynomial.

**3. Q:** Show that $E_{\text{DFA}} \in \text{NL}$ and $EQ_{\text{DFA}} \in \text{NL}$.  
**Solution.** *$E_{\text{DFA}}$.* A DFA $D$ has $L(D) \ne \emptyset$ iff some accept state is reachable from $q_0$ in $D$'s state graph, i.e. this is $PATH$ on that graph. The NL algorithm for $\overline{E_{\text{DFA}}}$: store a current state (initially $q_0$) and a counter; repeatedly accept if the current state is an accept state, otherwise guess an input symbol and follow its transition by looking it up in the input description; reject when the counter reaches the number of states $k$. This stores $O(\log k) \subseteq O(\log n)$ bits, so $\overline{E_{\text{DFA}}} \in \text{NL}$, and by Immerman–Szelepcsényi $E_{\text{DFA}} \in \text{coNL} = \text{NL}$.  
*$EQ_{\text{DFA}}$.* $L(D_1) \ne L(D_2)$ iff some string drives the pair of states from $(s_1, s_2)$ to a pair where exactly one component is accepting. Store the current pair and a counter up to $k_1 k_2$ (still $O(\log n)$ bits); guess symbols one at a time, updating both states; accept on reaching a disagreeing pair. So $\overline{EQ_{\text{DFA}}} \in \text{NL}$ and $EQ_{\text{DFA}} \in \text{coNL} = \text{NL}$. The product automaton is never written down — only one pair is in memory at a time.

**4. Q:** A nondeterministic log-space machine has 7 states, a work alphabet of 3 symbols, and uses $3\log_2 n$ work cells. Give a polynomial bound on its number of configurations, and say what this implies.  
**Solution.** A configuration is (state, input-head position, work-head position, work contents). Counts: $7$ states; at most $n + 2$ input positions; $3\log_2 n$ work positions; $3^{3\log_2 n} = n^{3\log_2 3} \approx n^{4.755}$ work contents. Total $\le 7 (n+2)(3\log_2 n)\, n^{4.755} = O(n^{5.755}\log n)$ — polynomial. Consequences: a shortest accepting branch repeats no configuration, so if the machine accepts $w$ it does so within that many steps; and since the configuration graph has polynomially many nodes, BFS decides the language in polynomial time (the argument of Corollary 8.26).

**5. Q:** Decide whether $\theta = \forall a\, \exists b\, \forall c\, [(a \lor b) \land (\neg a \lor \neg b \lor c) \land (\neg b \lor \neg c \lor a)]$ is true, and give a winning strategy in the formula game for the player who has one.  
**Solution.** Consider A's choice $a = 0$. Clause 1 then forces $b = 1$ (with $b = 0$ it is false). With $a = 0, b = 1$: clause 2 is true (by $\neg a$), and clause 3 becomes $\neg c$, which A falsifies by choosing $c = 1$. So the subformula $\exists b\, \forall c\, [\dots]$ is false at $a = 0$, and therefore $\theta$ is **false**. **A** has the winning strategy: "pick $a = 0$; if E then picks $b = 0$, pick anything (clause 1 is already false); if E picks $b = 1$, pick $c = 1$." For completeness, at $a = 1$ E would win with $b = 0$ (clause 1 by $a$, clauses 2 and 3 by $\neg b$), but A never chooses $a = 1$. The recursive TQBF algorithm reaches the same verdict: the $\forall a$ node evaluates to $\text{false} \land \text{true} = \text{false}$. (Checked by brute force.)

**6. Q:** Prove: if some NL-complete language $B$ (under $\le_L$) is in L, then $\text{L} = \text{NL}$.  
**Solution.** $\text{L} \subseteq \text{NL}$ always. Conversely let $A \in \text{NL}$. Since $B$ is NL-complete, $A \le_L B$. By Theorem 8.23 (proved above by recomputing the symbols of $f(w)$ on demand), $A \le_L B$ and $B \in \text{L}$ give $A \in \text{L}$. Hence $\text{NL} \subseteq \text{L}$, so $\text{L} = \text{NL}$. In particular, a deterministic log-space algorithm for $PATH$ would prove $\text{L} = \text{NL}$.

**7. Q:** Let $DIST = \{\langle G, s, t, k\rangle \mid G \text{ has a directed path from } s \text{ to } t \text{ of length at most } k\}$. Show $DIST$ is NL-complete.  
**Solution.** *In NL:* run the $PATH$ algorithm but with a step limit: store the current node $v$, a counter $i$, and the guessed next node; accept if $v = t$ while $i \le k$; reject when $i$ exceeds $\min(k, m)$, where $m$ is the number of nodes (a shortest path has $< m$ edges, so capping at $m$ loses nothing and keeps the counter at $O(\log n)$ bits). *NL-hard:* reduce $PATH \le_L DIST$ by $\langle G, s, t\rangle \mapsto \langle G, s, t, m\rangle$. Correctness: a path from $s$ to $t$ exists iff a simple one exists iff one of length $\le m - 1 \le m$ exists. The transducer copies its input to the output and appends $m$ in binary, computed with an $O(\log n)$-bit counter while scanning the node list, so it uses log space. Since $PATH$ is NL-complete and $\le_L$ is transitive, $DIST$ is NL-complete.

**8. Q:** Let $EXACT = \{\langle G, s, t, k\rangle \mid \text{the shortest path from } s \text{ to } t \text{ has length exactly } k\}$. Show $EXACT \in \text{NL}$.  
**Solution.** For $k \ge 1$: $\langle G, s, t, k\rangle \in EXACT$ iff (i) $\langle G, s, t, k\rangle \in DIST$ and (ii) $\langle G, s, t, k-1\rangle \notin DIST$. (For $k = 0$, $EXACT$ just asks whether $s = t$, which is checked directly.) Condition (i) is in NL by Problem 7. Condition (ii) asks for membership in $\overline{DIST} \in \text{coNL}$, and $\text{coNL} = \text{NL}$ by Theorem 8.27, so there is an NL machine $N_2$ for $\overline{DIST}$. The NL machine for $EXACT$ first runs the NL machine for (i); on each accepting branch it erases its work tape and runs $N_2$ on the instance with $k-1$ (it reads $G, s, t$ from the input and keeps $k - 1$ on the work tape, $O(\log n)$ bits); it accepts iff both accept. Some branch accepts iff both conditions hold, because each machine has an accepting branch exactly on its yes-instances. Space is $O(\log n)$ throughout. (This is the general proof that NL is closed under intersection.)

**9. Q:** In the I–S algorithm, a student proposes to drop the check "`seen != c_prev` ⇒ REJECT". Show that the modified machine can accept an instance in which $t$ *is* reachable.  
**Solution.** Take the two-node graph with the single edge $s \to t$. The true counts are $c_0 = 1$, $c_1 = 2$. Without the check, a branch computing $c_1$ may guess "not reachable" for $u = s$ for every candidate $v$; then `hit` is always false and it records $c_1 = 0$. In the final loop the same branch guesses "not reachable" for every $u$, so `seen` $= 0$, which equals its (wrong) count, and it accepts — claiming $t$ is unreachable although $s \to t$ is an edge. The check forces every surviving branch to find *all* $c_{i-1}$ nodes of $R_{i-1}$; that is exactly what makes the counts trustworthy and the final "accept" sound.
