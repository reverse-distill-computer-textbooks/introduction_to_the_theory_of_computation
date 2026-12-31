# Chapter 8 — Space Complexity

**Editions:** §8.1–8.6 in all three. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch08.rs) · [Python](../python/ch08.py)

Time is spent; memory can be **reused**. That one fact changes the theory: nondeterminism becomes cheap, and nondeterministic space is closed under complement. After this chapter you should be able to bound the memory of a recursive algorithm, recognize problems about games as PSPACE-complete, and design algorithms that use only a few pointers.

**Definitions.** $SPACE(f(n))$: decided by a deterministic TM using $O(f(n))$ cells. $NSPACE(f(n))$: nondeterministic, $O(f(n))$ on **every** branch. For $f(n) \ge n$ one tape holds both input and work.

A basic count used everywhere: a machine using $f(n)$ cells has $2^{O(f(n))}$ configurations, so a halting one runs at most $2^{O(f(n))}$ steps.

SAT is in $SPACE(n)$: try every assignment, overwriting the previous one. Exponential time, linear space.

## 8.1 Savitch's theorem

**Theorem 8.5:** $NSPACE(f(n)) \subseteq SPACE(f(n)^2)$ for $f(n) \ge n$. (The same holds down to $\log n$ with a read-only input tape.)

The naive simulation, trying each branch, needs to remember $2^{O(f(n))}$ choices. Instead ask a different question: can configuration $c_1$ reach $c_2$ within $t$ steps?

CANYIELD$(c_1, c_2, t)$: if $t = 1$, check equality or one step. Otherwise for **every** configuration $m$: ask CANYIELD$(c_1, m, t/2)$, then, **reusing the space**, CANYIELD$(m, c_2, t/2)$.

Depth is $\log t = O(f(n))$, each frame stores one configuration of $O(f(n))$ bits: total $O(f(n)^2)$.

```python
def reaches(nodes, edges, a, b, t, depth=0, peak=None):
    peak[0] = max(peak[0], depth)
    if t <= 1:
        return a == b or (a, b) in edges
    return any(reaches(nodes, edges, a, m, t // 2, depth + 1, peak)
               and reaches(nodes, edges, m, b, t - t // 2, depth + 1, peak) for m in nodes)

nodes = range(9)
edges = {(i, i + 1) for i in range(8)}
peak = [0]
assert reaches(nodes, edges, 0, 8, 8, peak=peak) and peak[0] == 3   # depth log2(8)
assert not reaches(nodes, edges, 8, 0, 8, peak=[0])
```

**Cost:** far more time than breadth-first search, far less memory. BFS stores every visited node. (If the machine's bound $f(n)$ cannot be computed, try $f = 1, 2, 3, \dots$ in turn.)

## 8.2 The class PSPACE

$$PSPACE = \bigcup_k SPACE(n^k)$$

By Savitch, $PSPACE = NPSPACE$, because squaring a polynomial is a polynomial.

$$P \subseteq NP \subseteq PSPACE \subseteq EXPTIME$$

- $P \subseteq PSPACE$: a machine cannot use more cells than steps.
- $NP \subseteq PSPACE$: try all certificates in the same memory.
- $PSPACE \subseteq EXPTIME$: configuration count.

$P \ne EXPTIME$ (Chapter 9), so at least one inclusion is strict; we do not know which.

Example: does an NFA reject some string? Guess a string one symbol at a time, storing only the current **set** of states; if it is non-accepting, accept. A shortest rejected string has length at most $2^q$, so count up to that. That places $ALL_{NFA}$ in PSPACE, although the witness may be exponentially long.

## 8.3 PSPACE-completeness

$B$ is **PSPACE-complete** if $B \in PSPACE$ and every PSPACE language reduces to it in **polynomial time**. The reduction must be weaker than the class being studied, or it could solve the problem itself.

### TQBF (Theorem 8.9)

A **fully quantified Boolean formula** has every variable bound by $\forall$ or $\exists$. TQBF is the set of true ones. SAT is the case with only $\exists$.

**In PSPACE:** evaluate recursively, trying 0 then 1 for each variable and reusing space. Memory is linear in the number of variables.

```python
def value(prefix, body, chosen=()):
    if not prefix:
        return body(*chosen)
    both = (value(prefix[1:], body, chosen + (b,)) for b in (False, True))
    return all(both) if prefix[0] == "A" else any(both)

differ = lambda x, y: x != y
assert value("AE", differ)          # for all x there is a different y
assert not value("EA", differ)      # no single x differs from every y
```

**Hard:** encode "$c_{start}$ reaches $c_{accept}$" as in Savitch. Writing $\exists m\,[\phi(c_1,m) \land \phi(m,c_2)]$ **doubles** the formula at each level. The trick is to use one copy for both halves:
$$\exists m\; \forall (a,b) \in \{(c_1,m), (m,c_2)\}\; \phi_{t/2}(a,b).$$
Now the formula grows by a fixed amount per level: polynomial overall.

### Games

A quantified formula is a two-player game: the $\exists$ player wants it true, the $\forall$ player false, and they pick variables in order. A **winning strategy** answers every reply of the opponent; a single winning play proves nothing. FORMULA-GAME is TQBF restated (8.11).

**Generalized geography** (8.14): players extend a simple path in a directed graph; whoever cannot move loses. It is PSPACE-complete: variables become diamonds where a player chooses a side, then the $\forall$ player challenges a clause and the $\exists$ player names a true literal in it, which wins exactly if that literal's node is unused.

Why care: planning against an adversary, many puzzle games and verification of concurrent systems are PSPACE-hard. Unlike NP, there is no short certificate: a strategy is a tree. A SAT solver is not enough.

## 8.4 The classes L and NL

### Less memory than the input

To speak of $\log n$ space, give the TM a **read-only input tape**, not counted, and a counted work tape. $L = SPACE(\log n)$, $NL = NSPACE(\log n)$. $\log n$ bits hold a constant number of pointers or counters.

- $\{0^k1^k\} \in L$: count both in binary.
- $PATH \in NL$: walk the graph, storing the current node and a step counter, guessing each next node; stop after $n$ steps.

A configuration now includes the input head position, so there are $n \cdot 2^{O(f(n))}$ of them.

## 8.5 NL-completeness

Since $NL \subseteq P$, polynomial reductions are too strong (they could solve the source). Use **log space reductions**, $\le_L$: a transducer with read-only input, $O(\log n)$ work tape and **write-only** output.

**Theorem 8.23:** $A \le_L B$ and $B \in L$ imply $A \in L$. The obvious composition fails: $f(w)$ may be longer than the memory. Instead, whenever $B$'s machine wants symbol $i$ of $f(w)$, **rerun** the reduction and discard everything but that symbol. Time is traded for space.

**PATH is NL-complete** (8.25): for an NL machine on $w$, output its configuration graph (nodes = configurations, edges = steps) and ask for a path from start to accept. Each edge can be decided looking at two node names.

Hence **$NL \subseteq P$** (8.26). Whether $L = NL$ is open: is there a deterministic log-space path finder for directed graphs? (For **undirected** graphs there is, a 2005 result of Reingold, newer than the 1st edition.)

## 8.6 NL equals coNL

**Theorem 8.27 (Immerman–Szelepcsényi):** show "there is **no** path from $s$ to $t$" is in NL. A nondeterministic machine can certify that a path exists; how can it certify none does, without storing visited nodes?

**Inductive counting.** Let $c_i$ be the number of nodes reachable within $i$ steps. If you **know** $c_i$, you can enumerate that set reliably: for each node guess whether it is in, verify by guessing a path, and at the end require that exactly $c_i$ were verified. A branch that missed one **rejects**, so surviving branches saw everything.

From $c_i$ compute $c_{i+1}$: for each node $v$, enumerate the set of $c_i$ nodes and see whether any equals $v$ or has an edge to $v$. Start with $c_0 = 1$. After $n-1$ rounds, enumerate once more and accept if $t$ is not among them. Only a few counters are stored.

The counting logic, with path guessing replaced by a lookup:

```python
def no_path(n, edges, s, t):
    layer = {s}                       # the machine keeps only len(layer)
    for _ in range(n - 1):
        layer = {v for v in range(n)
                 if v in layer or any((u, v) in edges for u in layer)}
    return t not in layer

assert no_path(4, {(0, 1), (2, 3)}, 0, 3)
assert not no_path(4, {(0, 1), (1, 3)}, 0, 3)
```

This model shows **what** is computed, not the space bound: it stores the set, which the real machine must not.

So $NL = coNL$. The time analogue, $NP = coNP$, is open.

$$L \subseteq NL = coNL \subseteq P \subseteq NP \subseteq PSPACE$$

and $NL \ne PSPACE$.

### Experiments to run with your AI

Predict first.

1. *"Compare BFS and Savitch reachability on a 30-node path: peak memory and number of calls."*
2. *"Write a QBF evaluator and return the winning strategy when true."* Predict the size of the strategy for 10 alternations.
3. *"Process a 10 GB log to find whether any request ID appears without a response, using only constant memory."* Predict what the AI says is impossible without more memory or passes.
4. *"Show why flipping accept and reject in an NFA-like search does not decide non-reachability."*

## Exam practice and answers

**1. Does Savitch give $L = NL$?**
No, only $NL \subseteq SPACE(\log^2 n)$.

**2. Why is TQBF in PSPACE yet exponential in time?**
Only one root-to-leaf path of the recursion is stored; all $2^n$ leaves are still visited.

**3. Show PSPACE is closed under complement. Why is it trivial here but not for NL?**
A deterministic decider's answer can be flipped. NL is nondeterministic, and needs inductive counting.

**4. Show that any PSPACE-hard language is NP-hard.**
SAT is in PSPACE, so SAT $\le_P$ the language, and reductions compose.

**5. Is $\forall x \exists y\,[(x \lor y)\land(\overline x \lor \overline y)]$ true?**
Yes: the strategy is $y = \overline{x}$. With the quantifiers swapped it is false.

**6. Why can't an NL machine keep a visited array?**
It needs $n$ bits; only $O(\log n)$ are available.

**Questions to ask when reviewing AI-written code:** What is the recursion depth and the size of each frame? Is something materialized that could be streamed or recomputed? For a game solver, is it proving a strategy or just finding one winning line?
