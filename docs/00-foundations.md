# Chapter 0 — Introduction & Mathematical Foundations

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch00.rs](../src/ch00.rs) (Rust) · [python/ch00.py](../python/ch00.py) (Python)

> **Why this chapter matters for your final exam:** Every theorem in this course is a mathematical statement about sets, strings, functions, graphs, and formal languages. Most lost exam points happen not because a student missed the automata idea, but because of sloppy set notation, an invalid induction base case, or a broken proof by contradiction.

### Learning Outcomes
After this chapter you should be able to:
- Read and write set-builder notation, and prove two sets equal by **double inclusion**.
- Classify functions (injective / surjective / bijective) and relations (reflexive / symmetric / transitive), and prove that an equivalence relation partitions its domain.
- Use the vocabulary of strings and languages ($\Sigma$, $\Sigma^*$, $\varepsilon$, $\emptyset$, concatenation, $L^*$, shortlex order) without confusing the objects involved.
- Negate statements with nested quantifiers — the skill behind every pumping-lemma proof.
- Write complete proofs by construction, contradiction, (strong / structural) induction, the pigeonhole principle, and diagonalization.
- Explain why $\Sigma^*$ is countable but the set of all languages is not, and why this forces unsolvable problems to exist.

---

## 0.1 Automata, Computability, and Complexity — The Big Picture

### Why this exists and when to use it

- **Problem:** Engineering effort cannot beat a theorem. This map tells you which requests are impossible (decide whether any program halts), which are probably intractable (optimal schedules for any input) and which merely need a stronger model (matching nested brackets).
- **Trade-off:** The theory speaks about worst cases and unbounded inputs, so it can sound more pessimistic than your real data.
- **When:** Use it before promising a feature that says *always*, *exactly* or *fast for every input*. The wrong move is to treat "hard in general" as "give up": restrict the input, approximate, or allow "unknown".


Theory of Computation asks one central question: **What are the fundamental capabilities and limitations of computers?** Sipser divides the course into three parts:

| Part | Chapters | Central Question | Typical Result |
|---|---|---|---|
| **Automata & Languages** | 1–2 | What can simple restricted machines (finite memory, one stack) compute? | Regular languages (DFA/NFA/Regex) $\subsetneq$ Context-free languages (CFG/PDA). |
| **Computability Theory** | 3–6 | What can *any* computer solve at all, given unlimited time and memory? | The Halting Problem ($HALT_{\text{TM}}$) and $A_{\text{TM}}$ are **undecidable**. |
| **Complexity Theory** | 7–10 | Among decidable problems, which ones are *practically* solvable (polynomial time/space)? | $\text{L} \subseteq \text{NL} = \text{coNL} \subseteq \text{P} \subseteq \text{NP} \subseteq \text{PSPACE} \subseteq \text{EXPTIME}$. |

**Problems as languages.** Throughout the course a *yes/no question* ("is this graph connected?", "does this program halt?") is modelled as a **language**: the set of all encodings of the inputs whose answer is *yes*. For example, the connectivity question becomes the language $\{\langle G\rangle \mid G \text{ is a connected undirected graph}\}$, where $\langle G\rangle$ is some fixed encoding of $G$ as a string (for instance, its vertex list followed by its edge list). "Can a machine solve the problem?" then becomes "can a machine recognize/decide this language?". This is why so much of Chapter 0 is about strings and sets of strings.

---

## 0.2 Mathematical Notions and Terminology

### Why this exists and when to use it

- **Problem:** Informal words such as "the set of inputs" or "the same kind of state" hide the mistakes that break proofs. Sets, functions, relations, graphs and strings make a claim precise enough to be refuted.
- **Trade-off:** Notation takes practice, and near-identical symbols ($\varepsilon$, $\emptyset$, $\{\varepsilon\}$) mean very different things.
- **When:** Use a set when order and repeats do not matter, a tuple when position has a role, an equivalence relation when you want to treat things as identical. Check all three properties: "differs by at most 1" is not an equivalence.


### Sets, Subsets, and Power Sets
- A **set** is an unordered collection of distinct objects (no duplicates). Write $a \in A$ ("$a$ is an element of $A$"), $\emptyset$ for the empty set, and $|A|$ for cardinality.
- **Subset:** $A \subseteq B$ means every element of $A$ is in $B$. **Proper subset:** $A \subsetneq B$ means $A \subseteq B$ and $A \neq B$.
- **Set operations:**
  - Union: $A \cup B = \{x \mid x \in A \text{ or } x \in B\}$
  - Intersection: $A \cap B = \{x \mid x \in A \text{ and } x \in B\}$
  - Difference: $A \setminus B = \{x \mid x \in A \text{ and } x \notin B\}$
  - Complement (relative to universe $U$): $\overline{A} = U \setminus A$
- **Power set:** $\mathcal{P}(A) = \{S \mid S \subseteq A\}$. If $|A| = n$, then $|\mathcal{P}(A)| = 2^n$.  
  *Exam connection:* In Chapter 1, the subset construction converts an $n$-state NFA into a DFA with up to $2^n$ states — literally $\mathcal{P}(Q)$!  
  *Code:* `power_set` in [ch00.rs](../src/ch00.rs) and [ch00.py](../python/ch00.py).

**More vocabulary.**
- *Set-builder notation* $\{x \mid P(x)\}$ is "the set of all $x$ such that $P(x)$ holds", e.g. $\{n \in \mathbb{N} \mid n \text{ is even}\} = \{0, 2, 4, \dots\}$. In this course $\mathbb{N} = \{0, 1, 2, \dots\}$ (some books start at 1 — state your convention when it matters).
- Order and repetition do not matter: $\{1, 2, 2\} = \{2, 1\}$, which has cardinality 2.
- **Disjoint** sets have $A \cap B = \emptyset$.
- **De Morgan's laws for sets:** $\overline{A \cup B} = \overline{A} \cap \overline{B}$ and $\overline{A \cap B} = \overline{A} \cup \overline{B}$. These turn closure under union + complement into closure under intersection (Chapter 1).
- $\emptyset$, $\{\emptyset\}$ and $\{\{\emptyset\}\}$ are three *different* sets: $|\emptyset| = 0$, $|\{\emptyset\}| = 1$. In particular $\mathcal{P}(\emptyset) = \{\emptyset\}$ (one subset: the empty one) and $\mathcal{P}(\mathcal{P}(\emptyset)) = \{\emptyset, \{\emptyset\}\}$.

**Why $|\mathcal{P}(A)| = 2^n$.** List $A = \{a_1, \dots, a_n\}$. A subset $S$ is fixed by answering $n$ independent yes/no questions "is $a_i \in S$?". The answers form an $n$-bit string, and every $n$-bit string gives exactly one subset, so subsets correspond bijectively to $\{0,1\}^n$, which has $2^n$ elements. (This is exactly how `power_set` enumerates subsets: bit $i$ of a counter `mask` says whether item $i$ is in.)

#### Worked Example 0.1 — proving a set identity by double inclusion
**Claim.** For all sets $A, B, C$: $A \setminus (B \cup C) = (A \setminus B) \cap (A \setminus C)$.

To prove $X = Y$ for sets, prove $X \subseteq Y$ **and** $Y \subseteq X$; to prove $X \subseteq Y$, take an arbitrary element of $X$ and show it lies in $Y$.

- ($\subseteq$) Let $x \in A \setminus (B \cup C)$. Then $x \in A$ and $x \notin B \cup C$. Since $x \notin B \cup C$, $x \notin B$ and $x \notin C$. So $x \in A \setminus B$ and $x \in A \setminus C$, i.e. $x \in (A \setminus B) \cap (A \setminus C)$.
- ($\supseteq$) Let $x \in (A \setminus B) \cap (A \setminus C)$. Then $x \in A$, $x \notin B$, and $x \notin C$. Being in neither $B$ nor $C$ means $x \notin B \cup C$, so $x \in A \setminus (B \cup C)$.

Both inclusions hold, so the sets are equal. $\blacksquare$ (Sanity check: $A = \{1,2,3\}$, $B = \{1\}$, $C = \{2\}$ gives $\{3\}$ on both sides.)

### Sequences, Tuples, and Cartesian Products
- A **sequence** is an ordered list (duplicates allowed), written $(a_1, a_2, \dots, a_k)$ (a **$k$-tuple**).
- **Cartesian product:** $A \times B = \{(a, b) \mid a \in A, b \in B\}$, with $|A \times B| = |A| \cdot |B|$.
- $A^k = \underbrace{A \times A \times \dots \times A}_{k\text{ times}}$.

Unlike sets, order and repetition matter in tuples: $(1, 2) \neq (2, 1)$ and $(1, 1)$ is a legitimate pair. A 2-tuple is an **ordered pair**. Example: $\{0,1\} \times \{a, b, c\} = \{(0,a), (0,b), (0,c), (1,a), (1,b), (1,c)\}$, six pairs as the formula $2 \cdot 3$ predicts.

*Exam connection:* every machine in this course is defined as a tuple — a DFA is a 5-tuple $(Q, \Sigma, \delta, q_0, F)$, a CFG a 4-tuple, a Turing machine a 7-tuple — and the transition function of a DFA has domain $Q \times \Sigma$.

### Functions and Relations
- A **function** $f : D \to R$ maps each element of domain $D$ to **exactly one** element of range (codomain) $R$.
  - **Injective (one-to-one):** $f(x) = f(y) \implies x = y$.
  - **Surjective (onto):** $\forall y \in R, \exists x \in D$ such that $f(x) = y$.
  - **Bijective (correspondence):** Both injective and surjective. Two sets have the same cardinality iff there is a bijection between them.
- A **binary relation** $R$ on $A$ is a subset $R \subseteq A \times A$.
- An **equivalence relation** $\sim$ on $A$ satisfies three axioms for all $x, y, z \in A$:
  1. **Reflexive:** $x \sim x$
  2. **Symmetric:** $x \sim y \implies y \sim x$
  3. **Transitive:** $(x \sim y \land y \sim z) \implies x \sim z$
  - *Key theorem:* Every equivalence relation partitions $A$ into disjoint **equivalence classes** $[x] = \{y \in A \mid y \sim x\}$.  
  - *Exam connection:* The **Myhill–Nerode Theorem** (Chapter 1) is literally an equivalence relation on $\Sigma^*$!  
  - *Code:* `is_equivalence_relation` and `equivalence_classes` in [ch00.rs](../src/ch00.rs) and [ch00.py](../python/ch00.py).

**Functions in more detail.**
- A function of $k$ arguments $f : A_1 \times \dots \times A_k \to R$ is a **$k$-ary** function; $k$ is its **arity**. Example: $\delta : Q \times \Sigma \to Q$ is binary.
- The **image** (some books say *range*) of $f$ is $\{f(x) \mid x \in D\}$; $f$ is surjective exactly when the image is all of $R$.
- A **predicate** (property) is a function whose codomain is $\{\text{TRUE}, \text{FALSE}\}$. A $k$-ary relation is the same thing as a $k$-ary predicate: $R(a_1, \dots, a_k)$ is true iff $(a_1, \dots, a_k) \in R$.
- Examples on $\mathbb{N}$: $f(n) = 2n$ is injective but not surjective onto $\mathbb{N}$ (1 is missed); $g(n) = \lfloor n/2 \rfloor$ is surjective but not injective ($g(2) = g(3) = 1$); $h(n) = n$ is bijective.
- **Counting** (for finite $|A| = m$, $|B| = n$): there are $n^m$ functions $A \to B$ (each of the $m$ inputs independently picks one of $n$ outputs); $n(n-1)\cdots(n-m+1)$ injective ones; and $2^{m^2}$ binary relations on $A$ (each of the $m^2$ pairs is in or out). E.g. a 3-element set has $2^9 = 512$ relations, of which exactly 5 are equivalence relations.

**Properties of relations — know a counterexample for each.**

| Relation on | Reflexive | Symmetric | Transitive | Equivalence? |
|---|---|---|---|---|
| $=$ on any set | yes | yes | yes | yes |
| $\le$ on $\mathbb{N}$ | yes | **no** ($1 \le 2$, $2 \not\le 1$) | yes | no (a *partial order*) |
| $<$ on $\mathbb{N}$ | **no** | no | yes | no |
| "differ by at most 1" on $\mathbb{Z}$ | yes | yes | **no** ($0,1,2$) | no |
| "same length" on $\Sigma^*$ | yes | yes | yes | yes — classes $\Sigma^0, \Sigma^1, \Sigma^2, \dots$ |

**Theorem (equivalence classes partition $A$).** If $\sim$ is an equivalence relation on $A$, then (i) every $x \in A$ lies in some class, and (ii) any two classes are either equal or disjoint.

*Proof.* (i) By reflexivity $x \sim x$, so $x \in [x]$. (ii) Suppose $[x] \cap [y] \neq \emptyset$; pick $z$ in both, so $z \sim x$ and $z \sim y$. By symmetry $x \sim z$, and by transitivity $x \sim y$. Now let $w \in [x]$, so $w \sim x$; with $x \sim y$, transitivity gives $w \sim y$, so $w \in [y]$. Hence $[x] \subseteq [y]$, and the symmetric argument (using $y \sim x$) gives $[y] \subseteq [x]$. So $[x] = [y]$. $\blacksquare$

#### Worked Example 0.2 — a Myhill–Nerode-style equivalence on strings
Define $x \sim y$ on $\{0,1\}^*$ iff "$x$ and $y$ end with the same symbol, or both are $\varepsilon$". Reflexive and symmetric are immediate. Transitive: if $x \sim y$ and $y \sim z$, then the last symbol of $x$ equals that of $y$, which equals that of $z$ (or all three are $\varepsilon$, since $\varepsilon$ is related only to itself), so $x \sim z$. There are exactly **three classes**: $\{\varepsilon\}$, $\{w \mid w \text{ ends in } 0\}$, and $\{w \mid w \text{ ends in } 1\}$. In Chapter 1, a DFA for "ends in 1" needs one state per class of a relation like this one.

### Graphs and Trees
- **Undirected graph** $G = (V, E)$: vertices $V$ and unordered edges $E \subseteq \{\{u, v\} \mid u, v \in V\}$.
- **Directed graph (digraph)** $G = (V, E)$: ordered pairs $(u, v) \in V \times V$.
- **Degree** of $v$: number of incident edges. **Handshaking Lemma:** $\sum_{v \in V} \deg(v) = 2|E|$ (hence every graph has an even number of odd-degree vertices).
- **Path** from $u$ to $v$: sequence of vertices connected by edges. A **simple path** repeats no vertices. A **cycle** is a path starting and ending at the same vertex.
- **Tree:** a connected, acyclic undirected graph ($|E| = |V| - 1$).  
  *Code:* `reachable` (BFS) and `has_cycle` (3-color DFS) in [ch00.rs](../src/ch00.rs) and [ch00.py](../python/ch00.py).

**More vocabulary.** A graph is **connected** if every two vertices are joined by a path; a digraph is **strongly connected** if there is a directed path from every vertex to every other. In a digraph each vertex has an **out-degree** and an **in-degree**. $H$ is a **subgraph** of $G$ if its vertices and edges are subsets of $G$'s. In a **labeled graph** edges carry labels — a DFA state diagram is a labeled digraph. A **rooted tree** has a designated root; vertices of degree 1 other than the root are **leaves**. (We assume no self-loops or repeated edges in undirected graphs unless stated.) A cycle in an undirected graph must have at least 3 vertices; in a digraph a self-loop is a cycle of length 1.

**Why the Handshaking Lemma holds.** Count pairs (vertex, incident edge). Counting by vertex gives $\sum_v \deg(v)$; counting by edge gives 2 per edge (its two endpoints). Same set counted twice, so the totals agree. Since the sum is even, the odd terms must come in an even number.

**Theorem (trees).** Every tree with $n \ge 1$ vertices has exactly $n - 1$ edges.

*Proof by induction on $n$.* Base $n = 1$: one vertex, no possible edge, $0 = n - 1$. Step: let $T$ have $n + 1 \ge 2$ vertices. Take a longest simple path $v_0 v_1 \dots v_k$ in $T$ ($k \ge 1$ because $T$ is connected with $\ge 2$ vertices). Its end $v_k$ has degree 1: any other neighbour $u$ would either lie on the path (closing a cycle) or extend the path (contradicting maximality). Removing $v_k$ and its single edge leaves a graph that is still acyclic and still connected (no path between two other vertices used $v_k$ as an inner vertex, since $v_k$ has one neighbour), so it is a tree with $n$ vertices and, by the IH, $n - 1$ edges. Adding back gives $n$ edges $= (n+1) - 1$. $\blacksquare$

**Encoding graphs as input.** `reachable([[1], [2], [], []], 0)` uses an *adjacency list*: entry $i$ lists the out-neighbours of vertex $i$. Here $0 \to 1 \to 2$, and 3 is isolated, so the answer is `[True, True, True, False]`. BFS visits each vertex and edge at most once — $O(|V| + |E|)$ time — which is why reachability (the language $PATH$) is in P (Chapter 7) and, with a cleverer method, in NL (Chapter 8).

### Strings and Formal Languages (Crucial Notation!)
- **Alphabet** $\Sigma$: a **finite, nonempty** set of symbols (e.g., $\Sigma = \{0, 1\}$).
- **String (word)** $w$ over $\Sigma$: a finite sequence of symbols from $\Sigma$.
  - Length $|w|$: number of symbols in $w$.
  - **Empty string** $\varepsilon$: the unique string of length $0$. (**Never** confuse $\varepsilon$ with $\emptyset$! $\{\varepsilon\}$ has size 1; $\emptyset$ has size 0.)
  - **Reverse** $w^{\mathcal{R}}$: symbols of $w$ in reverse order.
  - **Concatenation** $xy$: string $x$ followed by $y$, with $x\varepsilon = \varepsilon x = x$.
  - **Power** $w^k$: $w$ concatenated $k$ times ($w^0 = \varepsilon$).
  - **Kleene star** $\Sigma^*$: the set of *all* finite strings over $\Sigma$ (including $\varepsilon$). Note $\Sigma^*$ is **countably infinite**!
  - **Shortlex (string) order:** order strings by length first, then lexicographically: $\varepsilon, 0, 1, 00, 01, 10, 11, \dots$
- **Language** $L$: **any subset** $L \subseteq \Sigma^*$.
  - A language can be finite, countably infinite, empty ($\emptyset$), or $\{\varepsilon\}$.
  - The set of *all* languages over $\Sigma$ is $\mathcal{P}(\Sigma^*)$, which is **uncountable**! (This is why uncomputable languages must exist in Chapter 4.)

**Substrings, prefixes, suffixes.** $z$ is a **substring** of $w$ if $w = xzy$ for some strings $x, y$; a **prefix** if $w = zy$; a **suffix** if $w = xz$. A *proper* prefix is a prefix $\neq w$. Example: the prefixes of $011$ are $\varepsilon, 0, 01, 011$. A language is **prefix-free** if no member is a proper prefix of another member (e.g. $\{0, 10, 11\}$ is prefix-free, $\{0, 01\}$ is not).

**Counting strings.** $|\Sigma^n| = |\Sigma|^n$ (each of $n$ positions has $|\Sigma|$ choices). Over $\{0,1\}$ there are $1 + 2 + \dots + 2^n = 2^{n+1} - 1$ strings of length at most $n$; e.g. $7$ strings of length $\le 2$.

**Lexicographic vs shortlex.** Pure dictionary order on $\{0,1\}^*$ starts $\varepsilon, 0, 00, 000, \dots$ and *never reaches* $1$ — it is not a list in which every string appears at a finite position. Shortlex fixes this, which is why we use it whenever we enumerate $\Sigma^*$. A neat formula for $\{0,1\}^*$: the 0-based shortlex position of $w$ is (the number whose binary representation is $1w$) minus 1. For $w = 01$: $101_2 - 1 = 4$, and indeed the list is $\varepsilon\,(0), 0\,(1), 1\,(2), 00\,(3), 01\,(4)$.

**Operations on languages** (defined fully in Chapter 1; you need the notation now). For $A, B \subseteq \Sigma^*$:
- $AB = A \circ B = \{xy \mid x \in A, y \in B\}$; $A^0 = \{\varepsilon\}$, $A^{k+1} = A^k A$;
- $A^* = \bigcup_{k \ge 0} A^k$ (zero or more pieces, so always $\varepsilon \in A^*$), and $A^+ = AA^* = \bigcup_{k \ge 1} A^k$;
- $A^{\mathcal{R}} = \{w^{\mathcal{R}} \mid w \in A\}$, and $\overline{A} = \Sigma^* \setminus A$.

#### Worked Example 0.3 — concatenating languages
Let $A = \{a, ab\}$ and $B = \{\varepsilon, b\}$. Form all four products: $a\varepsilon = a$, $ab$, $ab\,\varepsilon = ab$, $abb$. So $AB = \{a, ab, abb\}$ — only **3** strings, because $ab$ arises twice. In general $|AB| \le |A| \cdot |B|$, with equality only when no string has two factorizations. Also $AA = \{aa, aab, aba, abab\}$, and $A\emptyset = \emptyset$ (no $y \in \emptyset$ to append), while $A\{\varepsilon\} = A$.

**A first string proof.** *Claim:* $(xy)^{\mathcal{R}} = y^{\mathcal{R}} x^{\mathcal{R}}$ for all strings $x, y$. *Proof by induction on $|y|$.* Base $|y| = 0$: $y = \varepsilon$ and both sides equal $x^{\mathcal{R}}$. Step: write $y = y'a$ with $a \in \Sigma$, $|y'| = |y| - 1$. Reversing a string that ends in $a$ puts $a$ first, so $(xy'a)^{\mathcal{R}} = a\,(xy')^{\mathcal{R}} = a\, y'^{\mathcal{R}} x^{\mathcal{R}}$ (IH), and $a\,y'^{\mathcal{R}} = (y'a)^{\mathcal{R}} = y^{\mathcal{R}}$. $\blacksquare$

### Boolean Logic
- Operations: $\neg$ (NOT), $\land$ (AND), $\lor$ (OR), $\oplus$ (XOR), $\to$ (implication: $P \to Q \equiv \neg P \lor Q$), $\leftrightarrow$ (iff).
- **De Morgan's Laws:** $\neg(P \land Q) \equiv \neg P \lor \neg Q$ and $\neg(P \lor Q) \equiv \neg P \land \neg Q$.
- **Distributive Laws:** $P \land (Q \lor R) \equiv (P \land Q) \lor (P \land R)$ and $P \lor (Q \land R) \equiv (P \lor Q) \land (P \lor R)$.
- **Contrapositive:** $(P \to Q) \equiv (\neg Q \to \neg P)$. (**Never** confuse with the converse $Q \to P$!)

**Truth table for implication and its relatives** (1 = true):

| $P$ | $Q$ | $P \to Q$ | contrapositive $\neg Q \to \neg P$ | converse $Q \to P$ |
|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 1 |
| 0 | 1 | 1 | 1 | **0** |
| 1 | 0 | 0 | 0 | 1 |
| 1 | 1 | 1 | 1 | 1 |

Columns 3 and 4 agree on every row, so they are equivalent; column 5 differs on rows 2 and 3. Note that $P \to Q$ is *true* whenever $P$ is false ("vacuous truth") — this is why "every string in $\emptyset$ has property $X$" is true.

**Formulas you will meet again.** A **Boolean formula** is built from variables, constants and $\neg, \land, \lor$. It is **satisfiable** if some assignment makes it true. A **literal** is a variable or its negation; a **clause** is an OR of literals; a formula is in **conjunctive normal form (CNF)** if it is an AND of clauses, e.g. $(x \lor \neg y) \land (\neg x \lor y \lor z)$. Deciding satisfiability of CNF formulas ($SAT$, $3SAT$) is the first NP-complete problem (Chapter 7).

**Quantifiers and how to negate them.** $\forall x\, P(x)$ means "for every $x$"; $\exists x\, P(x)$ means "there is some $x$". Negation swaps them and pushes $\neg$ inward:
$$\neg \forall x\, P(x) \equiv \exists x\, \neg P(x), \qquad \neg \exists x\, P(x) \equiv \forall x\, \neg P(x).$$
For example, the negation of "$\exists p\, \forall s\, (|s| \ge p \to \exists$ a good split of $s)$" is "$\forall p\, \exists s\, (|s| \ge p \land$ every split of $s$ is bad$)$" — note that $\neg(A \to B) \equiv A \land \neg B$. This exact negation is the structure of every pumping-lemma proof in Chapters 1 and 2: *for whatever $p$ the opponent picks, you exhibit one long string all of whose splits fail.*

---

## 0.3–0.4 Definitions, Theorems, and Proof Techniques

### Why this exists and when to use it

- **Problem:** Tests check finitely many inputs; the claims here cover all strings and all programs, and a claim of impossibility cannot be tested at all.
- **Trade-off:** A proof takes longer than a test and proves only what was stated, about the model, not about your implementation.
- **When:** Construct for *there exists*, contradict for *there is no*, induct for *every length*, pigeonhole for *two must coincide*. The wrong choice is offering examples for a *for all* statement.


Mathematical writing uses fixed words. A **definition** fixes the meaning of a term. A **theorem** is a proven statement of importance; a **lemma** is a helper statement proved on the way; a **corollary** follows quickly from a theorem. A **proof** is a convincing argument, at a level of detail the reader can check, that a statement is true *in every case it covers*.

**How to find a proof (practical advice).** (1) Rewrite the statement precisely: what is assumed, what must be shown, which quantifiers are involved? An "iff" is two proofs. (2) Try small examples to see *why* it is true; if an example breaks it, you have a counterexample instead. (3) Try the simplest relevant technique below. (4) Write the final proof so every step follows from earlier ones, then re-read it as a sceptic.

Every proof on a Theory of Computation final exam uses one of five templates:

### 1. Proof by Construction
To prove "there exists an object with property $P$" (e.g., "the class of regular languages is closed under union"), explicitly **construct** the object (e.g., the product DFA) and **prove** it satisfies property $P$.

**Worked example (original).** *Claim:* for every $n \ge 1$ there are $n$ consecutive positive integers, none of them prime.
*Construction:* let $N = (n+1)!$ and take $N + 2, N + 3, \dots, N + (n+1)$ — that is $n$ consecutive integers. *Verification:* for $2 \le k \le n + 1$, $k$ divides $(n+1)!$ and $k$ divides $k$, so $k$ divides $N + k$; since $1 < k < N + k$, the number $N + k$ is composite. For $n = 4$: $N = 120$, giving $122, 123, 124, 125$, divisible by $2, 3, 4, 5$ respectively. $\blacksquare$

The two-part shape — *describe the object, then prove it works* — is exactly how closure proofs in Chapter 1 and every reduction in Chapters 5 and 7 are written. Forgetting the second part is the most common way to lose marks.

### 2. Proof by Contradiction
Assume the statement is **false** ($\neg P$), derive a logical impossibility (e.g., $1 = 0$, or a machine both accepts and rejects the same input), and conclude $P$ must be true.
- *Classic example:* $\sqrt{2}$ is irrational. Suppose $\sqrt{2} = m/n$ in lowest terms ($\gcd(m,n)=1$). Then $2n^2 = m^2 \implies m$ is even ($m=2k$) $\implies 2n^2 = 4k^2 \implies n^2 = 2k^2 \implies n$ is even. Contradiction!
  (The step "$m^2$ even $\implies m$ even" is itself a contrapositive: if $m$ is odd, $m = 2j+1$, then $m^2 = 4j^2 + 4j + 1$ is odd. The contradiction is that both $m$ and $n$ are even although $\gcd(m, n) = 1$.)
- *Where it appears on finals:* Pumping Lemma proofs (Ch 1 & 2), undecidability via diagonalization (Ch 4), and reductions (Ch 5).

**Worked example (original).** *Claim:* $\log_2 3$ is irrational.
*Proof.* Suppose not: $\log_2 3 = m/n$ for integers $m, n$ with $n \ge 1$. Since $\log_2 3 > 0$, also $m \ge 1$. Then $2^{m/n} = 3$, so $2^m = 3^n$. The left side is even (as $m \ge 1$) and the right side is odd (a product of odd numbers). An even number cannot equal an odd number — contradiction. $\blacksquare$

### 3. Proof by Mathematical Induction
To prove $P(n)$ holds for all integers $n \ge n_0$:
1. **Base case:** Prove $P(n_0)$ directly.
2. **Induction hypothesis (IH):** Assume $P(k)$ holds for an arbitrary $k \ge n_0$ (or for **strong induction**, assume $P(j)$ holds for all $n_0 \le j \le k$).
3. **Inductive step:** Prove $P(k + 1)$ using the IH.
- *Where it appears on finals:* Correctness of DFA state invariants, NFA $\equiv$ DFA, CFG derivation length, and structural induction on regexes/parse trees.

**Worked example — ordinary induction.** *Claim:* $2^n > n^2$ for every integer $n \ge 5$.
- Base $n = 5$: $32 > 25$. ✓ (The claim is false at $n = 3$, since $8 < 9$, and $n = 4$ gives equality $16 = 16$ — the base case is where the claim *starts*, so choose it carefully.)
- Step: assume $2^k > k^2$ for some $k \ge 5$. Then $2^{k+1} = 2 \cdot 2^k > 2k^2$. It remains to show $2k^2 \ge (k+1)^2$, i.e. $k^2 \ge 2k + 1$, i.e. $k^2 - 2k - 1 \ge 0$. For $k \ge 5$, $k^2 - 2k - 1 = k(k-2) - 1 \ge 5 \cdot 3 - 1 > 0$. ✓ So $2^{k+1} > (k+1)^2$. $\blacksquare$

**Worked example — strong induction.** *Claim:* every integer $n \ge 2$ is a product of one or more primes.
- Base $n = 2$: 2 is prime (a product of one prime).
- Step: assume every $j$ with $2 \le j \le k$ is a product of primes, and consider $k + 1$. If $k + 1$ is prime, done. Otherwise $k + 1 = ab$ with $2 \le a, b \le k$; by the IH both $a$ and $b$ are products of primes, so $ab$ is too. $\blacksquare$
Ordinary induction would not work here: knowing the claim for $k$ alone says nothing about the factors $a, b$ of $k+1$.

**Structural induction** proves a property for every object built by a recursive definition: show it for the base objects and show that each building rule preserves it. *Example (preview of Chapter 1):* every regular expression built **without** star describes a finite language. Base: $a$, $\varepsilon$, $\emptyset$ describe languages of size 1, 1, 0. Union: $|L(R_1) \cup L(R_2)| \le |L(R_1)| + |L(R_2)|$, finite. Concatenation: $|L(R_1)L(R_2)| \le |L(R_1)| \cdot |L(R_2)|$, finite. No other rules are used, so every star-free expression gives a finite language. $\blacksquare$

### 4. Pigeonhole Principle
If $n + 1$ pigeons are placed into $n$ holes, at least one hole contains $\ge 2$ pigeons.
- *Where it appears on finals:* The **entire proof** of the Regular Pumping Lemma (a DFA with $p$ states processing a string of length $\ge p$ visits $p+1$ states, so some state repeats!).

**General form.** If $m$ objects go into $k$ boxes, some box holds at least $\lceil m/k \rceil$ objects (otherwise the total is at most $k(\lceil m/k \rceil - 1) < m$).

**Worked example (shortening an accepted string).** *Claim:* if a DFA $M$ with $k$ states accepts at least one string, then it accepts some string of length at most $k - 1$.
*Proof.* Let $w$ be a *shortest* string accepted by $M$, and suppose for contradiction $|w| = n \ge k$. Reading $w$, $M$ passes through $n + 1 \ge k + 1$ states $r_0, r_1, \dots, r_n$ (with $r_n$ accepting). By pigeonhole, $r_i = r_j$ for some $i < j$. Delete the symbols $w_{i+1} \dots w_j$: on the shorter string $w' = w_1 \dots w_i\, w_{j+1} \dots w_n$, the machine reaches $r_i = r_j$ after $i$ symbols and then follows the same path as before to $r_n$, so $w'$ is accepted, and $|w'| = n - (j - i) < n$. This contradicts the choice of $w$ as shortest. $\blacksquare$
Consequence: to test whether $L(M) = \emptyset$ you only need to try strings shorter than $k$ — or, better, search the state graph (Chapter 4's $E_{\text{DFA}}$).

### 5. Diagonalization (Preview of Ch 4)
Given a list $s_0, s_1, \dots, s_{n-1}$ of $n$-bit strings, construct $d$ by flipping the $i$-th bit of $s_i$: $d[i] = 1 - s_i[i]$. Then $d$ differs from every $s_i$ at position $i$, so $d$ is guaranteed not to be in the list.
- *Code:* `cantor_diagonal_bitstring` in [ch00.rs](../src/ch00.rs) and [ch00.py](../python/ch00.py).

**Worked example.** List $s_0 = 0110$, $s_1 = 1010$, $s_2 = 0001$, $s_3 = 1111$. The diagonal bits are $s_0[0] = 0$, $s_1[1] = 0$, $s_2[2] = 0$, $s_3[3] = 1$; flipping gives $d = 1110$, which indeed differs from $s_i$ in position $i$ for each $i$.

**Countable and uncountable.** A set $S$ is **countable** if it is finite or there is a bijection $\mathbb{N} \to S$ (equivalently, its elements can be listed $x_0, x_1, x_2, \dots$ so that every element appears at some finite position). An infinite set with no such list is **uncountable**.
- $\mathbb{Z}$ is countable: $0, 1, -1, 2, -2, \dots$
- $\mathbb{N} \times \mathbb{N}$ is countable: list pairs by diagonals $i + j = 0, 1, 2, \dots$. The **Cantor pairing function** $\pi(i, j) = \frac{(i+j)(i+j+1)}{2} + j$ gives each pair's position, e.g. $\pi(3, 0) = 6$, $\pi(2, 1) = 7$, $\pi(0, 3) = 9$. Hence $\mathbb{Q}$ (fractions $m/n$) is countable too.
- $\Sigma^*$ is countable: the shortlex list contains every string at a finite position (there are only finitely many strings of each length).
- A countable union of countable sets is countable (list them along diagonals, as for $\mathbb{N} \times \mathbb{N}$).

**Theorem (Cantor).** For every set $A$, there is no surjection $f : A \to \mathcal{P}(A)$. In particular $\mathcal{P}(\mathbb{N})$ is uncountable.

*Proof.* Let $f : A \to \mathcal{P}(A)$ be any function. Define the "diagonal" set $D = \{a \in A \mid a \notin f(a)\}$. Suppose $D = f(d)$ for some $d \in A$. If $d \in D$, then by the definition of $D$, $d \notin f(d) = D$; if $d \notin D = f(d)$, then by definition $d \in D$. Either way we have a contradiction, so $D$ is not in the image of $f$. $\blacksquare$
The bit-flipping picture is the same argument: row $a$ is the characteristic sequence of $f(a)$, and $D$ flips the diagonal.

**Consequence for computing.** Every Turing machine (or program) is a finite string over a fixed alphabet, so there are only countably many machines, and each recognizes one language. But the languages over $\Sigma$ form the uncountable set $\mathcal{P}(\Sigma^*)$. Therefore **some languages are recognized by no machine at all**. Chapter 4 makes this concrete with $A_{\text{TM}}$.

---

## Common Final Exam Pitfalls

1. **Confusing $\emptyset$ and $\{\varepsilon\}$:** $\emptyset \cdot L = \emptyset$, whereas $\{\varepsilon\} \cdot L = L$. Also $\emptyset^* = \{\varepsilon\}$ (zero copies of anything gives $\varepsilon$!).
2. **Proving "only one direction" of an iff ($\iff$):** Whenever a theorem says "$A$ iff $B$" (e.g., "$L(M) = L$"), you must prove **both** $w \in L \implies M \text{ accepts } w$ AND $M \text{ accepts } w \implies w \in L$.
3. **Forgetting the induction base case** or applying the induction hypothesis to $k+1$ instead of $k$.
4. **Assuming a finite set of test cases is a proof:** Code tests check finite instances; proofs quantify over *all* strings in $\Sigma^*$.
5. **Confusing $\in$ and $\subseteq$:** $\varepsilon \in \Sigma^*$ and $\{\varepsilon\} \subseteq \Sigma^*$, but $\varepsilon \subseteq \Sigma^*$ is meaningless. Likewise $\emptyset \subseteq A$ for every $A$, but $\emptyset \in A$ only if $A$ actually contains the empty set as an element.
6. **Counting $|AB|$ as $|A| \cdot |B|$:** duplicates collapse (Worked Example 0.3).
7. **Negating quantifiers wrongly:** the negation of "for all splits, pumping works" is "*some* split fails", not "all splits fail". Write the quantifiers out before negating.
8. **Proving the converse instead of the contrapositive:** to prove $P \to Q$ you may prove $\neg Q \to \neg P$, never $Q \to P$.
9. **"Countable" means "finite":** no — $\mathbb{N}$, $\Sigma^*$ and the set of all Turing machines are infinite but countable. Uncountability needs a diagonal argument (or a bijection with a known uncountable set).
10. **Calling a contradiction proof "done" without naming the contradiction:** say explicitly which assumption or known fact is violated.

---

## Final Exam Cheat Sheet — Foundations

| Object | Key facts |
|---|---|
| Sets | $X = Y$ ⇔ $X \subseteq Y$ and $Y \subseteq X$; $\lvert\mathcal{P}(A)\rvert = 2^{\lvert A\rvert}$; $\lvert A \times B\rvert = \lvert A\rvert\lvert B\rvert$; De Morgan |
| Functions | $n^m$ functions from an $m$-set to an $n$-set; bijection ⇔ same size |
| Equivalence relations | reflexive + symmetric + transitive ⇔ partition into classes |
| Graphs | $\sum \deg = 2\lvert E\rvert$; tree on $n$ vertices has $n-1$ edges; BFS reachability $O(\lvert V\rvert + \lvert E\rvert)$ |
| Strings | $\lvert\Sigma^n\rvert = \lvert\Sigma\rvert^n$; $(xy)^{\mathcal{R}} = y^{\mathcal{R}}x^{\mathcal{R}}$; shortlex lists all of $\Sigma^*$ |
| Languages | $L\emptyset = \emptyset$, $L\{\varepsilon\} = L$, $\emptyset^* = \{\varepsilon\}$, $\varepsilon \in L^*$ always |
| Logic | $P \to Q \equiv \neg P \lor Q \equiv \neg Q \to \neg P$; $\neg\forall \equiv \exists\neg$; $\neg(A \to B) \equiv A \land \neg B$ |
| Countability | $\mathbb{N}, \mathbb{Z}, \mathbb{Q}, \mathbb{N}^2, \Sigma^*$, all TMs: countable. $\mathcal{P}(\mathbb{N})$, all languages, $\mathbb{R}$: uncountable |
| Proof templates | construct + verify; assume ¬P → contradiction; base + step (strong/structural); pigeonhole; diagonal $D = \{a \mid a \notin f(a)\}$ |

**Check it yourself** (standard library only; run with `python3 -I`):
```python
import itertools
# |P(A)| = 2^n and the Cantor pairing function is a bijection onto an initial segment
assert len([c for r in range(4) for c in itertools.combinations("abc", r)]) == 8
pi = lambda i, j: (i + j) * (i + j + 1) // 2 + j
assert sorted(pi(i, j) for i in range(20) for j in range(20) if i + j < 20) == list(range(210))
# shortlex position of w over {0,1} is int("1"+w, 2) - 1
words = [''.join(t) for n in range(5) for t in itertools.product("01", repeat=n)]
assert all(int("1" + w, 2) - 1 == k for k, w in enumerate(words))
print("all checks passed")
```

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Give three small relations, each failing exactly one equivalence property." Predict which is hardest to build on two elements.
2. "Find the flaw: every graph with n nodes and n-1 edges is a tree (by induction)." The claim is false; see whether the AI says so or patches the proof.
3. "List the first 20 binary strings in shortlex and in dictionary order." Predict where `1` appears in each.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Prove that for any finite alphabet $\Sigma$, $\Sigma^*$ is countably infinite, whereas the set of all languages over $\Sigma$ is uncountable.  

   **Solution.** *Part 1: $\Sigma^*$ is countably infinite.* It is infinite because $\Sigma \neq \emptyset$: if $a \in \Sigma$, then $\varepsilon, a, aa, \dots$ are distinct. Fix an order on the $k = |\Sigma|$ symbols and list strings in shortlex order: all strings of length 0, then of length 1 in dictionary order, then length 2, and so on. There are $k^n$ strings of length $n$ — finitely many — so a string of length $n$ appears at a position less than $1 + k + \dots + k^n$, a finite number. Thus the list $s_0, s_1, s_2, \dots$ contains every string exactly once, and $i \mapsto s_i$ is a bijection $\mathbb{N} \to \Sigma^*$.

   *Part 2: the set of languages is uncountable.* Suppose for contradiction the languages could be listed $L_0, L_1, L_2, \dots$. Define $D = \{s_i \mid s_i \notin L_i\}$. $D$ is a language over $\Sigma$, so $D = L_j$ for some $j$. Ask whether $s_j \in D$: by the definition of $D$, $s_j \in D \iff s_j \notin L_j = D$ — a contradiction. Hence no list contains every language. (In bit form: the $i$-th bit of $\chi_D$ is the flipped $i$-th bit of $\chi_{L_i}$.) $\blacksquare$

2. **Q:** Let $R$ be the relation on $\mathbb{Z}$ defined by $a \sim b \iff a \equiv b \pmod 3$. Prove $R$ is an equivalence relation and list its equivalence classes.  

   **Solution.** Recall $a \equiv b \pmod 3$ means $3 \mid (a - b)$, i.e. $a - b = 3t$ for some integer $t$. *Reflexive:* $a - a = 0 = 3 \cdot 0$. *Symmetric:* if $a - b = 3t$ then $b - a = 3(-t)$. *Transitive:* if $a - b = 3t$ and $b - c = 3u$, adding gives $a - c = 3(t + u)$. So $\sim$ is an equivalence relation. *Classes:* by the division algorithm every integer is $3q + r$ with $r \in \{0, 1, 2\}$, and $a \sim r$; distinct $r, r' \in \{0,1,2\}$ are not related since $0 < |r - r'| < 3$. So there are exactly three classes: $[0] = \{\dots, -3, 0, 3, 6, \dots\}$, $[1] = \{\dots, -2, 1, 4, \dots\}$, $[2] = \{\dots, -1, 2, 5, \dots\}$. Note $-1 \in [2]$ because $-1 - 2 = -3$.

3. **Q:** Prove by induction that a full binary tree with $k$ leaves has $2k - 1$ total nodes.  

   **Solution.** A *full* binary tree is a rooted tree in which every node has either 0 or 2 children. We use induction on $k \ge 1$. *Base* $k = 1$: if the root had 2 children there would be at least 2 leaves, so the tree is the root alone: $1 = 2 \cdot 1 - 1$ node. *Step:* let $T$ be full with $k \ge 2$ leaves, and assume the claim for full trees with $k - 1$ leaves. Since $k \ge 2$, the root is not a leaf. Let $v$ be a leaf of maximum depth; it is not the root, so it has a parent $u$, and $u$ has a second child $v'$ (fullness). If $v'$ had children, they would be deeper than $v$, so $v'$ is also a leaf. Delete $v$ and $v'$: $u$ now has 0 children, so the result $T'$ is still full, with $k - 2 + 1 = k - 1$ leaves ($v, v'$ gone, $u$ became a leaf). By the IH $T'$ has $2(k-1) - 1 = 2k - 3$ nodes, so $T$ has $2k - 3 + 2 = 2k - 1$. $\blacksquare$

4. **Q:** Prove or disprove: for all sets $A, B$, $\mathcal{P}(A \cup B) = \mathcal{P}(A) \cup \mathcal{P}(B)$.

   **Solution.** *False.* Counterexample: $A = \{1\}$, $B = \{2\}$. Then $\{1, 2\} \in \mathcal{P}(A \cup B)$, but $\{1,2\} \not\subseteq A$ and $\{1, 2\} \not\subseteq B$, so $\{1,2\} \notin \mathcal{P}(A) \cup \mathcal{P}(B)$. (Sizes confirm it: $4$ versus $|\{\emptyset, \{1\}, \{2\}\}| = 3$.) What *is* true is the inclusion $\mathcal{P}(A) \cup \mathcal{P}(B) \subseteq \mathcal{P}(A \cup B)$: if $S \subseteq A$ or $S \subseteq B$, then $S \subseteq A \cup B$.

5. **Q:** (a) How many languages over $\{0, 1\}$ contain only strings of length at most 2? (b) How many of those contain $\varepsilon$? (c) Is the set of *finite* languages over $\{0,1\}$ countable?

   **Solution.** (a) The strings of length $\le 2$ are $\varepsilon, 0, 1, 00, 01, 10, 11$ — seven of them. Each such language is a subset of this 7-element set, so there are $2^7 = 128$. (b) Fix $\varepsilon$ in; the other 6 strings are free: $2^6 = 64$. (c) Yes. Let $F_n$ be the set of languages all of whose strings have length $\le n$; $F_n$ is finite ($2^{2^{n+1}-1}$ members). Every finite language lies in some $F_n$ (take $n$ = its longest string's length), so the finite languages are $\bigcup_{n \ge 0} F_n$, a countable union of finite sets, hence countable: list $F_0$, then the new members of $F_1$, then of $F_2$, and so on.

6. **Q:** For languages over $\Sigma$, prove or disprove: (a) $L^* L^* = L^*$; (b) $(L_1 \cup L_2)^* = L_1^* \cup L_2^*$.

   **Solution.** (a) *True.* ($\supseteq$) If $w \in L^*$ then $w = w\varepsilon$ with $\varepsilon \in L^*$, so $w \in L^*L^*$. ($\subseteq$) If $w = xy$ with $x = x_1 \cdots x_m$ and $y = y_1 \cdots y_n$, all $x_i, y_j \in L$ ($m, n \ge 0$), then $w = x_1 \cdots x_m y_1 \cdots y_n$ is a concatenation of $m + n$ strings of $L$, so $w \in L^*$. (b) *False.* Take $L_1 = \{a\}$, $L_2 = \{b\}$. Then $ab \in (L_1 \cup L_2)^*$ (two pieces, $a$ then $b$), but every string in $L_1^* = \{a\}^*$ has no $b$, and every string in $L_2^*$ has no $a$, so $ab \notin L_1^* \cup L_2^*$. The inclusion $L_1^* \cup L_2^* \subseteq (L_1 \cup L_2)^*$ does hold.

7. **Q:** Write, without any $\neg$ sign in front of a quantifier, the negation of: "there is an integer $p \ge 1$ such that for every string $s \in A$ with $|s| \ge p$ there exist strings $x, y, z$ with $s = xyz$, $|y| > 0$, $|xy| \le p$, and $xy^iz \in A$ for all $i \ge 0$."

   **Solution.** Push the negation through each quantifier, swapping $\forall \leftrightarrow \exists$, and use $\neg(P \to Q) \equiv P \land \neg Q$ and $\neg(P \land Q) \equiv \neg P \lor \neg Q$: "For every integer $p \ge 1$ there is a string $s \in A$ with $|s| \ge p$ such that for all strings $x, y, z$ with $s = xyz$, $|y| > 0$ and $|xy| \le p$, there is some $i \ge 0$ with $xy^iz \notin A$." (Moving the conditions $s = xyz$, $|y|>0$, $|xy|\le p$ into the hypothesis of the "for all" is the same as writing "$\forall x,y,z\,[\neg(s = xyz \land |y|>0 \land |xy|\le p) \lor \exists i\; xy^iz \notin A]$".) This is precisely what a proof that $A$ is not regular must establish (Chapter 1).

8. **Q:** Prove that every undirected graph (no loops or repeated edges) with $n \ge 2$ vertices has two vertices of the same degree.

   **Solution.** Each degree lies in $\{0, 1, \dots, n - 1\}$ — $n$ possible values for $n$ vertices, so pigeonhole alone is not enough. But $0$ and $n - 1$ cannot both occur: a vertex of degree $n - 1$ is adjacent to every other vertex, so no vertex has degree 0. Hence the $n$ degrees take values in a set of at most $n - 1$ values (either $\{0, \dots, n-2\}$ or $\{1, \dots, n-1\}$). By the pigeonhole principle, two vertices share a degree. $\blacksquare$

9. **Q:** Let $\mathcal{F}$ be the set of all functions $f : \mathbb{N} \to \{0, 1\}$. Show by a diagonal argument that $\mathcal{F}$ is uncountable, and explain why this implies that some functions $\mathbb{N} \to \{0,1\}$ cannot be computed by any program.

   **Solution.** Suppose $\mathcal{F}$ were countable, listed as $f_0, f_1, f_2, \dots$. Define $g(n) = 1 - f_n(n)$. Then $g \in \mathcal{F}$, but for every $n$, $g(n) \neq f_n(n)$, so $g \neq f_n$. Thus $g$ is missing from the list — contradiction. Now every program is a finite string over a finite alphabet, so the programs form a subset of a countable set $\Sigma^*$ and are countable; each program computes at most one function in $\mathcal{F}$. A countable set of programs cannot cover an uncountable set of functions, so some $f \in \mathcal{F}$ is computed by no program. (Equivalently, the language $\{0^n \mid f(n) = 1\}$ is undecidable for such an $f$.) $\blacksquare$
