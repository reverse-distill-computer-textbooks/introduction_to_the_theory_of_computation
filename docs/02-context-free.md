# Chapter 2 — Context-Free Languages & Deterministic Parsing

**Core in all three editions (1e, 2e, 3e); major new Section 2.4 (DPDA, DCFL, DCFG, LR(k)) added in the 3rd edition.**  
**Code:** [src/ch02.rs](../src/ch02.rs) (Rust) · [python/ch02.py](../python/ch02.py) (Python)

> **Big Picture:** Finite automata cannot even count arbitrarily high (they fail on $\{0^n 1^n\}$). Adding a single **LIFO stack** gives **Pushdown Automata (PDAs)**, which match **Context-Free Grammars (CFGs)** — the mathematical backbone of programming language syntax and compilers. Crucially, unlike finite automata, **nondeterminism strictly increases power** for PDAs ($\text{DCFL} \subsetneq \text{CFL}$).

### Learning Outcomes
After working through this chapter you should be able to:
- write a CFG for a described language, argue that it generates exactly that language, and recognise and remove ambiguity;
- convert any CFG to Chomsky Normal Form step by step, and run the CYK algorithm by hand on a short string;
- design a PDA for a language, convert a CFG into a PDA, and convert a normalised PDA into a CFG;
- prove a language is **not** context-free with the CFL pumping lemma (full case analysis) or with closure properties;
- state which operations preserve CFLs and DCFLs, with a construction or counterexample for each;
- explain DPDAs, endmarkers, handles and LR parsing, and diagnose shift/reduce and reduce/reduce conflicts.

---

## 2.1 Context-Free Grammars (CFGs)

### Why this exists and when to use it

- **Problem:** Finite automata cannot describe nesting, which every programming language and data format has. A grammar also records structure, not just membership.
- **Trade-off:** Grammars can be ambiguous, and no algorithm detects ambiguity in general. Normal forms make algorithms easy and grammars unreadable.
- **When:** Use a grammar for syntax; leave "declared before use" and types to a later pass. The wrong choice is one flat rule $E \to E+E \mid E \times E$ that leaves precedence undefined.


### Formal Definition (Sipser Def 2.2)
A **Context-Free Grammar** is a 4-tuple $G = (V, \Sigma, R, S)$ where:
1. $V$ is a finite set of **variables (nonterminals)**.
2. $\Sigma$ is a finite set of **terminals** ($V \cap \Sigma = \emptyset$).
3. $R$ is a finite set of **rules (productions)** of the form $A \to w$ where $A \in V$ and $w \in (V \cup \Sigma)^*$.
4. $S \in V$ is the **start variable**.

- **Derivation:** $uAv \Rightarrow uwv$ if $A \to w \in R$. Write $u \Rightarrow^* v$ for zero or more steps.
- **Language:** $L(G) = \{w \in \Sigma^* \mid S \Rightarrow^* w\}$.
- **Leftmost derivation:** Always expand the leftmost variable first.
- **Ambiguity:** A string $w$ is derived **ambiguously** if it has $\ge 2$ distinct parse trees (equivalently, $\ge 2$ distinct leftmost derivations). A grammar is ambiguous if it generates some string ambiguously.
  - *Example:* $E \to E + E \mid E \times E \mid n$ is ambiguous on `n + n * n`. Fixing precedence/associativity gives the unambiguous grammar $E \to E + T \mid T$, $T \to T \times F \mid F$, $F \to (E) \mid n$.
  - **Inherently ambiguous CFL:** Some CFLs have *no* unambiguous CFG (e.g., $\{a^i b^j c^k \mid i = j \text{ or } j = k\}$).

A language is **context-free (a CFL)** if some CFG generates it. The strings in $(V \cup \Sigma)^*$ that appear during a derivation are called **sentential forms**. Notation: $A \to w_1 \mid w_2$ abbreviates the two rules $A \to w_1$ and $A \to w_2$.

**Parse trees.** A parse tree for $w$ has root $S$, internal nodes labelled by variables, leaves labelled by terminals or $\varepsilon$, and whenever a node $A$ has children $X_1, \dots, X_k$ (left to right) the rule $A \to X_1 \cdots X_k$ is in $R$. Reading the leaves left to right gives the **yield** $w$. Each parse tree corresponds to exactly one leftmost derivation (expand nodes in preorder), which is why "two parse trees" and "two leftmost derivations" are the same test. Two *different derivations* are not enough for ambiguity: $S \Rightarrow AB \Rightarrow aB \Rightarrow ab$ and $S \Rightarrow AB \Rightarrow Ab \Rightarrow ab$ may describe the same tree.

**Ambiguity worked out.** In $E \to E + E \mid E \times E \mid n$ the string `n + n * n` has two leftmost derivations:

```text
(1) E => E + E => n + E => n + E * E => n + n * E => n + n * n      tree:  n + (n * n)
(2) E => E * E => E + E * E => n + E * E => n + n * E => n + n * n  tree: (n + n) * n
```

In the layered grammar every `+` must be produced by the rule $E \to E + T$ at the $E$ level and every `*` by $T \to T \times F$ below it, so a `*` can never sit above a `+` without parentheses; each string then has a single tree.

### Designing CFGs — Techniques
1. **Matched counts:** wrap an inner part with paired terminals. $\{a^n c^n\}$: $S \to aSc \mid \varepsilon$.
2. **Sums of counts:** nest one matched block inside another. For $L = \{a^i b^j c^{i+j} \mid i, j \ge 0\}$ use $S \to aSc \mid T$, $T \to bTc \mid \varepsilon$. Each $a$ is paired with a $c$ from the outside in, then each $b$ with a $c$.
3. **Union of cases:** if $L = L_1 \cup L_2$, write grammars with starts $S_1, S_2$ and add $S \to S_1 \mid S_2$.
4. **"Equal number" languages:** $\{w \in \{a,b\}^* \mid \#_a(w) = \#_b(w)\}$ is generated by $S \to aSb \mid bSa \mid SS \mid \varepsilon$. (Why every such $w$ is generated: track the running difference $\#_a - \#_b$ along $w$. If it returns to 0 strictly inside $w$, split there and use $S \to SS$; otherwise $w$ starts and ends with opposite letters and $S \to aSb$ or $S \to bSa$ applies to the middle.)
5. **From a DFA (so every regular language is a CFL):** one variable $R_i$ per state $q_i$; rule $R_i \to a R_j$ whenever $\delta(q_i, a) = q_j$; rule $R_i \to \varepsilon$ whenever $q_i \in F$; start variable $R_0$. For "even number of $a$'s" over $\{a, b\}$: $R_0 \to aR_1 \mid bR_0 \mid \varepsilon$, $R_1 \to aR_0 \mid bR_1$. A derivation of $w$ simply follows the DFA's run, one letter per step.

To *prove* $L(G) = L$ you show two inclusions: $L(G) \subseteq L$ by induction on the length of the derivation (every sentential form keeps an invariant), and $L \subseteq L(G)$ by induction on $|w|$ (decompose $w$ and use the rules). Exams usually accept a clear argument of this shape. (The grammars in items 2 and 4 were checked by brute force against their definitions for all strings of length $\le 8$.)

### Chomsky Normal Form (CNF) — Theorem 2.9
A CFG is in **Chomsky Normal Form** if every rule has one of three forms:
- $A \to BC$ (where $B, C \in V \setminus \{S\}$),
- $A \to a$ (where $a \in \Sigma$),
- $S \to \varepsilon$ (allowed **only** for the start variable $S$).

**Theorem 2.9:** every CFL is generated by some CFG in Chomsky Normal Form.

**4-Step Conversion Algorithm (learn the order — it matters):**
1. **START:** Add a new start variable $S_0 \to S$ so the start variable never appears on any RHS.
2. **DEL (Eliminate $\varepsilon$-rules):** Find all *nullable* variables ($A \Rightarrow^* \varepsilon$). Remove every $A \to \varepsilon$ ($A \neq S_0$), and for every rule containing nullable variables on the RHS, add all combinations omitting subsets of them (avoiding re-adding $A \to \varepsilon$).
3. **UNIT (Eliminate unit rules $A \to B$):** Whenever $A \Rightarrow^* B$ via unit rules and $B \to u$ is a non-unit rule, add $A \to u$, then delete all unit rules.
4. **TERM & BIN:** Replace any terminal $a$ in a rule of length $\ge 2$ with a fresh variable $U_a \to a$, and break every rule $A \to B_1 B_2 \dots B_k$ ($k \ge 3$) into binary rules $A \to B_1 X_1,\; X_1 \to B_2 X_2, \dots$.

**Why each step preserves the language.** START changes nothing (one extra step at the beginning). DEL: whenever a derivation used $A \to \varepsilon$ for an occurrence of $A$ inside some rule, the new grammar uses the variant of that rule with this occurrence omitted, so the same nonempty strings are produced; $\varepsilon$ itself survives only as $S_0 \to \varepsilon$ when $S$ was nullable. Nullable variables are found by iteration: first those with a rule $A \to \varepsilon$, then any $A$ with a rule whose right side consists only of nullable variables, until nothing changes. UNIT: a chain $A \Rightarrow B \Rightarrow \dots \Rightarrow C \Rightarrow u$ of unit steps is replaced by the single rule $A \to u$. TERM/BIN only introduce variables that each have exactly one rule, so they cannot generate anything new. The order matters: doing UNIT before DEL can create new unit rules (deleting $\varepsilon$ from $A \to BC$ with $C$ nullable yields the unit rule $A \to B$).

*Fact:* Any derivation of a string $w$ of length $n \ge 1$ in a CNF grammar takes **exactly $2n - 1$ steps**. Reason: a sentential form starts with 1 symbol; each $A \to BC$ step adds one symbol, so exactly $n - 1$ such steps are needed to reach length $n$, and then each of the $n$ variables needs one $A \to a$ step: $(n-1) + n = 2n - 1$. (This bound is what makes $A_{\text{CFG}}$ decidable in Chapter 4.)  
*Code:* `Cfg::to_cnf` in [ch02.rs](../src/ch02.rs) and [ch02.py](../python/ch02.py).

#### Worked CNF Conversion (every step)
Grammar $G$: $S \to aSc \mid B$, $B \to bB \mid \varepsilon$, generating $\{a^n b^m c^n \mid n, m \ge 0\}$.

1. **START.** Add $S_0 \to S$.
2. **DEL.** Nullable variables: $B$ (rule $B \to \varepsilon$), then $S$ (rule $S \to B$), then $S_0$ (rule $S_0 \to S$). Process each rule:
   - $S \to aSc$ gives $aSc$ and $ac$ (omit $S$).
   - $S \to B$ would give $S \to \varepsilon$: not added.
   - $B \to bB$ gives $bB$ and $b$.
   - $S_0 \to S$: keep, and since $S_0$ is nullable keep $S_0 \to \varepsilon$.

   Now: $S_0 \to S \mid \varepsilon$; $S \to aSc \mid ac \mid B$; $B \to bB \mid b$.
3. **UNIT.** Unit pairs: $S_0 \Rightarrow^* S$, $S_0 \Rightarrow^* B$, $S \Rightarrow^* B$. Copy the non-unit rules down the chains and delete the unit rules: $S_0 \to aSc \mid ac \mid bB \mid b \mid \varepsilon$; $S \to aSc \mid ac \mid bB \mid b$; $B \to bB \mid b$.
4. **TERM.** Add $U_a \to a$, $U_b \to b$, $U_c \to c$ and replace terminals inside long rules: $S \to U_a S U_c \mid U_a U_c \mid U_b B \mid b$ (similarly for $S_0$), $B \to U_b B \mid b$.
5. **BIN.** Split $U_a S U_c$ with one fresh variable $X_1 \to S U_c$ (one shared helper is fine because the tail $S U_c$ is the same in both rules).

Final CNF grammar:

```text
S0 -> Ua X1 | Ua Uc | Ub B | b | ε
S  -> Ua X1 | Ua Uc | Ub B | b
X1 -> S Uc
B  -> Ub B | b
Ua -> a     Ub -> b     Uc -> c
```

*Checked:* this grammar, the repo's `Cfg.to_cnf` output for $G$, and the definition of the language agree on every string over $\{a,b,c\}$ of length at most 8 (brute-force run with `python/ch02.py`).

### CYK Parsing Algorithm (Dynamic Programming for CNF)
Given a CNF grammar $G$ and input $w = w_1 \dots w_n$ ($n \ge 1$):
- Table $T[i, j]$ stores all variables $A \in V$ such that $A \Rightarrow^* w_i \dots w_j$.
- **Base case:** $T[i, i] = \{A \mid A \to w_i \in R\}$.
- **Recurrence (for span length $2 \dots n$):** $A \in T[i, j]$ iff $\exists k \in [i, j-1]$ and rule $A \to BC$ with $B \in T[i, k]$ and $C \in T[k+1, j]$.
- **Accept** iff $S \in T[1, n]$. Time: $O(n^3 |R|)$; Space: $O(n^2 |V|)$.  
*Code:* `cyk`, `cyk_with_epsilon`, `CnfGrammar::accepts` in [ch02.rs](../src/ch02.rs) and [ch02.py](../python/ch02.py).

**Why it is correct.** In CNF a variable derives a string of length $\ge 2$ only via a first step $A \to BC$, after which $B$ derives some nonempty prefix and $C$ the remaining nonempty suffix; the split point $k$ ranges over all possibilities. Filling the table by increasing span length guarantees $T[i,k]$ and $T[k+1,j]$ are complete when $T[i,j]$ is computed (induction on span length). The $\varepsilon$ case is handled separately: accept $\varepsilon$ iff $S_0 \to \varepsilon$ is a rule. The running time: $O(n^2)$ cells, $O(n)$ split points per cell, $|R|$ rules per split.

#### Worked CYK Table
Grammar: the CNF grammar just built. Input `abbc` ($n = 4$), which is in the language (one $a/c$ pair, $m = 2$).

```text
span 1:  T[1,1]={Ua}   T[2,2]={Ub,B,S,S0}   T[3,3]={Ub,B,S,S0}   T[4,4]={Uc}
span 2:  T[1,2]={}     T[2,3]={B,S,S0}      T[3,4]={X1}
span 3:  T[1,3]={}     T[2,4]={X1}
span 4:  T[1,4]={S,S0}
```

How some entries arise: $T[2,3]$: split $k=2$ gives $(U_b, B) \in T[2,2] \times T[3,3]$, so $B \to U_b B$, $S \to U_b B$, $S_0 \to U_b B$ fire. $T[3,4]$: $(S, U_c)$ gives $X_1$. $T[2,4]$: split $k=3$ gives $(S, U_c)$ from $T[2,3] \times T[4,4]$, so $X_1$. $T[1,4]$: split $k=1$ gives $(U_a, X_1)$, so $S$ and $S_0$. Since $S_0 \in T[1,4]$, **accept**. For `aabc` (two $a$'s, one $c$) the same procedure ends with $T[1,4] = \emptyset$: reject. Both results match the repo's CYK.

---

## 2.2 Pushdown Automata (PDAs)

### Why this exists and when to use it

- **Problem:** A generator is not a recognizer. The stack is the least memory that can check matching pairs.
- **Trade-off:** Reading the stack destroys it, and recognizing all CFLs needs guessing.
- **When:** Think of recursive descent as a PDA using the call stack. If you need two independent counts, one stack is not enough.


### Formal Definition (Sipser Def 2.13)
A **(Nondeterministic) Pushdown Automaton** is a 6-tuple $P = (Q, \Sigma, \Gamma, \delta, q_0, F)$ where:
- $\Gamma$ is a finite **stack alphabet** (often includes bottom-of-stack marker `$`).
- $\delta : Q \times \Sigma_\varepsilon \times \Gamma_\varepsilon \to \mathcal{P}(Q \times \Gamma_\varepsilon)$.
- Transition $(r, b) \in \delta(q, a, x)$ means: in state $q$, read $a$ (or $\varepsilon$), pop $x$ from stack (or $\varepsilon$), move to state $r$, and push $b$ (or $\varepsilon$).
- **Acceptance (Sipser convention):** By **accept state** when all input is consumed (stack need not be empty, though using a bottom marker `$` lets you test stack emptiness).

Here $Q$ is the finite set of states, $\Sigma$ the input alphabet, $q_0$ the start state and $F \subseteq Q$ the accept states. **Formal acceptance:** $P$ accepts $w$ if $w$ can be written $w = w_1 w_2 \cdots w_m$ with each $w_i \in \Sigma_\varepsilon$, and there are states $r_0, \dots, r_m$ and stack strings $s_0, \dots, s_m \in \Gamma^*$ with (1) $r_0 = q_0$, $s_0 = \varepsilon$; (2) for each $i$, $(r_{i+1}, b) \in \delta(r_i, w_{i+1}, a)$ where $s_i = at$ and $s_{i+1} = bt$ for some $a, b \in \Gamma_\varepsilon$, $t \in \Gamma^*$; (3) $r_m \in F$. The stack is written top-first. A move that pushes several symbols at once ($q \xrightarrow{a,\, x \to yz} r$) is shorthand for a chain of fresh states pushing one symbol each.

The stack starts **empty** and a PDA has no built-in "is the stack empty?" test, so designs begin with `ε, ε → $` to plant a bottom marker and finish with `ε, $ → ε` to confirm the stack has been emptied.

#### Worked PDA Design
Language $L = \{a^i b^j c^{i+j} \mid i, j \ge 0\}$ (same as the grammar in technique 2). Idea: push one $X$ per $a$ or $b$, pop one $X$ per $c$, and accept when the marker reappears.

```text
q0 --ε, ε → $--> q1        plant the marker
q1 --a, ε → X--> q1        count a's
q1 --ε, ε → ε--> qb        guess: the a-block is over
qb --b, ε → X--> qb        count b's
qb --ε, ε → ε--> qc        guess: the b-block is over
qc --c, X → ε--> qc        match one c per counted symbol
qc --ε, $ → ε--> qacc      marker visible: everything matched      F = {qacc}
```

Trace on `abcc` (configuration = state, unread input, stack top-first): (q0, `abcc`, ε) → (q1, `abcc`, `$`) → (q1, `bcc`, `X$`) → (qb, `bcc`, `X$`) → (qb, `cc`, `XX$`) → (qc, `cc`, `XX$`) → (qc, `c`, `X$`) → (qc, ε, `$`) → (qacc, ε, ε): accept. On `abc` the promising branch reaches (qc, ε, `X$`) and is stuck; every other branch also fails, so `abc` is rejected. (The ε-guesses are harmless here — a deterministic version also exists — but "guess where a block ends" is exactly what makes PDAs for $\{ww^{\mathcal{R}}\}$ work.) *Checked with* `Pda.accepts` *on all strings over* $\{a,b,c\}$ *of length* $\le 7$.

### Theorem 2.20: A language is Context-Free $\iff$ some PDA recognizes it.
- **($\Rightarrow$) CFG $\to$ PDA:** Push `$` then $S$. In a single main loop state:
  - If top of stack is variable $A$, nondeterministically pop $A$ and push the RHS of some rule $A \to w$ (in reverse so the leftmost symbol is on top).
  - If top of stack is terminal $a$, read $a$ from input and pop $a$.
  - If top of stack is `$`, pop `$` and move to $q_{\text{accept}}$.
- **($\Leftarrow$) PDA $\to$ CFG:** First normalize PDA to have a single accept state, empty its stack before accepting, and either push *or* pop on every move (not both). Create variable $A_{pq}$ generating all strings taking the PDA from state $p$ (empty stack) to state $q$ (empty stack):
  1. $A_{pp} \to \varepsilon$ for all $p$.
  2. $A_{pq} \to A_{pr} A_{rq}$ for all $p, q, r$ (stack returns to empty at intermediate state $r$).
  3. $A_{pq} \to a A_{rs} b$ whenever $p \xrightarrow{a, \varepsilon \to u} r$ pushes $u$ and $s \xrightarrow{b, u \to \varepsilon} q$ pops that same $u$.

*Code:* `Pda::accepts` (demonstrated on even-length palindromes $\{ww^{\mathcal{R}}\}$, which requires nondeterminism) in [ch02.rs](../src/ch02.rs) and [ch02.py](../python/ch02.py).

**Why CFG → PDA works.** Invariant: after the PDA has read a prefix $x$ of the input, the stack (above `$`) holds a string $\alpha$ such that $x\alpha$ is a leftmost sentential form of $G$. Expanding a variable on top performs the next leftmost derivation step; matching a terminal moves that terminal from the "still to generate" part to the "already read" part. The stack reaches `$` with all input read exactly when a whole leftmost derivation $S \Rightarrow^* w$ has been carried out. Example with $S \to aSc \mid B$, $B \to bB \mid \varepsilon$ on input `abc`: stack `S$` → `aSc$` → (read a) `Sc$` → `Bc$` → `bBc$` → (read b) `Bc$` → `c$` → (read c) `$` → accept. The stack contents spell out the leftmost derivation $S \Rightarrow aSc \Rightarrow aBc \Rightarrow abBc \Rightarrow abc$.

**Normalising a PDA for the reverse direction.** (a) Single accept state: add ε-moves from every old accept state to a new one. (b) Empty stack before accepting: plant `$` at the start, and before accepting pop everything down to and including `$`. (c) Each move pushes or pops exactly one symbol: split a move that does both into a pop move then a push move through a fresh state; replace a move that does neither by a push of a dummy symbol followed by a pop of it.

**Why PDA → CFG works.** Claim: $A_{pq} \Rightarrow^* x$ iff $x$ can take $P$ from $p$ with empty stack to $q$ with empty stack.
- (*Grammar to PDA run*, induction on derivation length.) $A_{pp} \to \varepsilon$ is the zero-step run. For $A_{pq} \to a A_{rs} b$: push $u$ while reading $a$, run the computation for $A_{rs}$ on top of $u$ (it never touches $u$), then pop $u$ while reading $b$. For $A_{pq} \to A_{pr}A_{rq}$: concatenate two runs.
- (*PDA run to grammar*, induction on run length.) Look at a run from $p$ to $q$ that starts and ends with an empty stack. Its first move must be a push (the stack is empty) and its last move a pop. If the symbol pushed first is the one popped last, the stack is never empty in between and rule 3 applies with the inner run producing $A_{rs}$. Otherwise the stack becomes empty at some intermediate state $r$, and rule 2 splits the run at $r$.

Applying the claim with $p = q_0$ and $q = q_{\text{accept}}$ gives $L(G) = L(P)$ with start variable $A_{q_0 q_{\text{accept}}}$.

#### Worked PDA → CFG Conversion
PDA for $\{0^n 1^n \mid n \ge 1\}$, already normalised (one accept state $q_f$, ends with an empty stack, every move pushes or pops exactly one symbol):

```text
qs --ε, ε → $--> q1      (push $)
q1 --0, ε → X--> q1      (push X)
q1 --1, X → ε--> q2      (pop X)
q2 --1, X → ε--> q2      (pop X)
q2 --ε, $ → ε--> qf      (pop $)
```

Pair every push with every pop of the same symbol (rule 3):
- push `$` ($q_s \to q_1$, reads ε) with pop `$` ($q_2 \to q_f$, reads ε): $A_{q_s q_f} \to A_{q_1 q_2}$.
- push `X` ($q_1 \to q_1$, reads 0) with pop `X` ($q_1 \to q_2$, reads 1): $A_{q_1 q_2} \to 0\, A_{q_1 q_1}\, 1$.
- push `X` ($q_1 \to q_1$, reads 0) with pop `X` ($q_2 \to q_2$, reads 1): $A_{q_1 q_2} \to 0\, A_{q_1 q_2}\, 1$.

With $A_{q_1 q_1} \to \varepsilon$ (rule 1) the useful part of the grammar is $A_{q_s q_f} \to A_{q_1 q_2}$, $A_{q_1 q_2} \to 0A_{q_1 q_2}1 \mid 01$, which generates exactly $0^n 1^n$, $n \ge 1$. Rule 2 adds many more rules (one per triple of states), but here none of them produces new strings. On an exam, list the rule-3 rules carefully and state that rules 1 and 2 are added for all states. (The PDA was checked with `Pda.accepts` on all binary strings of length $\le 8$.)

---

## 2.3 Non-Context-Free Languages & The CFL Pumping Lemma

### Why this exists and when to use it

- **Problem:** It settles whether a feature can be put in the grammar at all.
- **Trade-off:** Five pieces and an adversary make the case analysis long, and the lemma cannot show that a language is context-free.
- **When:** Intersect with a regular language first to simplify, then pump. Remember $ww^{\mathcal R}$ is context-free and $ww$ is not.


### Theorem 2.34 (Pumping Lemma for Context-Free Languages)
If $A$ is a CFL, there exists a pumping length $p \ge 1$ such that every string $s \in A$ with $|s| \ge p$ can be split into **five** pieces $s = uvxyz$ satisfying:
1. $u v^i x y^i z \in A$ for every $i \ge 0$ ($v$ and $y$ pump **simultaneously**),
2. $|vy| > 0$ (at least one of $v, y$ is nonempty — **note:** one of them *can* be empty),
3. $|vxy| \le p$.

**Why it's true (1-line intuition):** In a parse tree for a sufficiently long string, some root-to-leaf path has length $> |V|$, so some variable $R$ repeats on that path. The lower $R$-subtree yields $x$, the upper $R$-subtree yields $vxy$; replacing the upper with the lower pumps down ($i=0$), and copying the upper into the lower pumps up ($i \ge 2$).

**Full proof.** Let $G = (V, \Sigma, R, S)$ generate $A$ and let $b \ge 2$ be the maximum number of symbols on a right-hand side (if $b \le 1$ the language is finite and any $p$ longer than its longest string works vacuously). A parse tree of height $h$ has at most $b^h$ leaves, so its yield has length at most $b^h$. Put $p = b^{|V|+1}$.

Take $s \in A$ with $|s| \ge p$ and choose a parse tree for $s$ with the **fewest nodes**. Since $|s| \ge p > b^{|V|}$, the tree has height at least $|V| + 1$. Take a longest root-to-leaf path: it has at least $|V| + 2$ nodes, all variables except the final leaf. Among the **lowest** $|V| + 1$ variable nodes on that path, two carry the same variable $R$ (pigeonhole). Call the upper one $R_1$ and the lower one $R_2$. Let $x$ be the yield of $R_2$'s subtree and $vxy$ the yield of $R_1$'s subtree; then $s = uvxyz$.
1. *Pumping.* Replacing $R_1$'s subtree by $R_2$'s gives a valid tree for $uxz$ ($i = 0$). Replacing $R_2$'s subtree by a copy of $R_1$'s gives a tree for $uv^2xy^2z$, and repeating gives every $i \ge 2$.
2. *$|vy| > 0$.* If $v = y = \varepsilon$, replacing $R_1$'s subtree by $R_2$'s gives a parse tree for the same $s$ with fewer nodes — contradicting minimality.
3. *$|vxy| \le p$.* $R_1$ lies within $|V| + 1$ variable nodes of the bottom of a longest path, so the subtree at $R_1$ has height at most $|V| + 1$ (a longer path inside it would give a longer path in the whole tree). Its yield $vxy$ therefore has length at most $b^{|V|+1} = p$. $\blacksquare$

**How to use it (adversarial template).** To show $L$ is not context-free:
1. Assume $L$ is context-free; let $p$ be the pumping length (you do **not** choose $p$).
2. **You choose** one string $s \in L$ with $|s| \ge p$, written in terms of $p$.
3. The adversary chooses any split $s = uvxyz$ with $|vxy| \le p$, $|vy| > 0$. You must handle **every** such split — usually by cases on where the window $vxy$ sits.
4. For each case **you choose** an $i$ (often $0$ or $2$) and show $uv^ixy^iz \notin L$.
5. Conclude the contradiction.

#### Worked Example 1: $B = \{a^n b^n c^n \mid n \ge 0\}$
- Choose $s = a^p b^p c^p \in B$.
- Because $|vxy| \le p$, the substring $vxy$ can touch **at most two** of the three symbol types (`a`, `b`, `c`) — it can NEVER contain both `a` and `c` (there are $p$ $b$'s between them).
- Pump $i = 2$: $u v^2 x y^2 z$ increases the count of 1 or 2 symbol types (since $|vy| > 0$) while leaving at least one symbol type at $p$. Thus the three counts are no longer equal $\implies$ not in $B$. Contradiction.
- *Detail often demanded:* if $v$ or $y$ contains two different letters (e.g. $v = ab$), then $uv^2xy^2z$ contains $\dots abab \dots$, which is out of order and so not in $B$ for that reason — mention this case explicitly, or pump down with $i = 0$ instead, which never creates disorder.

#### Worked Example 2: $D = \{ww \mid w \in \{0, 1\}^*\}$
- Choose $s = 0^p 1^p 0^p 1^p \in D$. (**Trap:** $0^p 1 0^p 1$ is NOT hard enough for CFL pumping — the split $u = 0^{p-1}$, $v = 0$, $x = 1$, $y = 0$, $z = 0^{p-1}1$ pumps to $0^{p-1+i}10^{p-1+i}1 \in D$ for every $i$. You need $0^p 1^p 0^p 1^p$.)
- Case 1: $vxy$ straddles the midpoint (inside $1^p 0^p$). Pump down ($i = 0$): removes $1$s from the first half and/or $0$s from the second half, destroying equality.
- Case 2: $vxy$ lies wholly in the first half $0^p 1^p$ (or wholly in the second half). Pumping (up or down) shifts the midpoint, making the two halves mismatch. Contradiction.

**Full write-up using $i = 0$ in every case.** Let $k = |vy|$, so $1 \le k \le p$, and let $s' = uxz$, of length $4p - k$. If $k$ is odd, $|s'|$ is odd and $s' \notin D$. Assume $k$ is even; each half of $s'$ has length $2p - k/2$.
- *$vxy$ inside the first $2p$ symbols.* Then $s' = t\,0^p1^p$ with $|t| = 2p - k$. The second half of $s'$ is the last $2p - k/2$ symbols, i.e. $0^{p - k/2}1^p$, which ends in $1$. The first half is $t$ followed by the first $k/2$ symbols of $0^p$, so it ends in $0$. The halves differ.
- *$vxy$ inside the last $2p$ symbols.* Then $s' = 0^p1^p\,t$ and the first half is $0^p 1^{p - k/2}$, starting with $0$, while the second half starts with the remaining $1^{k/2}$, i.e. with $1$. The halves differ.
- *$vxy$ straddles the centre.* Since $|vxy| \le p$, it lies inside the middle block $1^p0^p$, so $s' = 0^p 1^{\alpha} 0^{\beta} 1^p$ with $\alpha, \beta \le p$ and $\alpha + \beta = 2p - k < 2p$. If $s' = ww$, then $w$ must begin with $0^p$ followed by a $1$, and end with $0^{\beta}1^p$, forcing $w = 0^p1^{\alpha} = 0^{\beta}1^p$, i.e. $\alpha = \beta = p$ — impossible.

In every case $uxz \notin D$, contradicting condition 1. *Checked by brute force for* $p \le 6$ *over all legal splits.*

#### Worked Example 3: $E = \{a^i b^j c^i d^j \mid i, j \ge 0\}$
Choose $s = a^p b^p c^p d^p$. Any window $vxy$ of length $\le p$ meets at most two **adjacent** blocks: $a/b$, $b/c$ or $c/d$ (it cannot reach from the $a$'s to the $c$'s, because $p$ $b$'s lie in between). Pump down to $s' = uxz$:
- Window within the $a$'s and $b$'s: some $a$'s or $b$'s are removed but no $c$'s or $d$'s, so $\#_a < \#_c$ or $\#_b < \#_d$.
- Window within the $b$'s and $c$'s: removes $b$'s and/or $c$'s but no $d$'s or $a$'s, so $\#_b < \#_d$ or $\#_c < \#_a$.
- Window within the $c$'s and $d$'s: symmetric to the first case.

Removing symbols never creates disorder, so $s'$ is still of the form $a^*b^*c^*d^*$, but its counts violate one of the two required equalities: $s' \notin E$. Hence $E$ is not context-free. (Contrast: $\{a^i b^j c^j d^i\}$ *is* context-free — nested dependencies are fine, crossing ones are not. Pump-down claim checked by brute force for $p \le 5$.)

### CFL Closure Properties (MAJOR EXAM FAVORITE!)

| Operation | CFL Closed? | Proof / Counterexample |
|---|---|---|
| Union ($L_1 \cup L_2$) | **Yes** | New start $S \to S_1 \mid S_2$ |
| Concatenation ($L_1 \circ L_2$) | **Yes** | New start $S \to S_1 S_2$ |
| Kleene Star ($L_1^*$) | **Yes** | $S \to S S_1 \mid \varepsilon$ |
| Reversal ($L^{\mathcal{R}}$) | **Yes** | Reverse RHS of every production |
| **Intersection with Regular** ($L \cap R$) | **Yes!** | Product of PDA for $L$ and DFA for $R$! |
| **Intersection of two CFLs** ($L_1 \cap L_2$) | **NO!** | $\{a^n b^n c^m\} \cap \{a^m b^n c^n\} = \{a^n b^n c^n\}$ |
| **Complement** ($\overline{L}$) | **NO!** | If closed under $\overline{\cdot}$ and $\cup$, De Morgan would imply closed under $\cap$! |

**Proof details.**
- *Union, concatenation, star.* Rename variables so the grammars $G_1, G_2$ share none, then add a fresh start $S$ with the listed rules. For union, every derivation from $S$ commits on its first step to $S_1$ or $S_2$ and then stays inside one grammar, so it yields exactly $L_1 \cup L_2$. For concatenation, $S_1$ and $S_2$ develop independently. For star, $S \Rightarrow SS_1 \Rightarrow SS_1S_1 \Rightarrow \dots \Rightarrow S_1^k$ yields $L_1^k$ for every $k \ge 0$. Renaming is essential: if both grammars used a variable $A$, rules from one grammar could be applied to the other's $A$.
- *Reversal.* Show by induction on derivation length that $A \Rightarrow^* w$ in $G$ iff $A \Rightarrow^* w^{\mathcal{R}}$ in the reversed grammar.
- *Intersection with a regular language.* Let $P = (Q_P, \Sigma, \Gamma, \delta_P, q_P, F_P)$ and DFA $D = (Q_D, \Sigma, \delta_D, q_D, F_D)$. Build a PDA with states $Q_P \times Q_D$, start $(q_P, q_D)$, accept states $F_P \times F_D$. For a reading move $(r, y) \in \delta_P(q, a, x)$ with $a \in \Sigma$, add $((r, \delta_D(s, a)), y) \in \delta((q, s), a, x)$ for every $s$; for an ε-move $(r, y) \in \delta_P(q, \varepsilon, x)$ add $((r, s), y) \in \delta((q, s), \varepsilon, x)$ — the DFA stays put. The second component always equals the DFA's state on the input read so far, so a run accepts iff $P$ has an accepting branch and $D$ ends in $F_D$. This does **not** work for two PDAs: the product would need two stacks.
- *Intersection fails.* $\{a^n b^n c^m\}$ ($S \to TC$, $T \to aTb \mid \varepsilon$, $C \to cC \mid \varepsilon$) and $\{a^m b^n c^n\}$ are CFLs, but their intersection $\{a^nb^nc^n\}$ is not (Worked Example 1).
- *Complement fails.* $L_1 \cap L_2 = \overline{\overline{L_1} \cup \overline{L_2}}$; closure under complement plus union would force closure under intersection.
- *Using closure to prove non-context-freeness.* If $L \cap R$ is known not to be a CFL for some regular $R$, then $L$ is not a CFL. This is often far shorter than pumping $L$ directly (see Practice Question 1).

---

## 2.4 Deterministic Context-Free Languages (NEW in 3rd Edition!)

### Why this exists and when to use it

- **Problem:** A compiler cannot afford to guess and backtrack. Deterministic grammars can be parsed in one left-to-right pass, and conflicts are found when the parser is built.
- **Trade-off:** Some context-free languages have no deterministic parser, and LR conflict messages are hard to read.
- **When:** Use an LR generator for large grammars, recursive descent when error messages matter, a general parser when the grammar must stay ambiguous.


Section 2.4 is the **major addition of the 3rd edition** and is increasingly tested in courses using Sipser 3e.

### Deterministic Pushdown Automaton (DPDA)
A PDA is **deterministic** if for every $q \in Q$, $a \in \Sigma$, and $x \in \Gamma$:
$$|\delta(q, a, x)| + |\delta(q, a, \varepsilon)| + |\delta(q, \varepsilon, x)| + |\delta(q, \varepsilon, \varepsilon)| \le 1$$
In plain English: at any state and stack top, the machine has **at most one** legal move (no choice between reading vs $\varepsilon$-moving, or popping vs ignoring stack).
- A language is a **Deterministic CFL (DCFL)** iff some DPDA recognizes it.
- **Strict containment:** $\text{Regular} \subsetneq \text{DCFL} \subsetneq \text{CFL}$.
  - $\{a^n b^n\}$ and balanced parentheses are DCFLs.
  - $\{ww^{\mathcal{R}}\}$ and $\{a^i b^j c^k \mid i = j \text{ or } j = k\}$ are CFLs but **NOT** DCFLs.

*Definition variants.* The 3rd edition's formal DPDA lets each $\delta(q, a, x)$ be either empty or a single pair, and asks that **exactly one** of the four values above be nonempty, so the machine always has a move while a stack symbol is visible. The "at most one" form shown here (used by the repo's `Dpda`) recognises the same languages: add a non-accepting trap state that absorbs any missing move. A DPDA accepts by accept state after reading the whole input, exactly as a PDA does.

*Why the two examples are not DCFLs (companion-level reasons).* Every DCFL has an unambiguous grammar (deterministic grammars are unambiguous, and the endmarked equivalence below transfers this), and $\{a^i b^j c^k \mid i = j \text{ or } j = k\}$ is inherently ambiguous, so it cannot be a DCFL. For $\{ww^{\mathcal{R}}\}$ the intuition is that a deterministic machine must commit to "this is the middle" without seeing the rest of the input; the rigorous proof is longer and is rarely asked.

#### Worked DPDA: $\{0^n 1^n \mid n \ge 0\}$
States $q_0$ (start, accepting), $q_1$, $q_2$, $q_3$ (accepting):

```text
q0 --0, ε → $--> q1     first 0 plants the marker instead of an X
q1 --0, ε → X--> q1
q1 --1, X → ε--> q2
q1 --1, $ → ε--> q3     the 1 matching the first 0
q2 --1, X → ε--> q2
q2 --1, $ → ε--> q3                                        F = {q0, q3}
```

Determinism check for $q_1$: any two of its moves read different input ($0$ vs $1$) or pop different stack symbols ($X$ vs `$`), so no two can apply together; the same holds for $q_2$. Planting `$` on the first $0$ avoids an ε-move that would compete with reading. Run on `0011`: $q_0 \to q_1$ (stack `$`), read 0 (stack `X$`), read 1 and pop X → $q_2$ (stack `$`), read 1 and pop `$` → $q_3$: accept. The empty string is accepted in $q_0$; a string such as `011` reaches $q_3$ with input left over, finds no move, and is rejected. *Checked with the repo's* `Dpda` (`is_deterministic()` is true; agrees with the definition on all binary strings of length $\le 9$).

### Closure Properties of DCFLs (Contrast with CFLs!)
- **Closed under Complement!** (Sipser 3e Theorem 2.42): Unlike general CFLs, DCFLs ARE closed under complement. (*Subtlety:* you must handle reading loops / $\varepsilon$-moves after input ends by converting the DPDA to read-once-per-accept-region form, not just naively flipping $F$.)
- **Closed under Intersection with a Regular Language** (product of DPDA and DFA stays deterministic!).
- **NOT closed under Union or Intersection!**
  - *Proof:* $L_1 = \{a^i b^j c^k \mid i = j\}$ and $L_2 = \{a^i b^j c^k \mid j = k\}$ are both DCFLs, but $L_1 \cap L_2 = \{a^n b^n c^n\}$ is not even a CFL! By De Morgan and complement closure, DCFLs cannot be closed under union either!

**Why naive flipping fails.** A DPDA may (a) reject by getting stuck or by trying to pop an empty stack before reading all input — then neither it nor the flipped machine accepts; (b) loop forever on ε-moves; or (c) after reading the last symbol pass through several states by ε-moves, some accepting and some not — then it accepts, and the flipped machine would also accept. The proof first repairs the machine so that it always reads the entire input and never loops, and then arranges that the flipped machine accepts only if *none* of the states visited after the final input symbol (before the next read) is accepting.

**Exam pattern:** a language whose complement is *not* context-free cannot be a DCFL: if $L$ were a DCFL then $\overline{L}$ would be a DCFL, hence a CFL (Practice Question 9).

### Endmarkers (`$`), Handles, DCFGs, and LR(k) Parsing
- **Endmarker convention:** Appending a special end-of-input symbol $\dashv$ (or `$`) turns any DCFL $A$ into $A\dashv$ so a DPDA knows for sure when input has ended (preventing prefix ambiguity). Endmarking does not change which languages are DCFLs: $A$ is a DCFL iff $A\dashv$ is.
- **Handles & Bottom-Up Parsing:** In a rightmost derivation $S \Rightarrow_{\text{rm}}^* \alpha A w \Rightarrow_{\text{rm}} \alpha \beta w$, the substring $\beta$ (together with rule $A \to \beta$) is the **handle**. Bottom-up parsing scans left-to-right, **shifts** tokens onto a stack, and **reduces** a handle $\beta$ on top of the stack back to $A$ — reconstructing the rightmost derivation **in reverse**.
- **LR($k$) Grammars:** A CFG is **LR($k$)** if every handle can be uniquely identified by looking at the stack contents plus at most $k$ lookahead tokens.
  - **Theorem (Sipser 3e):** A language $A$ is a DCFL $\iff$ $A\dashv$ is generated by an **LR(1)** (in fact, even **LR(0)** with endmarker!) grammar — i.e., **Deterministic CFGs (DCFGs) $\equiv$ DPDAs**.
- **Canonical LR(1) Parser Construction:**
  1. Augment grammar with $S' \to S$.
  2. An **LR(1) item** is $[A \to \alpha \cdot \beta,\; a]$ meaning we have seen $\alpha$, expect $\beta$, and if we reduce $A \to \alpha\beta$, the next lookahead token will be $a \in \Sigma \cup \{\$\}$.
  3. **CLOSURE:** If $[A \to \alpha \cdot B \beta, a]$ is in the item set, add $[B \to \cdot \gamma, b]$ for every $B \to \gamma$ and every $b \in \text{FIRST}(\beta a)$.
  4. **GOTO($I, X$):** Advance the dot past $X$ in all matching items of $I$ and take CLOSURE.
  5. **Conflicts:**
     - **Shift/Reduce conflict:** Same state and lookahead has both `Shift(s)` and `Reduce(r)` (happens in ambiguous grammars like $E \to E + E \mid n$).
     - **Reduce/Reduce conflict:** Same state and lookahead has two different reductions `Reduce(r1)` and `Reduce(r2)`.
  - *Code:* Full `Dpda` simulator and canonical `Lr1Parser` generator with `ShiftReduce` / `ReduceReduce` conflict diagnostics in [ch02.rs](../src/ch02.rs) and [ch02.py](../python/ch02.py).

**Valid items and the DK test (LR(0) view).** A *dotted rule* (LR(0) item) $A \to \alpha\cdot\beta$ is **valid** for a stack string $\gamma$ if $\gamma = \delta\alpha$ for some rightmost sentential form $\delta\alpha\beta w$. The set of valid items for each stack string can be computed by a finite automaton (called **DK** in the 3rd edition): its states are item sets built with CLOSURE (without lookaheads) and GOTO exactly as above. The **DK test**: in every DK state containing a *completed* item $A \to \beta\cdot$, there must be no other completed item and no item with the dot immediately before a terminal. A grammar passing the test lets the parser always decide from the stack alone whether to shift or which handle to reduce; with an endmarker this is exactly the deterministic (DCFG) case. LR(1) items refine this by consulting one lookahead symbol, which removes many conflicts.

#### Worked Shift-Reduce Parse
Grammar (productions numbered as in `Lr1Parser`): 0: $E' \to E$, 1: $E \to E + T$, 2: $E \to T$, 3: $T \to n$. Input `n + n`, endmarker `$`.

| Stack (symbols) | Remaining input | Action |
|---|---|---|
| (empty) | `n + n $` | shift `n` |
| `n` | `+ n $` | reduce 3: $T \to n$ (handle `n`) |
| `T` | `+ n $` | reduce 2: $E \to T$ |
| `E` | `+ n $` | shift `+` |
| `E +` | `n $` | shift `n` |
| `E + n` | `$` | reduce 3: $T \to n$ |
| `E + T` | `$` | reduce 1: $E \to E + T$ |
| `E` | `$` | accept |

The reductions in order (3, 2, 3, 1) are the rightmost derivation $E \Rightarrow E + T \Rightarrow E + n \Rightarrow T + n \Rightarrow n + n$ read backwards. For `n + n + n` the repo's parser returns the reduction sequence `[3, 2, 3, 1, 3, 1]`: the first `n + n` is reduced to $E$ before the second `+` is shifted, i.e. `+` is left-associative. `Lr1Parser.build` reports 6 states and no conflicts for this grammar, and exactly one shift/reduce conflict (on lookahead `+`) for $E \to E + E \mid n$.

---

## Common Mistakes & Exam Traps
- **Choosing $p$ or the split yourself.** In the pumping lemma you choose only $s$ and $i$. The split is the adversary's; cover every placement of $vxy$.
- **Forgetting that $v$ or $y$ may be empty, or may straddle a block boundary.** Straddling pieces create out-of-order strings when pumped up; handle them (or pump down, which never reorders).
- **Using the regular-language lemma's structure** ($xyz$, $|xy| \le p$): for CFLs the window $vxy$ can be anywhere, not just at the start.
- **Picking a string that pumps** (e.g. $0^p10^p1$ for $\{ww\}$). Test your string against the obvious split before writing the proof.
- **Thinking "pumpable" means context-free.** The lemma is only a necessary condition.
- **CNF order.** START, DEL, UNIT, then TERM/BIN. Forgetting START lets $S$ appear on a right side, which CNF forbids when $S \to \varepsilon$ is present.
- **Claiming CFLs are closed under intersection or complement.** Only intersection with a *regular* language is safe.
- **Confusing $L - R$ with $R - L$** ($L$ context-free, $R$ regular): $L - R = L \cap \overline{R}$ is a CFL; $R - L$ need not be (take $R = \Sigma^*$).
- **Assuming PDA nondeterminism can be removed** as for NFAs. It cannot: $\{ww^{\mathcal{R}}\}$ needs it.
- **Flipping accept states of a DPDA** to complement it without first removing ε-loops and handling the end of input.
- **"Different derivations" is not ambiguity**: you need different parse trees (different *leftmost* derivations).

## Cheat Sheet
- CFG $= (V, \Sigma, R, S)$; PDA $= (Q, \Sigma, \Gamma, \delta, q_0, F)$ with $\delta : Q \times \Sigma_\varepsilon \times \Gamma_\varepsilon \to \mathcal{P}(Q \times \Gamma_\varepsilon)$.
- CFL $\iff$ CFG $\iff$ PDA (Theorem 2.20). Regular $\subsetneq$ DCFL $\subsetneq$ CFL.
- CNF: $A \to BC$, $A \to a$, $S \to \varepsilon$. Conversion: START → DEL → UNIT → TERM/BIN. Derivations of $|w| = n \ge 1$ take $2n - 1$ steps.
- CYK: $T[i,i]$ from $A \to w_i$; $T[i,j] = \bigcup_k \{A : A \to BC,\ B \in T[i,k],\ C \in T[k+1,j]\}$; $O(n^3|R|)$.
- CFG→PDA: stack holds the unexpanded part of a leftmost derivation. PDA→CFG: $A_{pq}$ = strings from $p$ to $q$ with empty stack at both ends; rules $A_{pp} \to \varepsilon$, $A_{pq} \to A_{pr}A_{rq}$, $A_{pq} \to aA_{rs}b$.
- Pumping: $s = uvxyz$, $|vy| > 0$, $|vxy| \le p$, $uv^ixy^iz \in A$ for all $i \ge 0$; $p = b^{|V|+1}$.
- Closed: $\cup$, $\circ$, $*$, reversal, $\cap$ regular. Not closed: $\cap$, complement.
- DCFL closed: complement, $\cap$ regular. Not closed: $\cup$, $\cap$.
- Not CFL: $a^nb^nc^n$, $ww$, $a^ib^jc^id^j$, $a^{n^2}$, equal numbers of $a,b,c$.

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Write recursive descent for $E \to E-T \mid T$." Predict what goes wrong with left recursion and check that `8-3-2` gives 3.
2. "Feed an ambiguous expression grammar to an LR generator and explain each conflict." Predict the number and kind.
3. "Implement CYK and time n = 100, 200, 400." Predict the ratios.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Prove $L = \{w \in \{a, b, c\}^* \mid \#_a(w) = \#_b(w) = \#_c(w)\}$ is not context-free.  
   *Outline:* Use closure under intersection with regular languages: if $L$ were a CFL, then $L \cap a^* b^* c^* = \{a^n b^n c^n \mid n \ge 0\}$ would be a CFL — contradiction.  
   **Solution.** Suppose $L$ is context-free. The language $R = a^*b^*c^*$ is regular (it is given by a regular expression). CFLs are closed under intersection with regular languages, so $L \cap R$ would be context-free. A string lies in $L \cap R$ iff it has the form $a^ib^jc^k$ and $i = j = k$, so $L \cap R = \{a^nb^nc^n \mid n \ge 0\}$, which is not context-free by Worked Example 1. This contradiction shows $L$ is not context-free.

2. **Q:** Convert $S \to aSb \mid \varepsilon$ into Chomsky Normal Form.  
   *Outline:* $S_0 \to S \mid \varepsilon$; remove $S \to \varepsilon$ giving $S_0 \to S \mid \varepsilon$, $S \to aSb \mid ab$; remove unit rule $S_0 \to S$; isolate terminals $A \to a, B \to b$; binarize $S \to A X, X \to S B$, $S \to AB$ (and same for $S_0$).  
   **Solution.** START: add $S_0 \to S$. DEL: $S$ is nullable (and therefore $S_0$ too); delete $S \to \varepsilon$ and add the variant of $S \to aSb$ without $S$: $S \to aSb \mid ab$, while $S_0 \to S \mid \varepsilon$. UNIT: replace $S_0 \to S$ by copies of $S$'s rules: $S_0 \to aSb \mid ab \mid \varepsilon$. TERM: $A \to a$, $B \to b$, giving $S \to ASB \mid AB$ and $S_0 \to ASB \mid AB \mid \varepsilon$. BIN: $X \to SB$. Final grammar: $S_0 \to AX \mid AB \mid \varepsilon$; $S \to AX \mid AB$; $X \to SB$; $A \to a$; $B \to b$. Check on `aabb`: $S_0 \Rightarrow AX \Rightarrow aX \Rightarrow aSB \Rightarrow aABB \Rightarrow aaBB \Rightarrow aabB \Rightarrow aabb$ — $7 = 2\cdot 4 - 1$ steps, as predicted.

3. **Q:** Why does `E -> E + E | n` fail to be LR(1), while `E -> E + T | T; T -> n` succeeds?  
   *Outline:* After shifting `E + E` with lookahead `+`, the ambiguous grammar has both `[E -> E + E ·, +]` (reduce) and `[E -> E · + E, +]` (shift) in the same state — a Shift/Reduce conflict. Separating `E` and `T` forces left-associative reduction before shifting the next `+`.  
   **Solution.** In the first grammar, after the parser has `E + E` on its stack with lookahead `+`, the state contains the completed item $[E \to E + E\,\cdot,\ +]$ (reduce now, grouping as $(E+E)+\dots$) and the item $[E \to E\,\cdot + E,\ +]$ for the inner $E$ (shift the `+`, grouping as $E+(E+\dots)$). Both actions are possible on the same lookahead, so the ACTION table has a shift/reduce conflict and the grammar is not LR(1) — as it must be, since an ambiguous grammar is never LR($k$). In the second grammar the right operand of `+` is a $T$, which can only be a single `n`; once `E + T` is on the stack there is no item with the dot before `+` in that state, so the only action is "reduce $E \to E + T$". The repo's generator confirms: one conflict for the first grammar, none (6 states) for the second.

4. **Q:** Give a CFG for $L = \{a^i b^j \mid i \ne j\}$ and justify it.  
   **Solution.** Split into $i > j$ and $i < j$. Strings with $i > j$ are $a^{k}\, a^m b^m$ with $k \ge 1$; strings with $i < j$ are $a^m b^m\, b^k$ with $k \ge 1$. Grammar: $S \to AE \mid EB$, $E \to aEb \mid \varepsilon$, $A \to aA \mid a$, $B \to bB \mid b$. Here $E$ generates $\{a^mb^m\}$, $A$ generates $a^+$ and $B$ generates $b^+$. So $AE$ generates $a^{k+m}b^m$ ($k \ge 1$), exactly the strings with more $a$'s, and $EB$ those with more $b$'s. Conversely any $a^ib^j$ with $i > j$ equals $a^{i-j}\cdot a^jb^j$ and is generated by $AE$; symmetrically for $i < j$. (Checked by brute force for all strings of length $\le 9$.)

5. **Q:** Prove that $U = \{a^{n^2} \mid n \ge 0\}$ is not context-free.  
   **Solution.** Assume $U$ is context-free with pumping length $p$. Take $s = a^{p^2} \in U$, $|s| = p^2 \ge p$. Let $s = uvxyz$ be any split with $|vy| = k$, $1 \le k \le |vxy| \le p$. Since the alphabet is unary, $uv^2xy^2z = a^{p^2 + k}$. Now $p^2 < p^2 + k \le p^2 + p < p^2 + 2p + 1 = (p+1)^2$, so $p^2 + k$ lies strictly between two consecutive squares and is not a square. Hence $uv^2xy^2z \notin U$, contradicting the lemma. (Alternative view: every unary CFL is regular, and $U$ is not regular.)

6. **Q:** Design a PDA for $M = \{a^i b^j \mid i \le j \le 2i\}$.  
   **Solution.** For each $a$, nondeterministically push one or two $X$'s; then pop one $X$ per $b$; accept when the marker is uncovered with all input read. Transitions: `q0 --ε, ε → $--> q1`; `q1 --a, ε → X--> q1` (one X); `q1 --a, ε → X--> r` and `r --ε, ε → X--> q1` (two X's); `q1 --ε, ε → ε--> q2`; `q2 --b, X → ε--> q2`; `q2 --ε, $ → ε--> q3`; $F = \{q_3\}$. *Correctness.* If $i$ $a$'s push $t$ symbols in total, then $i \le t \le 2i$, and every value in that range is achievable (choose "two" for exactly $t - i$ of the $a$'s). The pop phase empties the stack exactly when $j = t$. So an accepting branch exists iff $j \in [i, 2i]$. An $a$ after a $b$ is impossible because no $a$ can be read in $q_2$. (Checked with `Pda.accepts` on all strings over $\{a, b\}$ of length $\le 9$.)

7. **Q:** CNF grammar $S \to AT \mid AB$, $T \to SB$, $A \to a$, $B \to b$. Run CYK on `aabb` and on `abab`.  
   **Solution.** `aabb`: span 1: $A, A, B, B$. Span 2: $T[1,2] = \emptyset$ (no rule $\to AA$), $T[2,3] = \{S\}$ (via $S \to AB$), $T[3,4] = \emptyset$. Span 3: $T[1,3]$: splits give $(A, S)$ and $(\emptyset, B)$ — no rule, so $\emptyset$; $T[2,4]$: split $k=3$ gives $(S, B)$, so $\{T\}$. Span 4: $T[1,4]$: split $k=1$ gives $(A, T)$, so $S \in T[1,4]$: **accept**. `abab`: span 1: $A, B, A, B$. Span 2: $\{S\}, \emptyset, \{S\}$. Span 3: $T[1,3]$ needs $(A, \emptyset)$ or $(S, A)$ — nothing; $T[2,4]$ needs $(B, S)$ or $(\emptyset, B)$ — nothing. Span 4: splits give $(A, \emptyset)$, $(S, S)$, $(\emptyset, B)$ — no rule matches: $T[1,4] = \emptyset$, **reject**. (The grammar generates $a^nb^n$, $n \ge 1$; both answers agree with the repo's `cyk`.)

8. **Q:** Let $L$ be context-free and $R$ regular. Which of $L - R$, $R - L$, $L \cup R$, $L \cap R$ must be context-free?  
   **Solution.** $L - R = L \cap \overline{R}$: regular languages are closed under complement, so this is a CFL intersected with a regular language — **always** context-free. $L \cup R$: $R$ is context-free, and CFLs are closed under union — **always**. $L \cap R$: **always**, by the product construction. $R - L$: **not necessarily**. Take $R = \{a,b,c\}^*$ and $L = \overline{\{a^nb^nc^n\}}$, which is context-free (Question 9). Then $R - L = \{a^nb^nc^n\}$, not context-free.

9. **Q:** Show $N = \{a, b, c\}^* - \{a^nb^nc^n \mid n \ge 0\}$ is context-free but not deterministic context-free.  
   **Solution.** *Context-free:* $w \in N$ iff (i) $w \notin a^*b^*c^*$, or (ii) $w = a^ib^jc^k$ with $i \ne j$, or (iii) $w = a^ib^jc^k$ with $j \ne k$. Part (i) is regular (complement of a regular language) hence context-free. Part (ii) is generated by $S_2 \to XC$ where $X$ generates $\{a^ib^j \mid i \ne j\}$ (Question 4) and $C \to cC \mid \varepsilon$; part (iii) symmetrically. The union of three CFLs is a CFL. *Not a DCFL:* DCFLs are closed under complement, so if $N$ were a DCFL then $\overline{N} = \{a^nb^nc^n\}$ would be a DCFL, hence a CFL — contradiction. This also shows directly that DCFL $\ne$ CFL.

10. **Q:** Show that the grammar $S \to aS \mid Sa \mid a$ is ambiguous, and give an unambiguous grammar for the same language.  
    **Solution.** The language is $a^+$ (every rule adds $a$'s, and $S \to a$ ends a derivation). The string `aa` has two leftmost derivations: $S \Rightarrow aS \Rightarrow aa$ and $S \Rightarrow Sa \Rightarrow aa$. These correspond to different parse trees (the root's children are $a, S$ in one and $S, a$ in the other), so the grammar is ambiguous. The grammar $S \to aS \mid a$ generates $a^+$ unambiguously: every parse tree is a right-leaning chain, and the string $a^n$ forces exactly $n - 1$ uses of $S \to aS$ followed by $S \to a$, so there is only one tree.
