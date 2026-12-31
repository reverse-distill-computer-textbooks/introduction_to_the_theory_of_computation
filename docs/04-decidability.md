# Chapter 4 — Decidability

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch04.rs](../src/ch04.rs) (Rust) · [python/ch04.py](../python/ch04.py) (Python)

> **Big Picture:** Now that we have Turing machines, we ask: *Which computational problems about automata, grammars, and programs can be solved algorithmically (decided), and which ones are fundamentally impossible?* Chapter 4 builds the master decidability table for Regular and Context-Free languages, then uses **Cantor's diagonalization** to prove our very first undecidable problem: $A_{\text{TM}}$.

## Learning Outcomes

After working through this chapter you should be able to:

- Write a correct high-level decider (with a halting argument) for questions about DFAs, NFAs, regular expressions and CFGs: membership, emptiness, equivalence, and combinations of these.
- Explain why $A_{\text{CFG}}$ needs Chomsky Normal Form (the $2n-1$ lemma) and run the CYK algorithm by hand.
- Prove that $\mathbb{N}$, $\mathbb{Q}$, $\Sigma^*$ and the set of all TMs are countable, and that $\mathbb{R}$ and the set of all languages are uncountable.
- Reproduce the diagonalization proof that $A_{\text{TM}}$ is undecidable, and explain exactly where it uses the assumption that $H$ is a *decider*.
- State and prove "decidable $\iff$ recognizable and co-recognizable", and use it to show $\overline{A_{\text{TM}}}$ is not Turing-recognizable.

---

## 4.0 Ground Rules: Encodings and How to Write a Decider

**Problems become languages.** "Does DFA $B$ accept $w$?" becomes the language of yes-instances; $\langle B, w \rangle$ is a string listing $B$'s states, alphabet, transition table, start and accept states, followed by $w$. Any reasonable encoding works. A decider must halt on **every** string, including malformed ones, so each decider implicitly begins "if the input is not a valid encoding, reject".

**Template for a decidability proof:** (1) name the language; (2) give the decider as numbered high-level stages; (3) **halting argument** — why every stage finishes; (4) **correctness** — it accepts exactly the yes-instances. Most lost marks come from (3): "simulate $M$ on $w$" is fine for a DFA (it stops after $|w|$ symbols) but **not** for a TM, which may run forever.

---

## 4.1 Decidable Languages (Regular & Context-Free)

### Why this exists and when to use it

- **Problem:** Tools need guarantees: equivalence of two state machines or emptiness of a grammar can be answered every time.
- **Trade-off:** Deciders built from constructions can be exponentially large, and equivalence is lost once you move to context-free grammars.
- **When:** If a question is about DFAs, expect an algorithm and ask for a counterexample string. Do not simulate a PDA to decide membership; convert to CNF.


### Decidable Problems for Regular Languages
Every standard question about DFAs, NFAs, and Regexes is **decidable**.

| Problem | Language Definition | Decider Algorithm (Proof Blueprint) |
|---|---|---|
| **$A_{\text{DFA}}$** (Thm 4.1) | $\{\langle B, w \rangle \mid B \text{ is a DFA accepting } w\}$ | Simulate $B$ on $w$ step-by-step; accept iff $B$ ends in $F$. Always halts in $|w|$ steps. |
| **$A_{\text{NFA}}$** (Thm 4.2) | $\{\langle B, w \rangle \mid B \text{ is an NFA accepting } w\}$ | Convert NFA $B$ to equivalent DFA $D$ (subset construction), then run $A_{\text{DFA}}$ decider on $\langle D, w \rangle$. |
| **$A_{\text{REX}}$** (Thm 4.3) | $\{\langle R, w \rangle \mid R \text{ is a regex generating } w\}$ | Convert regex $R$ to NFA $N$ (Thompson), then run $A_{\text{NFA}}$ decider on $\langle N, w \rangle$. |
| **$E_{\text{DFA}}$** (Thm 4.4) | $\{\langle A \rangle \mid A \text{ is a DFA and } L(A) = \emptyset\}$ | Run BFS/DFS from $q_0$ to mark all reachable states. Accept iff **no accept state is marked**. |
| **$EQ_{\text{DFA}}$** (Thm 4.5) | $\{\langle A, B \rangle \mid A, B \text{ are DFAs and } L(A) = L(B)\}$ | Build DFA $C$ for the **symmetric difference** $L(C) = (L(A) \cap \overline{L(B)}) \cup (\overline{L(A)} \cap L(B))$ using product + complement; run $E_{\text{DFA}}$ decider on $\langle C \rangle$. |

*Code:* `a_dfa`, `e_dfa`, `eq_dfa`, `dfa_equivalent` in [ch04.rs](../src/ch04.rs) and [ch04.py](../python/ch04.py).

#### Why each decider halts and is correct

- **$A_{\text{DFA}}$:** keep the current state on the tape, start at $q_0$, and for each symbol of $w$ look up $\delta$ in the encoded table. Exactly $|w|$ look-ups, so it halts; by induction on prefixes the final state is $\delta^*(q_0, w)$.
- **$A_{\text{NFA}}$:** the subset construction makes at most $2^{|Q|}$ states with a finite loop (ε-closures are finite reachability searches), so it halts and preserves the language. (Alternative: track the *set* of NFA states after each prefix of $w$ — the on-the-fly subset construction.)
- **$A_{\text{REX}}$:** regex → NFA is a recursion on the structure of $R$, whose depth is at most $|R|$.
- **$E_{\text{DFA}}$:** mark $q_0$, then repeatedly mark any state with an incoming transition from a marked state; at most $|Q|$ productive rounds. Marked = reachable. If $w \in L(A)$, the path of $w$ makes an accept state reachable; conversely the labels on a path from $q_0$ to a marked accept state spell an accepted string.
- **$EQ_{\text{DFA}}$:** $L(A) = L(B) \iff L(A) \triangle L(B) = \emptyset$, where $X \triangle Y = (X \cap \overline{Y}) \cup (\overline{X} \cap Y)$. Complement (swap accept states of a *complete* DFA) and product are finite constructions; the result has $|Q_A| \cdot |Q_B|$ states, and $(x, y)$ is accepting exactly when **one** of $x \in F_A$, $y \in F_B$ holds.

#### Worked Example 1 — the $E_{\text{DFA}}$ marking algorithm

DFA $A_1$ over $\{a, b\}$, states $q_0, \dots, q_4$, start $q_0$, accept set $\{q_3\}$:

| state | on $a$ | on $b$ |
|---|---|---|
| $q_0$ | $q_1$ | $q_0$ |
| $q_1$ | $q_1$ | $q_0$ |
| $q_2$ | $q_3$ | $q_4$ |
| $q_3$ | $q_3$ | $q_3$ |
| $q_4$ | $q_2$ | $q_2$ |

- Round 0: marked $= \{q_0\}$.
- Round 1: from $q_0$ we reach $q_1$ and $q_0$; marked $= \{q_0, q_1\}$.
- Round 2: from $q_1$ we reach only $q_1, q_0$ — nothing new. Stop.

$q_3$ is not marked, so the decider **accepts**: $L(A_1) = \emptyset$. Notice that $A_1$ *does* have an accept state; it is just unreachable — "has no accept states" is the wrong test.

Now change one entry: $\delta(q_1, b) = q_2$ (call this $A_2$). Rounds: $\{q_0\}$, then $q_1$, then $q_2$, then $q_3, q_4$. Now $q_3$ is marked, so the decider **rejects**. Reading the path $q_0 \xrightarrow{a} q_1 \xrightarrow{b} q_2 \xrightarrow{a} q_3$ gives the witness $aba \in L(A_2)$ — checked by running $A_2$ on $aba$.

#### Worked Example 2 — $EQ_{\text{DFA}}$ by exploring the product

Let $E$ be the 2-state DFA over $\{0,1\}$ for "even number of 1s" (states $e$ = even, $o$ = odd; $0$ loops, $1$ swaps; accept $\{e\}$).

**(a) An equivalent machine.** $R$ has states $r_0, r_1, r_2$: $0$ loops everywhere, $1$ goes $r_0 \to r_1$, $r_1 \to r_2$, $r_2 \to r_1$; accept $\{r_0, r_2\}$. Explore pairs reachable from $(e, r_0)$ by BFS:

| pair | $E$ accepts? | $R$ accepts? | on 0 | on 1 |
|---|---|---|---|---|
| $(e, r_0)$ | yes | yes | $(e, r_0)$ | $(o, r_1)$ |
| $(o, r_1)$ | no | no | $(o, r_1)$ | $(e, r_2)$ |
| $(e, r_2)$ | yes | yes | $(e, r_2)$ | $(o, r_1)$ |

No new pairs appear, and every reachable pair agrees, so the symmetric-difference DFA has no reachable accept state: **$L(E) = L(R)$**.

**(b) A non-equivalent machine.** $T$ counts 1s mod 3 (states $t_0, t_1, t_2$, $1$ advances, accept $\{t_0\}$). BFS from $(e, t_0)$: $(e, t_0)$ agrees; on 1 we reach $(o, t_1)$, which agrees (both reject); on 1 again we reach $(e, t_2)$ — $E$ accepts but $T$ rejects. The labels on the BFS path give the shortest witness **$11$**: two 1s is even, but not a multiple of 3. (The next witnesses, in shortlex order, are $011, 101, 110, 111$.)

**Run it yourself** (standard library only; `python3 -I` from the repo root after saving to a file):

```python
from collections import deque

def equivalent(A, FA, sA, B, FB, sB, alphabet):
    """EQ_DFA by BFS over reachable pairs; returns (True, None) or (False, witness)."""
    parent = {(sA, sB): None}
    queue = deque([(sA, sB)])
    while queue:
        x, y = pair = queue.popleft()
        if (x in FA) != (y in FB):           # an accept state of the symmetric difference
            word = ""
            while parent[pair] is not None:
                pair, c = parent[pair]
                word = c + word
            return False, word
        for c in alphabet:
            nxt = (A[x][c], B[y][c])
            if nxt not in parent:
                parent[nxt] = (pair, c)
                queue.append(nxt)
    return True, None

EVEN = {"e": {"0": "e", "1": "o"}, "o": {"0": "o", "1": "e"}}
R = {"r0": {"0": "r0", "1": "r1"}, "r1": {"0": "r1", "1": "r2"},
     "r2": {"0": "r2", "1": "r1"}}
T = {"t0": {"0": "t0", "1": "t1"}, "t1": {"0": "t1", "1": "t2"},
     "t2": {"0": "t2", "1": "t0"}}
print(equivalent(EVEN, {"e"}, "e", R, {"r0", "r2"}, "r0", "01"))   # (True, None)
print(equivalent(EVEN, {"e"}, "e", T, {"t0"}, "t0", "01"))         # (False, '11')
```

### Decidable Problems for Context-Free Languages
For CFGs, **membership** and **emptiness** are decidable, whereas **universality ($ALL_{\text{CFG}}$)** and **equivalence ($EQ_{\text{CFG}}$)** are **undecidable** (proved in Chapter 5).

| Problem | Language Definition | Decider Algorithm (Proof Blueprint) |
|---|---|---|
| **$A_{\text{CFG}}$** (Thm 4.7) | $\{\langle G, w \rangle \mid G \text{ is a CFG generating } w\}$ | Convert $G$ to **Chomsky Normal Form** $G'$. Any derivation of $w$ ($|w| = n \ge 1$) takes **exactly $2n - 1$ steps**. Check all derivations of length $2n-1$ (or run **CYK** in $O(n^3)$ time). For $w = \varepsilon$, check if $S_0 \to \varepsilon$. |
| **$E_{\text{CFG}}$** (Thm 4.8) | $\{\langle G \rangle \mid G \text{ is a CFG and } L(G) = \emptyset\}$ | **Bottom-up marking:** (1) Mark all terminals. (2) Repeat: mark variable $A$ if there is a rule $A \to U_1 \dots U_k$ where *every* $U_i$ is already marked. (3) Accept iff $S$ is **not** marked. |
| **Every CFL is decidable** (Thm 4.9) | For any fixed CFG $G$, $L(G)$ is decidable | Hardcode $\langle G \rangle$ and run the $A_{\text{CFG}}$ decider on $\langle G, w \rangle$. |

*Code:* `a_cfg` and `e_cfg` in [ch04.rs](../src/ch04.rs) and [ch04.py](../python/ch04.py).

**Why does naive BFS over derivations FAIL for $A_{\text{CFG}}$?**  
Because a general CFG can have $\varepsilon$-rules ($A \to \varepsilon$) or unit cycles ($A \to B \to A$), allowing arbitrarily long derivations of a short string. A search that tries longer and longer derivations would never be able to stop and say "no". Converting to **CNF** eliminates those and guarantees exact derivation length $2|w| - 1$.

#### The $2n-1$ lemma and the $A_{\text{CFG}}$ decider in full

Recall CNF: every rule is $A \to BC$ (with $B, C$ not the start variable) or $A \to a$, plus possibly $S_0 \to \varepsilon$.

**Lemma.** If $G$ is in CNF and $w \in L(G)$ with $|w| = n \ge 1$, every derivation of $w$ has exactly $2n - 1$ steps.

*Proof.* Track the length of the sentential form (number of symbols). It starts at 1 (just $S_0$) and ends at $n$. A step using $A \to BC$ raises the length by exactly 1; a step using $A \to a$ leaves it unchanged; $S_0 \to \varepsilon$ cannot be used when $n \ge 1$ (it would erase the only symbol, and $S_0$ never reappears). So there are exactly $n - 1$ binary steps. Each terminal of $w$ is created by exactly one terminal step and terminals are never rewritten, so there are exactly $n$ terminal steps. Total: $(n-1) + n = 2n - 1$. $\square$

**Decider $S$ for $A_{\text{CFG}}$:** on input $\langle G, w \rangle$:
1. Convert $G$ to an equivalent CNF grammar $G'$ (a terminating algorithm from Chapter 2).
2. If $w = \varepsilon$: accept iff $G'$ contains $S_0 \to \varepsilon$.
3. Otherwise list every derivation of $G'$ with exactly $2n - 1$ steps. Accept iff one of them yields $w$.

*Halting:* at each step there are finitely many choices (which variable occurrence, which rule), so there are finitely many derivations of a fixed length. *Correctness:* by the lemma, if $w \in L(G') = L(G)$ some derivation of length $2n-1$ produces it; if $w \notin L(G)$ none does.

The brute-force search is exponential. **CYK** (dynamic programming) decides the same thing in $O(n^3 \cdot |G'|)$ time: table entry $T[i, j]$ holds the set of variables that derive the substring $w_i \dots w_j$; length-1 entries come from rules $A \to a$, and $A \in T[i, j]$ iff there is a rule $A \to BC$ and a split $i \le k < j$ with $B \in T[i, k]$ and $C \in T[k+1, j]$. Accept iff $S_0 \in T[1, n]$.

#### Worked Example 3 — CYK on a CNF grammar

$G_{=}$ generates the **non-empty** strings over $\{a, b\}$ with equally many $a$'s and $b$'s:

$$S \to AB \mid BA \mid SS \mid AC \mid BD, \quad C \to SB, \quad D \to SA, \quad A \to a, \quad B \to b$$

($AC$ and $BD$ wrap a non-empty balanced core in $a \ldots b$ or $b \ldots a$; $AB$, $BA$ are the empty-core cases; $SS$ concatenates. Checked by brute force against "equal counts" for all strings up to length 8.)

Input $w = abba$. Table rows by substring length:

| length | position 1 | position 2 | position 3 | position 4 |
|---|---|---|---|---|
| 1 | $a$: $\{A\}$ | $b$: $\{B\}$ | $b$: $\{B\}$ | $a$: $\{A\}$ |
| 2 | $ab$: $\{S\}$ (via $AB$) | $bb$: $\emptyset$ | $ba$: $\{S\}$ (via $BA$) | |
| 3 | $abb$: $\{C\}$ (via $S \cdot B$, split $ab \cdot b$) | $bba$: $\emptyset$ | | |
| 4 | $abba$: $\{S\}$ | | | |

For the top cell, check all three splits: $a \cdot bba$ gives $\{A\} \times \emptyset$ — nothing; $ab \cdot ba$ gives $\{S\} \times \{S\}$ and $S \to SS$ applies; $abb \cdot a$ gives $\{C\} \times \{A\}$ — no rule $X \to CA$. So $S \in T[1,4]$: **accept**. A matching derivation, which indeed has $2 \cdot 4 - 1 = 7$ steps:

$$S \Rightarrow SS \Rightarrow ABS \Rightarrow aBS \Rightarrow abS \Rightarrow abBA \Rightarrow abbA \Rightarrow abba$$

For contrast, $w = abbb$ ends with $T[1,4] = \emptyset$ (reject), as it must since it has one $a$ and three $b$'s.

#### Worked Example 4 — the $E_{\text{CFG}}$ marking algorithm

Grammar $G_1$ (variables uppercase, terminals $a, b, c$):

$$S \to XY \mid Z, \quad X \to aX \mid b, \quad Y \to Yc \mid XW, \quad W \to WW, \quad Z \to aZb$$

- Round 1: $X \to b$ has an all-marked right side, so mark $X$.
- Round 2: $Y \to Yc$ needs $Y$; $Y \to XW$ needs $W$; $W \to WW$ needs $W$; $Z \to aZb$ needs $Z$; $S$ needs $Y$ or $Z$. Nothing new — stop.

$S$ is unmarked, so the decider **accepts**: $L(G_1) = \emptyset$. ($W$ and $Z$ can never finish a derivation, and $S$ depends on them.)

Add the rule $W \to c$ (grammar $G_2$): round 1 marks $X$ and $W$; round 2 marks $Y$ (via $XW$); round 3 marks $S$ (via $XY$). Now $S$ is marked and the decider **rejects**; for instance $S \Rightarrow XY \Rightarrow bY \Rightarrow bXW \Rightarrow bbW \Rightarrow bbc$.

*Why it is correct:* a variable gets marked iff it derives some all-terminal string. (If marked in round $r$, induct on $r$ to build a terminal string; if $A$ derives a terminal string with a parse tree of height $h$, induct on $h$ to show $A$ is marked by round $h$.) *Halting:* each productive round marks a new variable, so at most $|V|$ rounds.

#### Theorem 4.9 in detail — and the tempting wrong proof

For a fixed CFL $L = L(G)$, the TM $M_G$ = "On input $w$: run the $A_{\text{CFG}}$ decider on $\langle G, w \rangle$ and output its answer" decides $L$. The grammar is wired into $M_G$; it is not part of the input.

**Wrong proof:** "Convert $G$ to a PDA $P$ and simulate $P$ with a nondeterministic TM." A PDA's nondeterministic branches can run forever (e.g., $\varepsilon$-moves that keep pushing), so this simulation gives only a *recognizer*. The CNF bound is what makes halting guaranteed.

**Consequence (the language hierarchy):**

$$\text{Regular} \subsetneq \text{Context-free} \subsetneq \text{Decidable} \subsetneq \text{Turing-recognizable} \subsetneq \text{All languages}$$

Separating examples: $\{0^n1^n\}$ is context-free but not regular; $\{a^nb^nc^n\}$ is decidable but not context-free; $A_{\text{TM}}$ is recognizable but not decidable (4.2 below); $\overline{A_{\text{TM}}}$ is not even recognizable.

#### What does *not* carry over to CFGs

The $EQ_{\text{DFA}}$ trick needs complement and intersection, and CFLs are closed under **neither**. That is why $EQ_{\text{CFG}}$ and $ALL_{\text{CFG}}$ are not handled here — Chapter 5 proves both undecidable. What *does* carry over: a CFL intersected with a regular language is context-free (run a PDA and a DFA side by side), which lets you combine $E_{\text{CFG}}$ with DFAs (see Practice Question 5).

---

## 4.2 Undecidability & Diagonalization

### Why this exists and when to use it

- **Problem:** It marks the end of what analysis tools can do.
- **Trade-off:** The result is about all programs; particular programs can often be settled.
- **When:** When a feature asks a yes/no question about behavior, choose a compromise openly: *unknown*, a restricted language, a step bound, or a programmer-supplied proof. Never report "no evidence" as "no".


### Countable vs. Uncountable Sets (Cantor's Theorem)

**Definitions.** A function $f : A \to B$ is **one-to-one** if $a \ne a'$ implies $f(a) \ne f(a')$, and **onto** if every $b \in B$ equals $f(a)$ for some $a$. A **correspondence** (bijection) is both. Two sets have the **same size** if there is a correspondence between them — this is the only meaningful notion of size for infinite sets.

- A set $A$ is **countable** if it is finite or has a bijection with $\mathbb{N} = \{1, 2, 3, \dots\}$.
  - $\mathbb{N}$, $\mathbb{Z}$, $\mathbb{Q}$, $\Sigma^*$, and **the set of all Turing Machines** are all **countable** (every TM has a finite string encoding $\langle M \rangle \in \Sigma^*$).
- **Theorem 4.17 ($\mathbb{R}$ is uncountable):** Cantor's diagonalization shows no list can contain all real numbers in $(0, 1)$ (construct $x$ whose $i$-th decimal digit differs from the $i$-th digit of $f(i)$).
- **Corollary 4.18 (Non-Turing-recognizable languages exist):**
  - The set of all TMs is **countable**.
  - The set of all languages $\mathcal{B} = \mathcal{P}(\Sigma^*)$ is **uncountable** (bijection with infinite binary sequences $\chi_L$, diagonalized identically).
  - Therefore, almost all languages are NOT even Turing-recognizable.

**Countable = listable** as $a_1, a_2, \dots$ with every element at some finite position. $\mathbb{Z}$: $0, 1, -1, 2, -2, \dots$ $\mathbb{Q}^+$: walk the grid of fractions $m/n$ by anti-diagonals ($m+n = 2, 3, 4, \dots$), skipping non-lowest terms: $1/1, 1/2, 2/1, 1/3, 3/1, 1/4, 2/3, 3/2, 4/1, 1/5, \dots$ (walking along row 1 would never finish — a classic mistake). $\Sigma^*$: **shortlex** order, e.g. $\varepsilon, 0, 1, 00, 01, 10, 11, 000, \dots$ (each length class is finite). TMs: go through $\Sigma^*$ in shortlex order keeping only valid encodings $\langle M \rangle$.

**Theorem 4.17 full proof.** Suppose a correspondence $f : \mathbb{N} \to \mathbb{R}$ existed. Build $x \in (0, 1)$ whose $i$-th decimal digit is $4$ if the $i$-th digit of the fractional part of $f(i)$ is $5$, and $5$ otherwise. Then $x$ differs from every $f(n)$ in the $n$-th digit, so $f$ is not onto — contradiction. (Using only 4 and 5 avoids double expansions such as $0.1999\ldots = 0.2000\ldots$, so "differs in a digit" really means "different number".)

*Tiny illustration.* If the list begins $f(1) = 0.\underline{5}000\ldots$, $f(2) = 0.1\underline{3}57\ldots$, $f(3) = 0.33\underline{3}3\ldots$, $f(4) = 0.718\underline{2}\ldots$, the diagonal digits are $5, 3, 3, 2$, so $x = 0.4555\ldots$ — different from each $f(i)$ at position $i$.

**Corollary 4.18 full proof.**
1. Let $\mathcal{B}$ be the set of infinite binary sequences. $\mathcal{B}$ is uncountable: given any list $b_1, b_2, \dots$, the sequence whose $i$-th bit is the flip of the $i$-th bit of $b_i$ is missing from the list.
2. Let $s_1, s_2, s_3, \dots$ be $\Sigma^*$ in shortlex order. Map each language $L$ to its **characteristic sequence** $\chi_L$, whose $i$-th bit is 1 iff $s_i \in L$. This is a correspondence between $\mathcal{P}(\Sigma^*)$ and $\mathcal{B}$. Example over $\{0,1\}$: for $L$ = "odd number of 1s", the strings $\varepsilon, 0, 1, 00, 01, 10, 11, 000$ give $\chi_L = 0\,0\,1\,0\,1\,1\,0\,0\ldots$
3. So the set of all languages is uncountable, while the set of TMs is countable. Each TM recognizes exactly one language, so the recognizable languages form a countable set, and some (indeed most) languages are recognized by no TM. $\square$

This is an *existence* proof — it names no specific language. The rest of the chapter finds concrete ones.

### Theorem 4.11: $A_{\text{TM}}$ is Undecidable
$$A_{\text{TM}} = \{\langle M, w \rangle \mid M \text{ is a TM and } M \text{ accepts } w\}$$
Note: $A_{\text{TM}}$ **IS** Turing-recognizable via the **Universal Turing Machine $U$** (simulate $M$ on $w$; if $M$ accepts, accept; if $M$ rejects, reject; if $M$ loops, $U$ loops).

($U$ stores $M$'s encoded table and current configuration and repeatedly applies the matching transition.)

**Proof by Contradiction & Diagonalization (a proof you should be able to reproduce in full):**
1. Assume for contradiction that a decider $H$ decides $A_{\text{TM}}$:
   $$H(\langle M, w \rangle) = \begin{cases} \text{accept} & \text{if } M \text{ accepts } w \\ \text{reject} & \text{if } M \text{ does not accept } w \end{cases}$$
2. Construct a new TM $D$ that uses $H$ as a subroutine:
   - $D = \text{"On input } \langle M \rangle \text{, where } M \text{ is a TM:}$
     1. Run $H$ on input $\langle M, \langle M \rangle \rangle$.
     2. Output the **opposite** of what $H$ outputs (if $H$ accepts, **reject**; if $H$ rejects, **accept**)."
3. Run $D$ on its **own description** $\langle D \rangle$:
   - $D$ accepts $\langle D \rangle \iff H$ rejects $\langle D, \langle D \rangle \rangle \iff D$ does **not** accept $\langle D \rangle$.
4. Contradiction. Therefore, no decider $H$ for $A_{\text{TM}}$ can exist. $\blacksquare$

**Where the assumption is used.** Because $H$ is a *decider*, stage 1 of $D$ always finishes, so $D$ always halts and really outputs the opposite. With the recognizer $U$ in place of $H$, $D$ on $\langle D \rangle$ would simulate itself forever; then $D$ does not accept $\langle D \rangle$ and $U$ does not accept $\langle D, \langle D \rangle \rangle$ — no contradiction. Looping is the escape hatch recognizers have and deciders do not.

**The diagonal picture.** List all TMs $M_1, M_2, M_3, \dots$ (possible because they are countable). Make a table whose entry in row $i$, column $j$ is $H$'s answer on $\langle M_i, \langle M_j \rangle \rangle$. A few illustrative entries:

| | $\langle M_1 \rangle$ | $\langle M_2 \rangle$ | $\langle M_3 \rangle$ | $\langle M_4 \rangle$ | … |
|---|---|---|---|---|---|
| $M_1$ | **acc** | rej | acc | rej | |
| $M_2$ | acc | **acc** | acc | acc | |
| $M_3$ | rej | rej | **rej** | rej | |
| $M_4$ | acc | rej | rej | **acc** | |
| $D$ | rej | rej | acc | rej | … |

$D$'s row is the diagonal with every entry flipped. But $D$ is itself a TM, so $D = M_k$ for some $k$, and in column $\langle M_k \rangle$ its entry must equal the diagonal entry and its flip at the same time. This is Cantor's argument with "TMs" in place of "real numbers".

### Theorem 4.22 (Co-Turing-Recognizability Theorem — a very common exam question)
A language $A$ is **co-Turing-recognizable** if its complement $\overline{A}$ is Turing-recognizable.

> **Theorem 4.22:** $A$ is **decidable** $\iff$ $A$ is **both Turing-recognizable AND co-Turing-recognizable**.

**Proof Blueprint:**
- **($\Rightarrow$):** If $A$ is decidable, both $A$ and $\overline{A}$ are decidable, hence both are Turing-recognizable.
- **($\Leftarrow$):** Let $M_1$ recognize $A$ and $M_2$ recognize $\overline{A}$. Build decider $M$ on input $w$:
  - **Run $M_1(w)$ and $M_2(w)$ in parallel (alternating 1 step each).**
  - If $M_1$ accepts, **accept**; if $M_2$ accepts, **reject**.
  - Since every $w \in \Sigma^*$ belongs to either $A$ or $\overline{A}$, **at least one** of $M_1, M_2$ is guaranteed to accept in finite time, so $M$ always halts. $\blacksquare$

**Details examiners look for.** In ($\Rightarrow$), the complement decider swaps $M$'s answers — safe only because $M$ always halts (swapping a *recognizer's* answers does not recognize the complement). In ($\Leftarrow$), "in parallel" can be written as: for $t = 1, 2, 3, \dots$ run $M_1$ and $M_2$ on $w$ for $t$ steps each. *Halting:* if $w \in A$, $M_1$ accepts after some finite $t_1$ steps; if $w \in \overline{A}$, $M_2$ accepts after some $t_2$. *Correctness:* $M$ accepts only if $M_1$ accepts ($w \in A$) and rejects only if $M_2$ accepts ($w \in \overline{A}$); both cannot accept since $A \cap \overline{A} = \emptyset$. Running $M_1$ *first* and $M_2$ afterwards fails: on $w \in \overline{A}$, $M_1$ may loop and $M_2$ never gets a turn.

**Immediate Corollary 4.23:** $\overline{A_{\text{TM}}}$ is **NOT Turing-recognizable**.  
*Proof:* $A_{\text{TM}}$ is Turing-recognizable. If $\overline{A_{\text{TM}}}$ were also Turing-recognizable, Theorem 4.22 would imply $A_{\text{TM}}$ is decidable — contradiction.

**How to use Theorem 4.22 on an exam.** It gives a three-way classification of every undecidable language $L$: (i) $L$ recognizable, so $\overline{L}$ is not; (ii) $\overline{L}$ recognizable, so $L$ is not; (iii) neither. Once you know a language is undecidable and you can recognize it, its complement is automatically not recognizable — no further proof needed.

---

## Final Exam Master Classification Table (Ch 4)

| Language | Decidable? | Recognizable? | co-Recognizable? |
|---|---|---|---|
| $A_{\text{DFA}}, E_{\text{DFA}}, EQ_{\text{DFA}}, A_{\text{NFA}}, A_{\text{REX}}$ | **Yes** | Yes | Yes |
| $A_{\text{CFG}}, E_{\text{CFG}}$ | **Yes** | Yes | Yes |
| Every CFL; every regular language | **Yes** | Yes | Yes |
| $A_{\text{TM}}$ | **No** | **Yes** | **No** |
| $\overline{A_{\text{TM}}}$ | **No** | **No** | **Yes** |
| $D = \{\langle M \rangle : M \text{ does not accept } \langle M \rangle\}$ | **No** | **No** | **Yes** |

(The last row is Practice Question 6.)

---

## Common Mistakes & Exam Traps

1. **"Simulate $M$ on $w$" inside a decider when $M$ is a TM.** Allowed for DFAs and NFAs, for CFGs via CNF, for LBAs (Chapter 5) and for step-bounded runs; never allowed unboundedly for TMs.
2. **$E_{\text{DFA}}$: testing whether $F = \emptyset$.** The right test is whether an accept state is *reachable* (Worked Example 1).
3. **Complementing an NFA by swapping accept states.** That does not complement the language; convert to a (complete) DFA first.
4. **Using the $EQ_{\text{DFA}}$ method for CFGs.** CFLs are not closed under complement or intersection, and $EQ_{\text{CFG}}$ is undecidable.
5. **Diagonal proof errors:** giving $D$ the input $\langle M, w \rangle$ instead of $\langle M \rangle$; forgetting that $H$ must be a decider; concluding "contradiction" without stating the chain "$D$ accepts $\langle D \rangle \iff \ldots \iff D$ does not accept $\langle D \rangle$".
6. **"There are uncountably many TMs."** False — each TM is a finite string. The *languages* are uncountable.
7. **Theorem 4.22 with sequential simulation.** Must be parallel (dovetailed).
8. **"Undecidable" means no *single algorithm* answers *all* instances** — not that individual instances have no answer.
9. **Confusing "$M$ is a decider" with "$L(M)$ is decidable".** A looping machine may recognize a decidable language; decidability asks whether *some* decider exists.

---

## Cheat Sheet

- **Regular deciders:** $A$ = simulate; $E$ = reachability of accept states; $EQ$ = symmetric difference + $E$ (or BFS over pairs, which also yields a shortest witness).
- **CFG deciders:** $A$ = CNF + ($2n-1$ steps or CYK, $O(n^3)$); $E$ = mark generating variables bottom-up; every CFL decidable (hardcode $G$).
- **Undecidable for CFGs (Ch 5):** $ALL_{\text{CFG}}$, $EQ_{\text{CFG}}$.
- **Countable:** $\mathbb{N}, \mathbb{Z}, \mathbb{Q}, \Sigma^*$, TMs, finite subsets of $\mathbb{N}$. **Uncountable:** $\mathbb{R}$, infinite binary sequences, $\mathcal{P}(\Sigma^*)$ = all languages.
- **Diagonal pattern:** assume a complete list or a decider; build an object that disagrees with item $i$ at position $i$; it cannot be in the list.
- **$A_{\text{TM}}$:** recognizable (universal TM), undecidable (diagonalization with $D(\langle M \rangle) = \neg H(\langle M, \langle M \rangle \rangle)$).
- **Theorem 4.22:** decidable = recognizable $\cap$ co-recognizable; proof = run both recognizers in parallel.
- **Corollary:** $\overline{A_{\text{TM}}}$ is not recognizable.

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Find the shortest string separating two similar regexes by a product automaton." Predict it.
2. "Write `halts(source)` for any Python program," then run it on the contrary program. Predict whether the AI admits it cannot.
3. "Which are decidable: halts within 1000 steps; ever halts; longer than 100 lines; ever prints hello?" Answer first.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Show that $INFINITE_{\text{DFA}} = \{\langle A \rangle \mid A \text{ is a DFA and } L(A) \text{ is infinite}\}$ is decidable.

   **Solution.** Let $p$ be the number of states of $A$. *Claim:* $L(A)$ is infinite $\iff$ $A$ accepts some $w$ with $p \le |w| < 2p$.
   ($\Leftarrow$) If $|w| \ge p$, the pumping lemma (with pumping length $p$, valid for a $p$-state DFA) writes $w = xyz$ with $|y| \ge 1$ and $xy^iz \in L(A)$ for all $i \ge 0$, giving infinitely many strings.
   ($\Rightarrow$) If $L(A)$ is infinite it contains strings of length $\ge p$; let $s$ be a *shortest* such string. Suppose $|s| \ge 2p$. Pump down: $s = xyz$ with $|xy| \le p$, $|y| \ge 1$, $xz \in L(A)$. Then $p \le |s| - p \le |xz| < |s|$, contradicting the choice of $s$. So $p \le |s| < 2p$.
   *Decider:* on $\langle A \rangle$, for every string $w$ with $p \le |w| < 2p$ (finitely many: at most $|\Sigma|^p + \dots + |\Sigma|^{2p-1}$), run the $A_{\text{DFA}}$ decider; accept if any is accepted, else reject. Every stage is a finite loop of halting subroutines.
   *Graph method:* keep the "useful" states — reachable from $q_0$ (forward search) *and* able to reach an accept state (backward search). $L(A)$ is infinite iff the useful states contain a cycle: going round a useful cycle $k$ times gives infinitely many accepted strings, while without one every accepting path repeats no state, so accepted strings are shorter than $p$.

2. **Q:** Show that $EQ_{\text{DFA}}$ is decidable *without* using complement/symmetric difference.

   **Solution.** Decider: on $\langle A, B \rangle$ (complete DFAs over the same alphabet), run BFS over pairs starting at $(q_{0,A}, q_{0,B})$, where pair $(x, y)$ has successors $(\delta_A(x, a), \delta_B(y, a))$ for each symbol $a$. If some visited pair has exactly one component accepting, reject; when the BFS ends, accept.
   *Halting:* at most $|Q_A| \cdot |Q_B|$ pairs are ever visited.
   *Key invariant:* the pairs reachable from the start pair are exactly the pairs $(\delta_A^*(q_{0,A}, w), \delta_B^*(q_{0,B}, w))$ for strings $w$ (induction on $|w|$).
   *Correctness:* if some reachable pair disagrees, the string $w$ that reaches it is accepted by exactly one machine, so $L(A) \ne L(B)$ and rejecting is right. If no reachable pair disagrees, then for every $w$ both machines are in agreeing states after reading $w$, so $L(A) = L(B)$. Worked Example 2 runs this algorithm.

3. **Q:** Prove that if $A$ is Turing-recognizable and $A \le_m \overline{A}$ (or $A$ is co-recognizable), then $A$ is decidable.

   **Solution.** (Uses mapping reductions from Chapter 5.) Let $f$ be the computable function with $w \in A \iff f(w) \in \overline{A}$ for all $w$. Negating both sides: $w \in \overline{A} \iff f(w) \in A$, so the same $f$ shows $\overline{A} \le_m A$. Because $A$ is recognizable, so is $\overline{A}$ (Theorem 5.28: a recognizer for $\overline{A}$ computes $f(w)$ and runs $A$'s recognizer on it). Now $A$ is recognizable and co-recognizable, so it is decidable by Theorem 4.22. The "or co-recognizable" version is Theorem 4.22 directly.

4. **Q:** Show that $EVENLEN_{\text{DFA}} = \{\langle D \rangle \mid D \text{ is a DFA that accepts at least one string of even length}\}$ is decidable.

   **Solution.** Let $P$ be the fixed 2-state DFA over $D$'s alphabet that accepts exactly the strings of even length (states "even", "odd"; every symbol swaps them; start and accept = "even"). Decider: on $\langle D \rangle$, (1) build the product DFA $C$ with $L(C) = L(D) \cap L(P)$; (2) run the $E_{\text{DFA}}$ decider on $\langle C \rangle$; (3) if it accepts (i.e. $L(C) = \emptyset$) **reject**, otherwise **accept**.
   *Halting:* the product has $2|Q_D|$ states and is built by a finite loop; $E_{\text{DFA}}$ is a decider.
   *Correctness:* $L(C)$ is exactly the set of even-length strings accepted by $D$, so $L(C) \ne \emptyset$ iff $\langle D \rangle \in EVENLEN_{\text{DFA}}$. The general lesson: "does $D$ accept some string with regular property $X$?" reduces to emptiness of $L(D) \cap X$.

5. **Q:** Show that $\{\langle G, D \rangle \mid G \text{ is a CFG}, D \text{ is a DFA}, L(G) \cap L(D) \ne \emptyset\}$ is decidable.

   **Solution.** Decider: on $\langle G, D \rangle$:
   1. Convert $G$ to an equivalent PDA $P$ (Chapter 2 construction).
   2. Build the product PDA $P'$: its states are pairs $(p, q)$ with $p$ a state of $P$ and $q$ a state of $D$. A transition of $P$ that reads input symbol $a$ is paired with $D$'s move $q \to \delta_D(q, a)$; a transition of $P$ that reads $\varepsilon$ leaves $q$ unchanged; the stack is handled exactly as in $P$. Accept states are pairs with both components accepting.
   3. Convert $P'$ to an equivalent CFG $G'$ (Chapter 2 construction).
   4. Run the $E_{\text{CFG}}$ decider on $\langle G' \rangle$; accept iff it **rejects**.
   *Correctness:* $P'$ accepts $w$ iff $P$ has an accepting computation on $w$ and $D$ ends in an accept state after reading $w$, i.e. $L(P') = L(G) \cap L(D)$, so $L(G') \ne \emptyset$ iff the intersection is non-empty. *Halting:* every stage is a terminating construction or a decider. (This is the "CFL $\cap$ regular is CFL" closure property turned into an algorithm.)

6. **Q:** Let $D = \{\langle M \rangle \mid M \text{ is a TM that does not accept } \langle M \rangle\}$. Prove directly (without using $A_{\text{TM}}$) that $D$ is not Turing-recognizable, and show that $\overline{D}$ is recognizable.

   **Solution.** Suppose a TM $R$ recognizes $D$, so for every TM $M$: $R$ accepts $\langle M \rangle \iff \langle M \rangle \in D \iff M$ does not accept $\langle M \rangle$. Apply this with $M = R$: $R$ accepts $\langle R \rangle \iff R$ does not accept $\langle R \rangle$ — a contradiction. So $D$ is not recognizable.
   $\overline{D}$ consists of the strings that are not valid TM encodings together with $\{\langle M \rangle \mid M \text{ accepts } \langle M \rangle\}$. Recognizer: "On input $x$: if $x$ is not a valid TM encoding, accept; otherwise $x = \langle M \rangle$ — simulate $M$ on $\langle M \rangle$ (using the universal TM) and accept if it accepts." So $\overline{D}$ is recognizable; by Theorem 4.22 it is not decidable (else $D$ would be decidable). This gives the row for $D$ in the classification table.

7. **Q:** Let $QUICK_{\text{TM}} = \{\langle M, w \rangle \mid M \text{ is a TM that halts on } w \text{ within } |w|^2 + 1 \text{ steps}\}$. Is it decidable? Why does this not contradict the undecidability results of this chapter?

   **Solution.** Decidable. Decider: on $\langle M, w \rangle$, compute $b = |w|^2 + 1$ (in binary on a work tape), then simulate $M$ on $w$ for at most $b$ steps with a step counter. If $M$ enters $q_{\text{accept}}$ or $q_{\text{reject}}$ within those steps, accept; otherwise reject.
   *Halting:* the simulation is cut off after $b$ steps, and each simulated step is a finite table look-up. *Correctness:* by definition of the language.
   It does not contradict undecidability because the question has a **known, computable step bound**. The hard problems ($A_{\text{TM}}$, and halting in Chapter 5) ask about behaviour with **no** bound, where "not yet" never turns into "never". (The $+1$ just makes the bound positive when $w = \varepsilon$.)

8. **Q:** (a) Prove that the set of all **finite** subsets of $\mathbb{N} = \{1, 2, 3, \dots\}$ is countable. (b) Deduce that the set of all **infinite** subsets of $\mathbb{N}$ is uncountable.

   **Solution.** (a) Map a finite set $S$ to the number $g(S) = \sum_{i \in S} 2^{i-1}$, with $g(\emptyset) = 0$. Binary representations are unique, so $g$ is a correspondence between the finite subsets of $\mathbb{N}$ and $\{0, 1, 2, \dots\}$, which is countable. Example: $g(\{1, 3, 4\}) = 1 + 4 + 8 = 13$, and $13 = 1101_2$ has 1-bits in positions $0, 2, 3$, recovering $\{1, 3, 4\}$.
   (b) The set of all subsets of $\mathbb{N}$ is uncountable (the characteristic-sequence argument of Corollary 4.18: a subset is an infinite binary sequence). It is the union of the finite subsets and the infinite subsets. If both parts were countable, the union would be countable (list them alternately: first finite set, first infinite set, second finite set, …). Part (a) shows the finite part is countable, so the infinite part must be uncountable.
