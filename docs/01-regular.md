# Chapter 1 — Regular Languages

**All three editions (1e, 2e, 3e); 2nd edition adds important solved-problem coverage of the Myhill–Nerode Theorem.**  
**Code:** [src/ch01.rs](../src/ch01.rs) (Rust) · [python/ch01.py](../python/ch01.py) (Python)

> **Big Picture:** Regular languages are the languages recognizable by machines with a **fixed, finite amount of memory** (independent of input length $n$). Remarkably, four completely different formalisms — **DFAs**, **NFAs**, **Regular Expressions**, and **finite Myhill–Nerode index** — all define the exact same class of languages!

### Learning Outcomes
After this chapter you should be able to:
- Write the formal 5-tuple of a DFA or NFA, design one from an English description, and prove it correct with a state invariant.
- Carry out the product construction, the subset construction (with $\varepsilon$-closures), the regex→NFA construction and GNFA state elimination by hand on small machines.
- Prove that regular languages are closed under union, intersection, complement, concatenation and star.
- Prove the pumping lemma and use it, with a complete adversarial write-up, to show a language is not regular — or use closure properties as a shortcut.
- State and prove the Myhill–Nerode theorem, use distinguishable strings for lower bounds, and minimize a DFA with the table-filling algorithm.

---

## 1.1 Finite Automata (DFAs)

### Why this exists and when to use it

- **Problem:** Lexers, protocol handlers and controllers must react to an endless stream with fixed memory. A DFA is that program in its simplest form.
- **Trade-off:** Every distinct thing to remember is a state, so independent conditions multiply. There is no counting without a limit.
- **When:** Use it when a bounded summary of the past is enough. Do not use it, or a regex, for nesting.


### Formal Definition (Sipser Def 1.5)
A **Deterministic Finite Automaton (DFA)** is a 5-tuple $M = (Q, \Sigma, \delta, q_0, F)$ where:
1. $Q$ is a finite set of **states**.
2. $\Sigma$ is a finite **alphabet**.
3. $\delta : Q \times \Sigma \to Q$ is the **transition function** (must be **total**: exactly one outgoing arrow for every state and every symbol in $\Sigma$!).
4. $q_0 \in Q$ is the **start state**.
5. $F \subseteq Q$ is the set of **accept states**.

$F = \emptyset$ is allowed (the DFA then recognizes $\emptyset$), and so is $q_0 \in F$ (then $\varepsilon$ is accepted). In a state diagram, any missing arrow is shorthand for an arrow to a non-accepting **dead (trap) state** that loops to itself on every symbol — but when you complement a DFA you must draw that state explicitly.

### Acceptance & Language
On input $w = w_1 w_2 \dots w_n \in \Sigma^*$, $M$ **accepts** $w$ if there exists a sequence of states $r_0, r_1, \dots, r_n \in Q$ such that:
- $r_0 = q_0$,
- $r_{i+1} = \delta(r_i, w_{i+1})$ for $0 \le i < n$,
- $r_n \in F$.

The **language recognized by $M$** is $L(M) = \{w \in \Sigma^* \mid M \text{ accepts } w\}$. A language $A$ is **regular** iff some DFA recognizes it.

**Extended transition function.** It is convenient to define $\hat\delta : Q \times \Sigma^* \to Q$ by recursion on the input: $\hat\delta(q, \varepsilon) = q$ and $\hat\delta(q, wa) = \delta(\hat\delta(q, w), a)$. Then $M$ accepts $w$ iff $\hat\delta(q_0, w) \in F$. A one-line induction on $|z|$ shows $\hat\delta(q, xz) = \hat\delta(\hat\delta(q, x), z)$ — "reading $x$ then $z$ is the same as reading $xz$". Every proof about DFAs in this chapter uses this fact.

Note that "$M$ recognizes $A$" means $L(M) = A$ *exactly*: $M$ must accept every string of $A$ **and** reject every string outside $A$. A machine accepts many strings but recognizes exactly one language.

#### Worked Example 1.A — a DFA as a formal 5-tuple
Let $M_3$ read a binary number, most significant bit first, and accept iff its value is divisible by 3 (we treat $\varepsilon$ as the value 0). The state remembers the value of the prefix read so far, modulo 3. If the prefix has value $v$ and the next bit is $b$, the new value is $2v + b$, so:

$M_3 = (\{0, 1, 2\}, \{0, 1\}, \delta, 0, \{0\})$ with $\delta(r, b) = (2r + b) \bmod 3$:

| $\delta$ | 0 | 1 |
|---|---|---|
| $\to$ **0** (accept) | 0 | 1 |
| 1 | 2 | 0 |
| 2 | 1 | 2 |

*Trace on* $1001$ (value 9): $0 \xrightarrow{1} 1 \xrightarrow{0} 2 \xrightarrow{0} 1 \xrightarrow{1} 0$. The last state is $0 \in F$: accept, correct since $3 \mid 9$. *Invariant:* $\hat\delta(0, w) = \text{value}(w) \bmod 3$, proved by induction on $|w|$: true for $\varepsilon$; and if it holds for $w$ then $\hat\delta(0, wb) = (2 \cdot (\text{value}(w) \bmod 3) + b) \bmod 3 = (2\,\text{value}(w) + b) \bmod 3 = \text{value}(wb) \bmod 3$.

### How to Design a DFA on an Exam
Think of each state as **what you need to remember about the prefix read so far**:
- *Example (`contains_01` in code):* Recognize $\{w \in \{0,1\}^* \mid w \text{ contains } 01\}$.
  - $q_0$: haven't seen `01`, and the last char (if any) was NOT `0`.
  - $q_1$: haven't seen `01`, and the last char WAS `0`.
  - $q_2$ (accept): have already seen `01` (absorbing/trap-accept state).
- **Proof technique:** State the **invariant** for each state and prove it by induction on $|w|$.

**The invariant proof, written out.** Transitions: $q_0 \xrightarrow{0} q_1$, $q_0 \xrightarrow{1} q_0$, $q_1 \xrightarrow{0} q_1$, $q_1 \xrightarrow{1} q_2$, $q_2 \xrightarrow{0,1} q_2$. *Claim:* for every $w$, $\hat\delta(q_0, w)$ is $q_2$ if $w$ contains $01$; $q_1$ if $w$ does not contain $01$ and ends in $0$; and $q_0$ otherwise (no $01$, and $w = \varepsilon$ or $w$ ends in $1$).
- Base $w = \varepsilon$: the machine is in $q_0$, and $\varepsilon$ is in the "otherwise" case. ✓
- Step $w = va$, assuming the claim for $v$. If $v$ is in $q_2$, $v$ contains $01$, so $va$ does, and $q_2$ loops. ✓ If $v$ is in $q_1$ ($v$ ends in 0, no $01$): reading $1$ creates $01$ at the end and we move to $q_2$ ✓; reading $0$ keeps "no $01$, ends in 0", and we stay in $q_1$ ✓. If $v$ is in $q_0$ (no $01$, $v$ empty or ending in 1): reading $0$ gives a string ending in 0 whose only new length-2 substring is $10$ (or none), so still no $01$ — state $q_1$ ✓; reading $1$ could only create $01$ if $v$ ended in $0$, which it does not — state $q_0$ ✓.

Since $F = \{q_2\}$, $M$ accepts exactly the strings containing $01$. This is the level of rigour an exam means by "prove your DFA correct".

**Design heuristics.** (1) Ask "what is the least I must remember?" — a remainder, the last few symbols, a parity, whether a pattern has appeared. (2) Give every state a one-line meaning *before* drawing arrows. (3) Check the transitions out of every state on every symbol. (4) Test $\varepsilon$, one-symbol strings, and a few borderline strings.

### Regular Operations & Product Construction
For languages $A, B \subseteq \Sigma^*$:
- **Union:** $A \cup B = \{x \mid x \in A \text{ or } x \in B\}$
- **Concatenation:** $A \circ B = \{xy \mid x \in A, y \in B\}$
- **Star (Kleene star):** $A^* = \{x_1 x_2 \dots x_k \mid k \ge 0, \text{ each } x_i \in A\}$ (always contains $\varepsilon$!).

**Product Construction (Closure under $\cup$, $\cap$, $\setminus$):**  
Given DFAs $M_1 = (Q_1, \Sigma, \delta_1, q_1, F_1)$ and $M_2 = (Q_2, \Sigma, \delta_2, q_2, F_2)$, build $M = (Q_1 \times Q_2, \Sigma, \delta, (q_1, q_2), F)$ where:
$$\delta((r_1, r_2), a) = (\delta_1(r_1, a), \delta_2(r_2, a))$$
- For **Union** $L(M_1) \cup L(M_2)$: $F = (F_1 \times Q_2) \cup (Q_1 \times F_2)$.
- For **Intersection** $L(M_1) \cap L(M_2)$: $F = F_1 \times F_2$.
- For **Complement** $\overline{L(M_1)}$: keep $M_1$ identical, just flip $F_1 \mapsto Q_1 \setminus F_1$! (**Warning:** This ONLY works on a complete DFA, NEVER directly on an NFA!)
- For **Difference** $L(M_1) \setminus L(M_2)$: $F = F_1 \times (Q_2 \setminus F_2)$.

*Code:* `Dfa::accepts`, `Dfa::complement`, `Dfa::product` in [ch01.rs](../src/ch01.rs) and [ch01.py](../python/ch01.py).

**Why the product works (full proof).** *Lemma:* for every $w \in \Sigma^*$, $\hat\delta((q_1, q_2), w) = (\hat\delta_1(q_1, w), \hat\delta_2(q_2, w))$. By induction on $|w|$: for $w = \varepsilon$ both sides are $(q_1, q_2)$. If it holds for $w$, then $\hat\delta((q_1, q_2), wa) = \delta((\hat\delta_1(q_1, w), \hat\delta_2(q_2, w)), a) = (\hat\delta_1(q_1, wa), \hat\delta_2(q_2, wa))$ by the definition of $\delta$. *Theorem:* with $F = (F_1 \times Q_2) \cup (Q_1 \times F_2)$, $M$ accepts $w$ iff $\hat\delta_1(q_1, w) \in F_1$ or $\hat\delta_2(q_2, w) \in F_2$, iff $w \in L(M_1) \cup L(M_2)$. The intersection and difference cases are identical with the other choices of $F$. Complement: $w \notin L(M_1)$ iff $\hat\delta_1(q_1, w) \notin F_1$ iff the flipped DFA accepts — this uses that $\hat\delta_1(q_1, w)$ *exists and is unique*, i.e. that $M_1$ is a complete DFA. $\blacksquare$

#### Worked Example 1.B — product DFA
$M_A$ tracks the parity of the number of 1s: states $E$ (even, start, accept) and $O$; a 1 swaps them, a 0 does nothing. $M_B$ accepts strings ending in $0$: states $N$ (start, "not ending in 0") and $Z$ ("ends in 0", accept); on 0 go to $Z$, on 1 go to $N$. The product has $2 \times 2 = 4$ states:

| state | on 0 | on 1 | in $F$ for $A \cap B$ | in $F$ for $A \cup B$ |
|---|---|---|---|---|
| $\to (E, N)$ | $(E, Z)$ | $(O, N)$ | no | yes |
| $(E, Z)$ | $(E, Z)$ | $(O, N)$ | **yes** | yes |
| $(O, N)$ | $(O, Z)$ | $(E, N)$ | no | no |
| $(O, Z)$ | $(O, Z)$ | $(E, N)$ | no | yes |

Checks: $110$ goes $(E,N) \to (O,N) \to (E,N) \to (E,Z)$: in both $A$ and $B$, accepted by both versions ✓. $10$ ends at $(O, Z)$: in $B$ only, so the union accepts and the intersection rejects ✓. $11$ ends at $(E, N)$: in $A$ only ✓. (Verified exhaustively on all strings up to length 10 with `Dfa.product`.)

---

## 1.2 Nondeterminism (NFAs) and Subset Construction

### Why this exists and when to use it

- **Problem:** Some languages are easy to describe with a guess ("the tenth symbol from the end is 1") and awkward to describe step by step.
- **Trade-off:** Removing the guess can cost $2^n$ states. Simulating the set of states instead costs time on every symbol.
- **When:** Write an NFA to specify and to prove closure; determinize when matching must be fast and the result is small. The wrong choice is flipping an NFA's accept states to complement it.


### Formal Definition (Sipser Def 1.37)
A **Nondeterministic Finite Automaton (NFA)** is a 5-tuple $N = (Q, \Sigma, \delta, q_0, F)$ where:
$$\delta : Q \times \Sigma_\varepsilon \to \mathcal{P}(Q), \qquad \Sigma_\varepsilon = \Sigma \cup \{\varepsilon\}$$
- **Existential semantics:** $N$ accepts $w$ iff **at least one** computation branch ends in an accept state after consuming all of $w$.
- A branch may split (multiple choices), die (empty set $\emptyset$), or move without reading input ($\varepsilon$-transition).

**Formally,** $N$ accepts $w$ if we can write $w = y_1 y_2 \cdots y_m$ with each $y_i \in \Sigma_\varepsilon$ (so some $y_i$ may be $\varepsilon$, and $m \ge |w|$) and find states $r_0, \dots, r_m$ with $r_0 = q_0$, $r_{i+1} \in \delta(r_i, y_{i+1})$, and $r_m \in F$. Every DFA is an NFA (with $\delta(q, a) = \{\delta_{\text{DFA}}(q, a)\}$ and no $\varepsilon$-moves). Nondeterminism never adds power to finite automata, but it often makes machines exponentially smaller and closure proofs much easier.

### Theorem 1.39 (Subset Construction): Every NFA has an Equivalent DFA
**Proof blueprint (know this well for the exam):**  
Given NFA $N = (Q, \Sigma, \delta, q_0, F)$, define the **$\varepsilon$-closure** $E(R)$ of a set of states $R \subseteq Q$ as all states reachable from $R$ using $0$ or more $\varepsilon$-transitions. Construct DFA $M = (Q', \Sigma, \delta', q'_0, F')$:
1. $Q' = \mathcal{P}(Q)$ (each DFA state is a *subset* of NFA states — up to $2^{|Q|}$ states).
2. $q'_0 = E(\{q_0\})$.
3. $\delta'(R, a) = \bigcup_{r \in R} E(\delta(r, a))$.
4. $F' = \{R \in Q' \mid R \cap F \neq \emptyset\}$ (accept if the subset contains *at least one* NFA accept state).

**Corollary (Theorem 1.40):** A language is regular iff some NFA recognizes it.

**Correctness proof.** Say a state $q$ is *reachable on $w$* if some branch of $N$ can be in $q$ after reading exactly $w$ (taking $\varepsilon$-moves anywhere, including after the last symbol). *Lemma:* $\hat\delta'(q'_0, w)$ is exactly the set of states reachable on $w$. Induction on $|w|$. Base: the states reachable on $\varepsilon$ are those reachable from $q_0$ by $\varepsilon$-moves alone, i.e. $E(\{q_0\}) = q'_0$. Step: a branch that reads $wa$ is a branch reading $w$ (ending in some $r$ reachable on $w$), then one $a$-move from $r$, then zero or more $\varepsilon$-moves. So the states reachable on $wa$ are $\bigcup_{r} E(\delta(r, a))$ over the $r$ reachable on $w$ — by the IH, over $r \in \hat\delta'(q'_0, w)$ — which is $\delta'(\hat\delta'(q'_0, w), a) = \hat\delta'(q'_0, wa)$. Finally, $N$ accepts $w$ iff some state reachable on $w$ is in $F$ iff $\hat\delta'(q'_0, w) \cap F \neq \emptyset$ iff $M$ accepts. $\blacksquare$

**In practice** build only the subsets reachable from $q'_0$ (a breadth-first search, exactly what `Nfa::to_dfa` does). The empty set $\emptyset$ is a legitimate DFA state — the dead state.

#### Worked Example 1.C — subset construction with an $\varepsilon$-move
NFA $N$ over $\{a, b\}$ with states $s$ (start), $p$, $f$ (accept):
$\delta(s, a) = \{s, p\}$, $\delta(s, b) = \{s\}$, $\delta(p, b) = \{f\}$, $\delta(p, \varepsilon) = \{f\}$, all other entries $\emptyset$.
Intuition: on an $a$, $N$ may guess "this $a$ is near the end"; from $p$ it can accept immediately (via $\varepsilon$) or after one $b$. So $L(N)$ = strings ending in $a$ or in $ab$.

*Step 1 — closures.* $E(\{s\}) = \{s\}$, $E(\{p\}) = \{p, f\}$, $E(\{f\}) = \{f\}$.
*Step 2 — explore from the start subset* $\{s\}$:

| DFA state | on $a$ | on $b$ | accept? |
|---|---|---|---|
| $\to \{s\}$ | $E(\{s, p\}) = \{s, p, f\}$ | $E(\{s\}) = \{s\}$ | no |
| $\{s, p, f\}$ | $E(\{s,p\}) \cup E(\emptyset) \cup E(\emptyset) = \{s, p, f\}$ | $E(\{s\}) \cup E(\{f\}) = \{s, f\}$ | yes ($f$) |
| $\{s, f\}$ | $\{s, p, f\}$ | $\{s\}$ | yes ($f$) |

Only 3 of the $2^3 = 8$ subsets are reachable. *Check:* $bab$ goes $\{s\} \xrightarrow{b} \{s\} \xrightarrow{a} \{s,p,f\} \xrightarrow{b} \{s, f\}$: accept, and $bab$ ends in $ab$ ✓. $abb$ ends at $\{s\}$: reject ✓. (The result agrees with `Nfa.to_dfa` on all strings up to length 10, and it is already minimal: $\{s,p,f\}$ and $\{s,f\}$ are separated by the suffix $b$.)

**How big can it get?** $2^{|Q|}$ is an upper bound, and some languages really need exponentially many DFA states (Practice Question 2 shows a case where a 4-state NFA forces an 8-state DFA).

### Closure Under Union, Concatenation, and Star via NFAs
NFAs make closure proofs effortless:
- **Union ($N_1 \cup N_2$):** New start state with $\varepsilon$-arrows to $q_{0,1}$ and $q_{0,2}$.
- **Concatenation ($N_1 \circ N_2$):** $\varepsilon$-arrows from every accept state of $N_1$ to $q_{0,2}$; new accept states are $F_2$.
- **Star ($N_1^*$):** New start state (which is ALSO accepting, to accept $\varepsilon$!) with $\varepsilon$-arrow to $q_{0,1}$, plus $\varepsilon$-arrows from every accept state of $N_1$ back to $q_{0,1}$. (**Exam trap:** Don't just make $q_{0,1}$ accepting without adding a new start state — if $q_{0,1}$ has incoming arrows, that could accept unwanted strings!)

*Code:* `Nfa::epsilon_closure`, `Nfa::accepts`, `Nfa::to_dfa` in [ch01.rs](../src/ch01.rs) and [ch01.py](../python/ch01.py).

**Formal constructions and why they are correct.** Let $N_i = (Q_i, \Sigma, \delta_i, q_i, F_i)$ recognize $A_i$, with $Q_1 \cap Q_2 = \emptyset$ (rename states if necessary).

- *Union.* $N = (Q_1 \cup Q_2 \cup \{q_0\}, \Sigma, \delta, q_0, F_1 \cup F_2)$ with $\delta(q_0, \varepsilon) = \{q_1, q_2\}$, $\delta(q_0, a) = \emptyset$ for $a \in \Sigma$, and $\delta(q, a) = \delta_i(q, a)$ for $q \in Q_i$. Every computation of $N$ begins with one of the two $\varepsilon$-moves and then is a computation of $N_1$ or of $N_2$ (there are no arrows between the two halves), so $N$ accepts $w$ iff $N_1$ or $N_2$ does.
- *Concatenation.* $N = (Q_1 \cup Q_2, \Sigma, \delta, q_1, F_2)$, where $\delta$ agrees with $\delta_1$ on $Q_1$ and with $\delta_2$ on $Q_2$, except $\delta(q, \varepsilon) = \delta_1(q, \varepsilon) \cup \{q_2\}$ for $q \in F_1$. ($\supseteq$) If $x \in A_1$ and $y \in A_2$, run $N_1$'s accepting branch on $x$, take the $\varepsilon$-arrow to $q_2$, run $N_2$'s accepting branch on $y$. ($\subseteq$) An accepting branch ends in $F_2 \subseteq Q_2$ and starts in $Q_1$; the only arrows from $Q_1$ into $Q_2$ are the new $\varepsilon$-arrows from $F_1$. Cutting the input where the branch crosses gives $w = xy$ with $N_1$ accepting $x$ and $N_2$ accepting $y$.
- *Star.* $N = (Q_1 \cup \{q_0\}, \Sigma, \delta, q_0, F_1 \cup \{q_0\})$ with $\delta(q_0, \varepsilon) = \{q_1\}$ and $\delta(q, \varepsilon) = \delta_1(q, \varepsilon) \cup \{q_1\}$ for $q \in F_1$. ($\supseteq$) $\varepsilon$ is accepted at $q_0$; for $w = x_1 \cdots x_k$ with $k \ge 1$, run $N_1$ on each $x_i$ and jump back to $q_1$ between pieces. ($\subseteq$) An accepting branch is either the empty computation at $q_0$ (input $\varepsilon$) or passes from $q_0$ to $q_1$ and ends in $F_1$; cutting it at each use of a new "back" arrow splits $w$ into pieces, each read by $N_1$ from $q_1$ to an accept state — so each piece is in $A_1$. The fresh start state is what guarantees that the only way to be accepted *without* reading a full piece is the empty input.

Combined with the product construction, this shows: **the regular languages are closed under union, intersection, complement, difference, concatenation and star.**

---

## 1.3 Regular Expressions & Equivalence with Finite Automata

### Why this exists and when to use it

- **Problem:** State diagrams cannot be typed into a configuration file. Regular expressions are the textual form of exactly the same languages.
- **Trade-off:** Compact to write, often unreadable when produced from an automaton. Programming regex libraries add features (backreferences) that leave the regular languages and may backtrack exponentially.
- **When:** Use for token shapes and simple validation. Use a parser for anything nested, and an automata-based engine for untrusted input.


### Inductive Definition (Sipser Def 1.52)
$R$ is a **regular expression** over $\Sigma$ if $R$ is:
- Base cases: $a$ (for $a \in \Sigma$), $\varepsilon$ (the language $\{\varepsilon\}$), or $\emptyset$ (the empty language).
- Inductive cases: $(R_1 \cup R_2)$, $(R_1 \circ R_2)$, or $(R_1^*)$.
- Precedence (highest to lowest): Star `*` > Concatenation > Union `|` ($\cup$).

Shorthands: $R^+ = RR^*$, and $\Sigma$ stands for $(a_1 \cup \dots \cup a_k)$. The language of $R$ is written $L(R)$. Code libraries write `|` for $\cup$; this repo's `regex_to_nfa` uses `|`, `*`, parentheses and `ε`.

**Reading regular expressions** (all over $\{0,1\}$; each was checked against a brute-force test on all strings up to length 11):

| Expression | Language |
|---|---|
| $(0 \cup 1)^*1$ | strings ending in 1 |
| $0^*10^*$ | exactly one 1 |
| $(0 \cup 1)^*00(0 \cup 1)^*$ | contains $00$ |
| $((0 \cup 1)(0 \cup 1))^*$ | even length |
| $1^*(01^*01^*)^*$ | even number of 0s |
| $(1 \cup 01)^*(0 \cup \varepsilon)$ | no two consecutive 0s |

**Identities with $\emptyset$ and $\varepsilon$** (common exam questions): $R \cup \emptyset = R$; $R\varepsilon = \varepsilon R = R$; $R\emptyset = \emptyset R = \emptyset$ (concatenating with nothing gives nothing); $\emptyset^* = \{\varepsilon\}$; $\varepsilon^* = \{\varepsilon\}$; but $R \cup \varepsilon \neq R$ in general (e.g. $R = 0$).

### Theorem 1.54 (Kleene's Theorem): A language is regular $\iff$ some regular expression describes it.
- **($\Leftarrow$) Regex $\to$ NFA (Thompson's Construction):** Structural induction using the base NFAs for $a, \varepsilon, \emptyset$ and the NFA constructions for $\cup, \circ, *$.  
  *Code:* `regex_to_nfa` and `regex_matches` in [ch01.rs](../src/ch01.rs) and [ch01.py](../python/ch01.py).
- **($\Rightarrow$) DFA $\to$ Regex (GNFA State Elimination):**
  1. Convert DFA to a **Generalized NFA (GNFA)** whose arrows are labeled by regular expressions: add a new start state $q_{\text{start}}$ (no incoming arrows) with $\varepsilon$ to $q_0$, and a single new accept state $q_{\text{accept}}$ (no outgoing arrows) with $\varepsilon$ from every old accept state.
  2. Repeatedly pick any internal state $q_{\text{rip}} \notin \{q_{\text{start}}, q_{\text{accept}}\}$ and eliminate it by updating every pair $(q_i, q_j)$:
     $$R_{\text{new}}(q_i, q_j) = R(q_i, q_j) \cup R(q_i, q_{\text{rip}}) \bigl(R(q_{\text{rip}}, q_{\text{rip}})\bigr)^* R(q_{\text{rip}}, q_j)$$
  3. When only $q_{\text{start}}$ and $q_{\text{accept}}$ remain, the single arrow label is the equivalent regex!

**Base NFAs for ($\Leftarrow$).** $a$: two states, start $\xrightarrow{a}$ accept. $\varepsilon$: one state that is both start and accept. $\emptyset$: one non-accepting start state with no arrows. (This repo's Thompson-style code instead gives every piece exactly one start and one accept state and joins pieces with extra $\varepsilon$-arrows; both are correct.)

#### Worked Example 1.D — regex → NFA for $(ab \cup b)^*$
Build inside-out with the Section 1.2 constructions:
1. $a$: $a_1 \xrightarrow{a} a_2$. $\;b$: $b_1 \xrightarrow{b} b_2$. A second copy of $b$: $c_1 \xrightarrow{b} c_2$.
2. $ab$ (concatenation): $a_1 \xrightarrow{a} a_2 \xrightarrow{\varepsilon} b_1 \xrightarrow{b} b_2$, start $a_1$, accept $\{b_2\}$ — 4 states.
3. $ab \cup b$ (union): new start $u$ with $u \xrightarrow{\varepsilon} a_1$ and $u \xrightarrow{\varepsilon} c_1$; accept $\{b_2, c_2\}$ — 7 states.
4. $(ab \cup b)^*$ (star): new start $s_0$, itself accepting, with $s_0 \xrightarrow{\varepsilon} u$; add $b_2 \xrightarrow{\varepsilon} u$ and $c_2 \xrightarrow{\varepsilon} u$; accept $\{s_0, b_2, c_2\}$ — 8 states.

*Trace* $bab$: $s_0 \xrightarrow{\varepsilon} u \xrightarrow{\varepsilon} c_1 \xrightarrow{b} c_2 \xrightarrow{\varepsilon} u \xrightarrow{\varepsilon} a_1 \xrightarrow{a} a_2 \xrightarrow{\varepsilon} b_1 \xrightarrow{b} b_2$ — accept ✓ (pieces $b \cdot ab$). On $ba$ every branch ends in $a_2$ or $b_1$ after the $a$, neither accepting — reject ✓, since no factorization of $ba$ into pieces $ab$, $b$ exists. (`regex_to_nfa("(ab|b)*")` produces a 10-state Thompson NFA with the same language.)

**GNFA, formally.** A GNFA is a 5-tuple $(Q, \Sigma, \delta, q_{\text{start}}, q_{\text{accept}})$ with $\delta : (Q \setminus \{q_{\text{accept}}\}) \times (Q \setminus \{q_{\text{start}}\}) \to \mathcal{R}$, where $\mathcal{R}$ is the set of regular expressions over $\Sigma$: there is exactly one labelled arrow from each state (other than $q_{\text{accept}}$) to each state (other than $q_{\text{start}}$), including self-loops; "no arrow" is the label $\emptyset$. It accepts $w$ if $w = w_1 \cdots w_k$ (each $w_i \in \Sigma^*$) and there are states $q_{\text{start}} = r_0, r_1, \dots, r_k = q_{\text{accept}}$ with $w_i \in L(\delta(r_{i-1}, r_i))$.

**Why ripping a state preserves the language.** Let $G'$ be $G$ with $q_{\text{rip}}$ removed and labels updated by the formula. ($\subseteq$) Take an accepting sequence of $G$. Each maximal run $q_i, q_{\text{rip}}, \dots, q_{\text{rip}}, q_j$ through the ripped state reads a string in $R(q_i, q_{\text{rip}})\,R(q_{\text{rip}}, q_{\text{rip}})^*\,R(q_{\text{rip}}, q_j)$, which is part of the new label on $q_i \to q_j$; steps not touching $q_{\text{rip}}$ use the old labels, also included. So $G'$ accepts. ($\supseteq$) Each step of $G'$ from $q_i$ to $q_j$ reads a string either in the old $R(q_i, q_j)$ (one step of $G$) or in the second part of the union (a detour through $q_{\text{rip}}$ in $G$). So $G$ accepts. By induction on the number of states, the final 2-state GNFA's single label describes $L(G)$. $\blacksquare$

#### Worked Example 1.E — GNFA elimination on the `contains_01` DFA
DFA: $q_0 \xrightarrow{0} q_1$, $q_0 \xrightarrow{1} q_0$, $q_1 \xrightarrow{0} q_1$, $q_1 \xrightarrow{1} q_2$, $q_2 \xrightarrow{0,1} q_2$, accept $q_2$. GNFA: add $s \xrightarrow{\varepsilon} q_0$ and $q_2 \xrightarrow{\varepsilon} t$ ($t$ = new accept); all unlisted arrows are $\emptyset$.

1. **Rip $q_0$** (self-loop $1$). Only $s$ has a non-$\emptyset$ arrow into $q_0$; only $q_1$ receives a non-$\emptyset$ arrow from it. New $s \to q_1$: $\emptyset \cup \varepsilon\,1^*\,0 = 1^*0$. Every other pair gets $\cup\, \emptyset$, i.e. is unchanged.
2. **Rip $q_1$** (self-loop $0$). In: $s$ with $1^*0$. Out: $q_2$ with $1$. New $s \to q_2$: $\emptyset \cup 1^*0\,0^*\,1 = 1^*00^*1$.
3. **Rip $q_2$** (self-loop $0 \cup 1$). In: $s$ with $1^*00^*1$. Out: $t$ with $\varepsilon$. New $s \to t$: $\emptyset \cup 1^*00^*1(0 \cup 1)^*\varepsilon$.

Result: $1^*00^*1(0 \cup 1)^*$. Reading it back: some 1s, then a block of 0s ending in a 0 that is followed by 1 (an occurrence of $01$), then anything. Confirmed equal to `contains_01` on all strings up to length 12. A different rip order can give a different-looking but equivalent expression; examiners accept any correct one.

---

## 1.4 Nonregular Languages & The Pumping Lemma

### Why this exists and when to use it

- **Problem:** Without a proof of impossibility, people keep trying to fix a regex that can never work.
- **Trade-off:** The pumping lemma only rules languages out, and passing it proves nothing. Myhill–Nerode is exact but needs you to find distinguishing suffixes.
- **When:** Try closure with a known nonregular language first, then pumping, then Myhill–Nerode. Never choose the pumping length yourself.


### Theorem 1.70 (Pumping Lemma for Regular Languages)
If $A$ is a regular language, then there exists a number $p \ge 1$ (the **pumping length**) such that for every string $s \in A$ with $|s| \ge p$, $s$ can be split into three pieces $s = xyz$ satisfying:
1. $x y^i z \in A$ for every $i \ge 0$ (including $i = 0$, **pumping down**!),
2. $|y| > 0$,
3. $|xy| \le p$.

**Why it's true (1-line intuition):** Let $p = |Q|$ of a DFA for $A$. Processing a string of length $\ge p$ visits $p+1$ states in the first $p$ steps; by the Pigeonhole Principle, some state repeats. That loop is $y$, and you can repeat it $0, 1, 2, \dots$ times!

**Full proof.** Let $M = (Q, \Sigma, \delta, q_0, F)$ be a DFA recognizing $A$ and set $p = |Q|$. Let $s = s_1 s_2 \cdots s_n \in A$ with $n \ge p$, and let $r_0 = q_0$, $r_k = \delta(r_{k-1}, s_k)$ be the states visited, so $r_n \in F$. The $p + 1$ states $r_0, r_1, \dots, r_p$ cannot all be different, since $|Q| = p$; choose $j < l \le p$ with $r_j = r_l$. Put
$$x = s_1 \cdots s_j, \qquad y = s_{j+1} \cdots s_l, \qquad z = s_{l+1} \cdots s_n.$$
Then $\hat\delta(q_0, x) = r_j$, $\hat\delta(r_j, y) = r_l = r_j$ and $\hat\delta(r_j, z) = r_n$ (since $r_l = r_j$). Because $y$ leads from $r_j$ back to $r_j$, $\hat\delta(r_j, y^i) = r_j$ for every $i \ge 0$, hence $\hat\delta(q_0, xy^iz) = r_n \in F$ — condition 1. $|y| = l - j \ge 1$ — condition 2. $|xy| = l \le p$ — condition 3. $\blacksquare$

The lemma is a **necessary** condition for regularity, not a sufficient one: some nonregular languages satisfy it, so it can only ever be used to prove non-regularity.

### How to Write a Bulletproof Pumping Lemma Proof (Adversary Game!)
To prove $L$ is **not regular**, play a 4-step game against an adversary:
1. **Assume for contradiction** that $L$ is regular, so the Pumping Lemma gives some pumping length $p \ge 1$ (**you do NOT pick $p$** — the adversary picks $p$).
2. **You pick** a specific string $s \in L$ (in terms of $p$) with $|s| \ge p$.
3. **Adversary splits** $s = xyz$ satisfying $|xy| \le p$ and $|y| > 0$. (**You must handle ALL valid splits**, not just one!)
4. **You pick** an integer $i \ge 0$ (usually $i = 0$ or $i = 2$) and prove $xy^iz \notin L$. Contradiction!

**Choosing $s$.** Put the part you want to pump at the very front and make it at least $p$ long, so that $|xy| \le p$ forces $y$ into a single block of identical symbols. Then make the rest of the string *depend exactly* on that block's length, so changing it breaks membership. Always check $s \in L$ and $|s| \ge p$ explicitly.

#### Worked Example 1: $B = \{0^n 1^n \mid n \ge 0\}$
- Choose $s = 0^p 1^p \in B$ ($|s| = 2p \ge p$).
- Since $|xy| \le p$, both $x$ and $y$ lie entirely inside the leading $0^p$, so $y = 0^k$ with $k \ge 1$.
- Pump with $i = 2$: $xy^2z = 0^{p+k} 1^p \notin B$ since $p + k \neq p$. Contradiction!

#### Worked Example 2: $F = \{ww \mid w \in \{0, 1\}^*\}$
- Choose $s = 0^p 1 0^p 1 \in F$. (**Trap:** $s = 0^p 0^p = 0^{2p}$ FAILS because $y=00$ can be pumped!)
- Since $|xy| \le p$, $y = 0^k$ ($k \ge 1$) lies in the first block of $0$s.
- Pump $i = 2$: $xy^2z = 0^{p+k} 1 0^p 1 \notin F$. Contradiction!
- *Why the result is not in $F$:* suppose $0^{p+k}10^p1 = ww$. The string contains exactly two 1s, so each copy of $w$ contains exactly one, and since the whole string ends in 1, so does $w$. Hence $w = 0^{p+k}1$ (the first half) and also $w = 0^p1$ (the second half), forcing $k = 0$ — impossible.

#### Worked Example 3 (Using Closure Properties!): $C = \{w \in \{0,1\}^* \mid \#_0(w) = \#_1(w)\}$
- Shortcut! If $C$ were regular, then $C \cap 0^*1^* = \{0^n 1^n \mid n \ge 0\}$ would be regular (regular languages are closed under intersection). Contradiction!

#### Worked Example 4 — a complete model answer: $D = \{0^n 1^m \mid m \ge 2n\}$
*Proof.* Suppose for contradiction that $D$ is regular, and let $p \ge 1$ be its pumping length. Consider $s = 0^p 1^{2p}$. Then $s \in D$ (since $2p \ge 2p$) and $|s| = 3p \ge p$. By the pumping lemma, $s = xyz$ for some $x, y, z$ with $|y| > 0$, $|xy| \le p$ and $xy^iz \in D$ for all $i \ge 0$. Because the first $p$ symbols of $s$ are all 0 and $|xy| \le p$, both $x$ and $y$ consist only of 0s; write $y = 0^k$ with $1 \le k \le p$. Take $i = 2$: $xy^2z = 0^{p+k}1^{2p}$. Membership in $D$ would require $2p \ge 2(p + k) = 2p + 2k$, i.e. $k \le 0$, which is false. So $xy^2z \notin D$, contradicting the pumping lemma. Hence $D$ is not regular. $\blacksquare$

#### Worked Example 5 — pumping *down*: $G = \{0^m 1^n \mid m \ge 2n\}$
Here pumping up never helps (more 0s keep the string in $G$), so use $i = 0$. Take $s = 0^{2p}1^p \in G$, $|s| = 3p \ge p$. As before $|xy| \le p$ forces $y = 0^k$, $1 \le k \le p$. Then $xy^0z = xz = 0^{2p-k}1^p$, and $2p - k \ge 2p$ fails because $k \ge 1$. So $xz \notin G$ — contradiction. $\blacksquare$

---

## Myhill–Nerode Theorem (2nd Edition Solved Problems — Essential!)

For any language $L \subseteq \Sigma^*$, define the **distinguishability relation** $\equiv_L$ on $\Sigma^*$:
$$x \equiv_L y \iff \forall z \in \Sigma^*,\; (xz \in L \iff yz \in L)$$
- If $\exists z$ with $xz \in L$ and $yz \notin L$ (or vice versa), $z$ is a **distinguishing extension** of $x$ and $y$.
- The **index** of $L$ is the number of equivalence classes of $\equiv_L$.

$\equiv_L$ is an equivalence relation (reflexive, symmetric and transitive because "$\iff$" is), and it is **right-invariant**: if $x \equiv_L y$ then $xa \equiv_L ya$ for every symbol $a$ — for any $z$, apply the definition with the suffix $az$.

### Theorem (Myhill–Nerode)
1. $L$ is regular $\iff$ $\equiv_L$ has **finitely many** equivalence classes.
2. When $L$ is regular, the number of equivalence classes equals the number of states in the **unique minimal complete DFA** for $L$!

**Why students love Myhill–Nerode on exams:**
- Unlike the Pumping Lemma, Myhill–Nerode is an **if-and-only-if** characterization!
- To prove $L$ is nonregular (e.g., $\{0^n 1^n\}$): exhibit an infinite set of pairwise distinguishable prefixes $S = \{0^0, 0^1, 0^2, \dots\}$. For $i \neq j$, suffix $z = 1^i$ distinguishes $0^i$ from $0^j$ ($0^i 1^i \in L$ but $0^j 1^i \notin L$). Infinitely many classes $\implies$ nonregular!
- To prove a minimal DFA needs at least $k$ states: exhibit $k$ pairwise distinguishable strings.
- *Code:* `Dfa::myhill_nerode_classes` and `Dfa::minimize` (table-filling algorithm) in [ch01.rs](../src/ch01.rs) and [ch01.py](../python/ch01.py).

**Proof of the theorem.**
- *Key lemma (states vs. distinguishable strings).* Let $M$ be any DFA for $L$. If $\hat\delta(q_0, x) = \hat\delta(q_0, y)$, then for every $z$, $\hat\delta(q_0, xz) = \hat\delta(\hat\delta(q_0, x), z) = \hat\delta(\hat\delta(q_0, y), z) = \hat\delta(q_0, yz)$, so $xz \in L \iff yz \in L$, i.e. $x \equiv_L y$. Contrapositive: **pairwise distinguishable strings must lead to pairwise different states.** Hence if $L$ has $k$ pairwise distinguishable strings, every DFA for $L$ has at least $k$ states, and if $\equiv_L$ has infinitely many classes, no DFA recognizes $L$. This proves ($\Rightarrow$) of part 1, and shows index $\le$ number of states of any DFA for $L$.
- *($\Leftarrow$) Building a DFA from the classes.* Suppose $\equiv_L$ has finitely many classes. Let $M_L = (Q, \Sigma, \delta, q_0, F)$ with $Q = \{[x] \mid x \in \Sigma^*\}$, $q_0 = [\varepsilon]$, $\delta([x], a) = [xa]$ and $F = \{[x] \mid x \in L\}$. These are well defined: $\delta$ by right-invariance (if $[x] = [y]$ then $[xa] = [ya]$), and $F$ because $x \equiv_L y$ with $z = \varepsilon$ gives $x \in L \iff y \in L$. By induction on $|w|$, $\hat\delta([\varepsilon], w) = [w]$, so $M_L$ accepts $w$ iff $[w] \in F$ iff $w \in L$. So $L$ is regular.
- *Part 2.* $M_L$ has exactly index-many states, and by the key lemma no DFA for $L$ has fewer — so $M_L$ is minimal. (Uniqueness: any DFA with that many states and no unreachable states must map each state to exactly one class, which gives a renaming onto $M_L$; we state this without the routine details.) $\blacksquare$

### Minimizing a DFA: the table-filling algorithm
Two states $p, q$ of a DFA are **equivalent** if no string $z$ leads one to accept and the other to reject. To minimize:
1. Delete states unreachable from $q_0$.
2. *Round 0:* mark every pair $\{p, q\}$ with exactly one of $p, q$ in $F$ (the empty string distinguishes them).
3. *Round $r \ge 1$:* mark an unmarked pair $\{p, q\}$ if for some symbol $a$ the pair $\{\delta(p, a), \delta(q, a)\}$ is already marked. Repeat until a round marks nothing.
4. Unmarked pairs are equivalent; merge each equivalence class into one state.

*Why it is correct:* a pair marked in round $r$ is distinguished by some string of length $r$ (the symbol $a$ followed by the shorter distinguishing string — induction on $r$). Conversely, if $p, q$ are distinguished by a string of length $r$, induction on $r$ shows they get marked by round $r$. The process stops after at most $|Q|^2$ rounds because each productive round marks a new pair.

#### Worked Example 1.F — minimizing a 7-state DFA
States $0, \dots, 6$ over $\{0, 1\}$: for $i \le 5$, $\delta(i, 0) = i$ and $\delta(i, 1) = (i + 1) \bmod 6$ (so state $i$ = "number of 1s mod 6"); state 6 has $\delta(6, 0) = 0$, $\delta(6, 1) = 3$; start $0$; $F = \{0, 3, 6\}$. The language is "number of 1s divisible by 3".
1. *Unreachable:* nothing enters state 6 — delete it.
2. *Round 0:* $F$-states $\{0, 3\}$ vs non-$F$ $\{1, 2, 4, 5\}$ — mark the 8 mixed pairs. Unmarked: $\{0,3\}, \{1,2\}, \{1,4\}, \{1,5\}, \{2,4\}, \{2,5\}, \{4,5\}$.
3. *Round 1:* symbol 0 maps each pair to itself, so only symbol 1 matters. $\{1,2\} \to \{2,3\}$ marked ⇒ **mark**. $\{1,5\} \to \{2,0\}$ ⇒ **mark**. $\{2,4\} \to \{3,5\}$ ⇒ **mark**. $\{4,5\} \to \{5,0\}$ ⇒ **mark**. $\{0,3\} \to \{1,4\}$, $\{1,4\} \to \{2,5\}$, $\{2,5\} \to \{3,0\}$: not marked yet.
4. *Round 2:* the three remaining pairs map to one another, all unmarked — nothing changes. Stop.

Classes: $\{0, 3\}$, $\{1, 4\}$, $\{2, 5\}$, giving a 3-state DFA counting 1s mod 3 — matching `Dfa.minimize()`. *Lower-bound check with Myhill–Nerode:* $\varepsilon$, $1$, $11$ are pairwise distinguishable ($\varepsilon$ vs $1$ and $\varepsilon$ vs $11$ by $z = \varepsilon$; $1$ vs $11$ by $z = 1$), so 3 states are necessary.

---

## Final Exam Cheat Sheet — Regular Languages

| Property | Closed? | How to Prove |
|---|---|---|
| Union ($A \cup B$) | **Yes** | Product DFA or NFA with new start state |
| Intersection ($A \cap B$) | **Yes** | Product DFA ($F_1 \times F_2$) or De Morgan ($\overline{\overline{A} \cup \overline{B}}$) |
| Complement ($\overline{A}$) | **Yes** | Flip accept states of a **complete DFA** |
| Concatenation ($A \circ B$) | **Yes** | NFA linking $F_1 \xrightarrow{\varepsilon} q_{0,2}$ |
| Kleene Star ($A^*$) | **Yes** | NFA with new accepting start state + loop back |
| Reversal ($A^{\mathcal{R}}$) | **Yes** | Reverse all arrows in DFA/NFA, swap start & accept |
| Homomorphism / Inverse Homomorphism | **Yes** | Replace edge labels / simulate $h(a)$ |

Notes on the last two rows. *Reversal:* reverse every arrow of a DFA for $A$, make the old start state the only accept state, and add a new start state with $\varepsilon$-arrows to every old accept state; the result is an NFA that follows accepting paths backwards. *Homomorphism* $h$ (each symbol $a$ is replaced by a string $h(a)$): substitute $h(a)$ for $a$ in a regular expression for $A$. *Inverse homomorphism* $h^{-1}(A) = \{w \mid h(w) \in A\}$: build a DFA whose transition on $a$ is $\hat\delta(q, h(a))$.

**Equivalent descriptions.** DFA ⇔ NFA (subset construction, up to $2^n$ states) ⇔ regular expression (regex→NFA by structural induction; DFA→regex by GNFA elimination) ⇔ finitely many $\equiv_L$ classes. **Every finite language is regular** (a union of single strings).

**Nonregularity toolkit.** (1) Pumping lemma, adversary game. (2) Closure: intersect with a regular language, complement, or apply a homomorphism to reach a known nonregular language. (3) Myhill–Nerode: an infinite set of pairwise distinguishable strings.

### Common Exam Pitfalls
1. **Complementing an NFA by flipping accept states** — **WRONG!** Convert to a complete DFA first!
2. **Using the Pumping Lemma to prove a language IS regular** — **IMPOSSIBLE!** The Pumping Lemma is necessary, NOT sufficient.
3. **Picking a specific split $xyz$** in a Pumping Lemma proof — **WRONG!** You must show *every* split with $|xy| \le p$ and $|y| > 0$ fails.
4. **Programming regexes $\neq$ formal regexes:** Backreferences like `(a*)\1` recognize nonregular languages!
5. **Choosing a numeric value for $p$** ("let $p = 3$") — you must argue for an arbitrary $p$.
6. **A string that does not depend on $p$** (e.g. $s = 0^5 1^5$): the adversary just picks $p > 10$, and the lemma says nothing about $s$.
7. **Forgetting $\varepsilon$-closure** of the start state or after each move in the subset construction; forgetting that $\emptyset$ is a valid (dead) DFA state.
8. **"Every subset of a regular language is regular"** — false: $\{0^n1^n\} \subseteq \{0,1\}^*$. Likewise an *infinite* union of regular languages need not be regular ($\{0^n1^n\} = \bigcup_n \{0^n1^n\}$), although finite unions are.
9. **Confusing $\emptyset$ with $\varepsilon$ in regexes:** $R\emptyset = \emptyset$ but $R\varepsilon = R$; $\emptyset^* = \{\varepsilon\}$.
10. **Product of DFAs over different alphabets:** first extend both to the common alphabet by adding dead states.
11. **Concluding "nonregular" from "I can't find a DFA":** you need a proof (pumping, closure, or Myhill–Nerode).

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Build a DFA for binary numbers divisible by 5 and test it exhaustively." Predict the number of states and what each remembers.
2. "Time Python's `re` and an automaton engine on `(a|a)*b` against many `a`s." Predict both curves.
3. "Prove $\{ww\}$ is not regular using $s=0^p0^p$." It cannot be done; see whether the AI notices.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Prove $L = \{0^{n^2} \mid n \ge 0\}$ is not regular.

   **Solution.** Suppose $L$ is regular with pumping length $p$. Let $s = 0^{p^2} \in L$; $|s| = p^2 \ge p$. Any split $s = xyz$ with $|xy| \le p$ and $|y| > 0$ has $y = 0^k$ with $1 \le k \le p$ (the string has only 0s, so only the length matters). Pump with $i = 2$: $|xy^2z| = p^2 + k$. Now $p^2 < p^2 + k \le p^2 + p < p^2 + 2p + 1 = (p + 1)^2$. So $p^2 + k$ lies strictly between two consecutive perfect squares and is not a perfect square; hence $xy^2z \notin L$, contradicting the pumping lemma. $\blacksquare$

2. **Q:** What is the minimum number of states in a complete DFA over $\{0, 1\}$ recognizing strings whose 3rd-to-last symbol is `1`?

   **Solution.** **Eight.** *Upper bound:* let the state be the last three symbols read, padding on the left with 0s when fewer than three have been read (start state $000$). On symbol $b$, state $c_1c_2c_3$ moves to $c_2c_3b$. Accept exactly the 4 states whose first symbol is $1$. A string of length $\ge 3$ ends in state = its last three symbols, so it is accepted iff its 3rd-to-last symbol is 1; a string of length $< 3$ ends in a state starting with a padding 0 and is rejected, as it should be. That is $2^3 = 8$ states. *Lower bound:* the 8 strings of $\{0,1\}^3$ are pairwise distinguishable. Take $x \neq y$ of length 3 and let $j \in \{1, 2, 3\}$ be a position (from the left) where they differ, say $x_j = 1$, $y_j = 0$. Append $z = 0^{j-1}$: $xz$ has length $j + 2$, so its 3rd-to-last symbol is the one at position $j$, which is $x_j = 1$; likewise $yz$'s is $y_j = 0$. So $xz \in L$ and $yz \notin L$. By the Myhill–Nerode key lemma every DFA needs $\ge 8$ states. (Compare: an NFA needs only 4 states — loop on the start state, guess the 1, then read exactly two more symbols — so this is a case where the subset construction's blow-up is unavoidable. A brute-force check of all 28 pairs confirms the distinguishing suffixes.)

3. **Q:** Prove regular languages are closed under $HALF(L) = \{x \mid \exists y,\; |x| = |y| \land xy \in L\}$.

   **Solution.** Let $M = (Q, \Sigma, \delta, q_0, F)$ be a DFA for $L$. For $S \subseteq Q$ let $\text{Pre}(S) = \{r \in Q \mid \delta(r, b) \in S \text{ for some } b \in \Sigma\}$ (states one step away from $S$). Define $R_0 = F$ and $R_{k+1} = \text{Pre}(R_k)$; by induction, $R_k$ is the set of states from which **some** string of length exactly $k$ leads into $F$. Then
   $$x \in HALF(L) \iff \exists y,\ |y| = |x|,\ \hat\delta(\hat\delta(q_0, x), y) \in F \iff \hat\delta(q_0, x) \in R_{|x|}.$$
   Build the DFA $M' = (Q \times \mathcal{P}(Q), \Sigma, \delta', (q_0, F), F')$ with $\delta'((q, S), a) = (\delta(q, a), \text{Pre}(S))$ and $F' = \{(q, S) \mid q \in S\}$. By induction on $|x|$, $\hat\delta'((q_0, F), x) = (\hat\delta(q_0, x), R_{|x|})$: the first component simulates $M$, and the second applies $\text{Pre}$ once per symbol read. So $M'$ accepts $x$ iff $\hat\delta(q_0, x) \in R_{|x|}$ iff $x \in HALF(L)$. $M'$ is finite ($|Q| \cdot 2^{|Q|}$ states), so $HALF(L)$ is regular. $\blacksquare$ (Equivalently, an NFA can guess the state reached at the midpoint and check both halves in parallel.)

4. **Q:** Convert the NFA $N$ over $\{a, b\}$ with states $1$ (start), $2$, $3$ (accept) and transitions $\delta(1, a) = \{2\}$, $\delta(1, b) = \{1\}$, $\delta(2, b) = \{2, 3\}$, $\delta(3, a) = \{1\}$, $\delta(3, \varepsilon) = \{1\}$ (all others $\emptyset$) into a DFA by the subset construction.

   **Solution.** Closures: $E(\{1\}) = \{1\}$, $E(\{2\}) = \{2\}$, $E(\{3\}) = \{1, 3\}$. Start state $E(\{1\}) = \{1\}$. Explore:

   | DFA state | on $a$ | on $b$ | accept? |
   |---|---|---|---|
   | $\to \{1\}$ | $\{2\}$ | $\{1\}$ | no |
   | $\{2\}$ | $\emptyset$ | $E(\{2, 3\}) = \{1, 2, 3\}$ | no |
   | $\emptyset$ | $\emptyset$ | $\emptyset$ | no |
   | $\{1, 2, 3\}$ | $E(\{2\} \cup \{1\}) = \{1, 2\}$ | $E(\{1\} \cup \{2, 3\}) = \{1, 2, 3\}$ | **yes** |
   | $\{1, 2\}$ | $\{2\}$ | $\{1, 2, 3\}$ | no |

   Five reachable subsets (out of 8), one accepting. Check: $ab$ goes $\{1\} \to \{2\} \to \{1,2,3\}$, accept — indeed $1 \xrightarrow{a} 2 \xrightarrow{b} 3$ ✓. $aa$ goes to $\emptyset$, reject — $N$ has no move from 2 on $a$ ✓. (Agrees with `Nfa.to_dfa`; the 5-state DFA is already minimal.)

5. **Q:** Use GNFA state elimination to find a regular expression for "binary strings with an odd number of 1s", starting from the 2-state DFA with states $E$ (start) and $O$ (accept), where 1 swaps the states and 0 keeps them.

   **Solution.** GNFA: $s \xrightarrow{\varepsilon} E$, $O \xrightarrow{\varepsilon} t$; $E$ has self-loop $0$, $E \xrightarrow{1} O$, $O \xrightarrow{1} E$, $O$ has self-loop $0$; other arrows $\emptyset$. **Rip $E$:** arrows into $E$ come from $s$ ($\varepsilon$) and $O$ ($1$); arrows out of $E$ go to $O$ ($1$). New $s \to O$: $\emptyset \cup \varepsilon\,0^*\,1 = 0^*1$. New $O \to O$: $0 \cup 1\,0^*\,1$. ($s \to t$ and $O \to t$ unchanged, since $E \to t$ is $\emptyset$.) **Rip $O$:** in from $s$ ($0^*1$), self-loop $0 \cup 10^*1$, out to $t$ ($\varepsilon$). New $s \to t$: $\emptyset \cup 0^*1\,(0 \cup 10^*1)^*\,\varepsilon$. **Answer:** $0^*1(0 \cup 10^*1)^*$. Reading: reach the first 1, then any sequence of 0s and pairs "1, some 0s, 1" (each pair keeps the parity odd). Verified against the parity test on all strings up to length 12.

6. **Q:** Prove $L = \{0^i 1^j 0^k \mid i, j \ge 0,\ k = i + j\}$ is not regular.

   **Solution.** Suppose $L$ is regular with pumping length $p$. Take $s = 0^p\,1\,0^{p+1}$: here $i = p$, $j = 1$, $k = p + 1 = i + j$, so $s \in L$, and $|s| = 2p + 2 \ge p$. Let $s = xyz$ with $|xy| \le p$, $|y| > 0$. The first $p$ symbols are 0s, so $y = 0^m$ with $1 \le m \le p$, lying in the first block. Pump $i = 2$: $xy^2z = 0^{p+m}\,1\,0^{p+1}$. This string has exactly one 1, so the only way to read it as $0^i1^j0^k$ is $i = p + m$, $j = 1$, $k = p + 1$; membership needs $p + 1 = p + m + 1$, i.e. $m = 0$ — false. So $xy^2z \notin L$, a contradiction. $\blacksquare$

7. **Q:** The DFA $M_4$ reads binary numbers MSB-first with $\delta(r, b) = (2r + b) \bmod 4$, start $0$, accept $\{1\}$ — it accepts numbers $\equiv 1 \pmod 4$. Is it minimal? If not, find the minimal DFA and prove its size is optimal.

   **Solution.** *Not minimal.* Table-filling: round 0 marks $\{1, q\}$ for $q \in \{0, 2, 3\}$. Remaining: $\{0, 2\}, \{0, 3\}, \{2, 3\}$. Transitions: $0 \xrightarrow{0} 0$, $0 \xrightarrow{1} 1$; $2 \xrightarrow{0} 0$, $2 \xrightarrow{1} 1$ (since $5 \bmod 4 = 1$); $3 \xrightarrow{0} 2$, $3 \xrightarrow{1} 3$. Round 1: $\{0, 3\}$ on 1 goes to $\{1, 3\}$, marked ⇒ mark. $\{2, 3\}$ on 1 goes to $\{1, 3\}$ ⇒ mark. $\{0, 2\}$ goes to $\{0, 0\}$ and $\{1, 1\}$ — identical states, never marked. Round 2: nothing new. So $0 \equiv 2$, and the minimal DFA has **3 states**: $\{0, 2\}$ ("value even", start), $\{1\}$ (accept), $\{3\}$. The reason: the value mod 4 is determined by the last two bits, and from an even value, appending a bit gives the same remainder whether the value was $\equiv 0$ or $\equiv 2$. *Optimality:* $\varepsilon$, $1$, $11$ are pairwise distinguishable: $\varepsilon$ vs $1$ by $z = \varepsilon$ ($1$ accepted, $\varepsilon$ not); $1$ vs $11$ by $z = \varepsilon$; $\varepsilon$ vs $11$ by $z = 1$ ($1$ has value 1, accepted; $111$ has value 7 $\equiv 3$, rejected). So at least 3 states are needed.

8. **Q:** For $L \subseteq \Sigma^*$ let $\text{Pref}(L) = \{x \mid xy \in L \text{ for some } y \in \Sigma^*\}$. Prove that if $L$ is regular then so is $\text{Pref}(L)$.

   **Solution.** Let $M = (Q, \Sigma, \delta, q_0, F)$ recognize $L$. Let $F' = \{q \in Q \mid \hat\delta(q, y) \in F \text{ for some } y\}$ — the states from which an accept state is reachable in the state graph (computable by a backwards search from $F$). Let $M' = (Q, \Sigma, \delta, q_0, F')$. Then $M'$ accepts $x$ iff $\hat\delta(q_0, x) \in F'$ iff some $y$ has $\hat\delta(\hat\delta(q_0, x), y) = \hat\delta(q_0, xy) \in F$ iff $xy \in L$ for some $y$ iff $x \in \text{Pref}(L)$. So $\text{Pref}(L)$ is regular. $\blacksquare$ (Example: for $L = L((ab)^*)$, $\text{Pref}(L) = L((ab)^*(a \cup \varepsilon))$.)

9. **Q:** True or false? Justify each. (a) If $A \cup B$ is regular then $A$ and $B$ are regular. (b) If $A$ is regular and $B$ is not, then $A \cap B$ is not regular. (c) If $A$ is not regular, then $\overline{A}$ is not regular. (d) Every language with a finite number of strings of each length is regular.

   **Solution.** (a) *False:* $A = \{0^n1^n\}$, $B = \overline{A}$; $A \cup B = \{0,1\}^*$ is regular but $A$ is not. (b) *False:* $A = \emptyset$ gives $A \cap B = \emptyset$, regular. (c) *True:* if $\overline{A}$ were regular, then $A = \overline{\overline{A}}$ would be regular by closure under complement. (d) *False:* over a finite alphabet *every* language has finitely many strings of each length, including $\{0^n1^n\}$, which is not regular.
