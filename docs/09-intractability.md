# Chapter 9 — Intractability

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch09.rs](../src/ch09.rs) (Rust) · [python/ch09.py](../python/ch09.py) (Python)

> **Big Picture:** In Chapters 7–8, we couldn't prove $\text{P} \neq \text{NP}$ or $\text{NP} \neq \text{PSPACE}$. Can we prove that *some* decidable problem is intractable (strictly harder than P)? **Yes.** Chapter 9 proves unconditional separations using **diagonalization** (Hierarchy Theorems), exhibits a natural problem that provably needs exponential space, explains why diagonalization *alone* cannot resolve $\text{P} \stackrel{?}{=} \text{NP}$ (**Relativization / Baker–Gill–Solovay**), and introduces **Circuit Complexity** as a non-relativizing alternative.

## Learning Outcomes

After this chapter you should be able to:
1. State the space and time hierarchy theorems with their hypotheses (constructibility, the $o(\cdot)$ gap, the extra $\log t$ for time) and reproduce the diagonalizing machine $D$, including the resource clock and the padding.
2. Decide which class separations follow from the hierarchy theorems and which do not (e.g. $\text{P} \ne \text{EXPTIME}$ yes, $\text{TIME}(n^2) \ne \text{TIME}(n^2\log n)$ not directly).
3. Explain why $EQ_{\text{REX}\uparrow}$ is EXPSPACE-complete and hence provably not in P.
4. Define oracle machines, prove $\text{P}^{TQBF} = \text{NP}^{TQBF}$, construct an oracle $B$ with $\text{P}^B \ne \text{NP}^B$ stage by stage, and explain the relativization barrier.
5. Define circuits, size, depth and circuit families; explain how a $t(n)$-time TM yields $O(t(n)^2)$-size circuits; reduce $CIRCUIT\text{-}SAT$ to $3SAT$; and run Shannon's counting argument with explicit numbers.

---

## 9.1 Hierarchy Theorems (More Time/Space = Strictly More Power)

### Why this exists and when to use it

- **Problem:** Are more resources really more power, or could everything be done quickly? Hierarchy theorems prove separations.
- **Trade-off:** They separate the same resource at different bounds, and the witness language is artificial.
- **When:** Use them to get real lower bounds, including through complete problems. They do not separate P from NP.


### Constructible Functions
To prevent pathological functions that take too long just to compute their own resource bound:
- **$f(n)$ is space-constructible** ($f(n) \ge \log n$) if the map $1^n \mapsto \text{binary}(f(n))$ is computable in $O(f(n))$ space.
- **$t(n)$ is time-constructible** ($t(n) \ge n \log n$) if $1^n \mapsto \text{binary}(t(n))$ is computable in $O(t(n))$ time.
- All standard bounds are constructible: $\log_2 n$, $n$, $n \log n$, $n^k$, $2^n$ are space-constructible; $n \log n$, $n^{3/2}$, $n^k$ ($k \ge 2$), $2^n$ are time-constructible. ($\log n$ is too small to be time-constructible: the machine cannot even read its whole input in $O(\log n)$ steps.)

**Why we need constructibility.** The diagonalizer $D$ below must lay out its resource budget *before* simulating anything, and computing the budget must not itself exceed the budget. For example, to show $n^2$ is space constructible: count the input length $n$ in binary ($O(\log n)$ cells), multiply it by itself in binary ($O(\log n)$ cells), and the result fits easily in $O(n^2)$ space.

### Theorem 9.3 (Space Hierarchy Theorem)
For any space-constructible $f : \mathbb{N} \to \mathbb{N}$, there exists a language $A$ decidable in $O(f(n))$ space but **NOT** in $o(f(n))$ space:
$$\text{SPACE}(o(f(n))) \subsetneq \text{SPACE}(f(n))$$
- **Proof idea (Diagonalization with Space Counter):** Build TM $D$ on input $w$:
  1. Compute $f(|w|)$ and mark off $f(|w|)$ tape cells (if a simulation ever tries to exceed them, reject).
  2. Parse $w = \langle M \rangle 10^*$ (the padding $10^*$ ensures $M$ is tested on arbitrarily long inputs).
  3. Simulate $M$ on $w$ for at most $2^{f(|w|)}$ steps (to guarantee $D$ halts even if $M$ loops in $f(|w|)$ space).
  4. If $M$ accepts, **reject**; if $M$ rejects, **accept**.
- **Immediate Corollaries:**
  - $\text{NL} \subsetneq \text{PSPACE}$ (since $\text{NL} \subseteq \text{SPACE}(\log^2 n) \subsetneq \text{SPACE}(n) \subseteq \text{PSPACE}$).
  - $\text{PSPACE} \subsetneq \text{EXPSPACE}$.

**Full proof.** Let $A = L(D)$ for the machine $D$ above (if $w$ is not of the form $\langle M\rangle 10^k$, $D$ rejects).
1. *$D$ uses $O(f(n))$ space.* Stage 1 uses $O(f(n))$ by space constructibility. The step counter in stage 3 counts to $2^{f(n)}$, so it has $f(n)$ bits. The simulation is confined to the marked $f(n)$ cells. Hence $A \in \text{SPACE}(f(n))$.
2. *Simulation overhead.* $M$'s tape alphabet may be larger than $D$'s, so each cell of $M$ is encoded by a block of $d_M$ cells of $D$, where $d_M$ depends only on $M$. So $D$ can complete a simulation of $M$ provided $M$ uses at most $f(n)/d_M$ cells.
3. *No $o(f(n))$-space decider exists.* Suppose $M$ decides $A$ in space $g(n) = o(f(n))$. Because $g = o(f)$, there is $n_0$ such that for all $n \ge n_0$: $d_M\, g(n) \le f(n)$ (the simulation fits), and $M$'s running time, at most $2^{c\,g(n)}$ for some constant $c$ (configuration bound), is below $2^{f(n)}$ (the clock does not cut it off). Take $w = \langle M\rangle 10^k$ with $|w| \ge n_0$ — the padding makes this possible however long $\langle M\rangle$ is. On $w$, $D$ simulates $M$ to completion and outputs the opposite answer. So $w \in A \iff M$ rejects $w$, contradicting "$M$ decides $A$". $\blacksquare$

**More corollaries.** For real numbers $0 \le \epsilon_1 < \epsilon_2$: $\text{SPACE}(n^{\epsilon_1}) \subsetneq \text{SPACE}(n^{\epsilon_2})$ (because $n^{\epsilon_2}$ is space constructible for rational $\epsilon_2$, and between any two reals there is a rational). Also $TQBF \notin \text{NL}$: the reduction proving $TQBF$ PSPACE-hard can be computed in log space, so $TQBF \in \text{NL}$ would put all of PSPACE in NL.

### Theorem 9.10 (Time Hierarchy Theorem)
For any time-constructible $t : \mathbb{N} \to \mathbb{N}$, there exists a language $A$ decidable in $O(t(n))$ time but **NOT** in $o(t(n) / \log t(n))$ time:
$$\text{TIME}\!\left(o\!\left(\frac{t(n)}{\log t(n)}\right)\right) \subsetneq \text{TIME}(t(n))$$
- **Why the extra $\log t(n)$ factor?** The diagonalizer is a fixed single-tape machine that must keep a step clock of $\log_2 t(n)$ bits. To avoid walking back and forth across the tape, it drags the clock (and $M$'s transition table) along next to $M$'s simulated head, which costs $O(\log t(n))$ steps per simulated step. So within $O(t(n))$ steps it can only afford to simulate $t(n)/\log t(n)$ steps of $M$. (For multitape machines the analogous overhead comes from simulating many tapes with a fixed number of tapes — the Hennie–Stearns simulation.)
- **Immediate Corollary:** **$\text{P} \subsetneq \text{EXPTIME}$** (provably intractable decidable problems exist).
- **EXPSPACE-complete example:** Equivalence of regular expressions with **exponentiation** ($EQ_{\text{REX}\uparrow}$, where $R^k$ abbreviates $k$ copies) is EXPSPACE-complete — so it is not in PSPACE (by $\text{PSPACE} \subsetneq \text{EXPSPACE}$), and therefore not in P. See the subsection below.

**Full proof.** $D$ = "On input $w$:
1. Let $n = |w|$. Compute $t(n)$ (time constructibility) and store $\lceil t(n)/\log_2 t(n)\rceil$ in a binary counter. Before each simulated step, decrement it; if it reaches $0$, **reject**.
2. If $w$ is not of the form $\langle M\rangle 10^k$, or $|\langle M\rangle| > \log_2 t(n)$, **reject**.
3. Simulate $M$ on $w$, keeping $M$'s current state, its transition table and the counter on an extra track right next to the simulated head, shifting them along as the head moves.
4. If $M$ accepts, **reject**; if $M$ rejects, **accept**."

*Running time:* stage 1 takes $O(t(n))$. Each simulated step costs $O(|\langle M\rangle| + \log t(n)) = O(\log t(n))$ (that is why stage 2 caps the description length; for any fixed $M$, long padded inputs satisfy the cap). At most $t(n)/\log t(n)$ steps are simulated, so the total is $O(t(n))$, and $A = L(D) \in \text{TIME}(t(n))$.

*No faster decider:* suppose $M$ decides $A$ in time $g(n) = o(t(n)/\log t(n))$. For long enough inputs, $g(n) < t(n)/\log_2 t(n)$ and $|\langle M\rangle| \le \log_2 t(n)$. Take such a $w = \langle M\rangle 10^k$. Then $D$ finishes simulating $M$ on $w$ before its counter runs out and outputs the opposite answer, so $M$ does not decide $A$. Contradiction. $\blacksquare$

**More corollaries.** For reals $1 \le \epsilon_1 < \epsilon_2$: $\text{TIME}(n^{\epsilon_1}) \subsetneq \text{TIME}(n^{\epsilon_2})$. In particular, P has no "top level": for every $k$, some language in P is not in $\text{TIME}(n^k)$.

**Worked example (does a separation follow?).** Apply the theorem with $t(n) = n^2 \log_2 n$ to ask whether $\text{TIME}(n^2) \subsetneq \text{TIME}(n^2 \log n)$. We would need $n^2 = o(t/\log t)$. But $\log_2 t = 2\log_2 n + \log_2\log_2 n$, so $t/\log_2 t \approx n^2/2$, and the ratio $n^2 / (t/\log_2 t)$ tends to $2$, not to $0$ (numerically: $2.33$ at $n = 2^{10}$, $2.13$ at $n = 2^{40}$). **The theorem does not give this separation.** With $t(n) = n^2 \log_2^2 n$ instead, $t/\log_2 t \approx n^2 \log_2 n / 2$, and the ratio $n^2/(t/\log t) \to 0$ ($0.27$ at $n = 2^{10}$, $0.057$ at $n = 2^{40}$), so $\text{TIME}(n^2) \subsetneq \text{TIME}(n^2 \log^2 n)$ **does** follow. Compare space: $\text{SPACE}(n^2) \subsetneq \text{SPACE}(n^2 \log n)$ follows directly, since there is no log loss.

### Exponential Space Completeness: $EQ_{\text{REX}\uparrow}$
**Definition.** Regular expressions with exponentiation add the operation $R \uparrow k$, meaning $k$ concatenated copies of $R$, with $k$ written **in binary**.
$$EQ_{\text{REX}\uparrow} = \{\langle Q, R\rangle \mid Q, R \text{ are regular expressions with exponentiation and } L(Q) = L(R)\}.$$
**Succinctness.** $a \uparrow 1111101000$ (exponent $1000$ in binary, 10 bits) has a 12-symbol description but stands for $a^{1000}$. Nesting multiplies: $((a\uparrow 1010)\uparrow 1010)\uparrow 1010$ stands for $a^{1000}$ too, and $m$ nested levels of $\uparrow 1010$ give $a^{10^m}$ from $O(m)$ symbols. In general, since all exponents together are written with at most $n$ bits, their product is less than $2^n$, so the expanded expression has length at most about $n\,2^n$: exponentially long, never worse.

**Upper bound ($EQ_{\text{REX}\uparrow} \in \text{EXPSPACE}$).** Expand $Q$ and $R$ into ordinary regular expressions ($2^{O(n)}$ symbols) and convert each to an NFA ($2^{O(n)}$ states). Ordinary regular-expression inequivalence is solved in nondeterministic linear space in the size of the NFAs: guess a distinguishing string one symbol at a time, keeping only the two *sets* of current states, and accept when exactly one set contains an accept state (a counter bounds the guessing). That is $\text{NSPACE}(2^{O(n)})$ for $\overline{EQ_{\text{REX}\uparrow}}$; Savitch turns it into $\text{SPACE}(2^{O(n)})$, and a deterministic class is closed under complement.

**Lower bound (outline).** Let $A$ be decided by a TM $M$ in space $2^{n^k}$. Map $w$ to $\langle R, \Delta^*\rangle$, where $\Delta$ is the alphabet of computation histories and $R$ generates **every string that is not a rejecting computation history of $M$ on $w$**: strings that start wrongly, or never reject, or contain a "bad window" — two positions exactly one configuration-length apart that violate $M$'s transition function. A configuration has length $2^{n^k}$, so expressing "these two symbols are $2^{n^k}$ apart" needs the gap expression $\Delta \uparrow 2^{n^k}$, whose binary exponent has only $n^k + 1$ bits. (Without $\uparrow$ the expression would be exponentially long — that is exactly why plain $EQ_{\text{REX}}$ is only in PSPACE.) Since $M$ is a decider, $L(R) = \Delta^*$ iff $M$ has no rejecting history on $w$ iff $M$ accepts $w$. This is the computation-history technique of Chapter 5, scaled up.

**Consequence.** $EQ_{\text{REX}\uparrow}$ is EXPSPACE-complete, hence not in PSPACE, hence not in P: a *natural* problem that is provably intractable.

---

## 9.2 Relativization — Why Diagonalization Fails for $\text{P} \stackrel{?}{=} \text{NP}$

### Why this exists and when to use it

- **Problem:** Researchers needed to know why diagonalization kept failing on P versus NP.
- **Trade-off:** It is a limit on proof methods, not an answer.
- **When:** When you see a claimed proof, ask whether it would still hold with an oracle. If so, it cannot be right.


Recall oracle machines $M^A$ from Chapter 6. Let $\text{P}^A$ and $\text{NP}^A$ be the classes P and NP when machines are given an oracle for language $A$.

**Oracle TM, precisely.** An oracle TM has an extra *query tape* and three special states $q_?$, $q_{\text{yes}}$, $q_{\text{no}}$. When it enters $q_?$ with a string $y$ on the query tape, in **one step** it moves to $q_{\text{yes}}$ if $y \in A$ and to $q_{\text{no}}$ otherwise. Writing the query still costs one step per symbol, so a polynomial-time oracle machine can only ask polynomially long questions. Example: $\text{NP} \subseteq \text{P}^{SAT}$ and $\text{coNP} \subseteq \text{P}^{SAT}$ (reduce to $SAT$, ask once, and flip the answer for coNP).

### Theorem 9.20 (Baker–Gill–Solovay Theorem — 1975)
There exist two oracles $A$ and $B$ such that:
1. **$\text{P}^A = \text{NP}^A$** (take $A = TQBF$: since $TQBF$ is PSPACE-complete, $\text{P}^{TQBF} = \text{NP}^{TQBF} = \text{PSPACE}$).
2. **$\text{P}^B \neq \text{NP}^B$**.

**Proof of part 1.** Show a cycle of inclusions:
$$\text{NP}^{TQBF} \subseteq \text{NPSPACE} \subseteq \text{PSPACE} \subseteq \text{P}^{TQBF} \subseteq \text{NP}^{TQBF}.$$
- First: simulate the polynomial-time oracle NTM, and answer each (polynomially long) query by running the PSPACE algorithm for $TQBF$ on it, reusing the same space for every query. Polynomial space, nondeterministic.
- Second: Savitch's theorem.
- Third: for $L \in \text{PSPACE}$, compute the polynomial-time reduction $L \le_P TQBF$ and ask the oracle once.
- Fourth: a deterministic machine is a special nondeterministic one.

**How Oracle $B$ is Constructed (Key Exam Insight):**
Define the unary language $U_B = \{1^n \mid \exists w \in B \text{ with } |w| = n\}$.
- Clearly $U_B \in \text{NP}^B$ for **every** oracle $B$: just nondeterministically guess a string $w$ of length $n$ and query the oracle "$w \in B$?" in 1 step.
- Now construct $B$ in stages $i = 1, 2, 3, \dots$ to diagonalize against every polynomial-time oracle machine $M_i^B$ (running in time $n^i$):
  - Pick $n$ large enough that $n^i < 2^n$ (and larger than any previous oracle query).
  - Run $M_i^B(1^n)$. Whenever $M_i$ queries a string not yet fixed in $B$, answer **NO** and lock it out of $B$.
  - Since $M_i$ makes at most $n^i < 2^n$ queries, at least one string $w^*$ of length $n$ was **never queried**.
  - If $M_i$ accepts $1^n$, leave all length-$n$ strings out of $B$ (so $1^n \notin U_B$).
  - If $M_i$ rejects $1^n$, put $w^*$ into $B$ (so $1^n \in U_B$).
- Thus NO polynomial-time deterministic oracle TM decides $U_B$, proving $\text{P}^B \neq \text{NP}^B$. $\blacksquare$

**Details that make the construction work.**
- *Enumeration.* List all oracle TMs $M_1, M_2, \dots$ so that every polynomial-time oracle machine appears with a running-time bound $n^i$ (e.g. let $M_i$ be the $j$-th machine run with a clock of $n^i$ steps, for every pair $(j, i)$ — each real polynomial-time machine is then caught at some stage).
- *Why stage $i$'s answer stays fixed.* $M_i$'s run on $1^n$ only saw strings that were either fixed earlier or fixed NO during the run. Putting $w^*$ in afterwards does not change any answer it received, because $w^*$ was never queried. Later stages use a larger $n$ (longer than every string queried so far), so they never touch those strings.
- *Conclusion.* For every $i$, $M_i^B$ answers wrongly on $1^n$ for the $n$ of stage $i$. So $U_B \notin \text{P}^B$, while $U_B \in \text{NP}^B$.

**Worked example (three toy stages).** Toy "machines": $M_1$ queries $1^n$ only and accepts iff the answer is yes; $M_2$ makes no queries and rejects; $M_3$ queries every length-$n$ string beginning with $1$ and accepts iff all answers are no.
- *Stage 1:* smallest $n$ with $2^n > n^1$ is $n = 1$. $M_1$ queries "1": not fixed, so answer NO and lock "1" out. $M_1$ rejects. Unqueried string "0" goes **into** $B$. Now $1^1 \in U_B$ but $M_1$ rejected: wrong.
- *Stage 2:* need $n > 1$ and $2^n > n^2$: $n = 2, 3, 4$ fail ($4 \not> 4$, $8 \not> 9$, $16 \not> 16$), so $n = 5$ ($32 > 25$). $M_2$ rejects without queries; put $00000$ into $B$. $1^5 \in U_B$: $M_2$ wrong.
- *Stage 3:* need $n > 5$ and $2^n > n^3$: $n = 10$ ($1024 > 1000$; $n = 9$ fails since $512 < 729$). $M_3$ makes $2^9 = 512 \le 1000$ queries, all answered NO, so it accepts. Keep every length-10 string out: $1^{10} \notin U_B$, $M_3$ wrong.

A short script using the repo's `oracle_exists_of_length` to evaluate $U_B$ confirms all three stages.

*Code:* `oracle_exists_of_length` in [ch09.rs](../src/ch09.rs) and [ch09.py](../python/ch09.py).

**The Philosophical Moral (Relativization Barrier):**  
Any proof technique (like standard diagonalization or simulation) that treats Turing machines as black boxes **relativizes** — it would still hold verbatim with any oracle attached. Because $\text{P}^A = \text{NP}^A$ and $\text{P}^B \neq \text{NP}^B$ both exist, **no relativizing proof can ever settle $\text{P} \stackrel{?}{=} \text{NP}$**: a proof of $\text{P} = \text{NP}$ would also prove $\text{P}^B = \text{NP}^B$, and a proof of $\text{P} \ne \text{NP}$ would also prove $\text{P}^A \ne \text{NP}^A$.

**Which steps relativize?** Universal simulation (a machine running another machine's description — the oracle calls are simply passed through), clocking a simulation, padding, and diagonalizing over an enumeration of machines all work unchanged when every machine has the same oracle. That is why the hierarchy theorems also hold relative to any oracle, and why their proof method cannot separate P from NP.

---

## 9.3 Circuit Complexity

### Why this exists and when to use it

- **Problem:** Circuits are concrete objects that one might count and bound, unlike arbitrary machines.
- **Trade-off:** One circuit per input length allows uncomputable families, and explicit lower bounds remain very weak.
- **When:** Use circuits to reason about hardware and to feed SAT solvers. A counting bound shows hard functions exist, not which they are.


### Boolean Circuits
- A **Boolean circuit** is a DAG of `AND`, `OR`, and `NOT` gates (fan-in $\le 2$ for AND/OR, 1 for NOT) computing a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$.
- **Size** = number of gates; **Depth** = longest input-to-output path.
- A **circuit family** $C = (C_0, C_1, C_2, \dots)$ has one circuit $C_n$ for each input length $n$ (a **non-uniform** model of computation).
- **Theorem 9.30:** Every language in $\text{TIME}(t(n))$ (with $t(n) \ge n$) has circuits of size $O(t(n)^2)$. Thus $\text{P} \subseteq \text{P/poly}$ (polynomial-size circuit families).
  - **Consequence:** Proving that *any* problem in NP (e.g., $SAT$ or $CLIQUE$) requires super-polynomial circuit size would immediately prove **$\text{P} \neq \text{NP}$**.
- **Warning (Non-uniformity):** Because each $C_n$ can be chosen independently, $\text{P/poly}$ even contains **undecidable** unary languages like $\{1^n \mid \text{the } n\text{-th TM halts on } \varepsilon\}$.

**Definitions, precisely.** Inputs are nodes labelled $x_1, \dots, x_n$ (and possibly constants 0, 1). One gate is the output. A family $C$ **decides** $A \subseteq \{0,1\}^*$ if $w \in A \iff C_{|w|}(w) = 1$. Its **size complexity** is $s(n) = $ size of $C_n$, its **depth complexity** is the depth of $C_n$. A circuit is **minimal** if no smaller circuit computes the same function; the **circuit complexity** of a language is the size complexity of a minimal family for it. A family is **uniform** (e.g. log-space uniform) if some fixed efficient machine outputs $C_n$ on input $1^n$; with uniformity, polynomial-size families capture exactly P, and the paradox above disappears.

**Worked example 1 (majority).** $MAJ_3(x_1, x_2, x_3) = 1$ iff at least two inputs are 1. Rewrite $MAJ_3 = (x_1 \land (x_2 \lor x_3)) \lor (x_2 \land x_3)$: if $x_1 = 1$ we need one of the others, and if $x_1 = 0$ we need both. Gates: $g_1 = x_2 \lor x_3$, $g_2 = x_1 \land g_1$, $g_3 = x_2 \land x_3$, $g_4 = g_2 \lor g_3$ (output). **Size 4, depth 3** ($x_2 \to g_1 \to g_2 \to g_4$). Truth table in the order $x_1x_2x_3 = 000, 001, \dots, 111$: $0,0,0,1,0,1,1,1$ — exactly the inputs with at least two 1s.
```python
# Uses the repo module: run from the repository root with python3 -I.
import sys; sys.path.insert(0, ".")
from python.ch09 import BooleanCircuit, Gate, xor_circuit
# wires 0,1,2 are x1,x2,x3; gates create wires 3,4,5,6
maj = BooleanCircuit(3, [Gate("or", 1, 2), Gate("and", 0, 3),
                         Gate("and", 1, 2), Gate("or", 4, 5)], 6)
print([int(b) for b in maj.truth_table()])          # [0, 0, 0, 1, 0, 1, 1, 1]
print([int(b) for b in xor_circuit().truth_table()]) # [0, 1, 1, 0]
```
The repo's XOR circuit, $(x_0 \lor x_1) \land \neg(x_0 \land x_1)$, has size 4 and depth 3; chaining $n - 1$ copies gives an $n$-input parity circuit of size $4(n-1) = O(n)$, and arranging them as a balanced tree reduces the depth to $3\lceil\log_2 n\rceil$.

**Proof of Theorem 9.30.** Let $M$ be a single-tape TM deciding $A$ in time $t(n) \ge n$. Modify $M$ so that, when it accepts, it first moves its head to cell 1 and stays there. Build the $t(n) \times t(n)$ tableau whose row $i$ is the configuration after $i$ steps (a cell holds a tape symbol, or a state together with the scanned symbol). Encode each cell's contents with one wire per possible symbol ("light $(i, j, s)$ is on iff cell $(i, j)$ holds $s$"); the number of possible symbols is a constant $k$ depending on $M$.
1. *Row 1* is the start configuration: its lights are the input wires $x_1, \dots, x_n$ (and their negations) plus constants.
2. *Row $i+1$:* the contents of cell $(i+1, j)$ are determined by cells $(i, j-1), (i, j), (i, j+1)$ — the head moves at most one cell per step. So each cell of row $i+1$ is computed from $3k$ lights above it by a fixed circuit of constant size $c_M$.
3. *Output:* the light "cell $(t(n), 1)$ holds $q_{\text{accept}}$" (OR over the scanned symbol).

Size: $t(n)^2$ cells $\times$ $c_M$ gates $= O(t(n)^2)$. For instance, $t(n) = n^2$ and $n = 10$ give a $100 \times 100$ tableau: $10^4$ constant-size cell circuits. The construction is also *uniform*: the circuit for length $n$ can be written out in time polynomial in $t(n)$.

### $CIRCUIT\text{-}SAT$ and a second route to Cook–Levin
$CIRCUIT\text{-}SAT = \{\langle C\rangle \mid C \text{ is a satisfiable Boolean circuit}\}$ is **NP-complete**.
- *In NP:* the certificate is a satisfying input; evaluate the circuit gate by gate in polynomial time.
- *NP-hard:* for $A \in \text{NP}$ with polynomial-time verifier $V$, build the Theorem 9.30 circuit for $V$ on inputs of the right length, hard-wire $w$ into its first inputs, and leave the certificate bits as the free inputs. The circuit is satisfiable iff some certificate makes $V$ accept $w$ iff $w \in A$.
- *$CIRCUIT\text{-}SAT \le_P 3SAT$ (gate variables):* introduce a variable for every input and every gate, and add clauses that force each gate variable to equal its gate's output:

| gate | meaning | clauses |
|---|---|---|
| $g = a \land b$ | $g \leftrightarrow (a \land b)$ | $(\neg g \lor a)$, $(\neg g \lor b)$, $(g \lor \neg a \lor \neg b)$ |
| $g = a \lor b$ | $g \leftrightarrow (a \lor b)$ | $(g \lor \neg a)$, $(g \lor \neg b)$, $(\neg g \lor a \lor b)$ |
| $g = \neg a$ | $g \leftrightarrow \neg a$ | $(g \lor a)$, $(\neg g \lor \neg a)$ |
| output $g$ | must be 1 | $(g)$ |

Repeat a literal to pad short clauses to exactly three literals (e.g. $(g)$ becomes $(g \lor g \lor g)$). The formula has one variable per wire and at most $3 \cdot \text{size} + 1$ clauses — linear in the circuit size. *Equisatisfiable:* a satisfying input extends (uniquely) to all gate variables by evaluating the circuit, and conversely any satisfying assignment of the formula has gate values equal to the true gate outputs (by induction in topological order), with output 1, so its input part satisfies $C$.

**Worked example 2 (gate variables).** Circuit for $(x_1 \lor x_2) \land \neg(x_2 \land x_3)$: $g_4 = x_1 \lor x_2$, $g_5 = x_2 \land x_3$, $g_6 = \neg g_5$, $g_7 = g_4 \land g_6$ (output). Variables: $x_1, x_2, x_3, g_4, \dots, g_7$ (7). Clauses: $3 + 3 + 2 + 3 + 1 = 12$. The circuit is satisfied by exactly four inputs ($010, 100, 101, 110$), and the formula has exactly four satisfying assignments, one extending each; e.g. $x = 100$ extends to $g_4 = 1, g_5 = 0, g_6 = 1, g_7 = 1$.
```python
# Standalone: python3 -I
import itertools
C = []
def OR(g, a, b):  C.extend([[g, -a], [g, -b], [-g, a, b]])
def AND(g, a, b): C.extend([[-g, a], [-g, b], [g, -a, -b]])
def NOT(g, a):    C.extend([[g, a], [-g, -a]])
OR(4, 1, 2); AND(5, 2, 3); NOT(6, 5); AND(7, 4, 6); C.append([7])
sat = [v for v in itertools.product([0, 1], repeat=7)
       if all(any((v[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in C)]
print(len(C), [s[:3] for s in sat])   # 12 [(0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0)]
```
(Relation to Chapter 10: $CIRCUIT\text{-}VALUE$ — evaluate a *given* circuit on a *given* input — is in P and is P-complete; $CIRCUIT\text{-}SAT$ asks whether *some* input works and is NP-complete. Do not mix them up.)

### Shannon's Counting Argument (Almost All Functions Need Exponential Circuits)
- How many Boolean functions $f : \{0, 1\}^n \to \{0, 1\}$ exist? Exactly **$2^{2^n}$**. (For $n = 3$: $2^8 = 256$; for $n = 6$: $2^{64} \approx 1.8 \times 10^{19}$.)
- How many circuits of size $s$ exist? At most $(3(n + s)^2)^s \approx s^{O(s)}$.
- When $s \ll 2^n / n$, the number of circuits of size $s$ is **tiny** compared to $2^{2^n}$. Therefore, **almost every Boolean function requires exponential circuit size $\Omega(2^n / n)$** — yet no explicit function in NP is known to require even *superlinear* circuit size; the best known explicit lower bounds are of the form $c \cdot n$ for small constants $c$.

**The count, carefully.** Describe a circuit with $s$ gates by listing, for each gate, its type (3 choices) and its at most two inputs, each chosen from the $n$ inputs and $s$ gates ($\le (n + s)^2$ ordered choices); take the last gate as the output. So at most $(3(n+s)^2)^s$ descriptions have exactly $s$ gates, and at most $s \cdot (3(n+s)^2)^s$ have $\le s$ gates. Each description computes one function. If $s\,(3(n+s)^2)^s < 2^{2^n}$, some function has **no** circuit with $\le s$ gates. Taking logarithms, the condition is $\log_2 s + s \log_2(3(n+s)^2) < 2^n$; with $s = 2^n/(2n)$ the left side is roughly $\frac{2^n}{2n}(2n - 2\log_2(2n) + \log_2 3) < 2^n$.

**Worked numbers.** For $n = 20$ and $s = 2^{20}/40 = 26{,}214$: $\log_2 s + s\log_2(3(20 + s)^2) \approx 811{,}161 < 2^{20} = 1{,}048{,}576$. So some 20-input function needs more than 26,214 gates (and in fact a random function does, with overwhelming probability). The largest $s$ for which the exact-size bound $(3(n+s)^2)^s < 2^{2^n}$ holds is about $0.66 \cdot 2^n/n$ for $n = 16$ and $0.60 \cdot 2^n/n$ for $n = 30$; as $n$ grows the ratio tends to $1/2$. Conversely every function has a circuit of size $O(n 2^n)$ (an OR of up to $2^n$ minterms), so exponential is the right order.

*Code:* `boolean_function_count`, `BooleanCircuit`, `xor_circuit` in [ch09.rs](../src/ch09.rs) and [ch09.py](../python/ch09.py).

---

## Common Final Exam Pitfalls
1. **Dropping the hypotheses.** The hierarchy theorems need constructible bounds and a genuine little-$o$ gap; the time version loses a $\log t$ factor. "$\text{TIME}(n^2) \subsetneq \text{TIME}(n^2 \log n)$" does **not** follow from it directly.
2. **Forgetting the padding** $10^*$: without it, $D$ is only guaranteed to disagree with $M$ on the single input $\langle M\rangle$, where the asymptotic bound $g(n) < f(n)$ need not have kicked in yet.
3. **Forgetting the clock** in the space proof: $M$ might loop within its space bound, and $D$ must still be a decider.
4. **Using hierarchy theorems across models.** They compare deterministic time with deterministic time (or space with space). They say nothing about where NP sits between P and EXPTIME.
5. **A fixed-exponent "proof" of $\text{P} \ne \text{NP}$.** "If $\text{P} = \text{NP}$ then $SAT \in \text{TIME}(n^k)$; every NP language reduces to $SAT$, so $\text{NP} \subseteq \text{TIME}(n^k)$, contradicting $\text{TIME}(n^k) \subsetneq \text{TIME}(n^{k+1})$." The flaw: a reduction from $A$ takes time $n^j$ and produces an instance of size up to $n^j$, with $j$ depending on $A$; so $A \in \text{TIME}(n^{jk})$ — there is no single exponent for all of NP.
6. **Thinking an oracle result settles the real question.** $\text{P}^B \ne \text{NP}^B$ says nothing about $\text{P}$ vs $\text{NP}$ itself; it only rules out proof methods that relativize.
7. **In BGS, forgetting why an unqueried string exists** ($n^i < 2^n$ queries vs $2^n$ strings) or why later stages don't disturb earlier ones (choose $n$ beyond every string already queried).
8. **Confusing non-uniform with uniform.** $\text{P/poly}$ contains undecidable languages; $\text{P} \subseteq \text{P/poly}$ is proper. Small circuits for SAT would *not* by themselves give a polynomial-time algorithm.
9. **Mixing up $CIRCUIT\text{-}SAT$ (NP-complete) and $CIRCUIT\text{-}VALUE$ (in P).**
10. **Confusing "most functions are hard" with "this function is hard".** Shannon's argument is non-constructive; it names no hard function.

---

## Cheat Sheet

| Result | Statement | Proof tool |
|---|---|---|
| Space hierarchy (9.3) | $\text{SPACE}(o(f)) \subsetneq \text{SPACE}(f)$, $f$ space-constructible | diagonalize; mark $f(n)$ cells; clock $2^{f(n)}$; pad |
| Time hierarchy (9.10) | $\text{TIME}(o(t/\log t)) \subsetneq \text{TIME}(t)$, $t$ time-constructible | diagonalize; clock dragged with head |
| Corollaries | $\text{NL} \ne \text{PSPACE} \ne \text{EXPSPACE}$; $\text{P} \ne \text{EXPTIME}$; $TQBF \notin \text{NL}$ | hierarchy + Savitch |
| $EQ_{\text{REX}\uparrow}$ | EXPSPACE-complete, so $\notin$ P | NFA sets + Savitch; histories with $\Delta\uparrow 2^{n^k}$ |
| BGS (9.18) | $\text{P}^{TQBF} = \text{NP}^{TQBF}$; some $B$ has $\text{P}^B \ne \text{NP}^B$ | inclusion cycle; staged oracle vs $U_B$ |
| Barrier | relativizing proofs cannot settle P vs NP | both oracles exist |
| Circuits (9.30) | $\text{TIME}(t) \Rightarrow$ size $O(t^2)$; $\text{P} \subseteq \text{P/poly}$ | tableau, constant-size cell circuits |
| CIRCUIT-SAT | NP-complete; $\le_P 3SAT$ with $\le 3s + 1$ clauses | gate variables |
| Shannon | most $n$-input functions need $> 2^n/(2n)$ gates | $s(3(n+s)^2)^s < 2^{2^n}$ |

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Count functions of 3 inputs computable with at most k gates, k = 0..4."
2. "Turn a 4-bit adder into CNF and ask a SAT solver for inputs summing to 9."
3. "Why must a diagonalization proof of P ≠ NP fail?" Compare with the oracle argument.

## Practice Exam Questions (with Full Solutions)

**1. Q:** Why can't we use the Time Hierarchy Theorem to prove $\text{P} \neq \text{NP}$?  
**Solution.** The theorem compares deterministic time classes with each other: it shows $\text{TIME}(n^k) \subsetneq \text{TIME}(n^{k+1})$ and $\text{P} \subsetneq \text{EXPTIME}$. NP is defined by *nondeterministic* time, and all we know is $\text{P} \subseteq \text{NP} \subseteq \text{EXPTIME}$; the theorem does not say on which side of the gap NP lies. More fundamentally, its proof is a simulation-plus-diagonalization argument that relativizes: it holds verbatim relative to any oracle. By Baker–Gill–Solovay there are oracles with $\text{P}^A = \text{NP}^A$ and with $\text{P}^B \ne \text{NP}^B$, so no relativizing argument can decide the question either way.

**2. Q:** Why does the Space Hierarchy proof pad inputs as $\langle M \rangle 10^*$?  
**Solution.** The hypothesis "$M$ uses $g(n) = o(f(n))$ space" is asymptotic: it guarantees $d_M\, g(n) \le f(n)$ (simulation fits, with $d_M$ the encoding overhead) and $2^{c\,g(n)} < 2^{f(n)}$ (the clock does not cut $M$ off) only for $n \ge n_0$, where $n_0$ depends on $M$ and can be huge. The plain input $\langle M\rangle$ has a fixed length that may be below $n_0$, where $D$ might fail to finish the simulation and so might not disagree with $M$. Padding gives $D$ the inputs $\langle M\rangle 1 0^k$ for every $k$, all of which $D$ parses as "simulate $M$"; choosing $k$ with $|\langle M\rangle| + 1 + k \ge n_0$ produces an input on which $D$ provably completes the simulation and outputs the opposite of $M$. The separator $1$ marks where the description ends.

**3. Q:** Show that a unary undecidable language can still have polynomial-size circuits ($\text{P/poly}$).  
**Solution.** Let $U \subseteq \{1\}^*$ be any unary language, for instance $U = \{1^n \mid \text{the } n\text{-th TM halts on } \varepsilon\}$, which is undecidable (a decider for it would decide the halting problem on blank input). For each $n$ only one input of length $n$ matters for membership, namely $1^n$ (inputs containing 0 are never in $U$). Define $C_n$ as: if $1^n \in U$, the AND of all inputs $x_1 \land \dots \land x_n$ ($n - 1$ gates; outputs 1 exactly on $1^n$); if $1^n \notin U$, a circuit outputting constant 0 (e.g. $x_1 \land \neg x_1$, 2 gates). Every $C_n$ has size $\le n$, so $U \in \text{P/poly}$. No contradiction arises because the *family* is not computable: knowing which of the two circuits to use for each $n$ requires solving the halting problem. Circuit families are non-uniform.

**4. Q:** For each pair, say whether the hierarchy theorems prove the first class is strictly contained in the second: (a) $\text{TIME}(n^3)$ vs $\text{TIME}(n^{3.5})$; (b) $\text{SPACE}(n)$ vs $\text{SPACE}(n \log n)$; (c) $\text{TIME}(n^2)$ vs $\text{TIME}(n^2 \log n)$.  
**Solution.** (a) Yes. Take $t(n) = n^{3.5}$ (time constructible). $t/\log t = n^{3.5}/(3.5\log_2 n)$, and $n^3 / (n^{3.5}/(3.5 \log_2 n)) = 3.5\log_2 n / n^{0.5} \to 0$, so $n^3 = o(t/\log t)$. Hence $\text{TIME}(n^3) \subseteq \text{TIME}(o(t/\log t)) \subsetneq \text{TIME}(n^{3.5})$. (b) Yes. $f(n) = n\log n$ is space constructible and $n / (n \log n) = 1/\log n \to 0$, so $n = o(f)$, and the space theorem has no log loss. (c) Not directly: as computed in §9.1, $t/\log t \approx n^2/2$ for $t = n^2\log n$, so $n^2$ is not $o(t/\log t)$. (The separation is not *refuted* either; the theorem is simply too weak to give it.)

**5. Q:** Prove that $TQBF \notin \text{SPACE}(\log^2 n)$.  
**Solution.** Suppose $TQBF \in \text{SPACE}(\log^2 n)$ via a machine $M_T$. Every $A \in \text{PSPACE}$ satisfies $A \le_L TQBF$ (the Theorem 8.9 reduction can be computed in log space: it only writes out formula pieces indexed by counters of $O(\log n)$ bits), and the output has size at most $n^c$. Run $M_T$ on the reduction's output, recomputing output symbols on demand as in Theorem 8.23. Space: $O(\log n)$ for the transducer and counters plus $O(\log^2(n^c)) = O(c^2 \log^2 n)$ for $M_T$. So $A \in \text{SPACE}(\log^2 n)$, i.e. $\text{PSPACE} \subseteq \text{SPACE}(\log^2 n)$. But $\text{SPACE}(\log^2 n) \subsetneq \text{SPACE}(n) \subseteq \text{PSPACE}$ by the Space Hierarchy Theorem ($\log^2 n = o(n)$, and $n$ is space constructible). Contradiction.

**6. Q:** Show $\text{coNP}^{TQBF} = \text{NP}^{TQBF}$, and explain why this does not imply $\text{NP} = \text{coNP}$.  
**Solution.** From the proof of Baker–Gill–Solovay part 1, $\text{NP}^{TQBF} = \text{PSPACE}$. Then $\text{coNP}^{TQBF} = \{\overline{L} \mid L \in \text{NP}^{TQBF}\} = \{\overline{L} \mid L \in \text{PSPACE}\} = \text{PSPACE}$, because PSPACE is closed under complement. So both equal PSPACE. This is a statement about oracle classes. The real classes NP and coNP are different objects, and there are also oracles relative to which $\text{NP} \ne \text{coNP}$ (e.g. the same kind of staged construction works). So the equality relative to $TQBF$ settles nothing about the unrelativized question; it only shows that a proof of $\text{NP} \ne \text{coNP}$ cannot relativize.

**7. Q:** In the staged construction of $B$, stage $i = 2$ uses machine $M$ that on $1^n$ queries $0^n$ and $1^n$ and accepts iff both answers are NO. Previous stages fixed only strings of length $\le 3$. Carry out the stage.  
**Solution.** We need $n > 3$ (beyond every string already fixed or queried) and $2^n > n^2$: $n = 4$ fails ($16 = 16$), $n = 5$ works ($32 > 25$). Run $M$ on $1^5$: it queries $00000$ and $11111$; neither is fixed, so both are answered NO and locked out of $B$. Both answers are NO, so $M$ accepts. Then we keep **every** length-5 string out of $B$, so $1^5 \notin U_B$ while $M$ accepted: $M$ is wrong on $1^5$. (Had $M$ rejected, we would have put an unqueried length-5 string such as $00001$ into $B$; 30 of the 32 strings were never queried, consistent with $n^2 = 25 < 32$.) The next stage must use $n \ge 6$.

**8. Q:** Give a circuit for $MAJ_3$ with at most 4 gates, state its depth, and verify it on all inputs.  
**Solution.** $g_1 = x_2 \lor x_3$, $g_2 = x_1 \land g_1$, $g_3 = x_2 \land x_3$, $g_4 = g_2 \lor g_3$. Depth 3 (path $x_2 \to g_1 \to g_2 \to g_4$). Verification by cases: if $x_1 = 1$, $g_2 = x_2 \lor x_3$ and $g_4 = (x_2 \lor x_3) \lor (x_2 \land x_3) = x_2 \lor x_3$, which is 1 iff at least one of the other two is 1, i.e. iff the total count is $\ge 2$. If $x_1 = 0$, $g_2 = 0$ and $g_4 = x_2 \land x_3$, which is 1 iff both others are 1, i.e. iff the count is $\ge 2$. Truth table ($000 \dots 111$): $0,0,0,1,0,1,1,1$ (matches the repo evaluator, see Worked example 1).

**9. Q:** Apply the gate-variable reduction to the circuit $g_3 = \neg x_1$, $g_4 = g_3 \lor x_2$ (output). List the clauses, padded to exactly three literals, and check equisatisfiability.  
**Solution.** NOT gate: $(g_3 \lor x_1)$, $(\neg g_3 \lor \neg x_1)$. OR gate: $(g_4 \lor \neg g_3)$, $(g_4 \lor \neg x_2)$, $(\neg g_4 \lor g_3 \lor x_2)$. Output: $(g_4)$. Padded: $(g_3 \lor x_1 \lor x_1)$, $(\neg g_3 \lor \neg x_1 \lor \neg x_1)$, $(g_4 \lor \neg g_3 \lor \neg g_3)$, $(g_4 \lor \neg x_2 \lor \neg x_2)$, $(\neg g_4 \lor g_3 \lor x_2)$, $(g_4 \lor g_4 \lor g_4)$ — 4 variables, 6 clauses. The circuit computes $\neg x_1 \lor x_2$, true on inputs $00, 01, 11$. The first two clauses force $g_3 = \neg x_1$; the next three force $g_4 = g_3 \lor x_2$; the last forces $g_4 = 1$. So satisfying assignments are exactly $(x_1, x_2, g_3, g_4) = (0,0,1,1), (0,1,1,1), (1,1,0,1)$: one per satisfying input, as the general proof predicts.

**10. Q:** Show that for $n = 16$ some Boolean function on 16 inputs has no circuit with 2048 or fewer gates.  
**Solution.** Functions: $2^{2^{16}} = 2^{65536}$. Circuits with at most $s = 2048$ gates: at most $s \cdot (3(n+s)^2)^s = 2048 \cdot (3 \cdot 2064^2)^{2048}$. Its base-2 logarithm is $\log_2 2048 + 2048 \cdot \log_2(3 \cdot 2064^2) = 11 + 2048 \cdot (1.585 + 2 \times 11.011) \approx 11 + 2048 \times 23.607 \approx 48{,}359 < 65{,}536$. So there are fewer circuits of size $\le 2048$ than functions, and since each circuit computes one function, at least one function (in fact all but at most a $2^{-17{,}000}$ fraction of them) needs more than 2048 gates. Note $2048 = 2^{16}/(2 \cdot 16)$, matching the general bound $2^n/(2n)$.

**11. Q:** The expression $E = (0 \cup 1) \uparrow 1100100$ (exponent written in binary). What language does it describe, how long is it written out without $\uparrow$, and why is $EQ_{\text{REX}\uparrow}$ provably not in P while $EQ_{\text{REX}}$ might be?  
**Solution.** $1100100_2 = 64 + 32 + 4 = 100$, so $E$ describes all binary strings of length exactly 100 (that is $2^{100}$ strings). Written without $\uparrow$ it is 100 copies of $(0 \cup 1)$, i.e. $500$ symbols instead of $13$; in general the exponent's value is exponential in its bit length, so expansion can be exponential. $EQ_{\text{REX}\uparrow}$ is EXPSPACE-complete; if it were in P it would be in PSPACE, and then every EXPSPACE language (reducing to it in polynomial time, hence with polynomially long outputs) would be in PSPACE, contradicting $\text{PSPACE} \subsetneq \text{EXPSPACE}$ (Space Hierarchy). Plain $EQ_{\text{REX}}$ is in PSPACE (it is PSPACE-complete), and since $\text{P} \stackrel{?}{=} \text{PSPACE}$ is open, nobody can currently prove it is outside P.
