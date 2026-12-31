# Chapter 3 — The Church–Turing Thesis

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch03.rs](../src/ch03.rs) (Rust) · [python/ch03.py](../python/ch03.py) (Python)

> **Big Picture:** Finite automata have fixed memory; PDAs have one restricted LIFO stack. By allowing **random-access read/write memory on an unbounded tape**, we arrive at the **Turing Machine (TM)** — a model so powerful that *every* reasonable general-purpose computing model (multitape TMs, nondeterministic TMs, RAMs, Python, Rust, lambda calculus) computes the **exact same class of languages**.

### Learning Outcomes
After working through this chapter you should be able to:
- give the formal 7-tuple of a TM, write configurations, and trace a computation step by step (including the left-end rule);
- distinguish accept / reject / loop, recognizers from deciders, and Turing-recognizable from Turing-decidable languages;
- design TMs at the formal, implementation and high level, and estimate their running time;
- prove that multitape TMs, nondeterministic TMs and enumerators are no more powerful than ordinary TMs, explaining the key trick in each simulation (dotted heads, breadth-first search, dovetailing);
- state the Church–Turing thesis precisely, say why it is a thesis and not a theorem, and explain Hilbert's tenth problem in these terms.

---

## 3.1 Turing Machines

### Why this exists and when to use it

- **Problem:** To prove that *no program* can do something, "program" needs an exact definition that is as powerful as real computers.
- **Trade-off:** The model is painfully slow and low level; nobody programs it.
- **When:** Use it to define and prove, not to implement. Always separate *accepts correctly* from *always halts*: a timeout does not make a recognizer a decider.


### Formal Definition (Sipser Def 3.3)
A **Turing Machine** is a 7-tuple $M = (Q, \Sigma, \Gamma, \delta, q_0, q_{\text{accept}}, q_{\text{reject}})$ where:
1. $Q$ is a finite set of states.
2. $\Sigma$ is the **input alphabet**, NOT containing the blank symbol $\sqcup$.
3. $\Gamma$ is the **tape alphabet**, with $\sqcup \in \Gamma$ and $\Sigma \subseteq \Gamma$.
4. $\delta : Q \times \Gamma \to Q \times \Gamma \times \{\text{L}, \text{R}\}$ is the transition function.
5. $q_0 \in Q$ is the start state.
6. $q_{\text{accept}} \in Q$ and $q_{\text{reject}} \in Q$ are the accept and reject states, with $q_{\text{accept}} \neq q_{\text{reject}}$.

**Reading $\delta$.** $\delta(q, a) = (r, b, \text{L})$ means: in state $q$ reading $a$, write $b$ over it, move the head one cell left, and enter state $r$. The tape is infinite to the right and has a left end. The input $w = w_1 \cdots w_n$ starts in the leftmost $n$ cells, the rest is blank, and the head starts on the leftmost cell. Because $\sqcup \notin \Sigma$, the first blank marks the end of the input. If the machine tries to move left from the leftmost cell, the head **stays where it is**. Strictly, $\delta$ is defined on every pair $(q, a)$ with $q$ not a halting state; in diagrams and in the repo's simulator, a missing transition means "go to $q_{\text{reject}}$".

### Configurations & Computation
- A **configuration** $uqv$ represents: current state $q$, tape contents $uv$ (followed by infinitely many blanks), and tape head positioned on the **first symbol of $v$**.
- **Start configuration:** $q_0 w$.
- **Halting configurations:** Any configuration whose state is $q_{\text{accept}}$ or $q_{\text{reject}}$ (these take effect **immediately**, unlike DFAs/PDAs which wait for the end of input).
- Three possible outcomes on input $w$: **accept**, **reject**, or **loop forever** (never halt).

**The yields relation (formal).** For $a, b, c \in \Gamma$, $u, v \in \Gamma^*$ and states $q_i, q_j$:
- if $\delta(q_i, b) = (q_j, c, \text{L})$ then $ua\,q_i\,bv$ **yields** $u\,q_j\,acv$ (write $c$, step left onto $a$);
- if $\delta(q_i, b) = (q_j, c, \text{R})$ then $ua\,q_i\,bv$ yields $uac\,q_j\,v$ (write $c$, step right).

Special cases: at the left end, $q_i\,bv$ yields $q_j\,cv$ for a left move (the head cannot fall off); and a configuration $ua\,q_i$ with nothing after the state is treated as $ua\,q_i\,\sqcup$. $M$ **accepts** $w$ if there is a sequence of configurations $C_1, \dots, C_k$ with $C_1 = q_0w$, each $C_i$ yielding $C_{i+1}$, and $C_k$ an accepting configuration. $L(M)$, the language **recognized** by $M$, is the set of strings $M$ accepts. These configuration sequences reappear as **computation histories** in Chapter 5.

### Turing-Recognizable vs. Turing-Decidable (CRITICAL EXAM DISTINCTION!)
- **Turing-recognizable (recursively enumerable / r.e.):** $L = L(M)$ for some TM $M$ that accepts all $w \in L$, and either rejects *or loops* on $w \notin L$.
- **Turing-decidable (recursive):** $L = L(M)$ for some **decider** $M$ that **halts on every input** (accepts $w \in L$, rejects $w \notin L$).
- Every decidable language is recognizable, but (as Chapter 4 proves) **not every recognizable language is decidable** ($A_{\text{TM}}$ is recognizable but undecidable).

Why the distinction matters: a recognizer gives you a "yes" eventually for members, but for a non-member you may wait forever without ever learning the answer — you cannot tell "still running" from "will never stop". A decider always answers. A language is **co-Turing-recognizable** if its complement is recognizable; Chapter 4 shows that a language is decidable exactly when it is both recognizable and co-recognizable.

### Worked Textbook TMs (Implemented in Rust & Python!)
1. **$M_2$ deciding $A = \{0^{2^n} \mid n \ge 0\}$:**  
   Repeatedly sweep left-to-right across the tape crossing off every other `0` with `x`.
   - If a sweep finds **exactly one** `0`, **accept**.
   - If a sweep finds an **odd number $> 1$** of `0`s, **reject**.
   - Otherwise rewind head to the left end and repeat.  
   *Code:* `tm_power_of_two_zeros` in [ch03.rs](../src/ch03.rs) and [ch03.py](../python/ch03.py).
2. **$M_1$ deciding $B = \{w\#w \mid w \in \{0, 1\}^*\}$:**  
   Zig-zag back and forth matching and crossing off the first unmarked symbol before `#` with the first unmarked symbol after `#`. (Takes $O(n^2)$ time on 1 tape, vs $O(n)$ on 2 tapes — see `two_tape_ww_hash`.)

**Why $M_2$ is correct.** Each sweep halves the number of remaining `0`s (it crosses off every second one). A number of the form $2^n$ halves cleanly down to 1; any other positive number reaches an odd value greater than 1 at some point, and the empty input (zero `0`s) is rejected. The first `0` is overwritten by a blank, which serves as a left-end marker so the rewinding phase knows where to stop. In the repo's implementation (states numbered `q0`–`q4`, accept `q5`, reject `q6`) the run on `0000` is:

```text
q0 0000 ⊢ ⊔q1 000 ⊢ ⊔x q2 00 ⊢ ⊔x0 q3 0 ⊢ ⊔x0x q2 ⊔ ⊢ ⊔x0 q4 x ⊢ ⊔x q4 0x ⊢ ⊔ q4 x0x ⊢ q4 ⊔x0x
   ⊢ ⊔ q1 x0x ⊢ ⊔x q1 0x ⊢ ⊔xx q2 x ⊢ ⊔xxx q2 ⊔ ⊢ ⊔xx q4 x ⊢ ⊔x q4 xx ⊢ ⊔ q4 xxx ⊢ q4 ⊔xxx
   ⊢ ⊔ q1 xxx ⊢ ⊔x q1 xx ⊢ ⊔xx q1 x ⊢ ⊔xxx q1 ⊔ ⊢ ⊔xxx⊔ q5        accept after 21 steps
```

The blank written over the first `0` still stands for an uncrossed `0`. Sweep 1 crosses off cells 2 and 4, leaving two `0`s (cells 1 and 3); sweep 2 crosses off cell 3, leaving one; sweep 3 finds no uncrossed `0` after the marker, so exactly one `0` remains, and the machine accepts. On `000` the machine rejects after 4 steps: it reaches the end of the tape in the state meaning "odd count seen so far, more than one". The simulator accepts exactly $n \in \{1, 2, 4, 8, 16\}$ for $0 \le n \le 16$.

#### Worked Formal TM: $\{0^n 1^n \mid n \ge 0\}$ (complete state table)
Strategy: cross off the leftmost `0` (write `x`), run right to the first `1` and cross it off (write `y`), run back left to the last `x`, and repeat. When no `0` is left, check that only `y`'s remain.

| State | Reading | Write, Move, Next | Meaning |
|---|---|---|---|
| $q_1$ | `0` | `x`, R, $q_2$ | cross off a 0 |
| $q_1$ | `y` | `y`, R, $q_4$ | no 0s left: verify the rest |
| $q_1$ | $\sqcup$ | $\sqcup$, R, $q_{\text{accept}}$ | empty input |
| $q_2$ | `0` or `y` | same, R, $q_2$ | look for the first 1 |
| $q_2$ | `1` | `y`, L, $q_3$ | cross off the matching 1 |
| $q_3$ | `0` or `y` | same, L, $q_3$ | walk back |
| $q_3$ | `x` | `x`, R, $q_1$ | reached the crossed-off zone |
| $q_4$ | `y` | `y`, R, $q_4$ | skip y's |
| $q_4$ | $\sqcup$ | $\sqcup$, R, $q_{\text{accept}}$ | all matched |

All other pairs go to $q_{\text{reject}}$ (for example $q_1$ reading `1`, $q_2$ reaching $\sqcup$, $q_4$ reading `0` or `1`). Formally: $Q = \{q_1, q_2, q_3, q_4, q_{\text{accept}}, q_{\text{reject}}\}$, $\Sigma = \{0, 1\}$, $\Gamma = \{0, 1, x, y, \sqcup\}$, start state $q_1$.

Trace on `0011` (13 steps):

```text
q1 0011 ⊢ x q2 011 ⊢ x0 q2 11 ⊢ x q3 0y1 ⊢ q3 x0y1 ⊢ x q1 0y1 ⊢ xx q2 y1 ⊢ xxy q2 1
        ⊢ xx q3 yy ⊢ x q3 xyy ⊢ xx q1 yy ⊢ xxy q4 y ⊢ xxyy q4 ⊔ ⊢ xxyy⊔ q_accept
```

Trace on `001`: `q1 001 ⊢ x q2 01 ⊢ x0 q2 1 ⊢ x q3 0y ⊢ q3 x0y ⊢ x q1 0y ⊢ xx q2 y ⊢ xxy q2 ⊔ ⊢ q_reject` — the second `0` finds no `1` to match. Note the step `x q3 0y ⊢ q3 x0y`: the head moves left onto `x`, and $q_3$ reading `x` moves right again. *Checked:* this table, run on the repo's `TuringMachine` class, agrees with the definition of the language on every binary string of length $\le 10$. Running time: each round trip costs $O(n)$ steps and there are $n/2$ rounds, so $O(n^2)$.

#### TMs That Compute Functions (companion material)
A TM can also **compute** a function: it starts with $w$ on the tape and halts with $f(w)$ on the tape. Example: incrementing a binary number written **least significant bit first**. One working state $q_i$: on `1` write `0` and move right (carry continues); on `0` or $\sqcup$ write `1` and halt. Input `1101` (LSB first, value $1 + 2 + 8 = 11$): `qi 1101 ⊢ 0 qi 101 ⊢ 00 qi 01 ⊢ 001 q_halt 1`, leaving `0011` = $4 + 8 = 12$. (Writing numbers LSB-first avoids shifting the whole tape when a carry runs off the end. Checked for all inputs of length $\le 9$.) Computable functions are used to define mapping reductions in Chapter 5.

#### Implementation-Level Toolkit
Exam questions often ask for an implementation-level description. These standard moves are allowed without further justification:
- **Marking symbols** by adding new symbols to $\Gamma$ (crossed `x`, dotted $\dot{a}$, underlined, etc.).
- **Finding the left end:** mark the first cell at the start (as $M_2$ does with a blank or as a dotted symbol), or move left until a special symbol is found.
- **Shifting** the tape contents one cell right to make room (remember the displaced symbol in the state — possible because $\Gamma$ is finite).
- **Copying** a block to another region by repeated marking and zig-zagging.
- **Storing a bounded amount of information in the state** (for example "the symbol I just crossed off was a 1").
- **Multiple tracks:** treat each cell as holding a $k$-tuple of symbols, i.e. use tape alphabet $\Gamma^k$; this is a renaming, not a new model.

---

## 3.2 Variants of Turing Machines

### Why this exists and when to use it

- **Problem:** A definition is only trustworthy if reasonable changes do not alter what it can compute.
- **Trade-off:** Equal power is not equal speed: multitape costs a square, nondeterminism apparently an exponential.
- **When:** Pick whichever model makes the argument short. To run several possibly endless searches, dovetail; depth-first search can starve a branch.


**Robustness Theorem:** All the following variants are **equivalent in computability power** to the standard deterministic single-tape TM (they recognize the exact same class of languages, and decide the exact same class of languages).

The proof pattern is always the same: (1) the standard TM is trivially a special case of the variant, and (2) the variant can be **simulated** by a standard TM. Simulations must preserve halting behaviour (a simulated decider must give a decider) — check this explicitly on exams.

### 1. Multitape Turing Machines (Theorem 3.13)
A $k$-tape TM has $k$ tapes and $k$ independent heads: $\delta : Q \times \Gamma^k \to Q \times \Gamma^k \times \{\text{L}, \text{R}, \text{S}\}^k$.
- **Simulation on 1 tape:** Concatenate all $k$ tapes onto a single tape separated by `#`: `# tape_1 # tape_2 # ... # tape_k #`. Mark each head's position using a **dotted symbol** $\dot{a}$. Each multitape step requires sweeping the single tape to read all $k$ dotted symbols, then sweeping again to update them (shifting right if a tape needs to grow).
- *Time overhead:* $t(n)$ steps on $k$ tapes $\to O(t(n)^2)$ steps on 1 tape (polynomial — crucial for Chapter 7).

Initially tape 1 holds the input and tapes $2..k$ are blank. $\delta(q, a_1, \dots, a_k) = (r, b_1, \dots, b_k, \text{L}, \text{R}, \dots, \text{S})$ means: reading $a_i$ on tape $i$, write $b_i$ on tape $i$ and move head $i$ as indicated (S = stay).

**Worked layout.** Two tapes: tape 1 holds `011` with its head on the second cell, tape 2 holds `ab` with its head on the first cell. The single tape is

$$\#\ 0\ \dot{1}\ 1\ \#\ \dot{a}\ b\ \#$$

Suppose the 2-tape step is $\delta(q, 1, a) = (r, 0, c, \text{R}, \text{R})$. The simulator (in state "simulating $q$") sweeps from the left `#` to the last `#`, remembering in its finite state that the dotted symbols are $1$ and $a$. It now knows the move, sweeps again, replaces $\dot{1}$ by $0$ and dots the cell to its right, replaces $\dot{a}$ by $c$ and dots the next cell. If a head ever moves onto a `#`, the simulator first shifts the right part of the tape one cell right, writes a dotted blank $\dot{\sqcup}$ there, and continues. Result: $\#\ 0\ 0\ \dot{1}\ \#\ c\ \dot{b}\ \#$, state $r$.

**Proof of the $O(t(n)^2)$ bound.** Assume $t(n) \ge n$. After $t$ steps each tape has at most $t + n + 1 = O(t)$ visited cells, so the single tape has length $O(k \cdot t) = O(t)$. Simulating one step takes two sweeps ($O(t)$ each) plus at most $k$ shifts ($O(t)$ each), i.e. $O(t)$. Over $t(n)$ steps the total is $O(t(n)^2)$, plus $O(n)$ for the initial setup. Halting is preserved: the simulator enters accept/reject exactly when the simulated machine does, so deciders map to deciders.

### 2. Nondeterministic Turing Machines (Theorem 3.16)
Transition function $\delta : Q \times \Gamma \to \mathcal{P}(Q \times \Gamma \times \{\text{L}, \text{R}\})$. Accepts iff **at least one** branch in the computation tree reaches $q_{\text{accept}}$.
- **Simulation on a Deterministic 3-Tape TM:** Use **Breadth-First Search (BFS)** — NEVER Depth-First Search (DFS).
  - **Why BFS and NOT DFS? (CLASSIC EXAM QUESTION!)** A branch in the NTM's tree might loop forever! DFS would get stuck down an infinite non-accepting branch and never find an accepting branch to its right. BFS explores all paths of length 1, then length 2, etc., using an address tape over $\{1, \dots, b\}^*$ (where $b$ is max branching factor) to replay paths in shortlex order.
  - **Corollary 3.19:** A language is decidable iff some nondeterministic TM decides it (a nondeterministic *decider* halts on **all** branches, so its tree is finite and BFS halts).

**Full proof of the simulation.** Let $N$ be an NTM and $b$ the largest number of choices in any $\delta(q, a)$. Number the choices of each $\delta(q, a)$ as $1, 2, \dots$. A string over $\{1, \dots, b\}$ is an **address**: it names the branch that takes choice $d_1$ at step 1, $d_2$ at step 2, and so on (an address may name a choice that does not exist; such addresses are skipped). The deterministic machine $D$ has three tapes:
1. the **input tape**, never changed;
2. the **simulation tape**, a scratch copy of $N$'s tape for one branch;
3. the **address tape**, holding the current address.

$D$ works as follows. (1) Start with the empty address on tape 3. (2) Copy the input to tape 2. (3) Simulate $N$ on tape 2 deterministically, following the address on tape 3: at each step take the choice named by the next symbol. Stop this branch if the address runs out, the choice is invalid, or $N$ rejects. If $N$ accepts, **accept**. (4) Replace the address by the next string in shortlex order and go to (2).

*Correctness.* If $N$ accepts $w$, some accepting branch has finite length $\ell$ and a corresponding address $a$ of length $\ell$; $D$ reaches $a$ after finitely many addresses (there are fewer than $b^{\ell+1}$ addresses of length $\le \ell$), so $D$ accepts. If $N$ does not accept, no address leads to acceptance and $D$ never accepts. Hence $L(D) = L(N)$; by Theorem 3.13, $D$ can be converted to a single-tape TM. Thus **a language is Turing-recognizable iff some NTM recognizes it**.

*Deciders.* If $N$ halts on every branch for input $w$, its computation tree is finite: each node has at most $b$ children, and a finitely branching tree with no infinite path is finite (König's lemma). Let $h$ be its height. Modify $D$ to reject once every address of some length $d$ names a branch that has already halted (or does not exist). This happens at $d = h + 1$, so the modified $D$ halts on every input and decides $L(N)$.

*Cost.* With branches of length at most $t$, there are at most $b^t$ addresses of length $t$ and fewer than $b^{t+1}$ in total, each replayed in $O(t)$ steps: total $O(t \cdot b^{t+1}) = 2^{O(t)}$. This exponential blow-up is the origin of the P vs NP question in Chapter 7.

**Worked illustration (runs with `python3 -I`).** An NTM that accepts binary strings containing `11` by guessing where the `11` starts. Its second choice on a `0` sends one branch wandering right forever. A depth-first search that happened to try that choice first on input `0110` would never return; breadth-first search over addresses finds the accepting branch at depth 3. On `0101` (no `11`) the infinite branch keeps the search open forever, which is exactly the behaviour of a recognizer that is not a decider.

```python
from itertools import product

# NTM over {0,1}: accepts strings containing "11".
# delta maps (state, symbol) -> list of (new_state, write, move); choices are numbered 1, 2, ...
delta = {
    ("scan", "0"): [("scan", "0", +1), ("loop", "0", +1)],  # choice 2 wanders off forever
    ("scan", "1"): [("scan", "1", +1), ("seen1", "1", +1)],  # choice 2 guesses "11 starts here"
    ("seen1", "1"): [("acc", "1", +1)],
    ("loop", "0"): [("loop", "0", +1)],
    ("loop", "1"): [("loop", "1", +1)],
    ("loop", "_"): [("loop", "_", +1)],
}

def replay(w, address):
    """Run one branch, following the choices in `address`; report how it ended."""
    tape, head, state = dict(enumerate(w)), 0, "scan"
    for choice in address:
        if state == "acc":
            return "accept"
        options = delta.get((state, tape.get(head, "_")), [])
        if choice > len(options):
            return "invalid"           # address names a choice that does not exist
        state, tape[head], move = options[choice - 1]
        head = max(0, head + move)
    if state == "acc":
        return "accept"
    return "dead" if not delta.get((state, tape.get(head, "_"))) else "alive"

def bfs_accepts(w, b=2, max_depth=12):
    """Deterministic simulation: try addresses in shortlex order (all of length d before d+1)."""
    for d in range(max_depth + 1):
        results = [replay(w, a) for a in product(range(1, b + 1), repeat=d)]
        if "accept" in results:
            return True, d
        if "alive" not in results:     # every branch has halted without accepting
            return False, d
    return None, max_depth             # gave up (a recognizer would keep going)

print(bfs_accepts("0110"))   # (True, 3): address 1,2,1 = scan, guess, accept
print(bfs_accepts("0101"))   # (None, 12): the looping branch keeps the search open
```

Expected output: `(True, 3)` then `(None, 12)`. (The `max_depth` cut-off exists only so the demo terminates; the real simulator $D$ has no cut-off.)

### 3. Enumerators (Theorem 3.21)
An **enumerator** is a TM with a write-only printer that outputs a (possibly infinite, possibly repeating) list of strings.
- **Theorem 3.21:** A language $A$ is **Turing-recognizable $\iff$ some enumerator enumerates $A$**.
  - **($\Leftarrow$) Enumerator $E \to$ Recognizer $M$:** On input $w$, run $E$; whenever $E$ prints a string equal to $w$, **accept**. (If $w \notin A$, $M$ may loop forever.)
  - **($\Rightarrow$) Recognizer $M \to$ Enumerator $E$:** Use **dovetailing**. Let $s_1, s_2, \dots$ be $\Sigma^*$ in shortlex order. For $i = 1, 2, 3, \dots$: run $M$ for $i$ steps on each of $s_1, s_2, \dots, s_i$; print any string that accepts.
  - **Why dovetailing?** Running $M$ to completion on $s_1$ before trying $s_2$ would hang forever if $M$ loops on $s_1$.
- **Bonus Exam Fact (Problem 3.16):** $A$ is **decidable $\iff$** some enumerator enumerates $A$ in **strictly increasing (lexicographic/shortlex) order**.

The enumerator starts with a blank work tape and no input; the **language enumerated** is the set of all strings it ever prints. Order and repetitions do not matter.

**Full proof of Theorem 3.21.** ($\Leftarrow$) $M$ accepts $w$ iff $E$ eventually prints $w$, which happens iff $w \in A$; for $w \notin A$, $M$ simply runs forever, which a recognizer is allowed to do. ($\Rightarrow$) Every string printed by $E$ was accepted by $M$, so only members of $A$ are printed. Conversely, if $w \in A$ then $w = s_j$ for some $j$, and $M$ accepts $s_j$ after some finite number $t$ of steps. In round $i = \max(j, t)$ the enumerator runs $M$ on $s_j$ for $i \ge t$ steps, sees acceptance and prints $w$. Each round is finite (it runs $i$ simulations of $i$ steps each), so round $\max(j, t)$ is reached. Hence $E$ enumerates exactly $A$.

**Worked dovetailing schedule.** Let $M$ scan right and accept as soon as it reads a `1` (taking "position of the first 1" steps), and run right forever if there is no `1`. So $M$ accepts `1`, `10`, `11` in 1 step, `01` in 2 steps, and loops on ε, `0`, `00`. Shortlex order: $s_1 = \varepsilon$, $s_2 =$ `0`, $s_3 =$ `1`, $s_4 =$ `00`, $s_5 =$ `01`, $s_6 =$ `10`, $s_7 =$ `11`.

| Round $i$ | Runs ($i$ steps each) | Printed this round |
|---|---|---|
| 1 | $s_1$ | — |
| 2 | $s_1, s_2$ | — |
| 3 | $s_1, \dots, s_3$ | `1` |
| 4 | $s_1, \dots, s_4$ | `1` |
| 5 | $s_1, \dots, s_5$ | `1`, `01` |
| 6 | $s_1, \dots, s_6$ | `1`, `01`, `10` |
| 7 | $s_1, \dots, s_7$ | `1`, `01`, `10`, `11` |

The looping strings never block anything because every run is cut off after $i$ steps. Repetitions are allowed; to avoid them, in round $i$ print $s_j$ only if $M$ accepts it in exactly $i$ steps (for $j < i$) or within $i$ steps (for $j = i$). Then $s_j$ is printed once, in round $\max(j, t)$.

---

## 3.3 The Definition of Algorithm & The Church–Turing Thesis

### Why this exists and when to use it

- **Problem:** "Find a procedure" cannot be refuted until procedure is defined. Hilbert's tenth problem is the example.
- **Trade-off:** The Church–Turing thesis is supported, not proved, and says nothing about efficiency.
- **When:** From here on describe algorithms at a high level, provided every step finishes. "Try all integers, then reject" is not a step.


- **Hilbert's 10th Problem (1900):** Find an algorithm to test whether a multivariate polynomial has an integral root ($D = \{p \mid p \text{ has an integral root}\}$).
  - Note: $D$ IS **Turing-recognizable** (just dovetail over all integer tuples!). In 1970, Matiyasevich proved $D$ is **undecidable**.
- **Church–Turing Thesis:** *The intuitive notion of "algorithm" is completely captured by the formal notion of a Turing Machine.* (This is a thesis/definition connecting an informal concept to a formal one — it cannot be mathematically proved, only supported by the equivalence of all known models: TMs, $\lambda$-calculus, RAMs, Post systems, modern programming languages.)
- **Three Levels of TM Descriptions (use High-Level on exams!):**
  1. **Formal:** full 7-tuple and state diagram (only for tiny examples).
  2. **Implementation-level:** English description of tape head movement and marking.
  3. **High-level:** Algorithm pseudocode on encoded objects $\langle O \rangle$ (standard for Chapters 4–10!).

**Recognizing $D$ in detail.** On input $\langle p \rangle$ where $p$ has variables $x_1, \dots, x_m$: for $k = 0, 1, 2, \dots$, evaluate $p$ on every integer tuple in $\{-k, \dots, k\}^m$ and accept if any value is 0. Every integer tuple lies in some finite box, so a root, if it exists, is found at a finite stage; if there is no root the machine runs forever. Enumerating "all values of $x_1$ first" would fail for $m \ge 2$: the machine would never leave $x_2 = 0$. **One variable is decidable** (companion fact): an integer root of $c_1x^k + c_2x^{k-1} + \dots + c_{k+1}$ with $c_1 \ne 0$ must satisfy $|x| \le 1 + \max_{i \ge 2} |c_i| / |c_1|$ (Cauchy's bound), so only finitely many candidates need checking. Matiyasevich's theorem says no such bound exists in general for many variables.

**Encodings.** High-level descriptions take objects — graphs, automata, grammars, polynomials, TMs — encoded as strings $\langle O \rangle$, and $\langle O_1, O_2 \rangle$ for several objects. Any reasonable encoding works, because one can be translated into another by a TM. A high-level machine should first check that its input is a valid encoding and reject otherwise (often left implicit).

**Worked high-level decider (original).** $\text{BIP} = \{\langle G \rangle \mid G$ is an undirected graph whose nodes can be 2-coloured with no edge joining same-coloured nodes$\}$:

```text
M = "On input <G>:
  1. If <G> is not a valid graph encoding, reject.
  2. While some node is uncoloured:
       colour one uncoloured node red;
       repeat until no change: for each edge with exactly one coloured endpoint,
       give the other endpoint the opposite colour.
  3. If some edge joins two nodes of the same colour, reject; otherwise accept."
```

$M$ is a decider: stage 2 colours at least one node per pass of its outer loop and never recolours, so it ends after at most $|V|$ outer passes, each with at most $|V|$ inner passes over the edges; stage 3 is one pass. Correctness: within a connected component, the colour of every node is forced by the first node's colour, so a valid 2-colouring exists iff the forced colouring has no bad edge.

**Why the thesis is not a theorem.** "Algorithm" is an informal notion; a theorem needs two formal objects. The evidence is that every proposed formal model (λ-calculus, recursive functions, Post systems, RAMs, programming languages, multitape and nondeterministic TMs) has been proved to compute exactly the same functions. The thesis matters because it lets us prove that **no algorithm** solves a problem by proving that no TM does — which is how Chapter 4 settles problems like Hilbert's tenth.

---

## Closure Properties of Decidable & Recognizable Languages

| Operation | Decidable | Turing-Recognizable |
|---|---|---|
| Union ($A \cup B$) | **Yes** | **Yes** (run $M_1, M_2$ in parallel / dovetail!) |
| Intersection ($A \cap B$) | **Yes** | **Yes** (run $M_1$, if accepts run $M_2$) |
| Concatenation ($A \circ B$) | **Yes** | **Yes** (nondeterministically split $w = xy$) |
| Star ($A^*$) | **Yes** | **Yes** (nondeterministically split $w = x_1 \dots x_k$) |
| **Complement ($\overline{A}$)** | **Yes** (swap accept/reject) | **NO!** ($A_{\text{TM}}$ is recognizable, $\overline{A_{\text{TM}}}$ is NOT!) |

How to read the table: for **deciders**, sequential composition is safe because every sub-run halts; for **recognizers**, any sub-run may loop, so a construction must never wait for one machine before starting another unless the first one *must* accept for the answer to be yes (that is why intersection can be sequential but union must be run in parallel). Nondeterministic splitting is legitimate because an NTM can be converted to a deterministic TM (Theorem 3.16). Swapping accept and reject works only for a decider: a recognizer that loops on $w$ still loops after swapping, so $w$ would be in neither language.

---

## Common Mistakes & Exam Traps
- **Treating "rejects" and "does not accept" as the same.** A recognizer may *loop* on non-members; only deciders reject everything outside the language.
- **Forgetting the left-end rule.** A left move on the leftmost cell leaves the head in place. Traces must show this.
- **Thinking a TM must read all its input.** It halts the moment it enters $q_{\text{accept}}$ or $q_{\text{reject}}$, wherever the head is.
- **Using DFS in the NTM simulation**, or claiming the simulation is polynomial. BFS is required, and the cost is exponential.
- **Running one recognizer to completion before another** (union, enumerators, Hilbert's tenth): use dovetailing.
- **Calling the Church–Turing thesis a theorem**, or claiming it says that TMs are efficient (that is a different, stronger claim).
- **Complementing a recognizer by swapping states.** Valid only for deciders.
- **Multitape overhead:** single-tape simulation costs $O(t^2)$ (polynomial); nondeterministic simulation costs $2^{O(t)}$ (exponential). Do not mix them up.
- **Infinite tape is not infinite memory in use:** after $t$ steps at most $t + 1$ cells have been visited (beyond the input), which is what all the overhead estimates rely on.

## Cheat Sheet
- TM $= (Q, \Sigma, \Gamma, \delta, q_0, q_{\text{accept}}, q_{\text{reject}})$, $\delta : Q \times \Gamma \to Q \times \Gamma \times \{\text{L}, \text{R}\}$, $\sqcup \in \Gamma \setminus \Sigma$.
- Configuration $uqv$: head on the first symbol of $v$. Start $q_0w$. Left move at the left end stays put.
- Outcomes: accept / reject / loop. Recognizable: accept exactly $L$. Decidable: decider accepts exactly $L$.
- $k$-tape → 1-tape: `#`-separated tracks with dotted heads; $O(t^2)$ time.
- NTM → DTM: 3 tapes (input, simulation, address), BFS over addresses in shortlex order; $2^{O(t)}$ time; deciders stay deciders (König's lemma).
- Recognizable $\iff$ enumerable (dovetailing for $\Rightarrow$).
- Church–Turing thesis: intuitive algorithm = TM. Hilbert's tenth: recognizable, undecidable (Matiyasevich 1970); one variable decidable.
- Closure: decidable — $\cup, \cap, \circ, *$, complement; recognizable — $\cup, \cap, \circ, *$ but **not** complement.

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Simulate the machine for $0^{2^n}$ on 0000 and print each configuration." Predict the step count.
2. "Simulate a nondeterministic machine with one looping branch, depth first and breadth first." Predict which finishes.
3. "Is 'try every integer until a root appears, else reject' a decider?" Predict the objection.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Why can't we prove Turing-recognizable languages are closed under union by running $M_1(w)$ to completion and then running $M_2(w)$?  
   *Outline:* If $w \notin L(M_1)$ and $M_1$ loops forever, we would never start $M_2(w)$ even if $w \in L(M_2)$. Instead, **dovetail** (alternate 1 step of $M_1$ and 1 step of $M_2$) and accept as soon as either accepts.  
   **Solution.** Let $w \in L(M_2) \setminus L(M_1)$ with $M_1$ looping on $w$. The sequential machine starts $M_1$ on $w$, which never halts, so the machine never reaches the stage where $M_2$ would have accepted; it fails to accept $w$ even though $w \in L(M_1) \cup L(M_2)$. Correct construction: $M$ = "On input $w$: for $t = 1, 2, 3, \dots$ run $M_1$ for $t$ steps and $M_2$ for $t$ steps on $w$; if either has accepted, accept." (Alternatively use a 2-tape machine that advances both by one step at a time.) If $w \in L(M_1)$, say $M_1$ accepts after $t_1$ steps, then $M$ accepts in round $t_1$; similarly for $M_2$. If $w$ is in neither, neither ever accepts and $M$ never accepts. So $L(M) = L(M_1) \cup L(M_2)$. Rejections of one machine are simply ignored; $M$ may loop on non-members, which is allowed for a recognizer.

2. **Q:** Prove that a language $L$ is decidable iff an enumerator prints $L$ in strict shortlex order.  
   *Outline:* ($\Rightarrow$) Iterate $s_1, s_2, \dots \in \Sigma^*$ in shortlex order; run decider $D(s_i)$ and print if it accepts. ($\Leftarrow$) If $L$ is finite, it is regular hence decidable. If $L$ is infinite, on input $w$, run the enumerator until it prints a string $s \ge_{\text{shortlex}} w$; accept iff $s = w$, else reject (guaranteed to halt since $L$ is infinite!).  
   *(This result corresponds to a problem in the book, so it is left here as an outline.)*

3. **Q:** What happens if a single-tape TM's transition function allows a `Stay` move `S`? Does that increase computability power?  
   *Outline:* No — replace any `Stay` transition with a `Right` move to a dummy state followed by a `Left` move back to the same cell.  
   **Solution.** Every ordinary TM is a stay-put TM that never uses S, so stay-put machines are at least as powerful. Conversely, given a stay-put machine, replace each transition $\delta(q, a) = (r, b, \text{S})$ by $\delta'(q, a) = (r', b, \text{R})$ with a fresh state $r'$, and add $\delta'(r', c) = (r, c, \text{L})$ for every $c \in \Gamma$. The new machine writes $b$, steps right, and immediately steps back without changing anything, arriving in state $r$ on the same cell — exactly the effect of the S move, using two steps instead of one. (A right move followed by a left move always returns to the same cell, so the left-end rule causes no trouble.) Halting is unchanged, so recognizers map to recognizers and deciders to deciders, with at most a factor-2 slowdown.

4. **Q:** Trace the $\{0^n1^n\}$ machine from the table above on input `0101`.  
   **Solution.** `q1 0101 ⊢ x q2 101` ($q_1$ crosses off the first 0). $q_2$ reads `1`: write `y`, move left: `⊢ q3 xy01`. $q_3$ reads `x`: move right: `⊢ x q1 y01`. $q_1$ reads `y` (no unmarked 0 directly after the x's), so it enters the checking state: `⊢ xy q4 01`. $q_4$ reads `0`, which has no transition, so the machine goes to $q_{\text{reject}}$: `0101` is rejected after 5 steps. The rejection is correct: after the first $0$ was matched, the remaining part `01` sits after a `y`, so the input is not of the form $0^*1^*$.

5. **Q:** A TM is in configuration `0110 q5 1001` and $\delta(q_5, 1) = (q_9, 0, \text{L})$. Give the next configuration. What would it be from `q5 1001` instead?  
   **Solution.** The head reads the `1` right after $q_5$. Using the rule "$ua\,q_i\,bv$ yields $u\,q_j\,acv$" with $u =$ `011`, $a =$ `0`, $b =$ `1`, $v =$ `001`, $c =$ `0`: the next configuration is `011 q9 0 0 001`, i.e. `011q900001`, and the tape now reads `01100001`. From `q5 1001` the head is on the leftmost cell; it writes `0` and tries to move left, which leaves it in place: `q9 0001`.

6. **Q:** Give an implementation-level decider for $\{w \in \{a, b\}^* \mid \#_a(w) = \#_b(w)\}$ and bound its running time.  
   **Solution.** $M$ = "On input $w$: (1) Mark the left end (for example, replace the first symbol by a marked version of itself, or shift the input one cell right and write a special symbol in cell 1). (2) Scan right from the left end for the first symbol that is not crossed off. If the scan reaches $\sqcup$, accept. (3) Cross that symbol off and remember whether it was $a$ or $b$. Continue right looking for an uncrossed symbol of the *other* letter; if $\sqcup$ is reached first, reject; otherwise cross it off. (4) Return to the left end and go to (2)." *Correctness:* each round removes one $a$ and one $b$, so the difference $\#_a - \#_b$ among uncrossed symbols never changes; the machine accepts exactly when everything is crossed off in pairs, i.e. when the difference was 0, and rejects when an unmatched letter remains. *Termination and time:* each round crosses off two symbols, so there are at most $n/2$ rounds of $O(n)$ steps: $O(n^2)$ in total. (A table-driven version of this machine was checked on all strings of length $\le 10$; its worst-case step counts grow quadratically, e.g. 112 steps at $n = 10$.)

7. **Q:** Describe a nondeterministic decider for $\text{COMP} = \{1^n \mid n \ge 4$ is composite$\}$ and estimate the cost of the deterministic simulation.  
   **Solution.** $N$ = "On input $1^n$: (1) Nondeterministically write a block $1^p$ with $2 \le p \le n$ on a second tape and a block $1^q$ with $2 \le q \le n$ on a third. (2) Deterministically check whether $p \cdot q = n$ (for each $1$ of the $p$-block, sweep across the $q$-block while advancing over the input; check that the input ends exactly when the $p$-block is used up). Accept if equal, otherwise reject." Every branch halts, because the guessed blocks have length at most $n$ and the check is a bounded loop, so $N$ is a decider; it accepts iff some factorisation $n = pq$ with $p, q \ge 2$ exists, i.e. iff $n$ is composite. Here the guessing phase has only about $n^2$ possible outcomes (pairs $p, q$), but in general the BFS simulation costs time exponential in the length of the branches; a deterministic decider for this particular language also exists directly (try all $p$ in turn).

8. **Q:** A 3-tape TM decides $L$ in time $t(n) = n \log_2 n$. What running time does the standard single-tape simulation give? What if the 3-tape machine were nondeterministic?  
   **Solution.** The single-tape simulation squares the running time: $O(t(n)^2) = O(n^2 \log^2 n)$ (since $t(n) \ge n$, the hypothesis of the bound holds). If the 3-tape machine were nondeterministic, first simulate it by a deterministic multitape machine using BFS, costing $2^{O(t(n))}$, and then convert to one tape, squaring this, which is still $2^{O(t(n))} = 2^{O(n \log n)}$.

9. **Q:** True or false, with a reason. (a) Every finite language is decidable. (b) If a TM halts on every input, its language is decidable. (c) If $L$ is recognizable, then $\overline{L}$ is recognizable. (d) A language enumerated by an enumerator that prints each string infinitely often is still recognizable. (e) Every decidable language is context-free.  
   **Solution.** (a) **True**: a finite language is regular, and a DFA is easily turned into a TM that always halts. (b) **True**: that TM is a decider for its own language. (c) **False**: $A_{\text{TM}}$ is recognizable but $\overline{A_{\text{TM}}}$ is not (Chapter 4). (d) **True**: the language enumerated is the set of strings printed, regardless of repetitions, and the enumerator-to-recognizer construction still works. (e) **False**: $\{a^nb^nc^n\}$ is decidable (cross off one of each letter per pass) but not context-free.

10. **Q:** Explain why $D_2 = \{\langle p \rangle \mid p(x, y)$ is an integer polynomial with an integer root$\}$ is Turing-recognizable, and why the order of the search matters.  
    **Solution.** Search the integer pairs in a sequence that reaches every pair after finitely many steps, for example by "shells": for $k = 0, 1, 2, \dots$ test all $(x, y)$ with $\max(|x|, |y|) = k$ (there are $8k$ of them for $k \ge 1$, and 1 for $k = 0$). Accept as soon as $p(x, y) = 0$. If a root $(x_0, y_0)$ exists, it lies in shell $k_0 = \max(|x_0|, |y_0|)$ and is tested after finitely many evaluations, so the machine accepts; otherwise it runs forever, which is allowed. A search of the form "for $x = 0, 1, -1, 2, -2, \dots$, then for each $x$ all $y$" never finishes the first value of $x$, so a root with a different $x$ would never be tested. This is the same dovetailing idea as in the enumerator proof.

11. **Q:** In the dovetailing schedule above, suppose $M$ instead takes $|w| + 1$ steps to accept any string that contains a `1` (and still loops otherwise). In which round is `01` first printed?  
    **Solution.** `01` is $s_5$ and $M$ needs $|01| + 1 = 3$ steps. In round $i$ the enumerator runs $s_1, \dots, s_i$ for $i$ steps each, so `01` is printed in the first round $i$ with $i \ge 5$ (so that $s_5$ is run at all) and $i \ge 3$ (enough steps): round $\max(5, 3) = 5$. In general $s_j$ with acceptance time $t$ is first printed in round $\max(j, t)$, exactly as in the proof of Theorem 3.21.
