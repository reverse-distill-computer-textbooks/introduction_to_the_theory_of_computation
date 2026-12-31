# Chapter 5 — Reducibility

**Editions:** §5.1–5.3 in all three. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch05.rs) · [Python](../python/ch05.py)

Diagonalization was hard work. A **reduction** reuses it: "if I could solve $B$, I could solve $A$; nobody can solve $A$; so nobody can solve $B$." After this chapter you should be able to prove a property of programs undecidable, and recognize in seconds that a requested analysis tool cannot exist.

## 5.1 Undecidable problems from language theory

### The direction

To prove $B$ undecidable, assume a decider for $B$ and **use it to decide a known undecidable $A$**. The reduction goes from the known hard problem to the new one. Solving $A$'s instances with $B$'s solver shows $B$ is at least as hard. The other direction (using $A$ to solve $B$) shows nothing about hardness.

### The halting problem (Theorem 5.1)

$HALT_{TM} = \{\langle M, w\rangle : M \text{ halts on } w\}$. Given a decider $R$, decide $A_{TM}$: run $R$; if $M$ does not halt, reject; otherwise simulate $M$ on $w$, now safely, and copy its answer.

### The wrapper pattern

Most proofs write the **source code of a new program** that hides $M$ and $w$ inside. The new program is only written, never run.

**$E_{TM}$, is the language empty? (Theorem 5.2)** Given $\langle M,w\rangle$, write

$M_1$ = on input $x$: if $x \ne w$, reject; else run $M$ on $w$ and accept if it does.

$L(M_1)$ is $\{w\}$ if $M$ accepts $w$, else empty. A decider for $E_{TM}$ applied to $\langle M_1\rangle$ therefore decides $A_{TM}$ (with the answer flipped). Impossible.

```python
def wrap(M, w):
    def M1(x):
        return x == w and M(w)
    return M1

calls = []
def M(w):
    calls.append(w)
    return w == "ok"

M1 = wrap(M, "ok")
assert calls == []                      # building M1 runs nothing
assert M1("no") is False and calls == []
assert M1("ok") is True
```

The separation between **constructing** and **running** is what most wrong answers miss. The function that builds $M_1$ must always halt; $M_1$ itself may loop.

**$REGULAR_{TM}$ (Theorem 5.3).** Write $M_2$ = on input $x$: if $x$ has the form $0^n1^n$, accept; else run $M$ on $w$ and accept if it does. Then $L(M_2)$ is $\Sigma^*$ (regular) if $M$ accepts $w$, else $\{0^n1^n\}$ (not regular).

**$EQ_{TM}$ (Theorem 5.4).** Reduce from $E_{TM}$: compare $M$ with a fixed machine that rejects everything.

### Rice's theorem

In the body of the 1st edition as a problem, with a worked solution in the 2nd and 3rd (Problem 5.28 in the 3rd).

**Every nontrivial property of the language a TM recognizes is undecidable.** A property $P$ (a set of TM descriptions) must be:

1. **semantic:** $L(M_1) = L(M_2)$ implies both or neither are in $P$;
2. **nontrivial:** some TM has it and some does not.

Proof: suppose the empty language does not have $P$ (otherwise use $\overline{P}$), and let $T$ have $P$. Given $\langle M, w\rangle$ write $M'$ = on $x$: run $M$ on $w$; if it accepts, run $T$ on $x$. Then $L(M')$ is $L(T)$ or $\emptyset$, so deciding $P$ for $M'$ decides $A_{TM}$.

| Question | Rice applies? | Decidable? |
|---|---|---|
| is $L(M)$ finite / regular / empty / does it contain $\varepsilon$ | yes | no |
| does $M$ have more than 5 states | no, about the machine | yes |
| does $M$ halt on $\varepsilon$ within 100 steps | no | yes |
| does $M$ ever enter state $q_5$ on $\varepsilon$ | no | still **no**, by a direct reduction |
| is $L(M)$ recognizable | trivial (always true) | yes |

"Rice does not apply" never means "decidable".

### Reductions via computation histories

Some problems are not about TMs, so the wrapper has nothing to hide inside. Instead, encode an entire run as a string. An **accepting computation history** is $\#C_1\#C_2\#\dots\#C_l\#$ where $C_1$ is the start configuration, each $C_{i+1}$ follows from $C_i$, and $C_l$ accepts. $M$ accepts $w$ iff such a string exists, and **checking** a given string needs only local comparisons.

A **linear bounded automaton (LBA)** is a TM confined to the cells of its input.

- $A_{LBA}$ is **decidable** (Theorem 5.9): with $q$ states, $g$ tape symbols and length $n$ there are $qng^n$ configurations; running longer means a loop.
- $E_{LBA}$ is **undecidable** (5.10): an LBA can check that its input is an accepting history of $M$ on $w$. Its language is empty iff $M$ does not accept $w$.

The difference: $A_{LBA}$ fixes the input, so memory is bounded. $E_{LBA}$ asks about **all** inputs.

- $ALL_{CFG}$ is **undecidable** (5.13): build a PDA that accepts every string that is **not** an accepting history, by guessing where the flaw is (bad start, bad end, or one bad step). To compare $C_i$ with $C_{i+1}$ on a stack, write every other configuration reversed. It accepts everything iff no accepting history exists. Hence $EQ_{CFG}$ is undecidable too.

A PDA can find **one** error but cannot verify **all** steps, which is why the construction is about non-histories.

## 5.2 A simple undecidable problem

### Post Correspondence Problem

Given tiles, each with a top and bottom string, is there a nonempty sequence (repeats allowed) whose tops and bottoms spell the same string? It mentions no machines at all, which makes it a convenient source for reductions about grammars and other combinatorial questions (ambiguity of a CFG is one).

```python
from collections import deque

def pcp(tiles, max_length):
    """Shortest matching index sequence up to max_length, else None."""
    queue = deque([("", "", [])])
    while queue:
        top, bottom, used = queue.popleft()
        for i, (a, b) in enumerate(tiles):
            t, s = top + a, bottom + b
            if t == s:
                return used + [i]
            if len(used) + 1 < max_length and (t.startswith(s) or s.startswith(t)):
                queue.append((t, s, used + [i]))
    return None

tiles = [("b", "ca"), ("a", "ab"), ("ca", "a"), ("abc", "c")]
assert pcp(tiles, 8) == [1, 0, 2, 1, 3]
assert pcp([("abc", "ab"), ("ca", "a")], 12) is None     # tops are always longer
```

**Undecidable (Theorem 5.15).** Idea: the tiles force the bottom string to run exactly one configuration ahead of the top. The start tile puts $\#q_0w\#$ on the bottom. Transition tiles let the top copy a configuration while the bottom writes its successor. Once the bottom reaches the accept state, extra tiles absorb symbols until the top catches up. So a match exists iff $M$ accepts $w$. The technical wrinkle: a match must be forced to begin with the start tile, done by first solving a modified version (MPCP) and then interleaving a marker symbol.

The bounded search above can only say "no match **up to** this length". PCP is recognizable, not decidable.

## 5.3 Mapping reducibility

### Why a more precise notion

"Use a solver for $B$" allowed flipping its answer, which hides whether $B$ is recognizable. A **mapping reduction** $A \le_m B$ is a **computable function** $f$ (a TM that halts on every input) with
$$w \in A \iff f(w) \in B.$$
It translates the question and returns $B$'s answer unchanged, like compiling one problem into another.

| If $A \le_m B$ and | then |
|---|---|
| $B$ decidable | $A$ decidable (Thm 5.22) |
| $A$ undecidable | $B$ undecidable (5.23) |
| $B$ recognizable | $A$ recognizable (5.28) |
| $A$ not recognizable | $B$ not recognizable (5.29) |

Also $A \le_m B$ iff $\overline{A} \le_m \overline{B}$, by the same $f$.

So to show $B$ is **not recognizable**, show $\overline{A_{TM}} \le_m B$, equivalently $A_{TM} \le_m \overline{B}$.

- $A_{TM} \le_m HALT_{TM}$: change $M$ so that wherever it would reject, it loops.
- The $E_{TM}$ construction gives $A_{TM} \le_m \overline{E_{TM}}$. There is **no** mapping reduction from $A_{TM}$ to $E_{TM}$: it would make $\overline{A_{TM}}$ recognizable, since $\overline{E_{TM}}$ is.
- **$EQ_{TM}$ is neither recognizable nor co-recognizable** (Theorem 5.30). Given $\langle M,w\rangle$, let $R$ reject everything, $T$ accept everything, and $S$ accept everything exactly when $M$ accepts $w$. Then $A_{TM} \le_m \overline{EQ_{TM}}$ via $\langle R, S\rangle$, and $A_{TM} \le_m EQ_{TM}$ via $\langle T, S\rangle$.

In practice this says: no tool can confirm that two arbitrary programs are equivalent, and none can confirm that they differ in general. Testing finds differences only when some input gives two finished, different outputs.

### Experiments to run with your AI

Predict first.

1. *"Prove that 'this program never accesses the network' is undecidable, using a wrapper function."* Predict the wrapper.
2. *"Give a reduction from HALT to A_TM and one in the wrong direction, then explain which proves HALT undecidable."*
3. *"Find the shortest match for tiles [(1,111),(10111,10),(10,0)]."* Predict its length.
4. *"I want a linter that finds all dead code exactly. Design it."* Predict what the AI trades away.

## Exam practice and answers

**1. Prove $\{\langle M\rangle : M$ accepts at least two strings$\}$ is undecidable. Is it recognizable?**
Semantic and nontrivial, so Rice. It is recognizable: dovetail $M$ over all strings and accept after two accepts.

**2. Show $E_{TM}$ is not recognizable.**
$\overline{E_{TM}}$ is recognizable (dovetail). If $E_{TM}$ were too, $E_{TM}$ would be decidable, contradicting Theorem 5.2.

**3. Is $\{\langle M\rangle : M$ ever moves left on input $\varepsilon\}$ decidable?**
Yes. Simulate. While it moves only right it reads only blanks, so after more steps than there are states, a state repeats and it will move right forever.

**4. A proof says: "Given a decider for $A_{TM}$, we decide $B$. So $B$ is undecidable." Comment.**
Backwards. It shows only that $B$ is no harder than $A_{TM}$.

**5. Does $A \le_m B$ with $B$ regular imply $A$ regular?**
No. $\{0^n1^n\} \le_m \{1\}$: the reduction decides membership itself and outputs `1` or `0`. A reduction may be far more powerful than the target.

**6. Show that "does this CFG generate every string" being undecidable implies $EQ_{CFG}$ is.**
Fix a grammar $G_0$ for $\Sigma^*$; map $G$ to $\langle G, G_0\rangle$.

**7. Why is $A_{LBA}$ decidable but $A_{TM}$ not?**
An LBA on $w$ has finitely many configurations, so loops are detectable. A TM can use ever more tape.

**Questions to ask when reviewing an AI-written reduction:** Which known problem is the source? Is the translating function total? Are both directions of the "iff" argued? Is the target's answer flipped (not allowed for $\le_m$)?
