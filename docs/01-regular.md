# Chapter 1 — Regular Languages

**Editions:** 1st, 2nd and 3rd (§1.1–1.4). Theorem numbers below are the 3rd edition's. **Code:** [Rust](../src/ch01.rs) · [Python](../python/ch01.py)

A program with a fixed amount of memory, however long its input, can only be in finitely many situations. This chapter is about what such programs can and cannot do. They are everywhere: tokenizers, protocol handlers, UI state, hardware controllers. They are also the one model where nearly every question is decidable and every machine can be minimized automatically. After this chapter you should be able to say whether a problem fits in finite memory, build the machine, and prove it when it does not.

## 1.1 Finite automata

### The problem and the definition

A door controller, a traffic light or a lexer needs to react to a stream without storing it. A **deterministic finite automaton (DFA)** is a 5-tuple $(Q, \Sigma, \delta, q_0, F)$: states, alphabet, transition function $\delta : Q \times \Sigma \to Q$, start state, and set of accept states.

$\delta$ is **total**: every state has exactly one arrow for every symbol. Forgetting the "dead" state is the most common mistake, and it silently breaks complementing later.

$M$ **accepts** $w = w_1 \dots w_n$ if the states $r_0 = q_0$, $r_{i+1} = \delta(r_i, w_{i+1})$ end with $r_n \in F$. $L(M)$ is the set of accepted strings; a language is **regular** if some DFA recognizes it. A machine recognizes exactly one language, though it may accept many strings.

### Designing a DFA

Ask: **what must I remember about what I have read, to finish correctly?** Make one state per answer. Never "the whole string".

For "contains `001`", remember how much of `001` the input currently ends with: nothing, `0`, `00`, or "already seen".

```python
delta = {  # state: (on '0', on '1')
    "none": ("0", "none"),
    "0":    ("00", "none"),
    "00":   ("00", "seen"),     # a third 0 still ends in 00
    "seen": ("seen", "seen"),
}
def accepts(w):
    state = "none"
    for symbol in w:
        state = delta[state][int(symbol)]
    return state == "seen"

from itertools import product
for n in range(10):
    for bits in product("01", repeat=n):
        w = "".join(bits)
        assert accepts(w) == ("001" in w)
```

**How to prove it correct:** write one sentence per state saying which strings lead there (the **invariant**), then check by induction that every arrow preserves it. The exhaustive test above checks short strings; the invariant covers all of them.

### Regular operations and closure

For languages $A, B$: **union** $A \cup B$; **concatenation** $A \circ B = \{xy : x \in A, y \in B\}$; **star** $A^* = \{x_1 \dots x_k : k \ge 0, x_i \in A\}$, which always contains $\varepsilon$.

A class is **closed** under an operation if applying it to members gives a member. Closure is practical: it lets you build a recognizer from smaller tested ones, and it is a proof tool in §1.4.

**Union (Theorem 1.25), the product construction.** You cannot run $M_1$ and then rewind for $M_2$: the input is read once. So run both at once. States are pairs, $\delta((r_1,r_2),a) = (\delta_1(r_1,a), \delta_2(r_2,a))$, start $(q_1,q_2)$, and:

| Language | Accept the pair when |
|---|---|
| $A \cup B$ | $r_1 \in F_1$ **or** $r_2 \in F_2$ |
| $A \cap B$ | $r_1 \in F_1$ **and** $r_2 \in F_2$ |
| $A - B$ | $r_1 \in F_1$ and $r_2 \notin F_2$ |

The invariant: after any prefix, the pair holds the states each machine would be in.

**Complement:** swap accept and non-accept states. Correct only for a DFA with total $\delta$. **Cost** of products: $|Q_1| \cdot |Q_2|$ states, so combining many conditions multiplies.

Concatenation is harder: where does $x$ end and $y$ begin? A DFA cannot go back and try another split. That problem motivates the next section.

## 1.2 Nondeterminism

### Why allow guessing

A **nondeterministic finite automaton (NFA)** may have zero, one or many arrows per symbol, and **$\varepsilon$-arrows** taken without reading. It accepts if **some** path through it ends in an accept state. No real machine guesses; nondeterminism is a way to **specify**. "Somewhere the third symbol from the end is 1" is one line as an NFA and eight states as a DFA.

Think of it as running all choices in parallel: keep the set of states you could be in.

Formally $\delta : Q \times \Sigma_\varepsilon \to \mathcal{P}(Q)$, where $\Sigma_\varepsilon = \Sigma \cup \{\varepsilon\}$. A branch with no arrow dies; the others continue.

### Every NFA has an equivalent DFA (Theorem 1.39)

The set of possible states is a finite amount of information, so a DFA can store it. This is the **subset construction**.

1. $E(R)$, the **ε-closure**: states reachable from $R$ by zero or more $\varepsilon$-arrows.
2. DFA states: subsets of $Q$. Start: $E(\{q_0\})$.
3. $\delta'(R, a) = E\big(\bigcup_{r \in R} \delta(r, a)\big)$.
4. Accept $R$ if it contains **at least one** NFA accept state.
5. $\emptyset$ is a real state: the dead state.

Invariant: after reading a prefix, the DFA state is exactly the set of NFA states reachable on that prefix. Induction on prefix length proves it.

Worked example, with an $\varepsilon$-cycle. States 1, 2, 3; arrows $1 \xrightarrow{\varepsilon} 2$, $2 \xrightarrow{\varepsilon} 1$, $2 \xrightarrow{a} 3$, $3 \xrightarrow{b} 1$; start 1, accept 2. Then $E(\{1\}) = \{1,2\}$, which already accepts $\varepsilon$.

| DFA state | on a | on b | accept |
|---|---|---|---|
| {1,2} (start) | {3} | ∅ | yes |
| {3} | ∅ | {1,2} | no |
| ∅ | ∅ | ∅ | no |

The language is $(ab)^*$. Only 3 of the 8 subsets are reachable, so **build from the start state outward** instead of listing all subsets.

**Cost.** Up to $2^n$ states, and the bound is reached:

```python
def subsets(n):
    """NFA for 'the n-th symbol from the end is 1'; return the reachable DFA states."""
    def step(states, a):
        out = set()
        for q in states:
            if q == 0:
                out.add(0)
                if a == "1":
                    out.add(1)
            elif q < n:
                out.add(q + 1)
        return frozenset(out)
    start = frozenset({0})
    seen, work = {start}, [start]
    while work:
        r = work.pop()
        for a in "01":
            t = step(r, a)
            if t not in seen:
                seen.add(t)
                work.append(t)
    return len(seen)

assert [subsets(n) for n in (1, 3, 6, 10)] == [2, 8, 64, 1024]
```

**When to use which:** write an NFA (or regex) to describe; run a DFA when speed must be predictable; simulate the NFA with a state set when the DFA would explode. Real regex engines choose among exactly these.

### Closure under the regular operations (Theorems 1.45, 1.47, 1.49)

With guessing, all three become drawings.

- **Union:** a new start state with $\varepsilon$-arrows to both old starts.
- **Concatenation:** $\varepsilon$-arrows from each accept state of $N_1$ to the start of $N_2$; only $N_2$'s accept states remain accepting. The NFA guesses the split.
- **Star:** a **new accepting start state** with an $\varepsilon$-arrow to the old start, and $\varepsilon$-arrows from old accept states back to the old start.

Why the new start state? Simply making the old start accepting is wrong: if paths return to it midway through a word, the machine now accepts partial words. For example, a machine for "a followed by b" that loops back to its start on `c` would suddenly accept `ac`-shaped prefixes.

## 1.3 Regular expressions

### The definition

$R$ is a regular expression if it is $a \in \Sigma$, $\varepsilon$, $\emptyset$, or $(R_1 \cup R_2)$, $(R_1 \circ R_2)$, $(R_1^*)$. Precedence: star, then concatenation, then union. $R^+$ means $RR^*$.

Identities worth knowing: $R \cup \emptyset = R$, $R \circ \varepsilon = R$, but $R \cup \varepsilon$ may differ from $R$, and $R \circ \emptyset = \emptyset$.

### Equivalence with automata (Theorem 1.54)

A language is regular **iff** a regular expression describes it. So the readable notation and the executable machine are the same power.

**Regex → NFA** (Lemma 1.55): follow the definition, building each case with the constructions above. This is how a regex engine compiles a pattern.

**DFA → regex** (Lemma 1.60) by **state elimination**:

1. Add a new start with an $\varepsilon$-arrow to the old start, and one new accept state with $\varepsilon$-arrows from all old accept states. Arrows now carry regular expressions (a GNFA); a missing arrow is $\emptyset$.
2. Rip out any original state $r$. For every remaining pair $(i, j)$:
 $$R'_{ij} = R_{ij} \cup R_{ir}\,(R_{rr})^*\,R_{rj}$$
 The new label covers the old direct route, or the detour: go to $r$, loop any number of times, leave.
3. When only the new start and accept remain, the label between them is the answer.

Example: two states for "odd number of 1s", $A$ (start) and $B$ (accept); `0` loops on both, `1` swaps them. Rip $A$: start→$B$ becomes $0^*1$, and $B$→$B$ becomes $0 \cup 1\,0^*1$. Rip $B$: the result is $0^*1\,(0 \cup 10^*1)^*$.

```python
import re
from itertools import product
pattern = re.compile(r"0*1(0|10*1)*")
for n in range(11):
    for bits in product("01", repeat=n):
        w = "".join(bits)
        assert bool(pattern.fullmatch(w)) == (w.count("1") % 2 == 1)
```

Elimination order changes how long the expression is, never what it means. Results grow quickly, so convert back to text only when a human needs to read it.

**Practical warning.** Programming "regex" is more than this. Backreferences such as `^(a*)b\1$` recognize nonregular languages, and backtracking engines can take exponential time on patterns like `(a|a)*b`. If input is untrusted, ask for an engine based on automata (RE2, Rust's `regex`).

## 1.4 Nonregular languages

### The problem

$B = \{0^n 1^n : n \ge 0\}$ seems to need a counter with no upper limit. "Seems" is not a proof: $\{w : w$ has equally many `01` and `10` substrings$\}$ also seems to need counting, but is regular (it just says the first and last symbols agree).

### The pumping lemma (Theorem 1.70)

If $A$ is regular, there is a **pumping length** $p$ such that every $s \in A$ with $|s| \ge p$ splits as $s = xyz$ with:

1. $xy^iz \in A$ for every $i \ge 0$,
2. $|y| > 0$,
3. $|xy| \le p$.

**Why:** let $p$ be the number of states. Reading $p$ symbols visits $p+1$ states, so one repeats (pigeonhole). The part between the two visits is a loop, $y$, which can be taken zero or many times.

**Using it** is a game against an opponent who claims $A$ is regular:

| Move | Who | Note |
|---|---|---|
| choose $p$ | opponent | you may not assume a value |
| choose $s \in A$, $\lvert s\rvert \ge p$ | you | the clever step |
| split $s = xyz$ | opponent | you must beat **every** legal split |
| choose $i$ | you | often 0 or 2 |

**Example 1:** $B = \{0^n1^n\}$. Take $s = 0^p1^p$. Since $|xy| \le p$, $y$ is all 0s. Then $xy^2z$ has more 0s than 1s. So $B$ is not regular.

**Example 2:** $F = \{ww\}$. Take $s = 0^p10^p1$. $y$ is inside the first 0-block, so pumping unbalances the halves. Choosing $s = 0^p0^p$ fails: the opponent takes $y = 00$ and every pumped string is still in $F$.

**Example 3:** $\{1^{n^2}\}$. Take $s = 1^{p^2}$. Then $p^2 < |xy^2z| \le p^2 + p < (p+1)^2$, between consecutive squares.

**Example 4 (pump down):** $\{0^i1^j : i > j\}$. Take $s = 0^{p+1}1^p$. Pumping up only helps; $i = 0$ removes a 0 and breaks it.

**Closure is often shorter.** If $C = \{w : \text{equal 0s and 1s}\}$ were regular, then $C \cap 0^*1^* = B$ would be regular. It is not, so neither is $C$.

**What the lemma cannot do.** It is a necessary condition only. Some nonregular languages can be pumped. Never write "it pumps, so it is regular".

### Myhill–Nerode: the exact test

Developed in the 2nd and 3rd editions' solved problems, and worth knowing because it always works. Strings $x, y$ are **distinguishable** by $L$ if some suffix $z$ puts exactly one of $xz, yz$ in $L$.

**Theorem:** $L$ is regular iff there are finitely many classes of mutually indistinguishable strings, and that number is the size of the **smallest DFA**.

- Lower bound: two distinguishable strings must lead to different states, otherwise their futures would be identical.
- Upper bound: use the classes as states, with $\delta([x], a) = [xa]$.

For $B$: the strings $0, 00, 000, \dots$ are pairwise distinguishable ($0^i$ and $0^j$ are separated by $1^i$). Infinitely many, so not regular.

For design: **minimization** merges states that no suffix can tell apart. Start with the split accept / non-accept and keep refining.

```python
def minimize(states, delta, accept, alphabet="01"):
    block = {q: int(q in accept) for q in states}
    while True:
        signature = {q: (block[q], *(block[delta[q][a]] for a in alphabet)) for q in states}
        ids = {}
        new = {q: ids.setdefault(signature[q], len(ids)) for q in states}
        if len(ids) == len(set(block.values())):
            return len(ids)
        block = new

# Counts 1s modulo 6 but only asks "is the count even?": 6 states collapse to 2.
delta = {q: {"0": q, "1": (q + 1) % 6} for q in range(6)}
assert minimize(range(6), delta, {0, 2, 4}) == 2
```

### Which tool

| Goal | Use |
|---|---|
| show regular | give a DFA, NFA or regex, or use closure |
| show nonregular quickly | closure with a known nonregular language, else pumping |
| the language passes pumping, or you need the state count | Myhill–Nerode |

### Experiments to run with your AI

Predict first.

1. *"Give me a DFA for binary numbers divisible by 5, read most significant bit first, and test it exhaustively to 4096."* Predict the number of states and what each remembers.
2. *"Build the DFA for 'the 12th symbol from the end is 1' and report its size; then time the NFA state-set simulation on the same input."* Predict both sizes and which is faster.
3. *"Time Python's `re` and an automaton-based engine on `(a|a)*b` against `'a'*n` for n = 10 to 26."* Predict the shape of each curve.
4. *"Write a pumping lemma proof that $\{ww\}$ is not regular using $s = 0^p0^p$."* It cannot be done. See whether the AI notices or produces a convincing false proof.

## Exam practice and answers

**1. Is $\{w : |w| \text{ is divisible by 2 or 3}\}$ regular? How many states are needed?**
Yes: count length modulo 6, accept residues 0, 2, 3, 4. Six states are necessary because lengths 0–5 are pairwise distinguishable by a suitable suffix length.

**2. An NFA's accept states are flipped. Does it recognize the complement?**
No. A string with one accepting and one rejecting branch is accepted both before and after. Determinize first.

**3. Prove regular languages are closed under reversal.**
Reverse every arrow of a DFA, make a new start with $\varepsilon$-arrows to the old accept states, and make the old start accepting. An accepting path for $w$ read backwards is a path for $w^{\mathcal{R}}$, and conversely. The result is an NFA, which suffices.

**4. Is $\{1^ky : y \in \{0,1\}^*, y \text{ contains at least } k \text{ 1s}, k \ge 1\}$ regular? And with "at most"?**
"At least" is regular: it is $1(0 \cup 1)^*1(0\cup1)^*$, because choosing $k = 1$ is always the easiest choice. "At most" is not: take $s = 1^p0^p1^p$; pumping down leaves a leading run shorter than $p$ followed by 0s, so $k$ is smaller than the $p$ ones that follow.

**5. A student writes: "take $p = 3$ ...". What is wrong?**
The opponent chooses $p$. The argument must work for every $p$.

**6. What is the smallest DFA size for "third symbol from the end is 1"?**
8. The eight strings of length 3 are pairwise distinguishable: if they differ at position $j$, append $j-1$ symbols to move that position to third from the end.

**Questions to ask when reviewing AI-written code:** Is this input really regular, or is someone parsing nesting with a regex? Can the pattern backtrack exponentially on hostile input? Does the state machine handle every (state, event) pair? Is there a test that enumerates short inputs against a plain reference?
