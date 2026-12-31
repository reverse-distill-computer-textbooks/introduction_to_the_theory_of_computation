# Chapter 4 — Decidability

**Editions:** §4.1–4.2 in all three. The 1st and 2nd call §4.2 "The Halting Problem"; the 3rd calls it "Undecidability". **Code:** [Rust](../src/ch04.rs) · [Python](../python/ch04.py)

Which questions can a program always answer? Here you will see that nearly every question about finite automata is decidable, some questions about grammars are, and the most basic question about programs is not. After this chapter you should be able to give a decision procedure with a termination argument, and carry out a diagonalization proof.

## 4.1 Decidable languages

### Why phrase problems as languages

"Does this DFA accept this string?" becomes $A_{DFA} = \{\langle B, w\rangle : B \text{ is a DFA that accepts } w\}$. A decider for the language is exactly an algorithm for the question. The pattern of names: $A$ = acceptance, $E$ = emptiness, $EQ$ = equivalence, $ALL$ = accepts everything.

Every decider below starts by checking that the input is a well-formed encoding and rejecting otherwise.

### Regular languages

| Language | Method | Why it halts |
|---|---|---|
| $A_{DFA}$ (Thm 4.1) | run the DFA on $w$ | $\lvert w\rvert$ steps |
| $A_{NFA}$ (4.2), $A_{REX}$ (4.3) | convert to a DFA, reuse the above | conversions are finite |
| $E_{DFA}$ (4.4) | is any accept state reachable from the start? | each state marked once |
| $EQ_{DFA}$ (4.5) | build the DFA for the **symmetric difference** and test emptiness | product has $\lvert Q_1\rvert\lvert Q_2\rvert$ states |

$$L(C) = (L(A) \cap \overline{L(B)}) \cup (\overline{L(A)} \cap L(B))$$

$L(C)$ is empty iff $A$ and $B$ agree on everything. A breadth-first search of the product also returns a **shortest counterexample**, which is what you want when comparing two implementations:

```python
from collections import deque

def difference(d1, f1, d2, f2, alphabet="01"):
    """Shortest string on which two DFAs (start state 0) disagree, or None."""
    queue, seen = deque([(0, 0, "")]), {(0, 0)}
    while queue:
        p, q, w = queue.popleft()
        if (p in f1) != (q in f2):
            return w
        for a in alphabet:
            pair = (d1[p][a], d2[q][a])
            if pair not in seen:
                seen.add(pair)
                queue.append((*pair, w + a))
    return None

even = {0: {"0": 0, "1": 1}, 1: {"0": 1, "1": 0}}
mod4 = {i: {"0": i, "1": (i + 1) % 4} for i in range(4)}
assert difference(even, {0}, mod4, {0, 2}) is None
assert difference(even, {0}, mod4, {0}) == "11"
```

This is stronger than testing: it decides equality over infinitely many strings. The same idea underlies model checking.

### Context-free languages

- $A_{CFG}$ (Theorem 4.7): trying all derivations may never stop when $w$ is not generated, because of $\varepsilon$- and unit rules. Convert to CNF; then only derivations of length $2n-1$ (length 1 for $\varepsilon$) exist. Or run CYK.
- $E_{CFG}$ (4.8): mark terminals; mark a variable when some rule of it has only marked symbols (an $\varepsilon$-rule counts); repeat until nothing changes; accept if the start is unmarked.
- **Every CFL is decidable** (4.9): hard-wire its grammar into the $A_{CFG}$ decider. Do not simulate its PDA, which may loop.

```python
def productive(rules):
    marked, changed = set(), True
    while changed:
        changed = False
        for head, body in rules:
            if head not in marked and all(x.islower() or x in marked for x in body):
                marked.add(head)
                changed = True
    return marked

rules = [("S", "AB"), ("A", "a"), ("B", "bB"), ("C", "")]
assert productive(rules) == {"A", "C"}          # S needs B, which never terminates
assert productive(rules + [("B", "C")]) == {"A", "B", "C", "S"}
```

"Repeat until nothing changes, over a finite set" is the standard halting argument.

What is **missing**: $EQ_{CFG}$. CFLs are not closed under intersection or complement, so the symmetric-difference trick is unavailable, and Chapter 5 shows no other trick exists.

The hierarchy: regular ⊂ context-free ⊂ decidable ⊂ recognizable ⊂ all languages. Every inclusion is strict.

## 4.2 Undecidability

### The acceptance problem

$$A_{TM} = \{\langle M, w\rangle : M \text{ is a TM that accepts } w\}$$

It is **recognizable**: a **universal machine** $U$ simulates $M$ on $w$. That one machine can run any other from its description is the idea behind interpreters and virtual machines. But $U$ loops when $M$ loops. The question is whether something smarter can detect that.

Why it matters: this is the form of "does this program ever return true on this input?". If it cannot be decided, neither can most questions about program behavior.

### Diagonalization

Cantor's method compares infinite sizes: two sets have the same size if there is a correspondence between them. A set is **countable** if finite or in correspondence with $\mathbb{N}$.

- The rationals are countable (list the fractions diagonal by diagonal).
- The reals are **not** (Theorem 4.17): given any list, build a number whose $n$-th digit differs from the $n$-th digit of the $n$-th number. Avoid 0 and 9 to sidestep $0.999\ldots = 1$.

**Consequence (Corollary 4.18): some languages are not recognizable.** There are countably many TMs, since each is a finite string. There are uncountably many languages, since each is an infinite bit sequence saying which strings belong. So almost all languages have no recognizer at all.

### $A_{TM}$ is undecidable (Theorem 4.11)

Suppose $H$ decides it: $H(\langle M, w\rangle)$ accepts iff $M$ accepts $w$, otherwise rejects. Build

$D$ = on input $\langle M\rangle$: run $H(\langle M, \langle M\rangle\rangle)$ and answer **the opposite**.

Now run $D$ on $\langle D\rangle$. $D$ accepts $\langle D\rangle$ exactly when $H$ says $D$ does **not** accept $\langle D\rangle$. Contradiction, so $H$ does not exist. It is diagonalization: in the table of "machine $i$ on description $j$", $D$ is built to disagree with every row on the diagonal, including its own.

The same argument against a claimed halting checker, in code:

```python
def make_contrary(halts):
    def contrary():
        if halts(contrary):
            while True:
                pass
        return "halted"
    return contrary

# A checker that answers "no" is wrong, because contrary then halts.
says_no = lambda f: False
assert make_contrary(says_no)() == "halted"
# A checker that answers "yes" is wrong too: contrary would loop forever.
```

Any checker, however clever, is defeated by the program built from it. What you **can** have:

| Compromise | Example |
|---|---|
| answer "unknown" sometimes | static analyzers, type checkers |
| restrict the language so everything halts | non-recursive SQL, total languages |
| bound the steps | gas limits, timeouts |
| require the programmer to supply a proof | termination measures in verifiers |

Note that "halts within $k$ steps" **is** decidable: just run it.

### A language that is not even recognizable

A language is **co-recognizable** if its complement is recognizable.

**Theorem 4.22:** $L$ is decidable iff it is both recognizable and co-recognizable.

(⇒) Deciders give both. (⇐) Run a recognizer for $L$ and one for $\overline{L}$ **in parallel**, step by step. Every string is in one of the two, so one of them accepts eventually.

**Corollary 4.23:** $\overline{A_{TM}}$ is not recognizable; otherwise $A_{TM}$ would be decidable.

| | recognizable | co-recognizable |
|---|---|---|
| decidable languages | yes | yes |
| $A_{TM}$ | yes | no |
| $\overline{A_{TM}}$ | no | yes |
| harder ones, e.g. $EQ_{TM}$ | no | no |

Recognizable means "yes-answers have finite evidence". Ask of any question: what would convince me the answer is yes? A halting run proves acceptance. No finite observation proves a loop in general.

### Experiments to run with your AI

Predict first.

1. *"Give me two regexes that look equivalent and write the product-automaton check that finds the shortest difference."* Predict the counterexample.
2. *"Write `halts(program_source)` that works for any Python program."* Predict whether the AI refuses, gives a heuristic, or claims success. Then ask it to run its function on the contrary program.
3. *"Enumerate 8 bit strings and apply the diagonal construction."* Predict the result, then ask why adding it to the list does not finish the job.
4. *"List which of these are decidable: program halts in 1000 steps; program ever halts; program is longer than 100 lines; program prints 'hello'."* Decide first.

## Exam practice and answers

**1. Show $INFINITE_{DFA}$ (the DFA accepts infinitely many strings) is decidable.**
It is infinite iff some cycle is reachable from the start and can reach an accept state. With $p$ states, equivalently it accepts a string of length in $[p, 2p)$; test these finitely many.

**2. Show $\{\langle G\rangle : G$ generates some string in $1^*\}$ is decidable.**
$L(G) \cap 1^*$ is context-free. Construct its grammar (PDA × DFA) and apply $E_{CFG}$; accept iff nonempty.

**3. What is wrong with deciding $A_{TM}$ by "run $M$ on $w$; if it takes too long, reject"?**
There is no computable bound "too long". For any computable bound some machine accepts later.

**4. $L$ and $\overline{L}$ are both recognizable. Give the decider, and say why sequential execution fails.**
Alternate steps of both. Sequentially, the first may loop on a string that only the second accepts.

**5. Is there an undecidable language over the alphabet $\{1\}$?**
Yes. There are uncountably many unary languages and only countably many TMs.

**6. In the diagonal proof, could $D$ simulate $M$ on $\langle M\rangle$ instead of calling $H$?**
Then $D$ would loop when $M$ loops and could not reverse the answer. The hypothesis "H is a decider" is exactly what lets $D$ flip it.

**7. Is the set of all infinite binary sequences that are printed by some program countable?**
Yes: at most one sequence per program. So most sequences cannot be printed by any program. Diagonalizing over the list of printing programs does not yield a program, because one cannot decide which programs print infinitely many digits.

**Questions to ask when reviewing AI claims:** Is it promising a yes/no answer about arbitrary program behavior? Where is the step bound, and what is reported when it is hit? Is "no evidence found" being reported as "no"?
