# Chapter 3 — The Church–Turing Thesis

**Editions:** §3.1–3.3 in all three. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch03.rs) · [Python](../python/ch03.py)

To prove that **no program** can solve a problem, we need a definition of "program" that is exact and simple, yet as powerful as any real computer. The Turing machine is that definition. After this chapter you should be able to distinguish "answers yes correctly" from "always answers", argue that two models have the same power, and describe algorithms at the right level of detail.

## 3.1 Turing machines

### Why a new model

A DFA cannot count, and a PDA cannot read its stack without destroying it. A **Turing machine (TM)** has a tape it can read **and write**, a head that moves **both ways**, and unlimited room. It is $(Q, \Sigma, \Gamma, \delta, q_0, q_{accept}, q_{reject})$ with blank $\sqcup \in \Gamma - \Sigma$ and
$$\delta : Q \times \Gamma \to Q \times \Gamma \times \{L, R\},$$
with $q_{accept} \ne q_{reject}$. The tape has a left end (moving left there leaves the head in place). Accept and reject act **immediately**, without needing to read all input.

A **configuration** $u\,q\,v$ means: tape $uv$, state $q$, head on the first symbol of $v$. It is the complete snapshot of a computation. The start is $q_0w$. Configurations reappear in the proofs of Chapters 5, 7, 8 and 9, so learn the notation now.

### Three outcomes

On input $w$ a TM **accepts**, **rejects**, or **loops** (runs forever).

| Term | Requirement | Also called |
|---|---|---|
| **Turing-recognizable** | accepts exactly the strings in $L$; may loop on others | recursively enumerable |
| **decidable** | some TM recognizes $L$ and **halts on every input** (a **decider**) | recursive |

This distinction is the heart of Part Two. With a mere recognizer, silence means nothing: "still running" could become "yes" at any moment. A test harness with a timeout does not turn a recognizer into a decider; it gives a third answer, "don't know".

### An example machine

$\{0^{2^n}\}$: repeatedly cross off every second 0. If exactly one 0 is left, accept; if an odd number above one, reject. Halving works exactly when the count is a power of two.

```python
def run(w, limit=10_000):
    """Stages of the machine for 0^(2^n), acting on the tape contents."""
    tape, steps = list(w), 0
    while steps < limit:
        zeros = [i for i, c in enumerate(tape) if c == "0"]
        if len(zeros) == 1:
            return True
        if not zeros or len(zeros) % 2:
            return False
        for i in zeros[1::2]:
            tape[i] = "x"
        steps += 1

assert [n for n in range(1, 70) if run("0" * n)] == [1, 2, 4, 8, 16, 32, 64]
```

Termination argument: each pass at least halves the number of 0s. A decider proof always needs two parts, **correct answers** and **termination**.

A second classic is $\{w\#w\}$: zig-zag across the `#`, crossing off matching symbols, then check nothing is left unmatched. A single head makes it take quadratic time. Real TMs on the page also need a trick to find the left end: write a distinct mark in the first cell.

## 3.2 Variants of Turing machines

A definition is trustworthy if small changes do not matter. This is **robustness**. To show a variant is no stronger, **simulate** it.

### Stay put and other trivia

A "stay" move is a right move followed by a left move. Such additions change convenience only.

### Multitape machines (Theorem 3.13)

$k$ tapes with independent heads. One tape can hold all of them: `#tape1#tape2#...#`, with a dot on the symbol under each virtual head. To simulate one step: sweep once to read the dotted symbols, sweep again to update them; if a head runs into a `#`, shift everything right to make room.

**Cost:** each simulated step takes time proportional to the tape used, so $t$ steps become $O(t^2)$. No change to what is computable, a polynomial change in speed. Chapter 7 relies on this.

### Nondeterministic machines (Theorem 3.16)

The machine has several possible moves and accepts if **some** branch accepts. A deterministic machine explores the tree of choices **breadth first**: it keeps a choice sequence such as `2,1,3` on a tape, replays that path from the start, then tries the next sequence in shortlex order.

**Why not depth first?** A branch may run forever, and depth-first search would follow it and never reach an accepting branch next door.

```python
from collections import deque

def bfs_accepts(start, successors, accepting, limit=10_000):
    queue = deque([start])
    for _ in range(limit):
        if not queue:
            return False
        config = queue.popleft()
        if accepting(config):
            return True
        queue.extend(successors(config))
    return None          # unknown: ran out of budget

# Every string can grow by "a" forever, or stop with "!". BFS still finds the answer.
grow = lambda s: [] if s.endswith("!") else [s + "a", s + "!"]
assert bfs_accepts("", grow, lambda s: s == "aaa!") is True
assert bfs_accepts("", grow, lambda s: s == "b") is None
```

A nondeterministic **decider** halts on all branches, so its tree is finite and the simulation halts too: a language is decidable iff some nondeterministic TM decides it. **Cost:** exponential in the number of steps. Whether that is necessary is the P versus NP question.

### Enumerators (Theorem 3.21)

An **enumerator** is a machine that prints strings, possibly forever, possibly with repeats. A language is recognizable **iff** some enumerator prints it (hence "recursively enumerable").

- Enumerator → recognizer: on input $w$, run it and accept if $w$ is ever printed.
- Recognizer → enumerator: you cannot run $M$ on $s_1$ to completion, since it may loop. **Dovetail:** for $i = 1, 2, 3, \dots$ run $M$ for $i$ steps on each of $s_1, \dots, s_i$ and print those that accept.

Dovetailing is how to run infinitely many possibly non-halting searches fairly. You will use it often.

```python
def dovetail(cost, rounds):
    """cost(n) = steps M needs to accept n, or None if it loops."""
    found = []
    for i in range(1, rounds + 1):
        for n in range(i):
            if n not in found and cost(n) is not None and cost(n) <= i:
                found.append(n)
    return found

loops_on_odd = lambda n: None if n % 2 else 10 - n if n < 10 else 1
assert set(dovetail(loops_on_odd, 20)) == set(range(0, 20, 2))
```

**Equivalent models.** Random-access machines, two-stack machines, lambda calculus, and every general programming language (with unbounded memory) recognize the same class. So choose whichever is convenient.

## 3.3 The definition of algorithm

### Why a definition was needed

In 1900 Hilbert asked for "a process" to decide whether a polynomial with integer coefficients has an integer root. As long as "process" is informal, you can exhibit one but never prove none exists. Church (lambda calculus) and Turing (machines) gave formal definitions in 1936, and they coincide.

The **Church–Turing thesis**: anything we would intuitively call an algorithm can be carried out by a Turing machine. It is not a theorem, because one side is informal. It is supported by every proposed model turning out equivalent. It says nothing about **speed** (quantum computers do not break it, though they may be faster for some problems).

With the definition, Hilbert's problem was settled in 1970 (Matiyasevich, building on Davis, Putnam and Robinson): **no algorithm exists**. The set of polynomials with integer roots is recognizable (try all integer tuples) but not decidable. For one variable it is decidable, since roots are bounded by the coefficients:

```python
def has_integer_root(coefficients):          # highest degree first
    bound = sum(abs(c) for c in coefficients) // abs(coefficients[0]) + 1
    value = lambda x: sum(c * x**k for k, c in enumerate(reversed(coefficients)))
    return any(value(x) == 0 for x in range(-bound, bound + 1))

assert has_integer_root([1, -5, 6]) and not has_integer_root([1, 0, 1])
```

The bound is what turns an endless search into a decider. With several variables no computable bound exists.

### Three levels of description

| Level | Says | Use it |
|---|---|---|
| formal | every state and transition | tiny examples, a few exam questions |
| implementation | head movements and tape marks, in words | showing a TM can do a basic thing |
| high level | algorithm on encoded objects | almost everything from Chapter 4 on |

A high-level description begins "$M$ = on input $\langle G \rangle$:" and lists numbered stages. It may encode any finite object, run another machine as a subroutine, and check that input is well formed (rejecting if not). It must not contain a step that cannot be done in finite time, such as "check all integers; if none works, reject".

### Experiments to run with your AI

Predict first.

1. *"Write a TM simulator and the transition table for $\{0^{2^n}\}$; print every configuration for 0000."* Predict the number of steps.
2. *"Simulate a nondeterministic machine depth-first and breadth-first where one branch loops."* Predict which finishes.
3. *"Here is a machine description: 'try every integer value of x; if one is a root accept, otherwise reject'. Is it a decider?"* Predict the AI's objection.
4. *"Show that a machine with two stacks can simulate a TM tape."* Predict what each stack holds.

## Exam practice and answers

**1. Give the configuration after $u\,a\,q\,b\,v$ if $\delta(q, b) = (r, c, L)$.**
$u\,r\,a\,c\,v$: write $c$, then move left onto $a$.

**2. Show recognizable languages are closed under union.**
On input $w$ run $M_1$ and $M_2$ **alternately**, one step each; accept if either accepts. Running $M_1$ to completion first fails when it loops on a string that $M_2$ accepts.

**3. Is closure under intersection also tricky?**
No: both must accept, so running them in sequence works. If $M_1$ loops, the string is not in the intersection and looping is allowed.

**4. Show decidable languages are closed under complement. Why does the same trick fail for recognizers?**
Swap accept and reject; a decider always reaches one of them. A recognizer may loop, and swapping leaves looping as looping.

**5. Show: $L$ is decidable iff some enumerator prints it in shortlex order.**
(⇒) Test each string in shortlex order with the decider and print the accepted ones. (⇐) If $L$ is finite it is decidable by a table. Otherwise run the enumerator until it prints something at or after $w$ in order; accept iff $w$ was printed. It halts because $L$ is infinite.

**6. A "TM" may only move right or stay put. What can it recognize?**
Only regular languages. It can never return to a cell it has left, so what it writes behind the head is useless, and what it writes under the head can be remembered in the state. That leaves a finite-memory machine reading left to right.

**Questions to ask when reviewing AI-written code:** Does every loop have a termination argument, or a budget that is reported as "unknown"? Could a search follow one infinite branch and starve the others? Is a timeout being treated as "no"?
