# Chapter 9 — Intractability

**Editions:** §9.1–9.3 in all three. Often instructor-assigned. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch09.rs) · [Python](../python/ch09.py)

NP-completeness shows problems are probably hard. Can we **prove** that some decidable problem needs more than polynomial resources? Yes. This chapter also shows why the same method cannot settle P versus NP. After this chapter you should be able to use the hierarchy theorems, explain the relativization barrier, and relate algorithms to circuits.

## 9.1 Hierarchy theorems

### More resource, strictly more problems

$f$ is **space constructible** if $f(n)$ can be computed (from $1^n$) within $O(f(n))$ space; **time constructible** similarly in $O(t(n))$ time. Ordinary bounds ($\log n$ for space, $n\log n$, $n^k$, $2^n$) qualify. Without this condition strange bounds give strange results.

**Space hierarchy (9.3):** for space constructible $f$, some language is decidable in $O(f(n))$ space but not in $o(f(n))$.

**Proof.** Diagonalize with a budget. $D$ on input $w$ of length $n$:

1. Mark off $f(n)$ cells; reject if more are needed.
2. Reject unless $w = \langle M\rangle 10^*$.
3. Simulate $M$ on $w$, rejecting after $2^{f(n)}$ steps (to catch loops).
4. Answer the **opposite** of $M$.

$D$ uses $O(f(n))$ space and differs from every $o(f(n))$ machine. The padding $10^*$ is essential: "little-o" only promises $M$ fits for **large** inputs, so $D$ must get arbitrarily long inputs naming $M$.

**Time hierarchy (9.10):** some language is decidable in $O(t(n))$ time but not in $o(t(n)/\log t(n))$. Same plan with a step counter; the $\log$ is the cost of simulating another machine while carrying the counter along. So the time result is slightly weaker than the space result.

Consequences:

- $TIME(n^a) \subsetneq TIME(n^b)$ for $1 \le a < b$: no single exponent covers all of P.
- $NL \subsetneq PSPACE \subsetneq EXPSPACE$.
- $P \subsetneq EXPTIME$.

```python
for n in (10, 100, 1000):
    assert n**3 < 2**n or n < 10
assert all(n**5 < 2**n for n in range(23, 200))
```

(Any fixed polynomial is eventually below $2^n$; the small cases show why "eventually" matters.)

### A provably intractable problem

Allow regular expressions an exponent operator $R\uparrow k$ meaning $k$ copies, with $k$ in binary. Testing equivalence of such expressions, $EQ_{REX\uparrow}$, is **EXPSPACE-complete** (9.15), hence **not** in PSPACE or P.

Why so hard: $0\uparrow 1000000$ takes a dozen characters but denotes a million. Expanding costs exponential space, and hardness uses the succinctness to describe all non-histories of an exponential-space machine (the $ALL_{CFG}$ idea from Chapter 5). The practical lesson: **compact descriptions** (configuration templates, regex repetition counts) can make easy questions exponentially harder.

## 9.2 Relativization

### Could diagonalization separate P and NP?

Diagonalization and step-by-step simulation treat a machine as a black box. They still work if every machine gets the same **oracle**. Such a proof **relativizes**.

**Theorem 9.20 (Baker–Gill–Solovay):** there is an oracle $A$ with $P^A \ne NP^A$ and an oracle $B$ with $P^B = NP^B$. So a relativizing argument can prove neither $P = NP$ nor $P \ne NP$.

**$B$ = TQBF:** $NP^{TQBF} \subseteq NPSPACE = PSPACE \subseteq P^{TQBF}$. The oracle is so strong that guessing adds nothing.

**$A$, built in stages.** Let $L_A = \{w : A$ contains some string of length $|w|\}$. It is in $NP^A$: guess a string and ask. To defeat the $i$-th polynomial machine, pick a length $n$ larger than anything decided so far with $2^n$ above its running time, run it on $1^n$, and answer "no" to new queries. It cannot query all $2^n$ strings. If it accepts, put no string of length $n$ into $A$; if it rejects, put an **unqueried** one in. Either way it is wrong.

This is the familiar lower bound for unstructured search: without structure to exploit, you must look.

```python
def adversary(search, n):
    asked = []
    def oracle(x):
        asked.append(x)
        return False
    answer = search(n, oracle)
    if answer:
        return set(), answer                   # it claimed something that is not there
    unasked = next(format(i, f"0{n}b") for i in range(2**n) if format(i, f"0{n}b") not in asked)
    return {unasked}, answer

lazy = lambda n, oracle: any(oracle(format(i, f"0{n}b")) for i in range(n * n))
B, answer = adversary(lazy, 8)
assert B and answer is False                   # B is nonempty, the machine said no
```

The barrier is a statement about **proof techniques**, not about whether $P = NP$.

## 9.3 Circuit complexity

### A different handle

A **Boolean circuit** is an acyclic network of AND, OR and NOT gates. **Size** = gates, **depth** = longest path. One circuit handles one input length, so a language needs a **family** $C_0, C_1, \dots$. Circuits are concrete combinatorial objects, so one can hope to count and analyze them.

**Theorem 9.30:** if $A \in TIME(t(n))$ with $t(n) \ge n$, then $A$ has circuits of size $O(t^2(n))$. Build the tableau of Chapter 7: each cell depends on three cells above, so a fixed small circuit computes it; $t \times t$ copies suffice.

Consequence: a **superpolynomial circuit lower bound** for an NP language would prove $P \ne NP$.

The converse fails: a family may be chosen independently for each length (**nonuniform**). Every unary language, even an undecidable one, has tiny circuits. **Uniform** families must be generated by an algorithm (§10.5).

**CIRCUIT-SAT** is NP-complete (9.33) and gives a second proof of Cook–Levin: the circuit from the construction, with certificate bits as free inputs, turns into 3cnf with one variable per gate and a few clauses saying each gate is consistent, plus "output is true".

```python
from itertools import product

def AND_clauses(g, a, b):                 # g <-> (a and b)
    return [(-g, a), (-g, b), (g, -a, -b)]

for a, b, g in product([False, True], repeat=3):
    values = {1: a, 2: b, 3: g}
    holds = all(any(values[abs(l)] == (l > 0) for l in c) for c in AND_clauses(3, 1, 2))
    assert holds == (g == (a and b))
```

This linear encoding (Tseitin style) is how tools hand circuits to SAT solvers.

### Counting

There are $2^{2^n}$ functions of $n$ bits but far fewer small circuits, so **almost every function needs circuits of size about $2^n/n$**. Yet no one can exhibit an explicit NP function needing even, say, $100n$ gates in the unrestricted model. Existence is easy by counting; naming one is very hard.

### Experiments to run with your AI

Predict first.

1. *"Count Boolean functions of 3 inputs computable with at most k two-input gates, for k = 0..4."*
2. *"Turn a 4-bit adder into CNF and ask a SAT solver to find inputs that give sum 9."*
3. *"Expand the regex (a|b){50} into a DFA and report sizes; then nest repetitions."* Predict the growth.
4. *"Explain why a proof that P≠NP by diagonalization would have to fail, using the oracle TQBF."*

## Exam practice and answers

**1. Why does the hierarchy theorem not give $P \ne NP$?**
It compares the same resource with different bounds. It does not compare nondeterministic with deterministic time, and by §9.2 plain diagonalization cannot.

**2. Why the padding $10^*$?**
So $D$ sees inputs long enough for $M$'s asymptotic bound to take effect.

**3. Show $NTIME(n) \subsetneq PSPACE$.**
$NTIME(n) \subseteq NSPACE(n) \subseteq SPACE(n^2)$ by Savitch, and $SPACE(n^2) \subsetneq SPACE(n^3)$ by the hierarchy.

**4. Why does every unary language have small circuits?**
For each length there is one question (is $1^n$ in it?). The circuit is either "AND of the inputs" or "false".

**5. What does $P^{SAT}$ contain?**
All of NP and all of coNP (negate the oracle's answer).

**6. Does $P = NP$ imply $EXPTIME = NEXPTIME$?**
Yes, by padding: pad an NEXPTIME language with exponentially many symbols; it lands in NP, hence P, and unpadding gives an EXPTIME algorithm.

**Questions to ask when reviewing claims:** Does a proposed P≠NP argument work unchanged with an oracle? Is a "lower bound" only for one restricted algorithm or circuit class? Is input size measured in the compact or expanded form?
