# Chapter 7 — Time Complexity

**Editions:** §7.1–7.5 in all three. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch07.rs) · [Python](../python/ch07.py)

Decidable is not enough: an algorithm needing $2^n$ steps is useless at $n = 100$. This chapter sorts problems by running time and identifies a huge family, the **NP-complete** problems, that stand or fall together. After this chapter you should be able to recognize such a problem, prove it, and decide what to do instead of looking for a fast exact algorithm.

## 7.1 Measuring complexity

### Worst case, as a function of input length

$f(n)$ is the maximum number of steps over all inputs of length $n$. **Why worst case:** it is a guarantee, and it needs no assumption about which inputs occur. The price is that it may describe inputs you never see.

- $f = O(g)$: $f(n) \le c\,g(n)$ for all $n \ge n_0$. An upper bound up to constants.
- $f = o(g)$: $f(n)/g(n) \to 0$. Strictly slower.

$5n^3 + 2n^2 = O(n^3)$; $n \log n = o(n^2)$; $2^{O(n)}$ is not the same as $O(2^n)$, since $2^{3n} = 8^n$.

$TIME(t(n))$ is the class of languages decided in $O(t(n))$ time by a deterministic single-tape TM.

### The model matters, a little

For $\{0^k1^k\}$, crossing off one pair per pass costs $O(n^2)$. Crossing off every second 0 and 1 per pass costs $O(n\log n)$. A two-tape machine does it in $O(n)$. A single tape cannot do better than $n \log n$ here: anything in $o(n\log n)$ is regular.

| Simulation | Cost |
|---|---|
| multitape → single tape (Thm 7.8) | $t(n) \to O(t(n)^2)$ |
| nondeterministic → deterministic (7.11) | $t(n) \to 2^{O(t(n))}$ |

The **running time of a nondeterministic decider** is the length of its longest branch.

Reasonable deterministic models differ **polynomially**; nondeterminism appears to differ **exponentially**. That gap defines the chapter.

## 7.2 The class P

$$P = \bigcup_k TIME(n^k)$$

**Why polynomial?** It is the same in every reasonable deterministic model, closed under composing algorithms, and in practice separates structured solutions from brute-force search. An $n^{100}$ algorithm would not be practical, but such cases are rare.

**Encoding matters.** Numbers must be written in binary (or any base ≥ 2), never unary.

- $PATH$: breadth-first search, polynomial (7.14).
- $RELPRIME$ (7.15): Euclid's algorithm takes $O(\log x)$ rounds. Trying all divisors up to $x$ is **exponential** in the number of digits.
- **Every CFL is in P** (7.16): the CYK dynamic program, $O(n^3)$. Trying all derivations would be exponential. Storing subproblem answers is what makes it polynomial.

```python
def gcd_steps(x, y):
    steps = 0
    while y:
        x, y = y, x % y
        steps += 1
    return x, steps

g, steps = gcd_steps(10**30 + 57, 10**29 + 31)
assert steps < 200          # trial division would need about 10**29 tries
```

## 7.3 The class NP

### Easy to check, apparently hard to find

A Hamiltonian path (visiting every node once) is hard to find but trivial to check. A **verifier** for $A$ is an algorithm $V$ with $A = \{w : V$ accepts $\langle w, c\rangle$ for some $c\}$. $c$ is a **certificate**. **NP** is the class with polynomial-time verifiers (time measured in $|w|$, so $c$ is polynomially long).

**Theorem 7.20:** NP is also the languages decided by polynomial-time **nondeterministic** TMs. Verifier → NTM: guess $c$, then check. NTM → verifier: $c$ is the list of choices of an accepting branch.

```python
def verify_hampath(edges, s, t, path, n):
    return (len(path) == n and len(set(path)) == n and path[0] == s and path[-1] == t
            and all((a, b) in edges for a, b in zip(path, path[1:])))

edges = {(1, 2), (2, 3), (3, 4), (1, 3)}
assert verify_hampath(edges, 1, 4, [1, 2, 3, 4], 4)
assert not verify_hampath(edges, 1, 4, [1, 3, 4], 4)
```

Also in NP: **CLIQUE** (certificate: the $k$ nodes) and **SUBSET-SUM** (the chosen numbers).

### P, NP and coNP

$P \subseteq NP$. **coNP** holds complements of NP languages: "there is **no** clique" has no obvious short certificate. You cannot just flip a nondeterministic machine's answer: "some branch rejects" is not "all branches reject".

Whether $P = NP$, and whether $NP = coNP$, are **open**. $P = NP$ would imply $NP = coNP$. All we know in general is $NP \subseteq EXPTIME$, by trying every certificate.

## 7.4 NP-completeness

### Polynomial-time reductions

$A \le_P B$: a **polynomial-time** computable $f$ with $w \in A \iff f(w) \in B$. Then $B \in P$ implies $A \in P$ (7.31). Reductions compose.

$B$ is **NP-complete** (7.34) if (1) $B \in NP$ and (2) every $A \in NP$ reduces to $B$. So **one** polynomial algorithm for any NP-complete problem gives $P = NP$ (7.35).

To prove a new $C$ complete: show $C \in NP$, and reduce a **known** complete problem **to** $C$ (7.36).

### SAT and the first reduction

A Boolean formula is **satisfiable** if some assignment makes it true. **3cnf** is an AND of clauses, each an OR of three literals.

**3SAT → CLIQUE (7.32).** For $k$ clauses make $k$ groups of three nodes, one per literal. Join two nodes unless they are in the same group or are contradictory ($x$ and $\overline{x}$). A $k$-clique picks one true literal per clause consistently, and conversely.

```python
from itertools import combinations, product

def has_clique(clauses):
    nodes = [(i, lit) for i, clause in enumerate(clauses) for lit in clause]
    ok = lambda a, b: a[0] != b[0] and a[1] != -b[1]
    return any(all(ok(a, b) for a, b in combinations(group, 2))
               for group in combinations(nodes, len(clauses)))

def satisfiable(clauses):
    n = max(abs(l) for c in clauses for l in c)
    return any(all(any(bits[abs(l) - 1] == (l > 0) for l in c) for c in clauses)
               for bits in product([False, True], repeat=n))

yes = [(1, 1, 2), (-1, -2, -2), (-1, 2, 2)]
no = [(1, 1, 1), (-1, -1, -1)]
for formula in (yes, no):
    assert has_clique(formula) == satisfiable(formula)
```

The test uses brute force; the **construction** is what is polynomial.

### The Cook–Levin theorem (7.37)

**SAT is NP-complete.** SAT is in NP (the assignment is the certificate). Hardness: take any $A \in NP$, decided by NTM $N$ in $n^k$ steps. Write a formula that says "there is an accepting computation of $N$ on $w$".

The run is a **tableau**: an $n^k \times n^k$ grid, row $i$ being configuration $i$. Variable $x_{i,j,s}$ means cell $(i,j)$ holds symbol or state $s$.

| Part | Says |
|---|---|
| $\phi_{cell}$ | every cell holds exactly one symbol |
| $\phi_{start}$ | row 1 is the start configuration on $w$ |
| $\phi_{move}$ | every $2\times3$ window is **legal** for $\delta$ |
| $\phi_{accept}$ | the accept state appears somewhere |

Why windows suffice: the head changes only adjacent cells, so if every window is legal, every row follows from the one above. Size: $O(n^{2k})$ cells, each with constantly many variables and constraints. So $\phi$ is built in polynomial time and is satisfiable iff $w \in A$.

**3SAT is complete too** (7.42): a long clause $(a_1 \lor a_2 \lor a_3 \lor a_4)$ becomes $(a_1 \lor a_2 \lor z) \land (\overline{z} \lor a_3 \lor a_4)$; short clauses repeat a literal. The new formula is **equisatisfiable**, not equivalent.

## 7.5 Additional NP-complete problems

The method: choose a source (usually 3SAT), build **gadgets** standing for variables (a two-way choice) and clauses (a requirement), and prove both directions.

### Vertex cover (7.44)

Is there a set of $k$ nodes touching every edge? For $m$ variables and $l$ clauses: a two-node edge per variable (pick at least one: the truth value) and a triangle per clause (pick at least two), with each triangle node joined to the matching variable node. $k = m + 2l$. A cover of that size exists iff every clause has one literal edge already covered from the variable side.

A shorter link: $S$ is a clique in $G$ iff $V - S$ is a vertex cover of the complement graph.

### Hamiltonian path (7.46)

Each variable is a chain traversed left-to-right (true) or right-to-left (false). Each clause is one node that can be visited by a detour from a chain only when traversed in the direction that satisfies it. A path through everything exists iff the formula is satisfiable. The undirected version follows by splitting each node into three (7.55).

### Subset sum (7.56)

Decimal numbers with one column per variable and per clause. For each variable two numbers (true, false), each with a 1 in its variable column and 1s in the clauses it satisfies; per clause two slack numbers. Target: 1 in each variable column, 3 in each clause column. **No column can carry** (at most 5 ones), so the digits are independent.

### Pseudo-polynomial is not polynomial

```python
def subset_sum(numbers, target):
    reachable = {0}
    for x in numbers:
        reachable |= {r + x for r in reachable if r + x <= target}
    return target in reachable

assert subset_sum([4, 11, 16, 21, 27], 25) and not subset_sum([4, 11, 16], 25)
```

This runs in about $O(n \cdot target)$: fast for small targets, but the target has only $\log(target)$ bits, so it is exponential in the input length. It does not show $P = NP$.

### What to do with an NP-complete problem

| Option | When |
|---|---|
| SAT / integer programming solver | real instances often have structure |
| approximation (§10.1) | near-optimal is acceptable |
| exploit a small parameter or special graph class | e.g. 2SAT, trees |
| exact exponential search with pruning | inputs stay small |
| heuristic with no guarantee | and say so |

The common error: proving your problem reduces **to** SAT and concluding it is hard. That direction shows only that it is in NP.

### Experiments to run with your AI

Predict first.

1. *"Encode Sudoku as CNF, solve with a SAT solver, and count variables and clauses."* Predict both.
2. *"Implement the 3SAT→subset-sum table and print it for a 3-variable, 2-clause formula."* Check there are no carries.
3. *"Time brute force, DP and a meet-in-the-middle subset sum as n grows and as the numbers grow."* Predict which parameter hurts which.
4. *"Here is a proof that my scheduling problem is NP-hard by reducing it to 3SAT."* Predict the AI's response.

## Exam practice and answers

**1. Prove INDEPENDENT-SET is NP-complete.**
In NP: check the $k$ nodes pairwise. Hard: $\langle G,k\rangle \mapsto \langle \overline{G},k\rangle$ reduces CLIQUE; polynomial, and cliques in $G$ are independent sets in $\overline{G}$.

**2. You showed $A \le_P B$ with $B$ NP-complete. What follows?**
$A \in NP$. Nothing about hardness.

**3. Why can't 3SAT reduce to 2SAT (as far as we know)?**
2SAT is in P (a clause $a \lor b$ is the implications $\overline a \to b$ and $\overline b \to a$; unsatisfiable iff some $x$ and $\overline{x}$ reach each other). Such a reduction would give $P = NP$.

**4. If $P = NP$, which languages are NP-complete?**
Every language in P except $\emptyset$ and $\Sigma^*$: the reduction solves the instance and outputs a fixed yes or no instance.

**5. Show P is closed under star.**
Dynamic program: for $w$, mark position $j$ reachable if some reachable $i < j$ has $w[i{:}j] \in A$. $O(n^2)$ membership tests.

**6. Why is an assignment a certificate for SAT but not for UNSAT?**
One assignment proves satisfiability. Proving none works appears to need all $2^n$; that is coNP.

**Questions to ask when reviewing AI-written code:** What is $n$, in bits? Is there hidden exponential enumeration? Is a "polynomial" DP polynomial in the value instead of the length? Does the code claim optimality for a heuristic?
