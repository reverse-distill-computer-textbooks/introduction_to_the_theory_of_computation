# Chapter 10 — Advanced Topics in Complexity Theory

**Editions:** §10.1–10.6 in all three; the 2nd edition repaired the primality proof. Usually a selection is assigned. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch10.rs) · [Python](../python/ch10.py)

What do you do when exact answers are too expensive? Relax something: accept a near-optimal answer, flip coins, talk to a stronger party, use many processors. And sometimes hardness is what you want: cryptography. The sections are independent. For each, know what was relaxed and what is guaranteed.

## 10.1 Approximation algorithms

For an optimization problem, a **$k$-approximation** runs in polynomial time and returns a feasible solution within factor $k$ of optimal (at most $k \cdot OPT$ for minimization, at least $OPT/k$ for maximization).

**Vertex cover, 2-approximation (10.1):** repeatedly take an uncovered edge and add **both** endpoints. The chosen edges share no node, so any cover needs one node per chosen edge: $OPT \ge |M|$, and we used $2|M|$.

The pattern: you do not know $OPT$, so compare against a **lower bound** you can compute. Picking one endpoint instead has no such guarantee.

**MAX-CUT:** split nodes into two sides to maximize crossing edges. Move any node with more neighbors on its own side; repeat. Each move gains an edge, so it stops within $|E|$ moves; then every node has at least half its edges crossing, so the cut is at least $|E|/2 \ge OPT/2$.

```python
def local_cut(n, edges):
    side = [0] * n
    improved = True
    while improved:
        improved = False
        for v in range(n):
            around = [a if b == v else b for a, b in edges if v in (a, b)]
            if sum(side[u] == side[v] for u in around) * 2 > len(around):
                side[v] ^= 1
                improved = True
    return sum(side[a] != side[b] for a, b in edges)

k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
assert local_cut(5, k5) * 2 >= len(k5)
```

NP-complete problems differ widely in approximability even though reductions link them: a reduction need not preserve the ratio.

## 10.2 Probabilistic algorithms

A **probabilistic TM** flips coins; its acceptance has a probability. $M$ decides $A$ with error $\varepsilon$ if each input is answered correctly with probability at least $1-\varepsilon$. **BPP**: polynomial time with error $1/3$.

**Amplification (10.5):** run it many times and take the majority. Error drops exponentially in the number of runs, so $1/3$ is arbitrary. This needs **independent** runs and a gap above $1/2$.

```python
from math import comb
majority_wrong = lambda runs, e: sum(comb(runs, k) * e**k * (1 - e)**(runs - k)
                                     for k in range(runs // 2 + 1, runs + 1))
assert majority_wrong(1, 1/3) > majority_wrong(11, 1/3) > majority_wrong(101, 1/3)
assert majority_wrong(101, 1/3) < 0.001
```

**RP** has one-sided error: a "yes" is always right. Amplify it by taking the OR.

### Primality

Fermat: if $p$ is prime, $a^{p-1} \equiv 1 \pmod p$. A failure proves compositeness, but **Carmichael numbers** such as 561 pass for every coprime $a$. The stronger test writes $n-1 = d\cdot 2^s$ and follows the squarings from $a^d$: a prime has no square root of 1 other than $\pm 1$.

```python
def probably_prime(n, bases=(2, 3, 5, 7, 11)):
    if n < 2 or any(n % p == 0 for p in bases):
        return n in bases
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

assert pow(2, 560, 561) == 1 and not probably_prime(561)
assert [n for n in range(2, 30) if probably_prime(n)] == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
```

With **random** bases, primes are always accepted and a composite passes with probability at most $4^{-k}$ after $k$ rounds, placing PRIMES in coRP. The fixed bases above are for reproducibility and can be fooled by large inputs. The 1st edition's analysis had a gap, credited as repaired (by Victor Shoup) in the 2nd. In 2002 PRIMES was shown to be in P (AKS), though randomized tests remain the practical choice.

### Read-once branching programs

A **branching program** is a decision DAG; **read-once** means each variable appears at most once per path. Testing equivalence of two is in BPP (10.13). Random Boolean inputs may almost never hit a difference. So **arithmetize**: replace the Boolean function by a polynomial (for a node on $x$, edge values are $v(1-x)$ and $vx$) and evaluate both at a random point over a large field. Distinct such polynomials agree on only a small fraction of points (the Schwartz–Zippel idea), so one evaluation exposes a difference with good probability.

```python
# x1 AND x2 versus the constant 0 differ on one Boolean input, but almost everywhere in a field.
p = 101
f = lambda x, y: x * y % p
differ = sum(f(x, y) != 0 for x in range(p) for y in range(p))
assert differ / p**2 > 0.97
```

## 10.3 Alternation

An **alternating** TM has existential states (accept if **some** child accepts) and universal states (accept if **all** do). It generalizes NP (only existential) and coNP (only universal).

| Theorem 10.21 | Meaning |
|---|---|
| $AP = PSPACE$ | alternating time = deterministic space |
| $APSPACE = EXPTIME$ | alternating space = exponential time |
| $AL = P$ | alternating log space = polynomial time |

The reason for the first: evaluating a game tree reuses space (like TQBF), and TQBF is solved by alternating through the quantifiers.

**Polynomial hierarchy:** allow only a fixed number of alternations. $\Sigma_1P = NP$, $\Pi_1P = coNP$, $\Sigma_2P$ is "exists ... for all ...": for example "is there a circuit of size $k$ computing this function on all inputs?" If $P = NP$ the whole hierarchy collapses to P.

```python
def wins(tree, existential=True):
    if isinstance(tree, bool):
        return tree
    pick = any if existential else all
    return pick(wins(child, not existential) for child in tree)

assert wins([[True, True], [False, True]])
assert not wins([[True, False], [False, True]])
```

## 10.4 Interactive proof systems

An all-powerful, **untrusted prover** talks with a polynomial-time **randomized verifier**. $A \in IP$ if for $w \in A$ some prover convinces with probability $\ge 2/3$ (**completeness**), and for $w \notin A$ **no** prover does better than $1/3$ (**soundness**).

**Graph non-isomorphism.** No short certificate is known for "these graphs differ". Protocol: the verifier secretly picks one of $G_1, G_2$, relabels it randomly and asks which it was. If the graphs differ, the prover can tell. If they are isomorphic, both choices give the same distribution, so any prover is right half the time; repeating $k$ times leaves $2^{-k}$. The **private coins** carry the soundness.

**IP = PSPACE** (10.29). $IP \subseteq PSPACE$: compute the best prover strategy by exploring the tree. $PSPACE \subseteq IP$: arithmetize TQBF (or first #SAT) into polynomials; the prover sends one-variable polynomials round by round, and the verifier checks consistency at random points (the **sum-check** protocol). A lie must propagate, and random points catch it with high probability.

Why care: verifying outsourced computation and zero-knowledge proof systems descend from this.

## 10.5 Parallel computation

Model: **uniform circuit families**; **size** stands for processors, **depth** for parallel time. **NC** = problems with polynomial size and polylogarithmic depth, "efficiently parallelizable".

Parity: a chain of XORs has depth $n$; a balanced tree has depth $\log n$, same size. Associativity is what buys parallelism.

```python
def tree_reduce(values, op):
    depth = 0
    while len(values) > 1:
        values = [op(*values[i:i + 2]) if i + 1 < len(values) else values[i]
                  for i in range(0, len(values), 2)]
        depth += 1
    return values[0], depth

assert tree_reduce([1] * 1024, lambda a, b: a ^ b) == (0, 10)
```

$NC^1 \subseteq L \subseteq NL \subseteq NC^2$ and $NC \subseteq P$. Whether $NC = P$ is open.

**P-complete** problems (complete under log space reductions) are those in P that probably do not parallelize; **CIRCUIT-VALUE** is one (10.44). If your bottleneck is P-complete, adding cores will not give polylog time.

## 10.6 Cryptography

Here hardness is an asset.

- **Secret key:** both sides share a key. A one-time pad is perfectly secret but needs a key as long as all messages, used once. Short keys can only be **computationally** secure.
- **Public key:** anyone can encrypt with the public key; only the private key decrypts, and signatures work the other way.
- **One-way function:** easy to compute, hard to invert **on average**. **Trapdoor function:** invertible with a secret.

**NP-hardness is not enough:** it speaks of the worst case; cryptography needs almost every key to be hard. The existence of one-way functions would imply $P \ne NP$; the converse is not known.

RSA on toy numbers:

```python
p, q, e = 61, 53, 17
n, phi = p * q, (p - 1) * (q - 1)
d = pow(e, -1, phi)
message = 65
cipher = pow(message, e, n)
assert cipher != message and pow(cipher, d, n) == message
assert pow(pow(2, e, n) * cipher, d, n) == 2 * message % n   # textbook RSA is malleable
```

This shows **inversion with the trapdoor**, not security. Real systems need large keys and randomized padding, and a vetted library. Large quantum computers would break RSA by factoring, a development that postdates the 1st edition's framing.

### Experiments to run with your AI

Predict first.

1. *"Run the matching 2-approximation and an exact vertex cover on random graphs; report the worst ratio."*
2. *"Find the smallest composite that fools Miller–Rabin with base 2 only."*
3. *"Simulate the graph non-isomorphism protocol with a cheating prover for k rounds."* Predict the success rate.
4. *"Attack textbook RSA: show two weaknesses that padding fixes."*

## Exam practice and answers

**1. Why does adding both endpoints give factor 2, and is it tight?**
$OPT \ge |M|$, output $2|M|$. Tight: on a single edge $OPT = 1$ and the output is 2.

**2. Error $1/3$, one-sided. How many runs for error below $10^{-6}$?**
$(1/3)^k < 10^{-6}$ gives $k = 13$.

**3. Why must the verifier's coins be hidden in the non-isomorphism protocol?**
A prover who sees the choice answers correctly even for isomorphic graphs, destroying soundness.

**4. Show $BPP \subseteq PSPACE$.**
Run all coin sequences one after another, reusing space, and count the accepting ones.

**5. If a P-complete problem is in NC, what follows?**
$P = NC$, since NC is closed under log space reductions (for suitably defined NC).

**6. What is the value of the tree: exists of (all(T, F), all(T, T))?**
True: the existential player picks the second child.

**7. Why does a random Boolean test fail to compare two branching programs that a field evaluation separates?**
They may differ on a single Boolean assignment out of $2^n$, while their polynomials differ at most field points.

**Questions to ask when reviewing AI-written code:** What is the proven ratio or error, and against what? Are random bases or keys from a secure source? Is custom cryptography being written at all? Is a "parallel" algorithm's depth actually logarithmic?
