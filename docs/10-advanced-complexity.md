# Chapter 10 — Advanced Topics in Complexity Theory

**All three editions (1e, 2e, 3e); 2nd edition explicitly repairs the probabilistic primality proof (crediting Victor Shoup).**  
**Code:** [src/ch10.rs](../src/ch10.rs) (Rust) · [python/ch10.py](../python/ch10.py) (Python)

> **Big Picture:** What do we do when a problem is NP-hard, or when we relax our computational model to allow **randomness**, **alternation**, **interaction with a prover**, **massive parallelism**, or **cryptographic hardness**? Chapter 10 surveys six pillars of modern complexity theory.

**Learning outcomes.** After this chapter you should be able to:
- define a $k$-approximation algorithm and prove the factor-2 bounds for Vertex Cover and MAX-CUT;
- define probabilistic TMs, BPP, RP and coRP, prove the amplification lemma, and run and justify the Miller–Rabin primality test by hand;
- arithmetize a read-once branching program and explain why random evaluation decides $EQ_{\text{ROBP}}$ with bounded error;
- define alternating TMs and the polynomial hierarchy, sketch why $\text{AP} = \text{PSPACE}$ and $\text{AL} = \text{P}$, and place problems such as $MIN\text{-}FORMULA$ in the hierarchy;
- state the definition of IP, give the Graph Non-Isomorphism protocol with its completeness/soundness analysis, and execute the sum-check protocol;
- define uniform circuit families and $\text{NC}^k$, prove the standard inclusions, and explain P-completeness;
- define one-way and trapdoor functions, compute a small RSA example, and prove that one-way functions imply $\text{P} \neq \text{NP}$.

---

## 10.1 Approximation Algorithms

### Why this exists and when to use it

- **Problem:** The exact optimum is too expensive, and a guaranteed near answer is often enough.
- **Trade-off:** A factor-2 guarantee may be far from what a heuristic achieves on typical data, and some problems cannot be approximated.
- **When:** Use when you need a promise, not only good averages. Compare against a computable lower bound.


When an optimization problem is NP-hard (like Minimum Vertex Cover), we seek a **polynomial-time $k$-approximation algorithm** guaranteed to output a valid solution within a factor $k$ of optimal ($OPT$).

**Precise definitions.** An *optimization problem* asks, for each instance, for a feasible solution minimizing (or maximizing) a cost. An algorithm is **$k$-optimal** (a $k$-approximation, $k \ge 1$) if it runs in polynomial time and always returns a feasible solution with
- cost $\le k \cdot OPT$ for a **minimization** problem;
- value $\ge OPT / k$ for a **maximization** problem.

The key proof technique is always the same: you cannot compute $OPT$, so you find a **quantity the algorithm can see that bounds $OPT$** (a lower bound for minimization, an upper bound for maximization) and compare the output against that quantity.

### 2-Approximation for Minimum Vertex Cover (Theorem 10.1)
- **Algorithm:** While an uncovered edge $(u, v)$ exists, add **both** $u$ and $v$ to the cover and delete all edges incident to $u$ or $v$.
- **Why $\le 2 \cdot OPT$? (short exam proof):**  
  Let $M$ be the set of edges picked by the algorithm. No two edges in $M$ share an endpoint (it is a **matching**): once an edge is picked, every edge touching its endpoints is deleted, so later picks are disjoint from it. Any optimal vertex cover must contain at least one endpoint of every edge in $M$, and since the edges of $M$ are disjoint these endpoints are all different, so $OPT \ge |M|$. Our algorithm outputs $2|M|$ vertices, hence $|C| = 2|M| \le 2 \cdot OPT$. $\blacksquare$
- **Feasibility** (do not forget this half of the proof): the loop stops only when no uncovered edge remains, so $C$ is a vertex cover. **Running time:** each iteration deletes at least one edge, so at most $|E|$ iterations.
- **Tightness:** on a single edge $\{u, v\}$ the algorithm outputs 2 vertices while $OPT = 1$, so the factor 2 in the analysis cannot be improved for this algorithm.
- *Code:* `two_approx_vertex_cover` in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).

**Worked example 1 (vertex cover).** Take the 6-cycle $1\!-\!2\!-\!3\!-\!4\!-\!5\!-\!6\!-\!1$ plus the chord $\{2,5\}$, edges processed in the order $(1,2),(2,3),(3,4),(4,5),(5,6),(6,1),(2,5)$.

| Edge examined | Uncovered? | Action | Cover so far |
|---|---|---|---|
| $(1,2)$ | yes | add 1, 2 | $\{1,2\}$ |
| $(2,3)$ | no (2 in cover) | skip | $\{1,2\}$ |
| $(3,4)$ | yes | add 3, 4 | $\{1,2,3,4\}$ |
| $(4,5)$ | no (4 in cover) | skip | $\{1,2,3,4\}$ |
| $(5,6)$ | yes | add 5, 6 | $\{1,\dots,6\}$ |
| $(6,1)$, $(2,5)$ | no | skip | $\{1,\dots,6\}$ |

$M = \{(1,2),(3,4),(5,6)\}$, so $|C| = 6$. Brute force shows $OPT = 3$ (both $\{1,3,5\}$ and $\{2,4,6\}$ cover all seven edges, and no 2 vertices can cover the three disjoint edges of $M$). Ratio $6/3 = 2$, exactly the worst case allowed. (Checked by running the repo's `two_approx_vertex_cover` and a brute-force search.)

### Companion: 2-approximation for MAX-CUT (local search)
$MAX\text{-}CUT$: given an undirected graph $G = (V, E)$, split $V$ into $S$ and $\bar S$ to maximize the number of **cut edges** (edges with one endpoint on each side).
- **Algorithm:** start with any partition. While some vertex $v$ has more neighbours on its own side than on the other side, move $v$ across.
- **Termination:** each move increases the cut by (same-side neighbours) $-$ (cross neighbours) $\ge 1$, and the cut is at most $|E|$, so there are at most $|E|$ moves, each found in polynomial time.
- **Ratio:** at the end, every vertex has $\text{cross}(v) \ge \deg(v)/2$. Summing over all vertices counts each cut edge twice: $2 \cdot \text{cut} = \sum_v \text{cross}(v) \ge \tfrac12 \sum_v \deg(v) = |E| \ge OPT$. So $\text{cut} \ge OPT/2$. $\blacksquare$

**Worked example 2 (MAX-CUT).** Vertices $1..5$, edges $12, 13, 23, 24, 34, 45, 35$ ($|E| = 7$). Start with all vertices on side $A$ (cut $= 0$) and scan $v = 1, 2, \dots$ for an improving move:
1. Vertex 1: neighbours 2, 3 both on $A$ → move 1 to $B$. Cut $= \{12, 13\}$, size 2.
2. Vertex 2: neighbours 3, 4 on $A$, 1 on $B$ (2 same vs 1 cross) → move 2 to $B$. Cut $= \{13, 23, 24\}$, size 3.
3. Vertices 1, 2, 3 are now balanced or better; vertex 4: neighbours 3, 5 on $A$, 2 on $B$ → move 4 to $B$. Cut $= \{13, 23, 34, 45\}$, size 4.
4. Vertex 2: neighbours 1, 4 on $B$, 3 on $A$ → move 2 back to $A$. $B = \{1, 4\}$, $A = \{2, 3, 5\}$, cut $= \{12, 13, 24, 34, 45\}$, size 5.
5. No vertex can improve; stop. Guarantee: $\ge 7/2$, i.e. $\ge 4$. Here the result 5 actually equals $OPT$ (verified by trying all $2^5$ partitions).

---

## 10.2 Probabilistic Algorithms (BPP, Primality, Read-Once Branching Programs)

### Why this exists and when to use it

- **Problem:** Random choices give simpler or faster algorithms, sometimes with no known deterministic equal.
- **Trade-off:** A small error probability, and dependence on good randomness.
- **When:** Repeat independent trials to shrink error. Never use a fixed or predictable seed against an adversary.


### The Class BPP (Bounded-Error Probabilistic Polynomial Time)
A probabilistic TM flips unbiased coins at each step. Formally it is a nondeterministic TM in which every nondeterministic step has exactly two choices, each taken with probability $1/2$; a computation branch $b$ that makes $k$ coin flips has probability $\Pr[b] = 2^{-k}$, and $\Pr[M \text{ accepts } w]$ is the sum of $\Pr[b]$ over accepting branches. $M$ **decides $A$ with error probability $\varepsilon$** if it gives the wrong answer with probability at most $\varepsilon$ on every input. Language $A \in \text{BPP}$ if there is a poly-time probabilistic TM $M$ such that:
- $w \in A \implies \Pr[M \text{ accepts } w] \ge 2/3$,
- $w \notin A \implies \Pr[M \text{ accepts } w] \le 1/3$.
- **Amplification Lemma (Lemma 10.5 — a standard exam proof):** Running $M$ independently $k$ times and taking the **majority vote** drives the error probability down exponentially to $\le 2^{-\Omega(k)}$ (via Chernoff bounds, or the elementary counting argument below). Thus $2/3$ can be replaced by $1/2 + n^{-c}$ or $1 - 2^{-n^c}$ without changing $\text{BPP}$.
- **Related classes:**
  - **RP** (one-sided error: no false positives; false negative $\le 1/2$). Precisely: $w \in A \Rightarrow \Pr[\text{accept}] \ge 1/2$; $w \notin A \Rightarrow \Pr[\text{accept}] = 0$.
  - **coRP** (one-sided error: no false negatives; false positive $\le 1/2$).
  - **ZPP** $= \text{RP} \cap \text{coRP}$ (zero error, expected poly time — Las Vegas algorithms). *(Companion material.)*

**Proof of amplification (elementary, full).** Let $M$ have error $\varepsilon < 1/2$ (e.g. $1/3$). Machine $M_k$ runs $M$ independently $2k$ times on $w$ and outputs the majority answer (treat a tie as wrong to be safe). $M_k$ errs only if at least $k$ of the $2k$ runs err. Fix one particular pattern of which runs are right and which are wrong, with $j \ge k$ wrong runs; its probability is
$$\varepsilon^{j}(1-\varepsilon)^{2k-j} \le \varepsilon^{k}(1-\varepsilon)^{k},$$
because turning a wrong run of the pattern into a right one multiplies the probability by $(1-\varepsilon)/\varepsilon > 1$. There are at most $2^{2k}$ patterns, so
$$\Pr[M_k \text{ errs}] \le 2^{2k}\,\varepsilon^k(1-\varepsilon)^k = \big(4\varepsilon(1-\varepsilon)\big)^k.$$
Since $\varepsilon < 1/2$, the base $4\varepsilon(1-\varepsilon) < 1$; for $\varepsilon = 1/3$ it is $8/9$. Choosing $k$ a suitable constant times $n^c$ makes the error $\le 2^{-n^c}$, and $M_k$ is still polynomial time. $\blacksquare$ (Numerical check: for $\varepsilon = 1/3$ and $k = 20$, the exact majority-error probability over 40 runs is about $0.021$, below the bound $(8/9)^{20} \approx 0.095$.)

**For RP the amplification is even simpler:** run $k$ times and accept if *any* run accepts. On $w \notin A$ no run ever accepts; on $w \in A$ all $k$ runs reject with probability $\le 2^{-k}$.

**Basic inclusions (with one-line reasons).**
- $\text{P} \subseteq \text{RP}$: a deterministic machine is a probabilistic one with zero error.
- $\text{RP} \subseteq \text{NP}$: an accepting branch is a certificate; on $w \notin A$ there is none.
- $\text{RP} \subseteq \text{BPP}$: amplify RP error to $\le 1/3$ by two runs ($1/4 \le 1/3$).
- $\text{BPP}$ is closed under complement (swap accept/reject) and $\text{BPP} \subseteq \text{PSPACE}$ (try every coin sequence of polynomial length, reusing space, and count the accepting ones).
- Open: whether $\text{BPP} \subseteq \text{NP}$; many researchers conjecture $\text{BPP} = \text{P}$.

### Probabilistic Primality Testing (2nd Edition Repair Note!)
- **Goal:** Decide $PRIMES = \{\langle n \rangle \mid n \text{ is prime}\}$ in poly($\log n$) time. The input length is the number of **bits**, about $\log_2 n$; trial division up to $\sqrt n$ is exponential in that length.
- **Fermat's little theorem:** if $p$ is prime and $p \nmid a$, then $a^{p-1} \equiv 1 \pmod p$. So an $a$ with $a^{n-1} \not\equiv 1 \pmod n$ proves $n$ composite (a *Fermat witness*).
- **Why Fermat's Little Theorem alone fails:** **Carmichael numbers** (like $561 = 3 \times 11 \times 17$) are composite yet satisfy $a^{n-1} \equiv 1 \pmod n$ for every $a$ coprime to $n$.
- **Square-root lemma:** if $p$ is prime and $x^2 \equiv 1 \pmod p$, then $p \mid (x-1)(x+1)$, so $x \equiv \pm 1 \pmod p$. Hence an $x$ with $x^2 \equiv 1$ but $x \not\equiv \pm 1 \pmod n$ (a **nontrivial square root of 1**) proves $n$ composite.
- **Miller–Rabin Test (repaired in 2nd edition, crediting Victor Shoup):**  
  Write $n - 1 = d \cdot 2^s$ ($d$ odd). Pick random base $a \in \{2, \dots, n-2\}$ and compute $a^d, a^{2d}, \dots, a^{2^{s-1}d} \pmod n$ using fast modular exponentiation (`mod_pow`). If $a^d \not\equiv 1 \pmod n$ and none of the squares equals $-1 \pmod n$, then $n$ is **definitely composite** (a nontrivial square root of $1 \pmod n$ was found, or Fermat failed).
  - **Why primes always pass:** the sequence $a^d, a^{2d}, \dots, a^{2^s d} = a^{n-1}$ ends in 1 by Fermat. Look at the first 1 in it: either it is $a^d$ itself, or the entry just before it squares to 1, so by the square-root lemma that entry is $-1$. Either way the test says "probably prime".
  - **Soundness:** Every prime passes 100% of the time; every odd composite fails for at least $3/4$ of bases $a$ (so $k$ rounds give error $\le 4^{-k}$, putting $PRIMES \in \text{coRP} \subseteq \text{BPP}$). The textbook-style analysis proves the weaker but sufficient bound "at least half of the bases are witnesses", giving error $\le 2^{-k}$; the $3/4$ bound is a sharper classical result.
  - *(Historical note: In 2002, Agrawal–Kayal–Saxena (AKS) proved $PRIMES \in \text{P}$ deterministically.)*
  - **Edition warning:** Do not reproduce the flawed 1st-edition primality proof; always use the repaired strong-pseudoprime / Miller–Rabin analysis.  
  *Code:* `mod_pow`, `is_probably_prime` (catching Carmichael 561) in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).

**Fast modular exponentiation.** To compute $a^e \bmod n$, square repeatedly ($a, a^2, a^4, \dots$) and multiply together the powers matching the 1-bits of $e$. That is $O(\log e)$ multiplications of $O(\log n)$-bit numbers, so each Miller–Rabin round is polynomial in the input length.

**Proof that at least half the bases are witnesses (companion write-up of the repaired argument).** Let $n$ be an odd composite. Call $a \in \{1,\dots,n-1\}$ a *strong liar* if the test passes for base $a$. Every liar is a unit (if $\gcd(a,n) > 1$ then $a^{n-1} \not\equiv 1$), so it suffices to show the liars lie inside a **proper subgroup** of the unit group $\mathbb{Z}_n^*$: a proper subgroup has at most half the elements (Lagrange), so there are at most $(n-1)/2$ liars.
1. *Case 1: some unit $b$ has $b^{n-1} \not\equiv 1$.* The Fermat liars $F = \{a \in \mathbb{Z}_n^* : a^{n-1} \equiv 1\}$ are closed under multiplication, so they form a subgroup, proper because $b \notin F$. Strong liars are Fermat liars. Done. (This case covers every prime power $p^e$ with $e \ge 2$.)
2. *Case 2: $n$ is a Carmichael number.* Then $n$ is not a prime power, so $n = n_1 n_2$ with $\gcd(n_1, n_2) = 1$, both odd and $> 1$. Let $j^*$ be the largest $j < s$ such that some unit $b$ has $b^{d 2^{j}} \equiv -1$ ($j = 0$ works with $b = -1$ because $d$ is odd). Put $m = d\,2^{j^*}$ and $B = \{a \in \mathbb{Z}_n^* : a^m \equiv \pm 1\}$, a subgroup.
   - *Every strong liar is in $B$:* if $a^d \equiv 1$ then $a^m \equiv 1$; if $a^{d 2^i} \equiv -1$ then $i \le j^*$ by maximality, and $a^m = (a^{d2^i})^{2^{j^*-i}} \equiv \pm 1$.
   - *$B$ is proper:* take $b$ with $b^m \equiv -1$. By the Chinese Remainder Theorem pick $a$ with $a \equiv b \pmod{n_1}$ and $a \equiv 1 \pmod{n_2}$. Then $a^m \equiv -1 \pmod{n_1}$ and $a^m \equiv 1 \pmod{n_2}$, so $a^m$ is neither $1$ nor $-1$ modulo $n$: the unit $a$ is not in $B$. $\blacksquare$

**Worked example 3 (Miller–Rabin by hand).**
- $n = 97$, base $a = 5$: $96 = 3 \cdot 2^5$, so $d = 3$, $s = 5$. Chain: $5^3 = 125 \equiv 28$; $28^2 = 784 \equiv 8$; $8^2 = 64$; $64^2 = 4096 \equiv 22$; $22^2 = 484 \equiv 96 \equiv -1$. A $-1$ appears → "probably prime" (and 97 is prime).
- $n = 341 = 11 \cdot 31$, base $a = 2$: Fermat is fooled, because $2^{10} = 1024 = 3\cdot 341 + 1 \equiv 1$, hence $2^{340} \equiv 1$. Miller–Rabin: $340 = 85 \cdot 2^2$; $2^{85} = (2^{10})^8 \cdot 2^5 \equiv 32$, then $32^2 = 1024 \equiv 1$. So 32 is a nontrivial square root of 1 → **composite**, without ever finding a factor.
- A composite can fool a single base: for $n = 91 = 7 \cdot 13$, base $a = 9$ gives $90 = 45 \cdot 2$ and $9^{45} \equiv 1 \pmod{91}$, so 9 is a strong liar. That is why the test picks bases at random and repeats.

```python
# Runs with: python3 -I (standard library only)
def mr_chain(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    x = pow(a, d, n)
    seq = [x]
    for _ in range(s):
        x = x * x % n
        seq.append(x)
    return d, s, seq

print(mr_chain(97, 5))    # (3, 5, [28, 8, 64, 22, 96, 1])
print(mr_chain(341, 2))   # (85, 2, [32, 1, 1])
print(mr_chain(561, 2))   # (35, 4, [263, 166, 67, 1, 1])
```

### Read-Once Branching Programs (ROBPs) & Polynomial Identity Testing
- A **branching program** is a DAG with one start node, two output nodes labelled 0 and 1, and query nodes each labelled by a variable $x_i$ with two out-edges labelled 0 and 1. On input $x$ you follow the edge matching the queried variable's value until you reach an output node.
- A **Read-Once Branching Program** is a DAG where each internal node queries a variable $x_i$ at most **once** on any path.
- **Problem $EQ_{\text{ROBP}}$:** Given two ROBPs $B_1, B_2$, do they compute the same Boolean function? (For general branching programs the equivalence problem is coNP-complete, so read-once really matters.)
- **BPP Algorithm (Theorem 10.13):** Arithmetize each ROBP into a multilinear polynomial $p(x_1, \dots, x_m)$ over a large finite field $\mathbb{F}_q$ (with $q \ge 3m$), evaluate both polynomials at a **random point** $(r_1, \dots, r_m) \in \mathbb{F}_q^m$, and accept iff they agree. By the **Schwartz–Zippel Lemma**, two distinct degree-$m$ polynomials agree on at most $m/q \le 1/3$ of points.
- *Code:* `eval_robp` in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).

**How the arithmetization works.** Give the start node value 1. A query node labelled $x_i$ with value $v$ sends $v \cdot r_i$ along its 1-edge and $v \cdot (1 - r_i)$ along its 0-edge; every node's value is the sum of what arrives on its incoming edges. The output is the value of the output-1 node. Equivalently,
$$p_B(x) = \sum_{\text{paths } \pi \text{ to output } 1}\ \prod_{(x_i = 1) \text{ on } \pi} x_i \prod_{(x_i = 0) \text{ on } \pi} (1 - x_i).$$
**Why the algorithm is correct.**
1. On a Boolean input exactly one path is followed; its product is 1 and every other product is 0, so $p_B$ agrees with $B$'s function on $\{0,1\}^m$.
2. Read-once means no variable appears twice in a product, so every $p_B$ is **multilinear** (degree $\le 1$ in each variable). A multilinear polynomial is determined by its values on $\{0,1\}^m$ (unique multilinear extension). Hence $B_1 \equiv B_2$ as functions **iff** $p_{B_1} = p_{B_2}$ as polynomials.
3. If they differ, $p_{B_1} - p_{B_2}$ is a nonzero polynomial of degree $\le 1$ in each of $m$ variables. The Schwartz–Zippel lemma (version: degree $\le d$ in each variable gives at most an $md/q$ fraction of zeros) bounds the chance of a false "equal" by $m/q \le 1/3$. If they are equal, the test always accepts — one-sided error, so in fact $EQ_{\text{ROBP}} \in \text{coRP}$.

**Worked example 4 (ROBP).** $m = 2$, field $\mathbb{F}_7$ ($7 \ge 3m = 6$), random point $(r_1, r_2) = (3, 5)$.
$B_1$ computes $x_1 \oplus x_2$, querying $x_1$ first. Propagate (all mod 7):
- start $= 1$; the $x_1$ node sends $1 \cdot 3 = 3$ to node "$x_2$ after $x_1{=}1$" and $1 \cdot (1-3) = -2 \equiv 5$ to node "$x_2$ after $x_1{=}0$".
- From value 3: edge $x_2 = 0$ carries $3(1-5) = -12 \equiv 2$ to output 1; edge $x_2 = 1$ carries $3 \cdot 5 = 15 \equiv 1$ to output 0.
- From value 5: edge $x_2 = 1$ carries $5 \cdot 5 = 25 \equiv 4$ to output 1; edge $x_2 = 0$ carries $5(-4) = -20 \equiv 1$ to output 0.
- Output 1 $= 2 + 4 = 6$; output 0 $= 1 + 1 = 2$. Sanity check: $6 + 2 = 8 \equiv 1$, the total "mass" leaving the start node.

Algebraically $p_{B_1} = x_1(1-x_2) + (1-x_1)x_2 = x_1 + x_2 - 2x_1x_2$, and $3 + 5 - 30 = -22 \equiv 6$. ✓ An ROBP that reads $x_2$ first and also computes XOR gives the same polynomial and hence the same value 6. An ROBP for $x_1 \lor x_2$ has $p = x_1 + x_2 - x_1 x_2$, giving $8 - 15 = -7 \equiv 0 \ne 6$, so the test correctly reports "different" at this point. The chance of a wrong "same" is at most $m/q = 2/7 < 1/3$.

---

## 10.3 Alternation & The Polynomial Hierarchy (PH)

### Why this exists and when to use it

- **Problem:** Questions with *exists* and *for all* layers do not fit NP.
- **Trade-off:** It is an analysis device; no machine alternates.
- **When:** Count the alternations: one gives NP or coNP, a fixed number the polynomial hierarchy, unlimited gives PSPACE.


- An **Alternating Turing Machine (ATM)** has both **existential ($\exists$)** states (accept if *some* child accepts) and **universal ($\forall$)** states (accept if *all* children accept).
- **Formal acceptance:** in the computation tree, label accepting configurations "accept" and rejecting ones "reject", then repeatedly label an $\exists$-configuration "accept" if some child is labelled "accept" and a $\forall$-configuration "accept" if all children are. The ATM accepts $w$ if the start configuration gets labelled "accept". A nondeterministic TM is an ATM with only $\exists$ states.
- $\text{ATIME}(t(n))$ and $\text{ASPACE}(f(n))$: every branch halts within $t(n)$ steps / uses at most $f(n)$ cells. $\text{AP} = \bigcup_k \text{ATIME}(n^k)$, $\text{APSPACE} = \bigcup_k \text{ASPACE}(n^k)$, $\text{AL} = \text{ASPACE}(\log n)$.
- **Key Equivalences (Theorem 10.21):**
  $$\text{AP} = \text{PSPACE}, \qquad \text{APSPACE} = \text{EXPTIME}, \qquad \text{AL} = \text{P}$$
  *(Alternating time = deterministic space; alternating space = exponential deterministic time.)* These follow from: for $f(n) \ge n$, $\text{ATIME}(f) \subseteq \text{SPACE}(f) \subseteq \text{ATIME}(f^2)$; for $f(n) \ge \log n$, $\text{ASPACE}(f) = \text{TIME}(2^{O(f)})$.

**Proof sketches of the four simulations.**
1. *$\text{ATIME}(t) \subseteq \text{SPACE}(t)$:* evaluate the computation tree depth-first. The depth is $\le t$. Instead of storing a configuration at every level ($t^2$ space), store only the sequence of branch choices (constant size per level) and recompute the current configuration from the start when needed: $O(t)$ space.
2. *$\text{SPACE}(f) \subseteq \text{ATIME}(f^2)$:* the ATM runs a Savitch-style test $\text{CANYIELD}(c_1, c_2, t)$: if $t = 1$ check directly; otherwise **$\exists$-guess** a midpoint configuration $c_m$ (writing it costs $O(f)$ time), then **$\forall$-branch** into $\text{CANYIELD}(c_1, c_m, t/2)$ and $\text{CANYIELD}(c_m, c_2, t/2)$. With $t = 2^{O(f)}$ there are $O(f)$ levels, each costing $O(f)$ time: $O(f^2)$ total. The $\forall$-branch replaces Savitch's "check both halves one after the other", which is why time (not space) is now the cost.
3. *$\text{ASPACE}(f) \subseteq \text{TIME}(2^{O(f)})$:* an ATM using space $f \ge \log n$ has at most $n \cdot f \cdot |Q| \cdot |\Gamma|^{f} = 2^{O(f)}$ configurations. Build the configuration graph and apply the labelling rule above repeatedly until nothing changes: polynomial in $2^{O(f)}$ steps.
4. *$\text{TIME}(2^{O(f)}) \subseteq \text{ASPACE}(f)$:* view the deterministic machine's $2^{O(f)} \times 2^{O(f)}$ tableau. To check "cell $(i, j)$ contains symbol $\sigma$", the ATM **$\exists$-guesses** the three cells above it in row $i-1$, checks they produce $\sigma$, then **$\forall$-branches** to verify each of the three guesses recursively. It only ever stores a constant number of indices $i, j$, each $O(f)$ bits — so space $O(f)$, even though the tableau is exponentially large. It starts by checking that the accept state appears in the last row.

Plugging in $f = \text{poly}$ gives $\text{AP} = \text{PSPACE}$ and $\text{APSPACE} = \text{EXPTIME}$; plugging in $f = \log n$ gives $\text{AL} = \text{TIME}(2^{O(\log n)}) = \text{P}$. The cleanest single example: $TQBF \in \text{AP}$ — for $\exists x$ existentially branch on $x$'s value, for $\forall x$ universally branch, then evaluate the formula deterministically.

**Worked example 5 (alternating evaluation).** $\psi_1 = \forall x\, \exists y\, [(x \lor y) \land (\lnot x \lor \lnot y)]$. The ATM $\forall$-branches on $x$:
- $x = 0$: $\exists$-branch on $y$; $y = 1$ makes $(0 \lor 1) \land (1 \lor 0) = 1$ → this $\exists$ node accepts.
- $x = 1$: $y = 0$ gives $(1 \lor 0) \land (0 \lor 1) = 1$ → accepts.

Both children of the $\forall$ root accept, so $\psi_1$ is true ($y = \lnot x$). Now swap the quantifiers: $\psi_2 = \exists y\, \forall x\, [\dots]$. For $y = 0$, $x = 0$ falsifies $(x \lor y)$; for $y = 1$, $x = 1$ falsifies $(\lnot x \lor \lnot y)$. Neither $\exists$-child accepts, so $\psi_2$ is false. Quantifier order matters.

- **The Polynomial Hierarchy ($\text{PH}$):** Restrict an ATM to a **constant number $k$** of quantifier alternations:
  - $\Sigma_1^P = \text{NP}$ ($\exists$), $\Pi_1^P = \text{coNP}$ ($\forall$).
  - $\Sigma_2^P$ ($\exists \forall$), $\Pi_2^P$ ($\forall \exists$). Example: $MIN\text{-}FORMULA$ (formulas with no shorter equivalent formula) is in $\Pi_2^P$, and its complement is in $\Sigma_2^P$ — see Practice Problem 8. *(Earlier versions of this note placed $MIN\text{-}FORMULA$ itself in $\Sigma_2^P$; with the definition above it is the complement that has the $\exists\forall$ form.)*
  - $\text{PH} = \bigcup_k \Sigma_k^P \subseteq \text{PSPACE}$.
  - *Collapse property:* If $\text{P} = \text{NP}$, the entire Polynomial Hierarchy collapses to $\text{P}$.
- **Quantifier characterization (equivalent and easier to use):** $A \in \Sigma_k^P$ iff there are a polynomial $p$ and a poly-time predicate $R$ with
  $$x \in A \iff \exists y_1\, \forall y_2\, \exists y_3 \cdots Q_k y_k\ R(x, y_1, \dots, y_k),\quad |y_i| \le p(|x|).$$
  $\Pi_k^P$ is the same with $\forall$ first; $\Pi_k^P = \text{co}\Sigma_k^P$.
- **Why $\text{P} = \text{NP}$ collapses PH (proof by induction):** if $\text{P} = \text{NP}$ then also $\text{coNP} = \text{P}$. Suppose $\Sigma_k^P = \text{P}$. For $A \in \Sigma_{k+1}^P$, write $x \in A \iff \exists y_1\, [\forall y_2 \cdots R]$; the bracket, as a language of pairs $(x, y_1)$, is in $\Pi_k^P = \text{co}\Sigma_k^P = \text{P}$. So $A$ is "$\exists y_1$ + poly-time check", i.e. in $\text{NP} = \text{P}$.
- **Why $\text{PH} \subseteq \text{PSPACE}$:** a $\Sigma_k^P$ condition can be evaluated by $k$ nested loops over all $y_i$ of polynomial length, reusing space.

---

## 10.4 Interactive Proof Systems ($\text{IP} = \text{PSPACE}$)

### Why this exists and when to use it

- **Problem:** A weak computer wants to check a claim from a powerful, untrusted one.
- **Trade-off:** Interaction and private randomness, with a small chance of being fooled.
- **When:** Think of this for verifying outsourced computation. Soundness must hold against every prover, not the honest one.


- Two parties: a **computationally unbounded Prover ($P$)** (can be dishonest!) and a **probabilistic polynomial-time Verifier ($V$)** exchanging messages.
- Language $A \in \text{IP}$ iff:
  - **Completeness:** $w \in A \implies \exists P$ such that $\Pr[V \text{ accepts } w] \ge 2/3$.
  - **Soundness:** $w \notin A \implies \forall P^*$, $\Pr[V \text{ accepts } w] \le 1/3$.
- Formal details: the interaction lasts a polynomial number of rounds, every message has polynomial length, and the verifier's coins are **private**. The constants $2/3$ and $1/3$ can be amplified by sequential repetition, as for BPP.
- **Easy inclusions:** $\text{NP} \subseteq \text{IP}$ (the prover sends a certificate, the verifier checks it with no randomness) and $\text{BPP} \subseteq \text{IP}$ (the verifier ignores the prover). The power of IP comes from combining both.
- **Classic Protocol — Graph Non-Isomorphism ($GNI \in \text{IP}$):**
  1. Verifier secretly flips a coin $b \in \{0, 1\}$, picks a random permutation $\pi$, and sends $H = \pi(G_b)$ to Prover.
  2. Prover responds with a bit $b'$; Verifier accepts iff $b' = b$.
  - If $G_0 \not\cong G_1$, unbounded Prover can always tell which graph $H$ came from (accepts with prob 1).
  - If $G_0 \cong G_1$, $H$ is identically distributed whether $b=0$ or $b=1$, so even an all-powerful cheating Prover can guess $b$ with prob at most $1/2$.
  - One round therefore has soundness error $1/2$, which is not yet $\le 1/3$: run the round **twice** (or $k$ times) with fresh coins and accept only if the prover is right every time. Completeness stays 1; soundness error becomes $1/4$ (or $2^{-k}$).
  - $GNI$ is in coNP but not known to be in NP: there is no obvious short certificate for non-isomorphism, yet interaction plus private coins gives a convincing proof.
  - *Code:* `verify_graph_isomorphism` in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).
- **Shamir's Theorem (Theorem 10.29):** **$\text{IP} = \text{PSPACE}$.** (Proved by arithmetizing $TQBF$ into low-degree polynomials and running the **Sum-Check Protocol**.)

**Worked example 6 (GNI).** $G_0$ = the path $0-1-2-3$ and $G_1$ = the star with centre 0 and leaves 1, 2, 3. Both have 4 vertices and 3 edges, but the degree sequences $(1,2,2,1)$ and $(3,1,1,1)$ differ, so $G_0 \not\cong G_1$. If the verifier sends $H$ with edges $\{2,0\},\{0,3\},\{3,1\}$, the honest prover sees degrees $(2,1,1,2)$, no vertex of degree 3, and answers $b' = 0$. Indeed $\pi = (0 \mapsto 2, 1 \mapsto 0, 2 \mapsto 3, 3 \mapsto 1)$ maps $G_0$ onto $H$ (`verify_graph_isomorphism(4, path, H, [2,0,3,1])` returns `True`).

**$\text{IP} \subseteq \text{PSPACE}$ (sketch).** For a fixed verifier and input, the best prover strategy is found by evaluating the tree of all message sequences and verifier coin outcomes: at prover nodes take the maximum acceptance probability, at verifier nodes the average. The tree has polynomial depth, so depth-first evaluation uses polynomial space. Accept iff the optimum is $\ge 2/3$.

**The sum-check protocol (core of $\text{PSPACE} \subseteq \text{IP}$).** First the warm-up $\#SAT \in \text{IP}$: the prover claims a formula $\phi(x_1,\dots,x_m)$ has exactly $k$ satisfying assignments.
1. **Arithmetize** over a prime field $\mathbb{F}_q$: $\lnot a \mapsto 1 - a$, $a \land b \mapsto ab$, $a \lor b \mapsto 1 - (1-a)(1-b) = a + b - ab$. The resulting polynomial $p$ equals $\phi$ on 0/1 inputs and has degree at most $|\phi|$ in each variable. Then $\#\phi = \sum_{x \in \{0,1\}^m} p(x)$; choose $q > 2^m$ so the count is determined by its value mod $q$.
2. **Round $i$** ($i = 1..m$): with $r_1, \dots, r_{i-1}$ already fixed, the honest prover sends the univariate polynomial
   $$g_i(z) = \sum_{x_{i+1},\dots,x_m \in \{0,1\}} p(r_1, \dots, r_{i-1}, z, x_{i+1}, \dots, x_m).$$
   The verifier checks $g_1(0) + g_1(1) = k$ (round 1) or $g_i(0) + g_i(1) = g_{i-1}(r_{i-1})$ (later rounds), then picks a fresh random $r_i \in \mathbb{F}_q$.
3. **Final check:** the verifier evaluates $p(r_1, \dots, r_m)$ itself (easy: plug numbers into the formula) and checks it equals $g_m(r_m)$.

*Soundness:* if the claim $k$ is false, then to survive round 1 the prover must send some $\tilde g_1 \neq g_1$. Two distinct polynomials of degree $\le d$ agree on at most $d$ points, so with probability $\ge 1 - d/q$ the value $\tilde g_1(r_1)$ is again a false claim about the next sum. The lie must propagate to the end, where the verifier checks directly. Union bound: $\Pr[\text{fooled}] \le m d / q$, tiny for large $q$. *Completeness:* the honest prover passes every check with probability 1.

For $TQBF$, $\forall x$ is arithmetized as the product $P(x{=}0) \cdot P(x{=}1)$ and $\exists x$ as $1 - (1 - P(x{=}0))(1 - P(x{=}1))$. Products can double degrees at every quantifier, so the full proof inserts **degree-reduction (linearization) steps** — replace $p$ by $(1-x)\,p|_{x=0} + x\,p|_{x=1}$, which has the same values on 0/1 and degree $\le 1$ in $x$ — between quantifiers, and runs a sum-check-like round for each operator. Since $TQBF$ is PSPACE-complete, $\text{PSPACE} \subseteq \text{IP}$.

**Worked example 7 (sum-check, honest run).** $\phi = (x_1 \lor x_2) \land (\lnot x_1 \lor x_3)$. Satisfying assignments: $x_1 = 0$ forces $x_2 = 1$ ($x_3$ free, 2 ways); $x_1 = 1$ forces $x_3 = 1$ ($x_2$ free, 2 ways): $k = 4$. Arithmetize: $p = A \cdot B$ with $A = x_1 + x_2 - x_1x_2$, $B = 1 - x_1 + x_1x_3$. Field $\mathbb{F}_{13}$ ($13 > 2^3$); suppose the verifier's random choices are $r_1 = 4$, $r_2 = 7$, $r_3 = 11$.

```text
Round 1: g1(z) = [A(z,0)+A(z,1)] * [B(z,0)+B(z,1)] = (z+1)(2-z) = -z^2 + z + 2
         check g1(0)+g1(1) = 2 + 2 = 4 = k                          OK
         r1 = 4:  g1(4) = -16 + 4 + 2 = -10 = 3 (mod 13)
Round 2: g2(z) = A(4,z) * [B(4,0)+B(4,1)] = (4 - 3z)(-3 + 1) = 6z - 8
         check g2(0)+g2(1) = -8 + -2 = -10 = 3 = g1(4)  (mod 13)     OK
         r2 = 7:  g2(7) = 42 - 8 = 34 = 8 (mod 13)
Round 3: g3(z) = A(4,7) * B(4,z) = (-17)(4z - 3) = 51 - 68z
         check g3(0)+g3(1) = 51 + (-17) = 34 = 8 = g2(7) (mod 13)    OK
         r3 = 11: g3(11) = 51 - 748 = -697 = 5 (mod 13)
Final:   verifier computes p(4,7,11) = A(4,7)*B(4,11) = (-17)(41) = -697 = 5   OK -> accept
```

(Every value above was recomputed by a script that interpolates each $g_i$ from its values at $z = 0, 1, 2$.) In this toy field the soundness bound $md/q = 3 \cdot 2/13$ is weak; real runs use a much larger prime.

---

## 10.5 Parallel Computation (The Class NC)

### Why this exists and when to use it

- **Problem:** More processors help only if the work splits.
- **Trade-off:** Low depth can mean more total work.
- **When:** Look for associative operations and tree-shaped dependencies. If the task is P-complete, do not expect a dramatic parallel speedup.


- Model: **Uniform families of Boolean circuits** with **polynomial size** ($n^{O(1)}$ processors/gates) and **polylogarithmic depth** ($O(\log^k n)$ parallel time).
- **Definitions.** A circuit family $(C_0, C_1, \dots)$ has one circuit per input length, built from AND, OR (fan-in 2) and NOT gates. **Size** = number of gates (≈ hardware/processors); **depth** = longest input-to-output path (≈ parallel time). The family is **uniform** if some log-space transducer outputs $\langle C_n \rangle$ on input $1^n$ (without uniformity, circuit families could even "decide" undecidable unary languages). $\text{NC}^k$ = languages decided by uniform families of size $n^{O(1)}$ and depth $O(\log^k n)$.
- **$\text{NC} = \bigcup_{k \ge 1} \text{NC}^k$** ("Nick's Class" — problems efficiently parallelizable).
- **Examples in $\text{NC}$:** Parity, binary addition, prefix sums ($O(\log n)$ depth via tree doubling), matrix multiplication, $PATH$ ($\text{NL} \subseteq \text{NC}^2$).
  - *Parity* $\in \text{NC}^1$: a balanced binary tree of XOR gadgets (each a constant-depth AND/OR/NOT circuit) has depth $O(\log n)$.
  - *Boolean matrix product* $\in \text{NC}^1$: $(AB)_{ij} = \bigvee_{k} (A_{ik} \land B_{kj})$ — one layer of ANDs, then an OR-tree of depth $\lceil \log_2 n \rceil$.
- **Master Inclusion:** $\text{NC}^1 \subseteq \text{L} \subseteq \text{NL} \subseteq \text{NC}^2 \subseteq \text{NC} \subseteq \text{P}$.
  - $\text{NC}^1 \subseteq \text{L}$: evaluate the output gate recursively. A gate is identified by its path from the output (a left/right string of length $O(\log n)$), and the recursion needs only that path plus a few bits per level, so $O(\log n)$ space; uniformity lets the log-space machine find each gate's inputs.
  - $\text{NL} \subseteq \text{NC}^2$: for an NL machine, form the adjacency matrix $G$ of its configuration graph (polynomially many configurations). Compute the reflexive transitive closure by squaring $(I \lor G)$ about $\log_2(\#\text{configs}) = O(\log n)$ times; each Boolean squaring has depth $O(\log n)$, total $O(\log^2 n)$. Accept iff the start configuration reaches the accepting one.
  - $\text{NC} \subseteq \text{P}$: generate $C_n$ in log space (hence polynomial time) and evaluate it gate by gate.
- **P-complete problems** (e.g., Circuit Value Problem $CVP$) are the "inherently sequential" problems in P: if any P-complete problem is in $\text{NC}$, then $\text{NC} = \text{P}$.
  - *Definition:* $B$ is P-complete if $B \in \text{P}$ and every $A \in \text{P}$ is **log-space** reducible to $B$. (Polynomial-time reductions would be useless inside P: every nontrivial problem in P would be complete.)
  - *$CVP$ is P-complete:* given a poly-time TM and input $w$, its tableau can be written, cell by cell, as a circuit whose gates compute each cell from the three cells above it; a log-space transducer can output this circuit. *Why $B \in \text{NC}$ gives $\text{NC} = \text{P}$:* log-space reductions are computable in $\text{NC}^2$, and composing an $\text{NC}^2$ reduction with an NC circuit for $B$ gives an NC circuit for $A$.
- *Code:* `parallel_prefix_sum` ($O(\log n)$ rounds) in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).

**Worked example 8 (parallel prefix sums).** Input $[3,1,4,1,5,9,2,6]$. In each round, every position $i \ge \text{offset}$ adds, in parallel, the old value at $i - \text{offset}$:

| Round (offset) | Array after the round |
|---|---|
| 1 | $[3, 4, 5, 5, 6, 14, 11, 8]$ |
| 2 | $[3, 4, 8, 9, 11, 19, 17, 22]$ |
| 4 | $[3, 4, 8, 9, 14, 23, 25, 31]$ |

After $\lceil \log_2 8 \rceil = 3$ rounds position $i$ holds $a_0 + \dots + a_i$ (check: $3+1+4+1+5+9+2+6 = 31$). Invariant: after the round with offset $2^j$, position $i$ holds the sum of the last $\min(i+1, 2^{j+1})$ inputs ending at $i$. That is $O(\log n)$ rounds with $n$ processors — the repo function returns exactly this array and `rounds = 3`.

---

## 10.6 Cryptography & One-Way Functions

### Why this exists and when to use it

- **Problem:** Here hardness protects secrets.
- **Trade-off:** Security rests on unproved assumptions and on average-case, not worst-case, hardness.
- **When:** Use vetted libraries. NP-hardness alone does not make a cipher, and textbook RSA is not secure.


- **Private-key setting.** Sender and receiver share a secret key. The **one-time pad** XORs the message with a uniformly random key of the same length: ciphertext $c = m \oplus k$, decryption $c \oplus k = m$. Every ciphertext is equally likely for every message, so it is perfectly secure, but the key is as long as all the traffic and cannot be reused. Example: $m = 10110010$, $k = 01101100$ gives $c = 11011110$, and $c \oplus k = 10110010$.
- **Public-key setting.** Everyone can encrypt with a public key; only the holder of the private key can decrypt. Security can then only be *computational* — this is where complexity theory enters.
- **One-way function:** Easy to compute ($f(x)$ in poly time), hard to invert on average (no poly-time algorithm finds $x'$ with $f(x') = f(x)$ except with negligible probability).
  - Precisely (length-preserving $f$): for every probabilistic poly-time $M$, every $c$, and all sufficiently large $n$, for $w$ uniformly random of length $n$, $\Pr[M(f(w)) = y \text{ with } f(y) = f(w)] \le n^{-c}$. "Negligible" means smaller than every inverse polynomial. A **one-way permutation** is a one-way function that is a bijection on each length.
- **Trapdoor one-way function:** Easy to invert *only* if you know a secret trapdoor key.
  - Formally: a poly-time generator produces pairs (public index, trapdoor); each indexed function is easy to compute and one-way without the trapdoor, while a poly-time algorithm given the trapdoor inverts it.
  - **RSA example:** Public key $(n = pq, e)$, encrypt $c = m^e \bmod n$. Without factoring $n$, inverting is believed intractable; with trapdoor $d = e^{-1} \bmod (p-1)(q-1)$, decrypt $m = c^d \bmod n$.
  - *Why decryption works:* $ed = 1 + t\,\varphi(n)$ with $\varphi(n) = (p-1)(q-1)$. If $\gcd(m, n) = 1$, Euler's theorem gives $m^{ed} = m \cdot (m^{\varphi(n)})^t \equiv m$. If $p \mid m$, both sides are $0 \bmod p$, and mod $q$ the same Fermat argument applies; the Chinese Remainder Theorem combines the two.
  - *Code:* `rsa_roundtrip` in [ch10.rs](../src/ch10.rs) and [ch10.py](../python/ch10.py).
- **Important distinction:** Cryptography requires **average-case** hardness (random keys must be hard to crack), whereas NP-completeness only addresses **worst-case** hardness.
- **One-way functions imply $\text{P} \neq \text{NP}$** (Practice Problem 11), so proving that one-way functions exist is at least as hard as separating P from NP. The converse is not known: $\text{P} \neq \text{NP}$ alone is not known to give one-way functions.

**Worked example 9 (toy RSA).** $p = 43$, $q = 59$: $n = 2537$, $\varphi(n) = 42 \cdot 58 = 2436$. Take $e = 5$ ($\gcd(5, 2436) = 1$).
- *Trapdoor:* $2436 = 5 \cdot 487 + 1$, so $5 \cdot (-487) \equiv 1$, i.e. $d = 2436 - 487 = 1949$. Check: $5 \cdot 1949 = 9745 = 4 \cdot 2436 + 1$.
- *Encrypt* $m = 1000$ by repeated squaring: $1000^2 = 1{,}000{,}000 \equiv 422$; $1000^4 \equiv 422^2 = 178{,}084 \equiv 494$; $1000^5 \equiv 494 \cdot 1000 = 494{,}000 \equiv 1822$. So $c = 1822$.
- *Decrypt:* $1822^{1949} \bmod 2537 = 1000$ (computed with fast exponentiation; the repo's `rsa_roundtrip(43, 59, 5, 1000)` returns `(1822, 1000)`).

---

## Final Exam Big-Picture Complexity Map (Chapters 7–10)

$$\text{NC}^1 \subseteq \text{L} \subseteq \text{NL} = \text{coNL} \subseteq \text{NC}^2 \subseteq \text{P} \subseteq \begin{cases} \text{BPP} \\ \text{NP}, \text{coNP} \end{cases} \subseteq \text{PH} \subseteq \text{PSPACE} = \text{NPSPACE} = \text{AP} = \text{IP} \subseteq \text{EXPTIME}$$

Reading notes: $\text{BPP} \subseteq \text{PH}$ is a known but harder theorem (BPP lies in $\Sigma_2^P \cap \Pi_2^P$), included here as companion material; the elementary facts you should be able to prove are $\text{BPP} \subseteq \text{PSPACE}$ and $\text{RP} \subseteq \text{NP}$. The only *proven* strict separations along this line come from the hierarchy theorems of Chapter 9 (e.g. $\text{NL} \subsetneq \text{PSPACE}$, $\text{P} \subsetneq \text{EXPTIME}$).

---

## Common Mistakes and Exam Traps

1. **Forgetting feasibility or the bound on $OPT$.** An approximation proof has three parts: the output is feasible, the algorithm is polynomial, and the output compares to a *provable* bound on $OPT$ (here the matching size). "Each step picks at most two vertices" is not a proof.
2. **Comparing to the wrong side.** For maximization, a $k$-approximation guarantees value $\ge OPT/k$, not $\le k \cdot OPT$.
3. **Measuring primality time in $n$ instead of $\log n$.** Trial division takes about $\sqrt n = 2^{(\log_2 n)/2}$ steps — exponential in the input length.
4. **Calling Miller–Rabin two-sided.** It never rejects a prime; errors happen only on composites. So $COMPOSITES \in \text{RP}$ and $PRIMES \in \text{coRP}$.
5. **"A probably-prime answer for one base proves primality."** Strong liars exist (9 for 91); only repetition with independent random bases gives small error.
6. **Amplifying BPP by "accept if any run accepts".** That works for RP only; for two-sided error you need the majority vote.
7. **Dropping "read-once".** If a variable can be read twice, path products contain $x_i^2$, the polynomial is no longer multilinear, and equal functions can give different polynomials (Practice Problem 7).
8. **Too small a field.** Schwartz–Zippel gives error $\le m/q$; with $q < 3m$ the bound exceeds $1/3$. In sum-check, $q$ must also exceed the largest possible count ($2^m$).
9. **Quantifier order in PH.** $\exists\forall$ is $\Sigma_2$, $\forall\exists$ is $\Pi_2$; swapping quantifiers can change the truth value (Worked example 5) and the class.
10. **Public coins in GNI.** If the prover sees $b$ (or $\pi$), soundness collapses. Also remember one round has error $1/2$, which must be amplified to reach $1/3$.
11. **Using poly-time reductions for P-completeness.** Within P you need log-space (or NC) reductions.
12. **"NP-hard implies good for cryptography."** Crypto needs average-case hardness and one-way functions; worst-case NP-hardness is not known to suffice.

---

## Cheat Sheet

| Topic | Key fact | Why |
|---|---|---|
| Vertex Cover | Take both ends of a maximal matching: $\le 2\,OPT$ | $OPT \ge \lvert M \rvert$ |
| MAX-CUT | Local search: cut $\ge \lvert E \rvert/2 \ge OPT/2$ | each vertex has cross-degree $\ge \deg/2$ |
| BPP amplification | $2k$ runs, majority: error $\le (4\varepsilon(1-\varepsilon))^k$ | count patterns, each $\le \varepsilon^k(1-\varepsilon)^k$ |
| RP amplification | $k$ runs, accept if any: error $\le 2^{-k}$ | one-sided error |
| Miller–Rabin | $n-1 = d2^s$; prime ⇒ chain starts at 1 or hits $-1$ | square roots of 1 mod a prime are $\pm 1$ |
| MR error | composite fools $\le 1/2$ (sharper: $1/4$) of bases | liars lie in a proper subgroup |
| ROBP | multilinear arithmetization, random point in $\mathbb{F}_q$, $q \ge 3m$ | unique multilinear extension + Schwartz–Zippel |
| Alternation | $\text{ATIME}(f) \subseteq \text{SPACE}(f) \subseteq \text{ATIME}(f^2)$; $\text{ASPACE}(f) = \text{TIME}(2^{O(f)})$ | DFS; Savitch with $\exists/\forall$; config graph; tableau |
| PH | $\Sigma_k^P$: $\exists\forall\exists\cdots$ ($k$ blocks) + poly-time $R$ | $\text{P} = \text{NP}$ ⇒ $\text{PH} = \text{P}$ |
| IP | completeness $\ge 2/3$ for some $P$, soundness $\le 1/3$ for all $P^*$ | $\text{IP} = \text{PSPACE}$ |
| GNI | random $\pi(G_b)$, prover names $b$ | isomorphic ⇒ same distribution |
| Sum-check | $g_i(0) + g_i(1) = g_{i-1}(r_{i-1})$, final direct check | a lie survives a round with prob $\le d/q$ |
| NC | uniform, poly size, $O(\log^k n)$ depth | $\text{NC}^1 \subseteq \text{L} \subseteq \text{NL} \subseteq \text{NC}^2 \subseteq \text{P}$ |
| P-complete | log-space reductions; $CVP$ complete | in NC ⇒ $\text{NC} = \text{P}$ |
| Crypto | one-way ⇒ $\text{P} \neq \text{NP}$; RSA trapdoor $d = e^{-1} \bmod \varphi(n)$ | invert bit by bit if $\text{P} = \text{NP}$ |

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Compare the matching 2-approximation with exact vertex cover on random graphs." Predict the worst ratio.
2. "Find the smallest composite fooling Miller–Rabin with base 2."
3. "Attack textbook RSA in two ways that padding prevents."

## Practice Exam Questions (with Full Solutions)

1. **Q:** Explain why the 2-approximation algorithm for Vertex Cover cannot be beaten to ratio $2$ by simply picking the endpoint of higher degree without further analysis — and prove why picking *both* endpoints of a maximal matching guarantees $\le 2 \cdot OPT$.  
   **Solution.** *Proof for the matching algorithm.* (i) Feasible: it stops only when every edge has an endpoint in $C$. (ii) Polynomial: each iteration removes $\ge 1$ edge, so at most $|E|$ iterations of $O(|E|)$ work. (iii) Ratio: the picked edges $M$ are pairwise disjoint, because picking $(u,v)$ deletes every edge touching $u$ or $v$. Any vertex cover, in particular an optimal one, contains an endpoint of each edge of $M$, and these endpoints are distinct, so $OPT \ge |M|$. The output has size $2|M| \le 2\,OPT$. *Why the higher-degree rule needs separate analysis:* the argument above relies on a lower bound on $OPT$ that the algorithm itself produces (the matching). Picking one vertex per step produces no such certificate — the edges handled need not be disjoint, so nothing says $OPT$ is at least the number of steps. In fact the greedy "highest degree first" rule is known to have an approximation ratio that grows like $\log n$ on suitably built bipartite graphs, so it is *not* a constant-factor algorithm. The matching algorithm's analysis is tight: a single edge gives output 2 versus $OPT = 1$.

2. **Q:** Why does the Fermat primality test fail on $561$, and how does Miller–Rabin catch it?  
   **Solution.** $561 = 3 \times 11 \times 17$ is a Carmichael number: for each prime factor $p$, $p - 1 \in \{2, 10, 16\}$ divides $560$, so for $\gcd(a, 561) = 1$ we have $a^{560} \equiv 1$ modulo 3, 11 and 17, hence modulo 561 (CRT). Every base coprime to 561 is a Fermat liar. Miller–Rabin factors $560 = 35 \cdot 2^4$ and, for $a = 2$, computes the chain $2^{35} \equiv 263$, $2^{70} \equiv 166$, $2^{140} \equiv 67$, $2^{280} \equiv 1 \pmod{561}$. The chain does not start at 1, and the entry just before the first 1 is $67 \not\equiv \pm 1$, yet $67^2 \equiv 1$. A prime has no nontrivial square roots of 1, so 561 is composite. (Indeed $\gcd(67 - 1, 561) = 33$ even exposes a factor.)

3. **Q:** In the Graph Non-Isomorphism interactive proof, why is it essential that the Verifier's coin flip $b$ and permutation $\pi$ be **private** (hidden from the Prover)?  
   **Solution.** Soundness rests on this: when $G_0 \cong G_1$, the graph $H = \pi(G_b)$ is a uniformly random relabelling of the same graph whichever $b$ was chosen, so $H$ carries no information about $b$, and any prover's answer is correct with probability exactly $1/2$ per round. If the prover saw $b$, it would simply echo it and be accepted with probability 1 on every isomorphic pair. If it saw only $\pi$, it could compute $\pi^{-1}(H) = G_b$, compare it with $G_0$ and $G_1$, and recover $b$ (whenever $G_0 \neq G_1$ as labelled graphs). Either leak makes the verifier accept false claims, breaking soundness; completeness is unaffected.

4. **Q:** Run the MAX-CUT local-search algorithm on the 4-cycle $a\!-\!b\!-\!c\!-\!d\!-\!a$ plus the chord $\{a, c\}$, starting from $S = \{a, b\}$, $\bar S = \{c, d\}$. What does the guarantee promise, and what is $OPT$?  
   **Solution.** Edges: $ab, bc, cd, da, ac$ ($|E| = 5$). Initial cut: $bc, da, ac$ → 3. Check each vertex: $a$ has neighbour $b$ on its side and $d, c$ across (1 vs 2), no move. $b$: $a$ same, $c$ across — balanced, no move. $c$: $d$ same; $b, a$ across, no move. $d$: $c$ same, $a$ across — balanced, no move. So the algorithm stops at cut 3. Guarantee: $\ge |E|/2 = 2.5$, so $\ge 3$ — met. $OPT$: triangle $a, b, c$ loses at least one of its edges in any partition, and so does triangle $a, c, d$; both triangles share only the edge $ac$, so at least one edge is uncut, giving $OPT \le 4$. The partition $\{a, c\}$ vs $\{b, d\}$ cuts $ab, bc, cd, da$, so $OPT = 4$. The local optimum 3 respects the factor-2 guarantee but is not optimal.

5. **Q:** A BPP machine has error $1/3$. Using the bound $(4\varepsilon(1-\varepsilon))^k$ for the majority over $2k$ runs, how many runs guarantee error $\le 2^{-20}$? How many runs would an RP machine with error $1/2$ need?  
   **Solution.** We need $(8/9)^k \le 2^{-20}$, i.e. $k \ge 20 \ln 2 / \ln(9/8) = 13.863 / 0.11778 \approx 117.7$. So $k = 118$, i.e. $2k = 236$ runs (checked: $(8/9)^{118} \le 2^{-20} < (8/9)^{117}$). The bound is loose — the true error is much smaller — but it is what the proof guarantees. For RP: $k$ runs, accept if any accepts, error $\le 2^{-k}$, so 20 runs suffice.

6. **Q:** Prove $\text{RP} \subseteq \text{NP}$ and $\text{RP} \subseteq \text{BPP}$. Is $\text{coRP} \subseteq \text{NP}$ known?  
   **Solution.** Let $M$ witness $A \in \text{RP}$, running in time $n^c$. *NP:* view $M$'s coin flips as nondeterministic choices. If $w \in A$, at least half the branches accept, in particular one does, so the NTM accepts. If $w \notin A$, no branch accepts. Hence $A \in \text{NP}$ (certificate = an accepting coin sequence, length $\le n^c$). *BPP:* run $M$ twice and accept if either run accepts. For $w \notin A$ the acceptance probability is $0 \le 1/3$; for $w \in A$ the rejection probability is $\le (1/2)^2 = 1/4$, so acceptance is $\ge 3/4 \ge 2/3$. *coRP:* the same argument gives $\text{coRP} \subseteq \text{coNP}$; whether $\text{coRP} \subseteq \text{NP}$ is open (it would follow from, e.g., $\text{NP} = \text{coNP}$).

7. **Q:** Show by example why the $EQ_{\text{ROBP}}$ algorithm is incorrect for branching programs that may read a variable twice.  
   **Solution.** Let $B$ query $x_1$, and on $x_1 = 1$ query $x_1$ again, going to output 1 on that second 1-edge (all other edges go to output 0). $B$ computes the function $x_1$, exactly like the one-node ROBP $B'$. Arithmetizing $B$ gives the path product $x_1 \cdot x_1 = x_1^2$, while $B'$ gives $x_1$. On Boolean inputs both agree ($0^2 = 0$, $1^2 = 1$), but as polynomials they differ: at $r_1 = 3$ in $\mathbb{F}_7$ we get $9 \equiv 2$ versus $3$. The test would declare these equivalent programs different. The step that fails is "same function ⇒ same polynomial", which needs both polynomials to be multilinear — guaranteed only by read-once.

8. **Q:** Let $MIN\text{-}FORMULA = \{\langle\phi\rangle : \phi$ is a Boolean formula and no shorter formula is equivalent to $\phi\}$. Show $\overline{MIN\text{-}FORMULA} \in \Sigma_2^P$ (so $MIN\text{-}FORMULA \in \Pi_2^P$), and conclude that $\text{P} = \text{NP}$ would put $MIN\text{-}FORMULA$ in $\text{P}$.  
   **Solution.** For a well-formed $\phi$, $\phi \notin MIN\text{-}FORMULA$ iff $\exists \psi$ with $|\psi| < |\phi|$ such that $\forall$ assignments $x$, $\psi(x) = \phi(x)$. The witness $\psi$ is shorter than the input, the assignment $x$ has at most $|\phi|$ bits, and checking $\psi(x) = \phi(x)$ takes polynomial time. This is the $\exists\forall$ form, so the complement is in $\Sigma_2^P$; complementing gives $\forall\psi\,\exists x\,[\psi(x) \neq \phi(x)]$, i.e. $MIN\text{-}FORMULA \in \Pi_2^P$. As an ATM: universally branch over all shorter $\psi$, then existentially guess a distinguishing $x$. If $\text{P} = \text{NP}$, the inner predicate "$\exists x\, \psi(x) \neq \phi(x)$" is an NP property of $(\phi, \psi)$, hence in P; then "$\forall \psi$ [poly-time check]" is a coNP property, and $\text{coNP} = \text{P}$. So $MIN\text{-}FORMULA \in \text{P}$, an instance of the collapse $\text{PH} = \text{P}$.

9. **Q:** Run the sum-check protocol over $\mathbb{F}_7$ for $\phi = x_1 \lor x_2$, claimed count $k = 3$, with verifier choices $r_1 = 2$, $r_2 = 5$. Then explain what a prover claiming $k = 4$ must do and how likely it is to escape.  
   **Solution.** $p = x_1 + x_2 - x_1x_2$. Round 1: $g_1(z) = p(z,0) + p(z,1) = z + (z + 1 - z) = z + 1$; check $g_1(0) + g_1(1) = 1 + 2 = 3 = k$ ✓. With $r_1 = 2$: $g_1(2) = 3$. Round 2: $g_2(z) = p(2, z) = 2 + z - 2z = 2 - z$; check $g_2(0) + g_2(1) = 2 + 1 = 3 = g_1(2)$ ✓. With $r_2 = 5$: $g_2(5) = -3 \equiv 4$. Final: $p(2, 5) = 2 + 5 - 10 = -3 \equiv 4$ ✓, accept. *Cheating with $k = 4$:* the prover must send some $\tilde g_1$ of degree $\le 1$ with $\tilde g_1(0) + \tilde g_1(1) = 4$, so $\tilde g_1 \neq g_1$; two distinct lines meet in at most one point of $\mathbb{F}_7$. Unless $r_1$ hits that point (probability $\le 1/7$), the value $\tilde g_1(r_1)$ is a false claim about $\sum_{x_2} p(r_1, x_2)$; in round 2 the same reasoning applies (another $\le 1/7$), after which the final direct evaluation exposes the lie. Total escape probability $\le 2/7$ ($= md/q$ with $m = 2$, $d = 1$); a larger field drives it toward 0.

10. **Q:** Show $PATH \in \text{NC}^2$ and estimate the depth for a graph with $n = 1024$ vertices.  
    **Solution.** Let $A$ be the adjacency matrix with 1s added on the diagonal ($A_{ii} = 1$). Then $(A^{t})_{ij} = 1$ (Boolean product) iff there is a path of length $\le t$ from $i$ to $j$. Squaring $\lceil \log_2 n \rceil$ times gives $A^{2^{\lceil \log_2 n \rceil}}$, which covers all paths (a simple path has $< n$ edges). One Boolean squaring computes each entry $\bigvee_k (A_{ik} \land A_{kj})$ with $n^3$ AND gates in one layer and OR-trees of depth $\lceil \log_2 n \rceil$: depth $O(\log n)$, size $O(n^3)$. In total, $O(\log n)$ squarings × $O(\log n)$ depth $= O(\log^2 n)$ depth and $O(n^3 \log n)$ size; the construction is clearly log-space uniform. Output the entry $(s, t)$. For $n = 1024$: $\log_2 n = 10$, each squaring has depth about $1 + 10 = 11$, and 10 squarings give depth about 110 — compared with roughly $n^2 \approx 10^6$ sequential steps for a breadth-first search on a dense graph.

11. **Q:** Prove that if one-way functions exist, then $\text{P} \neq \text{NP}$.  
    **Solution.** Contrapositive: assume $\text{P} = \text{NP}$ and let $f$ be any length-preserving poly-time function. Define $PRE_f = \{\langle y, u \rangle : \exists x$ with $|x| = |y|$, $x$ begins with $u$, and $f(x) = y\}$. $PRE_f \in \text{NP}$ (certificate $x$, checked in poly time), so $PRE_f \in \text{P}$. To invert $y = f(w)$: start with $u = \varepsilon$; for each of the $|y|$ positions, test $\langle y, u0 \rangle \in PRE_f$ and set $u := u0$ if yes, else $u := u1$ (which must then work, since a preimage extending $u$ exists). After $|y|$ poly-time tests, $u$ is a preimage of $y$. This deterministic algorithm inverts $f$ on every input with probability 1, so $f$ is not one-way. Hence no one-way function exists when $\text{P} = \text{NP}$. $\blacksquare$

12. **Q:** RSA with $p = 11$, $q = 17$, $e = 7$: find $d$, encrypt $m = 42$, and verify decryption.  
    **Solution.** $n = 187$, $\varphi(n) = 10 \cdot 16 = 160$. Extended Euclid: $160 = 22 \cdot 7 + 6$ and $7 = 1 \cdot 6 + 1$, so $1 = 7 - 6 = 7 - (160 - 22 \cdot 7) = 23 \cdot 7 - 160$; $d = 23$ (check: $7 \cdot 23 = 161 \equiv 1$). Encrypt: $42^2 = 1764 \equiv 81$; $42^4 \equiv 81^2 = 6561 \equiv 16$; $42^7 = 42^4 \cdot 42^2 \cdot 42 \equiv 16 \cdot 81 \cdot 42$; $16 \cdot 81 = 1296 \equiv 174$; $174 \cdot 42 = 7308 \equiv 15$. So $c = 15$. Decrypting, $15^{23} \bmod 187 = 42$ (verified by computation), as the Euler/CRT argument in §10.6 guarantees. Security note: anyone who factors $187 = 11 \cdot 17$ can recompute $d$ exactly as we did, which is why real moduli have hundreds of digits.

---

*All numerical examples in this chapter (Miller–Rabin chains and liar counts, amplification bounds, the vertex-cover and MAX-CUT runs, ROBP values, sum-check rounds, prefix sums, RSA) were recomputed with Python's standard library; the vertex-cover, prefix-sum, GNI and RSA examples were also cross-checked against the repo's `python/ch10.py`.*
