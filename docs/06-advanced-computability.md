# Chapter 6 — Advanced Topics in Computability Theory

**Editions:** §6.1–6.4 in all three. Often instructor-assigned. Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch06.rs) · [Python](../python/ch06.py)

Four ideas that follow from computability: programs can use their own source; truth in arithmetic cannot be mechanized; some undecidable problems are harder than others; and "information content" can be defined, but not computed. After this chapter you should be able to use self-reference in a proof and say precisely what incompleteness does and does not claim.

## 6.1 The recursion theorem

### The puzzle

Can a machine print its own description? It seems to need a copy of itself inside itself, and that copy another copy. The way out is to store the text **once** and use it **twice**: once as code, once as data.

**Lemma 6.1:** there is a computable $q$ with $q(w)$ = the description of a machine that prints $w$.

`SELF` has two parts. $A$ = "print $\langle B\rangle$". $B$ = "read the string $s$ on the tape; print $q(s)$ followed by $s$". $A$ is $q(\langle B\rangle)$, so $B$ can reconstruct $A$ from what it reads: no circularity, because $B$ is written first and $A$ is derived from it.

```python
source = 's = %r\nprint(s %% s)'
program = source % source

import contextlib, io
out = io.StringIO()
with contextlib.redirect_stdout(out):
    exec(program)
assert out.getvalue() == program + "\n"
```

`s` is used twice: as the template and as the value inserted into it.

### The theorem (Theorem 6.3)

For any computable $t(x, w)$ there is a machine $R$ with $r(w) = t(\langle R\rangle, w)$. In words: **any machine may begin with "obtain my own description"**, and then do anything with it.

Uses:

- **$A_{TM}$ is undecidable, in three lines** (6.5). Given a decider $H$, let $B$ on input $w$ obtain $\langle B\rangle$, run $H(\langle B, w\rangle)$, and do the opposite.
- **$MIN_{TM}$ is not recognizable** (6.7). $MIN_{TM}$ is the set of TMs with no shorter equivalent. Given an enumerator for it, let $C$ obtain $\langle C\rangle$, run the enumerator until a machine $D$ with a longer description appears, then behave as $D$. $C$ is shorter than $D$ and equivalent: contradiction.
- **Fixed points** (6.8): for any computable transformation $t$ of descriptions, some $F$ is equivalent to $t(\langle F\rangle)$. No program rewriter changes the behavior of **every** program.

Why care: self-replicating programs are not magic, and any defense that assumes "a program cannot know its own code" is wrong.

## 6.2 Decidability of logical theories

### Language and models

A formula uses relation symbols, $\land, \lor, \neg$, and quantifiers $\forall, \exists$ over individuals. A **sentence** has no free variables, so it is true or false once we fix a **model**: a universe plus meanings for the symbols. $Th(M)$ is the set of sentences true in $M$.

The same sentence, $\forall x\, \exists y\, (y < x)$, is false in $(\mathbb{N}, <)$ and true in $(\mathbb{Z}, <)$.

Over a **finite** model every sentence is decidable by trying all values:

```python
def holds(prefix, body, universe, values=()):
    if not prefix:
        return body(*values)
    quantify = all if prefix[0] == "A" else any
    return quantify(holds(prefix[1:], body, universe, values + (v,)) for v in universe)

# "every x has an additive inverse": true modulo 5, false for {0..4} with ordinary +
assert holds("AE", lambda x, y: (x + y) % 5 == 0, range(5))
assert not holds("AE", lambda x, y: x + y == 0, range(5))
```

The problem is infinite universes, where trying all values never ends.

### Addition is decidable (Theorem 6.12)

$Th(\mathbb{N}, +)$ is decidable. Idea: write numbers in binary and read several numbers **column by column**, one bit of each per symbol. A DFA can check $x + y = z$ by remembering the carry. Then:

- $\land, \lor, \neg$ use closure under intersection, union and complement;
- $\exists x$ **deletes** the $x$ track, and the NFA guesses its bits;
- $\forall x$ is $\neg \exists x \neg$.

Peel quantifiers until none remain and check whether the automaton accepts. It is Chapter 1 doing logic. The cost can be enormous (each complement may determinize), yet this idea powers practical arithmetic solvers in verification tools.

### Adding multiplication destroys it (Theorem 6.13)

$Th(\mathbb{N}, +, \times)$ is **undecidable**: with both operations one can write a formula $\phi_{M,w}$ saying "some number encodes an accepting computation history of $M$ on $w$". Deciding the sentence $\exists x\, \phi_{M,w}$ would decide $A_{TM}$.

### Incompleteness

Take a proof system where proofs are finite strings that a machine can check, and which is **sound** (proves only true statements).

- The provable statements are **recognizable**: enumerate all strings and check each as a proof (6.15).
- **Theorem 6.16:** some true sentence of $Th(\mathbb{N},+,\times)$ is unprovable. Otherwise, for any $\phi$, search for a proof of $\phi$ or of $\neg\phi$; one must appear, giving a decider.

A concrete one (6.17): using the recursion theorem, a sentence that says of itself "I am not provable". If it were provable it would be false, contradicting soundness; so it is unprovable, hence true.

**What it does not say:** not that truth is relative, not that a given conjecture is unprovable, not that stronger axioms cannot prove that sentence. It says every sound mechanical system misses some truth.

## 6.3 Turing reducibility

### Oracles

To compare **unsolvable** problems, grant a free answer box. An **oracle** for $B$ answers "is $x \in B$?" in one step; $M^B$ is an oracle TM. $A$ is **Turing reducible** to $B$, $A \le_T B$, if some $M^B$ decides $A$.

Example (6.19): with an oracle for $A_{TM}$, decide $E_{TM}$. Build $N$ that ignores its input and searches all strings for one $M$ accepts, accepting if found. Ask the oracle about $\langle N, 0\rangle$; answer the opposite.

| | $\le_m$ | $\le_T$ |
|---|---|---|
| queries | one, at the end | many, adaptive |
| may negate the answer | no | yes |
| preserves decidability | yes | yes (6.21) |
| preserves recognizability | yes | **no** |

$\overline{A_{TM}} \le_T A_{TM}$ but not $\le_m$.

Even with an $A_{TM}$ oracle, the acceptance problem for oracle machines that use it is undecidable, by the same diagonalization. So there is an endless ladder of harder problems.

```python
def decide_not_in(oracle, x):
    return not oracle(x)        # a Turing reduction from the complement

evens = lambda x: x % 2 == 0
assert [x for x in range(6) if decide_not_in(evens, x)] == [1, 3, 5]
```

## 6.4 A definition of information

### The idea

$0101\ldots01$ (a million bits) and a million coin flips have the same length but not the same information: one is described in a sentence. Define the **minimal description** $d(x)$ as the shortest $\langle M, w\rangle$ such that $M$ on $w$ halts with $x$ on its tape, and $K(x) = |d(x)|$, the **descriptive (Kolmogorov) complexity**.

- $K(x) \le |x| + c$ (6.24): a fixed machine that does nothing, with $x$ as input.
- $K(xx) \le K(x) + c$ (6.25): "produce $x$, then repeat it".
- $K(xy) \le 2K(x) + K(y) + c$ (6.26): the factor 2 pays for marking where the first description ends. It can be improved to about $K(x) + 2\log K(x) + K(y)$, but plain $K(x)+K(y)+c$ is **false**.
- **Invariance** (6.27): choosing another programming language changes $K$ by at most a constant, the length of an interpreter.

### Incompressible strings

$x$ is **$c$-compressible** if $K(x) \le |x| - c$, and **incompressible** if it is not compressible by 1. There are $2^n$ strings of length $n$ but only $2^n - 1$ descriptions shorter than $n$ (counting the empty one). So **every length has an incompressible string** (6.29), and at most a fraction $2^{1-c}$ of strings can be compressed by $c$ bits.

Hence no lossless compressor shrinks every input.

```python
import os, zlib
repetitive = b"01" * 5000
random_bytes = os.urandom(10_000)
assert len(zlib.compress(repetitive, 9)) < 100
assert len(zlib.compress(random_bytes, 9)) > len(random_bytes)
```

A compressor gives an **upper bound** on $K$ (plus the decompressor's size), never $K$ itself. A pseudorandom generator's output looks incompressible to zlib but has tiny $K$: a short seed and program.

### $K$ is not computable

If it were, the program "print the first string with $K(x) > 10^9$" would be a short description of a string with no short description (Berry's paradox). So you can show a string is simple by exhibiting a program, but not certify in general that it is random.

**Why care:** "random" becomes a property of a single string; incompressibility gives slick counting proofs; and it explains why no tool can find the smallest program for a behavior.

### Experiments to run with your AI

Predict first.

1. *"Write a quine in two languages and label which part is data and which is code."*
2. *"Compress 1 MB of digits of pi, of random bytes, and of repeated text."* Predict the ratios and explain the pi result.
3. *"Build the DFA that checks $x+y=z$ reading bits least significant first."* Predict the number of states.
4. *"State Gödel's first incompleteness theorem, then list three common overstatements."* Check them against §6.2.

## Exam practice and answers

**1. Why is $\overline{A_{TM}} \le_T A_{TM}$ but not $\le_m$?**
One query and a negation suffice. A mapping reduction cannot negate; it would make $\overline{A_{TM}}$ recognizable.

**2. Use the recursion theorem to show $E_{TM}$ is undecidable.**
Given decider $R$, let $B$ obtain $\langle B\rangle$ and run $R$ on it: if $R$ says "empty", accept the input; else reject. Either answer of $R$ is wrong.

**3. What fraction of $n$-bit strings have $K(x) \ge n - 10$?**
Descriptions shorter than $n-10$ number at most $2^{n-10}-1$, so more than $1 - 2^{-10}$.

**4. Is $\forall x\,\exists y\,(x + x = y)$ true in $(\mathbb{N},+)$? And with $x$ and $y$ swapped in the equation?**
The first is true. $\forall x\, \exists y\, (y+y = x)$ is false (take $x=1$).

**5. Does $A \le_T B$ with $B$ recognizable imply $A$ recognizable?**
No: $\overline{A_{TM}} \le_T A_{TM}$.

**6. Could a sound proof system for arithmetic be complete if we add the unprovable sentence as an axiom?**
No. The new system is still mechanical and sound, so the theorem applies again and yields another sentence.

**Questions to ask when reviewing AI claims:** Is "compressed size" being presented as true complexity? Is incompleteness being invoked for a question that is actually decidable? Are free variables hiding in a statement called true or false?
