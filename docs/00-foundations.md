# Chapter 0 — Introduction and Mathematical Foundations

**Editions:** 1st, 2nd and 3rd (§0.1–0.4 in all three). **Code:** [Rust](../src/ch00.rs) · [Python](../python/ch00.py)

This course asks what a computer can do **at all**, and what it can do **in reasonable time and memory**. No amount of engineering, and no AI assistant, changes the answers: they are theorems. After this chapter you should be able to read a formal statement, say exactly what would disprove it, and choose a way to prove it. Those are also the skills you need to check a proof an AI wrote for you, which is often fluent and wrong.

## 0.1 Automata, computability, and complexity

The three parts of the course ask one question with increasingly generous or strict limits.

| Part | Chapters | Question | A result you will prove |
|---|---|---|---|
| Automata | 1–2 | What can a machine do with very limited memory? | No finite automaton can match brackets. |
| Computability | 3–6 | What can any program do, with unlimited time and memory? | No program decides whether another program halts. |
| Complexity | 7–10 | What can be done with limited time or memory? | Thousands of search problems are equally hard. |

**Why study limits?** Each limit saves you from a doomed design.

- A request to "validate nested JSON with a regular expression" is impossible (Chapter 1). Use a parser.
- A request for "a linter that proves this function never loops" is impossible in general (Chapters 4–5). Ship a tool that answers *yes*, *no* or *don't know*.
- A request for "the optimal shift schedule, fast, for any input" is probably impossible (Chapter 7). Ask for an approximation, or restrict the input.

**Why automata come first.** A theory needs a model that is precise enough to prove things about. "A computer" is too vague. An automaton is a mathematical object, so a statement such as "no machine of this kind does X" has a meaning.

**What the theory costs.** It speaks about worst cases and unbounded input sizes. A problem that is NP-hard may be easy on every input you will ever see, and an undecidable question may be answerable for your particular program. Use the theory to stop promising what cannot be promised, not to stop trying.

## 0.2 Mathematical notions and terminology

### Sets, sequences and tuples

A **set** ignores order and repetition; a **sequence** keeps both. A sequence of length $k$ is a **$k$-tuple**. Every machine in this course is defined as a tuple, because order gives each component a fixed role.

- $A \subseteq B$: every element of $A$ is in $B$. $A \subsetneq B$ (proper subset): in addition $A \ne B$.
- Union $A \cup B$, intersection $A \cap B$, difference $A - B$, complement $\overline{A}$ (always relative to some universe, so state it).
- **Power set** $\mathcal{P}(A)$: all subsets of $A$. If $|A| = n$ then $|\mathcal{P}(A)| = 2^n$, since each element is independently in or out.
- **Cartesian product** $A \times B$: all ordered pairs, $|A|\cdot|B|$ of them.

These two sizes matter later. Running two automata side by side uses $Q_1 \times Q_2$. Removing nondeterminism uses $\mathcal{P}(Q)$, which is why it can blow up exponentially.

**To prove two sets equal, prove both inclusions.** Most incomplete exam answers prove one.

### Functions and relations

$f : D \to R$ assigns exactly one element of the range set $R$ to every element of the domain $D$. It is **one-to-one** if different inputs give different outputs, **onto** if every element of $R$ is hit, and a **correspondence** (bijection) if both. Correspondences are how Chapter 4 compares infinite sizes.

A **relation** is a set of tuples; a function is a special binary relation. An **equivalence relation** is reflexive, symmetric and transitive. Why care: it cuts a set into disjoint **classes** of things you may treat as identical. Chapter 1's smallest automaton has one state per class of strings.

A relation that fails one property can fool you. "Differs by at most 1" on integers is reflexive and symmetric but not transitive: $0 \sim 1 \sim 2$, yet not $0 \sim 2$. It defines no classes.

### Graphs

A graph is a set of nodes and a set of edges. In a **directed** graph edges are ordered pairs. A **path** follows edges; it is **simple** if no node repeats; a **cycle** returns to its start. A **tree** is connected with no cycle. A directed graph is **strongly connected** if every node reaches every other.

Automata are directed graphs with labels, and many decision procedures in Chapters 4 and 8 are just reachability:

```python
def reachable(edges, start):
    seen, frontier = {start}, [start]
    while frontier:
        node = frontier.pop()
        for nxt in edges.get(node, []):
            if nxt not in seen:
                seen.add(nxt)
                frontier.append(nxt)
    return seen

edges = {1: [2], 2: [3], 4: [1]}
assert reachable(edges, 1) == {1, 2, 3}      # 4 points into the component but is not reached
assert reachable(edges, 4) == {1, 2, 3, 4}
```

### Strings and languages

An **alphabet** $\Sigma$ is a finite nonempty set of symbols. A **string** is a finite sequence of them. $|w|$ is its length, $w^{\mathcal{R}}$ its reverse, $xy$ concatenation, $w^k$ repetition. $\varepsilon$ is the string of length 0. A **language** is any set of strings.

**Why languages?** Every yes/no problem becomes one: "is this graph connected?" becomes the set of encodings of connected graphs. One kind of object covers every problem, so theorems apply to all of them. $\langle G \rangle$ means "the encoding of $G$ as a string".

Keep these apart; confusing them breaks proofs.

| Object | What it is | Size |
|---|---|---|
| $\varepsilon$ | a string | length 0 |
| $\emptyset$ | a language with no strings | 0 strings |
| $\{\varepsilon\}$ | a language with one string | 1 string |

So $\emptyset \circ A = \emptyset$ but $\{\varepsilon\} \circ A = A$, and $\emptyset^* = \{\varepsilon\}$.

**Shortlex order** lists shorter strings first, then alphabetically: $\varepsilon, 0, 1, 00, 01, \dots$ Plain alphabetical order would list $0, 00, 000, \dots$ forever and never reach $1$. The difference decides whether an enumeration proof works.

### Boolean logic and quantifiers

$\land, \lor, \neg$, exclusive or $\oplus$, equivalence $\leftrightarrow$, and implication $P \to Q$, which is false only when $P$ is true and $Q$ false.

- **Contrapositive** $\neg Q \to \neg P$ is equivalent to $P \to Q$. The **converse** $Q \to P$ is not.
- De Morgan: $\neg(P \land Q) = \neg P \lor \neg Q$.
- **Negating quantifiers:** $\neg \forall x\, P$ is $\exists x\, \neg P$, and $\neg \exists x\, P$ is $\forall x\, \neg P$. Push the negation inward one quantifier at a time.
- Order matters: $\forall x\, \exists y\, (y > x)$ is true over the integers; $\exists y\, \forall x\, (y > x)$ is false.

The pumping lemma in Chapters 1 and 2 has four alternating quantifiers. Students who cannot negate it cannot use it.

## 0.3 Definitions, theorems, and proofs

A **definition** fixes a meaning. A **theorem** is a statement proven true. A **lemma** is a helper theorem; a **corollary** follows quickly from a theorem.

**Why proofs, when you can test?** A test checks finitely many inputs. Claims here are about all strings, or all programs. "I ran the automaton on a thousand strings" says nothing about string 1001, and a claim of impossibility cannot be tested at all.

A workable routine for finding a proof:

1. Restate the claim with its quantifiers. What is given, what must be shown?
2. Try the smallest cases by hand. Look for the reason they work.
3. For "if and only if", plan two separate proofs.
4. State the idea in one sentence before writing details.
5. Reread looking for the step that uses something you have not shown.

## 0.4 Types of proof

### Proof by construction

To show something exists, build it, then **prove the thing you built works**. The second part is the one that gets skipped. A theorem such as "a $k$-regular graph exists for every even $n > k \ge 2$" is proved by saying which edges to add and then counting degrees.

### Proof by contradiction

Assume the claim is false and derive an impossibility. Use it when the claim is negative ("there is no ..."), because the assumption hands you an object to work with.

Claim: $\sqrt{2}$ is irrational. Suppose $\sqrt2 = m/n$ in lowest terms. Then $m^2 = 2n^2$, so $m$ is even, say $m = 2k$. Then $4k^2 = 2n^2$, so $n^2 = 2k^2$ and $n$ is even. Both even contradicts "lowest terms".

### Proof by induction

To show $P(k)$ for all $k \ge b$: prove the **basis** $P(b)$, then the **step** $P(k) \to P(k+1)$, where $P(k)$ is the **induction hypothesis**.

Claim: a full binary tree (every node has 0 or 2 children) with $k$ leaves has $2k-1$ nodes. Basis $k=1$: one node. Step: take a tree with $k+1$ leaves. A deepest internal node has two leaf children; delete them. The parent becomes a leaf, so the smaller tree has $k$ leaves and, by the hypothesis, $2k-1$ nodes. The original had two more: $2k+1 = 2(k+1)-1$.

Note the direction: start from the **large** object and shrink it. Starting from a small tree and growing it risks missing shapes you never produce.

A broken induction shows why both halves matter. "All horses in any group of $h$ have the same colour: remove one horse, the rest match; remove a different one, the rest match; so all match." The step needs the two smaller groups to overlap, which fails going from 1 to 2. One link missing sinks the whole chain.

### Choosing a method

| The claim looks like | Try first |
|---|---|
| "there exists", "closed under" | construction |
| "there is no", "cannot" | contradiction (later: pumping, diagonalization, reduction) |
| "for every $n$", "for every string" | induction on length or size |
| "some two must be equal" | pigeonhole principle |

**Pigeonhole principle:** put $n+1$ items into $n$ boxes and some box holds two. It is the entire engine of both pumping lemmas.

A fifth tool, **diagonalization**, builds an object that differs from every item of a list in at least one place:

```python
def diagonal(rows):
    """A bit string that differs from row i at position i."""
    return "".join("1" if row[i] == "0" else "0" for i, row in enumerate(rows))

rows = ["010", "111", "001"]
assert diagonal(rows) == "100"
assert diagonal(rows) not in rows
```

On a finite list this is a curiosity. On an infinite list it is the proof that some problems have no algorithm (Chapter 4).

### Experiments to run with your AI

Predict the answer before you ask.

1. *"Write a function that checks whether a relation is an equivalence relation. Then give me three small relations, each failing exactly one property."* Predict which property is hardest to violate alone on a two-element set.
2. *"Here is my induction proof that every graph with $n$ nodes and $n-1$ edges is a tree: [write one]. Find the flaw."* The statement is false. See whether the AI says so, or politely repairs the proof of a false claim.
3. *"List the first 20 strings over {0,1} in shortlex order and in dictionary order."* Predict where `1` appears in each.
4. *"Negate: for every $p$ there is a string $s$ such that for every split of $s$ there is an $i$ that ..."* Do it yourself first; this is the shape of Chapter 1's hardest argument.

## Exam practice and answers

**1. Is $\{\emptyset\}$ empty? What is $\mathcal{P}(\emptyset)$?**
No: it has one element, the empty set. $\mathcal{P}(\emptyset) = \{\emptyset\}$, size $2^0 = 1$.

**2. Negate: "every DFA with a loop accepts infinitely many strings." Is the statement true?**
Negation: there is a DFA with a loop that accepts only finitely many strings. The negation is true: a loop from which no accept state is reachable adds nothing. So the original is false.

**3. Prove $\Sigma^*$ is countable for $\Sigma = \{0,1\}$.**
List strings in shortlex order. There are $2^n$ of length $n$, finitely many, so every string appears at a finite position. Position in the list is a correspondence with the natural numbers. Dictionary order would not work.

**4. Prove that a graph with at least two nodes has two nodes of equal degree.**
Degrees lie in $0 \dots n-1$, which is $n$ values for $n$ nodes. But 0 and $n-1$ cannot both occur: a node joined to everyone leaves no node isolated. So at most $n-1$ distinct values are available for $n$ nodes; by pigeonhole two agree.

**5. Why is "the program passed all my tests" not a proof of correctness?**
It establishes "for these inputs", while correctness says "for all inputs". One counterexample would refute it, but no finite set of successes proves it.

**Questions to ask when reviewing an AI-written proof:** Which quantifier does this step handle? Did it prove both directions? Does the induction basis match where the step starts working? Where exactly is each assumption used?
