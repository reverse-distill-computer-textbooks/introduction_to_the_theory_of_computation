# Chapter 2 — Context-Free Languages

**Editions:** §2.1–2.3 are in all three. **§2.4 is new in the 3rd edition.** Theorem numbers are the 3rd edition's. **Code:** [Rust](../src/ch02.rs) · [Python](../python/ch02.py)

Regular expressions cannot match nested brackets, yet every programming language, data format and arithmetic expression nests. Context-free grammars describe nesting, and a finite automaton with a **stack** recognizes them. After this chapter you should be able to write and debug a grammar, say why a parser generator reports a conflict, and prove that some structure needs more than a stack.

## 2.1 Context-free grammars

### The problem and the definition

We want a finite description of infinitely many nested strings, one that also records the **structure** of each string. A **context-free grammar** is $(V, \Sigma, R, S)$: variables, terminals, rules $A \to w$ with $w \in (V \cup \Sigma)^*$, and a start variable. "Context-free" means a variable may be replaced no matter what surrounds it.

$uAv \Rightarrow uwv$ is one step; $\Rightarrow^*$ is any number; $L(G) = \{w \in \Sigma^* : S \Rightarrow^* w\}$. A **parse tree** shows which rule expanded each variable.

Design patterns:

| Need | Rule |
|---|---|
| matched pairs $a^nb^n$ | $S \to aSb \mid \varepsilon$ |
| a sequence of things | $S \to SS \mid \dots$ or, unambiguously, $S \to TS \mid \varepsilon$ |
| either of two languages | $S \to S_1 \mid S_2$ |
| a regular part | one variable per DFA state: $R_i \to aR_j$, and $R_i \to \varepsilon$ if accepting |

### Ambiguity

A string is derived **ambiguously** if it has two parse trees (equivalently two leftmost derivations). It matters because the tree carries meaning. With $E \to E + E \mid E \times E \mid a$, the string $a + a \times a$ has two trees, giving two values. Two different *derivation orders* of the same tree are not ambiguity.

The fix is to encode precedence and associativity in the variables:

$$E \to E + T \mid T,\quad T \to T \times F \mid F,\quad F \to (E) \mid a$$

Some languages are **inherently ambiguous**: every grammar for $\{a^ib^jc^k : i = j \text{ or } j = k\}$ is ambiguous, because strings with $i=j=k$ belong for two independent reasons. No algorithm decides whether a given grammar is ambiguous (Chapter 5), so parser generators check a stricter, decidable property instead (§2.4).

### Chomsky normal form (Theorem 2.9)

Arbitrary rules allow $\varepsilon$-rules and cycles, so a short string can have unboundedly long derivations and search never ends. **CNF** allows only $A \to BC$ (neither $B$ nor $C$ the start), $A \to a$, and $S \to \varepsilon$. Then a string of length $n \ge 1$ takes **exactly $2n-1$ steps**: $n-1$ splits and $n$ terminals.

Conversion, in this order:

1. New start $S_0 \to S$.
2. Remove $A \to \varepsilon$ (except $S_0$): for each rule using $A$, add the versions with any subset of those occurrences deleted.
3. Remove unit rules $A \to B$: give $A$ the rules of $B$.
4. Break long rules into pairs, and replace terminals in pairs by new variables.

Example, $S \to aSb \mid \varepsilon$:

| Step | Rules |
|---|---|
| start | $S_0 \to S$; $S \to aSb \mid \varepsilon$ |
| ε | $S_0 \to S \mid \varepsilon$; $S \to aSb \mid ab$ |
| unit | $S_0 \to aSb \mid ab \mid \varepsilon$; $S \to aSb \mid ab$ |
| split | $S_0 \to AX \mid AB \mid \varepsilon$; $S \to AX \mid AB$; $X \to SB$; $A \to a$; $B \to b$ |

**Cost:** the grammar can grow (roughly quadratically when this order is used) and the parse trees no longer look like the originals. CNF is for algorithms and proofs, not for people.

The **CYK** algorithm uses CNF to decide membership in $O(n^3)$ time by filling a table of which variables produce each substring:

```python
def cyk(w, unit, pairs, start="S0"):
    n = len(w)
    T = {(i, i + 1): {A for A, a in unit if a == w[i]} for i in range(n)}
    for length in range(2, n + 1):
        for i in range(n - length + 1):
            j = i + length
            T[i, j] = {A for k in range(i + 1, j) for A, B, C in pairs
                       if B in T[i, k] and C in T[k, j]}
    return n > 0 and start in T[0, n]

unit = [("A", "a"), ("B", "b")]
pairs = [("S0", "A", "X"), ("S0", "A", "B"), ("S", "A", "X"), ("S", "A", "B"), ("X", "S", "B")]
assert [w for w in ["ab", "aabb", "aaabbb", "aab", "abab", "ba"] if cyk(w, unit, pairs)] == ["ab", "aabb", "aaabbb"]
```

The empty string is handled separately, by checking for $S_0 \to \varepsilon$.

## 2.2 Pushdown automata

### The model

A grammar generates; we also want a machine that **recognizes**. A **pushdown automaton (PDA)** is an NFA plus an unbounded stack: $(Q, \Sigma, \Gamma, \delta, q_0, F)$ with $\delta : Q \times \Sigma_\varepsilon \times \Gamma_\varepsilon \to \mathcal{P}(Q \times \Gamma_\varepsilon)$. A move "$a, b \to c$" reads $a$, pops $b$, pushes $c$; any of the three may be $\varepsilon$.

Sipser's PDA accepts by **state** at end of input. It has no built-in empty-stack test, so it first pushes a marker `$` and looks for it later.

Why a stack? It is the cheapest unbounded memory that matches nesting: the last bracket opened is the first closed. It cannot compare three counts or copy a string, because reading the stack destroys it.

- $\{0^n1^n\}$: push each 0, pop one per 1, accept when `$` reappears.
- $\{ww^{\mathcal{R}}\}$: push, **guess the middle**, then match by popping. The guess is essential.

Here, unlike for finite automata, **nondeterminism adds power**. Deterministic PDAs are strictly weaker (§2.4). One branch rejecting means nothing; a string is rejected only if **all** branches fail.

### PDAs and grammars are equivalent (Theorem 2.20)

**Grammar → PDA** (Lemma 2.21). The stack holds the part of a leftmost derivation not yet matched.

1. Push `$`, then $S$.
2. Repeat: if the top is a variable, nondeterministically replace it with the right side of one of its rules (push in reverse, leftmost on top). If it is a terminal, read that input symbol and pop. If it is `$`, accept.

This is top-down parsing. A recursive-descent parser is this machine with the call stack as its stack.

**PDA → grammar** (Lemma 2.27). First normalize: one accept state, empty stack before accepting, and every move either pushes or pops, not both. Create variables $A_{pq}$ meaning "all strings that take the machine from $p$ with an empty stack to $q$ with an empty stack". The stack either returns to empty in between, or it does not:

- $A_{pq} \to A_{pr}A_{rq}$ (it emptied at state $r$ in the middle),
- $A_{pq} \to a A_{rs} b$ (the symbol pushed first, on reading $a$ from $p$ to $r$, is popped last, on reading $b$ from $s$ to $q$),
- $A_{pp} \to \varepsilon$.

Induction on the number of steps shows both directions. The start variable is $A_{q_0 q_{accept}}$.

A corollary: every regular language is context-free, since an NFA is a PDA that ignores its stack.

## 2.3 Non-context-free languages

### The pumping lemma for CFLs (Theorem 2.34)

If $A$ is context-free there is $p$ such that every $s \in A$ with $|s| \ge p$ splits as $s = uvxyz$ with $uv^ixy^iz \in A$ for all $i \ge 0$, $|vy| > 0$, and $|vxy| \le p$.

**Why:** a long string needs a tall parse tree, so some root-to-leaf path repeats a variable $R$. The lower $R$ subtree yields $x$, the upper yields $vxy$. Swapping the upper for the lower pumps down; repeating the upper pumps up. **Two** pieces grow together, one on each side.

One of $v$ or $y$ may be empty. And the window $vxy$ can be anywhere, not just at the start.

**Example 1:** $\{a^nb^nc^n\}$, $s = a^pb^pc^p$. A window of length $p$ touches at most two letter kinds, so pumping changes at most two counts. Also, if $v$ or $y$ contains two kinds, pumping breaks the **order**. Both cases must be mentioned.

**Example 2:** $\{a^ib^jc^k : i \le j \le k\}$, same $s$. If $vy$ has no `c`, pump **up** (a or b exceeds c). If $vy$ has no `a`, pump **down** (b or c falls below a). One of the two always applies.

**Example 3:** $\{ww\}$, $s = 0^p1^p0^p1^p$. If $vxy$ lies in one half, pumping shifts the midpoint so the halves differ. If it straddles the middle, pumping down shortens the inner 1-block or 0-block only. The shorter choice $0^p10^p1$ **can** be pumped, so it proves nothing.

Note the contrast: $\{ww^{\mathcal{R}}\}$ is context-free (a stack reverses), $\{ww\}$ is not.

As with regular languages, passing the pumping condition does not show a language is context-free.

### Closure properties

| Operation | CFLs closed? | Reason |
|---|---|---|
| union, concatenation, star | yes | $S \to S_1 \mid S_2$, $S \to S_1S_2$, $S \to S_1S \mid \varepsilon$ |
| reversal | yes | reverse every right side |
| intersection with a **regular** language | **yes** | run PDA and DFA together; only one stack is needed |
| intersection | **no** | $\{a^nb^nc^m\} \cap \{a^mb^nc^n\} = \{a^nb^nc^n\}$ |
| complement | **no** | union plus complement would give intersection |

The regular-intersection rule is a useful weapon: if $L = \{$equal numbers of a, b, c$\}$ were context-free, so would be $L \cap a^*b^*c^*$.

In practice this is why parsers accept a context-free **superset** of a language and check the rest (variables declared before use, argument counts, types) in a later semantic pass.

## 2.4 Deterministic context-free languages

*3rd edition only. Check whether your course assigns it.*

### Why it exists

The PDA from §2.2 guesses. A compiler must not: backtracking makes parsing slow, error messages poor and ambiguity invisible. We want the class that a stack machine can handle **with no choices**, and grammars we can check for it.

A **DPDA** has, for every state, input symbol and stack top, **exactly one** move among the applicable forms (reading or not, popping or not). It may make $\varepsilon$-moves, but never alongside an alternative. It may reject by getting stuck or looping on $\varepsilon$-moves; any DPDA can be converted to one that always reads its whole input (Lemma 2.41).

### Properties of DCFLs

- **Closed under complement** (Theorem 2.42), unlike CFLs. Swapping accept states needs care: after the last symbol the machine may take more $\varepsilon$-moves through both kinds of state.
- So: **if a CFL's complement is not a CFL, the language is not a DCFL.**
- Not closed under union or intersection. $\{a^ib^jc^k : i \ne j\}$ and $\{\dots : j \ne k\}$ are DCFLs but their union is not.

$\{ww^{\mathcal{R}}\}$ is not a DCFL: the middle cannot be found without guessing. Adding a marker, $\{w\#w^{\mathcal{R}}\}$, makes it one. Language design does this constantly: terminators and keywords remove guesses.

**Endmarkers.** $A$ is a DCFL iff $A\dashv$ is (Theorem 2.43). Knowing where input ends simplifies both machines and grammars.

### Deterministic grammars: handles

Bottom-up parsing runs a derivation backwards. A **reduce step** replaces the right side $h$ of some rule by its left side. The substring so replaced, in a rightmost derivation run backwards, is the **handle**. A handle $h$ in a valid string $xhy$ is **forced** if it is the handle in every valid string beginning $xh$: you can reduce it without looking further right. A grammar is a **deterministic CFG (DCFG)** if every valid string has a forced handle.

The **DK test** decides this. Build a DFA whose states are sets of **dotted rules** ($T \to T \times \cdot F$ means "seen $T\times$, expecting $F$"), closing each set under "a dot before a variable adds that variable's rules". The grammar passes if every accepting state contains **exactly one completed rule** and **no rule with a terminal right after the dot**.

- Two completed rules: **reduce/reduce** conflict.
- A completed rule plus a terminal after a dot: **shift/reduce** conflict.

For $E \to E + E \mid a$, after reading $E + E$ the state holds both $E \to E+E\cdot$ and $E \to E \cdot + E$. Reduce now, or read more? That is the ambiguity, seen mechanically. The grammar $E \to E + T \mid T$, $T \to a$ passes.

**Theorem:** DPDAs and DCFGs describe the same languages (on endmarked strings).

### LR(k) parsing

Allowing the parser to look at $k$ upcoming symbols gives **LR(k)** grammars: each handle is forced once you see $k$ symbols past it. With $k = 1$ this covers most programming-language syntax and is what yacc-family tools build. Every DCFL (endmarked) has an LR(0) grammar, so lookahead buys **convenient grammars**, not more languages.

A shift-reduce parse of $a+a\dashv$ with $E \to E+T \mid T$, $T \to a$:

| Stack | Remaining input | Action |
|---|---|---|
| | a + a ⊣ | shift |
| a | + a ⊣ | reduce $T \to a$ |
| T | + a ⊣ | reduce $E \to T$ |
| E | + a ⊣ | shift, shift |
| E + a | ⊣ | reduce $T \to a$ |
| E + T | ⊣ | reduce $E \to E+T$ |
| E | ⊣ | accept |

[The code](../python/ch02.py) includes an LR(1) table builder that reports both conflict kinds.

**Choosing a parser.** Hand-written recursive descent: best error messages, full control. LR generator: large grammars, ambiguity found at build time. CYK or Earley: any CFG, including ambiguous ones, at up to cubic time. A regex: only when there is no nesting.

### Experiments to run with your AI

Predict first.

1. *"Write a recursive-descent parser for $E \to E + T \mid T$."* Predict what happens with the left-recursive rule, and how the AI changes the grammar. Check `8-3-2` evaluates to 3, not 7.
2. *"Feed this ambiguous expression grammar to an LR parser generator and explain each conflict."* Predict the number and kind.
3. *"Implement CYK and time it for n = 100, 200, 400."* Predict the ratio between timings.
4. *"Give me a C snippet showing the dangling else, and rewrite the grammar to remove the ambiguity."* Predict which `if` the `else` belongs to.

## Exam practice and answers

**1. Give a CFG for $\{a^ib^j : i \ne j\}$.**
$S \to aSb \mid A \mid B$, $A \to aA \mid a$, $B \to bB \mid b$. Matched pairs are peeled off; what remains is a nonempty run of one letter.

**2. Is $\{a^ib^jc^k : i \ne j\}$ context-free? Is $\{a^nb^nc^n\}$'s complement?**
Yes to both. The first is the grammar above with $c^*$ appended. The complement of $\{a^nb^nc^n\}$ is the union of "wrong order" (regular), $i \ne j$ and $j \ne k$, all context-free, although the language itself is not.

**3. Why does that show the complement of $\{a^nb^nc^n\}$ is not a DCFL?**
DCFLs are closed under complement. If it were a DCFL, $\{a^nb^nc^n\}$ would be a DCFL and so a CFL. It is not.

**4. A string has two leftmost derivations. Two derivations, one leftmost and one rightmost. Which shows ambiguity?**
The first. The second may describe the same tree.

**5. Why does intersecting a CFL with a regular language work, but not with a CFL?**
The product needs both machines' memory. A DFA adds only finite state, which fits in the PDA's states. A second PDA needs a second independent stack, and two stacks make a Turing machine.

**6. In CNF, how many steps derive a string of length 5? Why does that give decidability?**
9. Only finitely many derivations have 9 steps, so try them all (or use CYK).

**7. Your generator reports a reduce/reduce conflict. What does that tell you?**
Two different rules match the same stack top in the same context: usually two variables that generate the same strings in the same position. Merge them or decide the difference later, semantically.

**Questions to ask when reviewing AI-written parsers:** Are precedence and associativity tested with three operators? Is there left recursion in recursive descent? Are trailing tokens rejected? Is nesting depth bounded against hostile input?
