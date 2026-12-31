# Chapter 6 — Advanced Topics in Computability Theory

**All three editions (1e, 2e, 3e).**  
**Code:** [src/ch06.rs](../src/ch06.rs) (Rust) · [python/ch06.py](../python/ch06.py) (Python)

> **Big Picture:** Chapter 6 explores four deep consequences of computability theory: (1) programs can inspect their own source code (**Recursion Theorem**), (2) formal arithmetic is inherently incomplete (**Gödel's Incompleteness Theorem**), (3) undecidable problems form an infinite hierarchy of hardness (**Turing Reducibility & Oracles**), and (4) randomness can be defined via shortest program length (**Kolmogorov Complexity**).

### Learning outcomes
After working through this chapter you should be able to:
- build a self-printing machine (`SELF`) from the two-part $A$/$B$ trick, and explain why the obvious one-part attempt is circular;
- state the Recursion Theorem and the Fixed-Point Theorem, and use "obtain your own description" to prove undecidability and non-recognizability results ($A_{\text{TM}}$, $E_{\text{TM}}$, $MIN_{\text{TM}}$);
- read and write first-order sentences over a model, and explain step by step why $\text{Th}(\mathbb{N},+)$ is decidable (automata on binary columns) while $\text{Th}(\mathbb{N},+,\times)$ is not;
- prove Gödel's incompleteness theorem from undecidability, and construct the explicit true-but-unprovable sentence with the Recursion Theorem;
- define oracle machines and $\le_T$, decide one language relative to another, and contrast $\le_T$ with $\le_m$;
- define Kolmogorov complexity $K(x)$, prove the standard upper bounds, count incompressible strings, and use incompressibility as a proof tool.

Background you need: Turing machines and encodings $\langle M \rangle$ (Ch. 3), $A_{\text{TM}}$ and diagonalization (Ch. 4), reductions and $\le_m$ (Ch. 5), DFA/NFA closure constructions (Ch. 1).

---

## 6.1 The Recursion Theorem (Self-Reference)

### Why this exists and when to use it

- **Problem:** It justifies a program using its own source, which looks circular.
- **Trade-off:** The proof is short and unintuitive; the trick is storing text once and using it as both code and data.
- **When:** Use it for slick impossibility proofs and fixed points. Do not build a defense on the assumption that a program cannot know its own code.


### Why self-reference is surprising
Suppose you try to write a machine that prints its own description. The natural first attempt is "print the string $X$", where $X$ is the machine's own description. But then the machine *contains* $X$ as a literal plus the instructions around it, so its description is longer than $X$ — a contradiction. A machine cannot simply carry a verbatim copy of itself. Living cells do copy themselves, and the Recursion Theorem explains how a machine can too: store a description of *part* of yourself, and compute the rest.

### Lemma 6.1 (`SELF`) & Theorem 6.3 (The Recursion Theorem)
- **The printing function $q$ (the lemma behind `SELF`):** there is a computable function $q : \Sigma^* \to \Sigma^*$ such that for every string $w$, $q(w) = \langle P_w \rangle$, where $P_w$ is the TM that, on any input, erases the tape, writes $w$, and halts.
  - *Proof.* On input $w$, write out the transition table of a machine that first erases its input and then has one state per character of $w$: state $i$ writes $w_i$ and moves right; after the last character it halts. This table is produced by a simple loop over the characters of $w$, so $q$ is computable. $\square$
- **`SELF` — a TM that ignores its input, prints its own description $\langle \text{SELF} \rangle$, and halts.**
  - **How it works (2-part trick):** Split `SELF` into two parts $A$ and $B$, run in sequence ($A$ first, then control passes to $B$):
    - $A$ simply prints $\langle B \rangle$ onto the tape and passes control to $B$. So $A = P_{\langle B \rangle}$ — and $A$ can only be written down *after* $B$ is fixed.
    - $B$ reads whatever description $\langle X \rangle$ is on the tape, computes $q(\langle X \rangle)$ (the description of a machine that prints $\langle X \rangle$), and outputs $\langle q(\langle X \rangle), X \rangle$, i.e. the description of the combined machine "first $P_{\langle X \rangle}$, then $X$".
    - Running $A$ then $B$: $A$ leaves $\langle B \rangle$ on the tape; $B$ computes $q(\langle B \rangle) = \langle A \rangle$ and prints $\langle A B \rangle = \langle \text{SELF} \rangle$.
  - **Why there is no circularity:** $B$ is defined *without* mentioning $A$ (it works for any tape contents). Then $A$ is defined from $B$. If instead we had tried "$B$ prints $\langle A \rangle$", we would need $A$ before $B$ and $B$ before $A$.
  - *Code:* `self_reproducing_string` in [ch06.rs](../src/ch06.rs) and [ch06.py](../python/ch06.py).
- **Theorem 6.3 (Recursion Theorem):** Let $T$ be any TM that computes a function $t : \Sigma^* \times \Sigma^* \to \Sigma^*$. Then there exists a TM $R$ computing $r(w) = t(\langle R \rangle, w)$.
  - **In plain English:** When designing a Turing Machine $R$, you are allowed to include the instruction *"Obtain my own description $\langle R \rangle$"* as a built-in step. $T$ is "the program you would like to write if you were handed your own source code as an extra argument"; $R$ is the real program that behaves that way.

#### Worked example 1 — the $A$/$B$ trick as a real program
The two lines below form a Python program whose output is exactly its own source text (checked with `python3 -I`: the output is byte-identical to the file).

```python
b = 'print("b = " + repr(b)); print(b)'
print("b = " + repr(b)); print(b)
```

Match it against the construction:

| `SELF` part | Python line | Role |
|---|---|---|
| $A = P_{\langle B \rangle}$ | line 1 | stores the text of part $B$ as data (in variable `b`) |
| $B$ | line 2 | computes $q$(`b`) = `"b = " + repr(b)` (the source of a line that would store `b`) and prints it — that is line 1 — then prints `b` itself — that is line 2 |

Step by step: after line 1, `b` holds the text of line 2. Line 2 prints `b = '...'` (line 1 reconstructed from the data, quotes and all) and then the contents of `b` (line 2). Nothing in line 2 refers to line 1 literally, exactly as $B$ never mentions $A$. The repo's `self_reproducing_string` returns the one-line variant `s = 's = %r; print(s %% s)'; print(s % s)`, where `%r` plays the role of $q$.

#### Proof of the Recursion Theorem (full)
Build $R$ from three parts run in sequence, $R = A\,B\,T$:
1. **$A$** $= P_{\langle BT \rangle}$, modified so that it does *not* erase the input $w$: it writes $\langle BT \rangle$ after $w$. Tape afterwards: $w, \langle BT \rangle$.
2. **$B$** examines the tape, finds the description $\langle BT \rangle$ at the end, computes $q(\langle BT \rangle) = \langle A \rangle$ (the printing function, with the same "keep the input" tweak), combines the pieces into $\langle ABT \rangle = \langle R \rangle$, and rearranges the tape into the pair $\langle \langle R \rangle, w \rangle$. Then it passes control to $T$.
3. **$T$** runs on $\langle \langle R \rangle, w \rangle$ and outputs $t(\langle R \rangle, w)$.

Definitional order: $T$ is given; $B$ is a fixed machine independent of $A$; $A$ is defined from $\langle BT \rangle$. No circularity, and $R$ outputs $t(\langle R \rangle, w)$ on every $w$. $\blacksquare$

`SELF` is the special case where $T$ ignores $w$ and prints its first argument.

### Killer Exam Applications of the Recursion Theorem
1. **3-Line Proof that $A_{\text{TM}}$ is Undecidable (Theorem 6.5):**  
   Assume $H$ decides $A_{\text{TM}}$. Define TM $B$ on input $w$: (1) Obtain own description $\langle B \rangle$. (2) Run $H(\langle B, w \rangle)$. (3) Do the opposite: if $H$ accepts, reject; if $H$ rejects, accept. Contradiction!  
   *Full write-up.* $B$ is a legal TM by the Recursion Theorem (take $T$ = "on $\langle X \rangle, w$: run $H$ on $\langle X, w \rangle$ and flip the answer"). Because $H$ is a decider, $B$ halts on every input. Fix any $w$. If $B$ accepts $w$, then $\langle B, w \rangle \in A_{\text{TM}}$, so $H$ accepts $\langle B, w \rangle$, so step 3 makes $B$ reject $w$. If $B$ rejects $w$, then $H$ rejects, so $B$ accepts $w$. Both cases are impossible, so $H$ cannot exist. $\blacksquare$  
   Compare Ch. 4: the diagonal machine $D$ had to be *fed its own description* as input; here $B$ *obtains* it internally.
2. **$MIN_{\text{TM}} = \{\langle M \rangle \mid M \text{ is a minimal-length TM for } L(M)\}$ is NOT Turing-Recognizable (Theorem 6.7):**  
   Here "$M$ is minimal" means no TM $M'$ with $L(M') = L(M)$ has a shorter description: $|\langle M' \rangle| < |\langle M \rangle|$ is impossible.  
   Suppose enumerator $E$ enumerates $MIN_{\text{TM}}$. Build TM $C$: (1) Obtain own description $\langle C \rangle$. (2) Run $E$ until it prints some TM $\langle D \rangle$ with $|\langle D \rangle| > |\langle C \rangle|$. (3) Simulate $D$ on input $w$. Then $L(C) = L(D)$, contradicting that $D$ was minimal!  
   *Details students forget.*
   - *Recognizable ⇔ enumerable* (Ch. 3), so assuming an enumerator is the same as assuming recognizability.
   - *Step 2 terminates.* $MIN_{\text{TM}}$ is infinite: there are infinitely many distinct Turing-recognizable languages (for example $\{0^k\}$ for each $k$), each has at least one minimal machine, and different languages have different minimal machines. Only finitely many strings are no longer than $\langle C \rangle$, so $E$ must eventually print a longer one.
   - *The contradiction.* $C$ behaves exactly like $D$ on every input, so $L(C) = L(D)$, yet $|\langle C \rangle| < |\langle D \rangle|$; hence $D$ is not minimal, but $E$ printed it. $\blacksquare$
3. **Fixed-Point Theorem (Theorem 6.8):** For every computable function $t : \Sigma^* \to \Sigma^*$, there exists a TM $F$ such that $L(F) = L(t(\langle F \rangle))$. (Convention: if $t(\langle F \rangle)$ is not a valid TM description, read it as a fixed machine that rejects everything.)  
   *Proof.* Let $F$ = "On input $w$: (1) Obtain own description $\langle F \rangle$. (2) Compute $t(\langle F \rangle)$, giving a description $\langle G \rangle$. (3) Simulate $G$ on $w$; accept iff $G$ accepts." Then $F$ accepts $w$ iff $G$ accepts $w$, i.e. $L(F) = L(G) = L(t(\langle F \rangle))$. $\blacksquare$  
   *Reading:* no computable "program transformer" can change the language of *every* machine; some machine is mapped to an equivalent one.  
   *Example.* Let $t$ swap the accept and reject states of a machine. A fixed point $F$ must satisfy $L(F) = L(F^{\text{swapped}})$, and that forces $L(F) = \emptyset$: if $F$ accepted some $w$, it halts in its accept state on $w$, so $F^{\text{swapped}}$ rejects $w$, so $w \notin L(F^{\text{swapped}}) = L(F)$, a contradiction. (The constructed $F$ in fact never halts: the twin it simulates starts the very same simulation again, endlessly.) Fixed points always exist, but they can be degenerate.

#### A reusable template for recursion-theorem proofs
To show a property $P$ of machines cannot be decided (or recognized):
1. Assume a decider $H$ for $P$ (or an enumerator).
2. Write a machine $X$ that (a) obtains $\langle X \rangle$, (b) asks $H$ about $\langle X \rangle$, (c) behaves so that it has property $P$ exactly when $H$ says it does not.
3. Check that both answers of $H$ lead to contradiction, and check that $X$ really is a TM (every step must be computable — calling $H$ is fine because $H$ was assumed to be a decider).

**Exam traps for 6.1.**
- "Obtain own description" is *not* "receive $\langle X \rangle$ on the tape". The input $w$ is still free; you must not assume $w = \langle X \rangle$.
- In $MIN_{\text{TM}}$, you must say why $E$ eventually prints a *longer* description; otherwise step 2 might loop and the argument fails.
- Writing $A$ = "print $\langle A B \rangle$" for `SELF` is circular and earns no credit; the point is that $A$ prints only $\langle B \rangle$.
- The Recursion Theorem is a *construction*, not a contradiction: it always succeeds. The contradiction comes from the assumed decider.

---

## 6.2 Decidability of Logical Theories

### Why this exists and when to use it

- **Problem:** Can mathematics itself be decided by machine? The answer depends on the operations allowed.
- **Trade-off:** Deciding addition is possible but can be astronomically expensive; adding multiplication makes it impossible.
- **When:** Stay within linear arithmetic when you need a solver that always answers. Incompleteness is about mechanical proof systems, not about truth being relative.


### Models, Sentences, and Theories
- A **model** $\mathcal{M} = (U, R_1, \dots, R_k)$ consists of a universe $U$ and relations/functions.
- The **theory** $\text{Th}(\mathcal{M})$ is the set of all **true first-order sentences** (formulas with no free variables, using $\forall, \exists, \land, \lor, \neg, =$) in model $\mathcal{M}$.

**Syntax in full.** The alphabet of first-order logic contains $\land, \lor, \neg$, parentheses, the quantifiers $\forall$ and $\exists$, variables $x_1, x_2, \dots$, and relation symbols $R_1, \dots, R_k$, each with a fixed *arity* (number of arguments).
- An **atomic formula** is $R_i(x_{j_1}, \dots, x_{j_a})$ where $a$ is the arity of $R_i$.
- **Formulas** are built from atomic formulas: if $\phi, \psi$ are formulas, so are $(\phi \land \psi)$, $(\phi \lor \psi)$, $\neg \phi$, $\exists x_i\, [\phi]$ and $\forall x_i\, [\phi]$.
- An occurrence of a variable is **bound** if it lies inside the scope of a quantifier on that variable, otherwise **free**. A **sentence** is a formula with no free variables. A formula with free variables $x_1, \dots, x_i$ is an *$i$-ary* formula: it is true or false only once values for those variables are supplied.
- Every formula can be rewritten in **prenex normal form**, $Q_1 x_1 \, Q_2 x_2 \cdots Q_\ell x_\ell \, [\psi]$ with each $Q_j \in \{\forall, \exists\}$ and $\psi$ quantifier-free. We assume this form below.

**Semantics.** The model assigns each relation symbol $R_i$ a relation $P_i$ on $U$ of the same arity; variables range over $U$. A sentence is then true or false in $\mathcal{M}$. The **language of the model** is the set of formulas that use only its relation symbols. For arithmetic we use $\text{PLUS}(a, b, c)$ meaning $a + b = c$, written $a + b = c$, and $\text{TIMES}(a, b, c)$ for $a \times b = c$.

#### Worked example 2 — the same sentence in two models
Take the language with one binary relation $<$.

| Sentence | In $(\mathbb{N}, <)$ | In $(\mathbb{Z}, <)$ |
|---|---|---|
| $\forall x\, \exists y\, [x < y]$ ("no largest element") | true: take $y = x + 1$ | true |
| $\forall x\, \exists y\, [y < x]$ ("no smallest element") | **false**: $x = 0$ has no $y$ | true: take $y = x - 1$ |
| $\exists x\, \forall y\, [\neg (y < x)]$ ("a least element exists") | true: $x = 0$ | false |

The second and third sentences are negations of each other in prenex form ($\neg \forall x \exists y [y < x] \equiv \exists x \forall y [\neg(y<x)]$), so exactly one of them is in each theory. A theory of a model is always **complete** in this sense: for every sentence $\phi$, exactly one of $\phi$ and $\neg \phi$ belongs to $\text{Th}(\mathcal{M})$. The question of this section is whether membership can be *decided*.

### The Dramatic Boundary Between `+` and `+, ×` (EXAM CLASSIC!)
| Theory | Structure | Decidable? | Why? |
|---|---|---|---|
| **$\text{Th}(\mathbb{N}, +)$** (Presburger Arithmetic, Thm 6.12) | Natural numbers with **addition only** | **DECIDABLE!** | Encode addition as a finite automaton (DFA) on base-2 column vectors; use DFA closure ($\cap, \overline{\cdot}$, projection/NFA) to eliminate $\exists$ and $\forall$ quantifiers! |
| **$\text{Th}(\mathbb{N}, +, \times)$** (Peano Arithmetic, Thm 6.13) | Natural numbers with **addition AND multiplication** | **UNDECIDABLE!** | With both $+$ and $\times$, you can encode TM computation histories as arithmetic formulas, reducing $A_{\text{TM}}$ to $\text{Th}(\mathbb{N}, +, \times)$! |

- *Code:* `eval_fo_mod` in [ch06.rs](../src/ch06.rs) and [ch06.py](../python/ch06.py) decides first-order sentences over finite additive structures $(\mathbb{Z}_m, +)$. (Finite universes are easy: a quantifier is just a loop over $m$ values. The hard and interesting case is the infinite universe $\mathbb{N}$.)

#### What $(\mathbb{N}, +)$ can express
Even without constants, addition defines a lot:
- $x = 0$: $\;x + x = x$.
- $x = y$: $\;\exists z\, [z + z = z \land x + z = y]$.
- $x \le y$: $\;\exists z\, [x + z = y]$.
- $x$ is even: $\;\exists y\, [y + y = x]$.
- $x = 1$: $\;\neg(x + x = x) \land \forall a\, \forall b\, [\neg(a + b = x) \lor a = x \lor b = x]$ (the only nonzero number that cannot be split into two nonzero summands).

What it *cannot* express is multiplication of two variables — and that is exactly what keeps it decidable.

#### Theorem 6.12 — full proof that $\text{Th}(\mathbb{N}, +)$ is decidable
*Encoding.* For $i \ge 0$ let $\Sigma_i$ be the alphabet of all columns of $i$ bits (so $|\Sigma_i| = 2^i$; $\Sigma_0$ has one symbol, the empty column). A string over $\Sigma_i$ is $i$ rows of bits stacked; row $j$ is the binary representation of a number $a_j$. In these notes the rows are written **least significant bit first** (reading left to right), and shorter numbers are padded with zeros. (Most-significant-first works equally well, because regular languages are closed under reversal.)

*Plan.* Given a sentence $\phi = Q_1 x_1 \cdots Q_\ell x_\ell\,[\psi]$ in prenex form, let $\phi_i = Q_{i+1} x_{i+1} \cdots Q_\ell x_\ell\,[\psi]$, a formula with free variables $x_1, \dots, x_i$; so $\phi_0 = \phi$ and $\phi_\ell = \psi$. We build, for $i = \ell, \ell-1, \dots, 0$, a finite automaton $A_i$ over $\Sigma_i$ that accepts exactly the column strings encoding tuples $(a_1, \dots, a_i)$ that make $\phi_i$ true. Each $A_i$ is also **padding-invariant**: appending all-zero columns never changes acceptance.

1. **Atomic formulas.** For $x_a + x_b = x_c$, use a DFA with states $\{0, 1, \text{dead}\}$ = the current carry. Reading a column with bits $(u, v, w)$ in rows $a, b, c$ in carry state $k$: let $s = u + v + k$; if $s \bmod 2 = w$ go to carry $\lfloor s/2 \rfloor$, otherwise go to dead. Accept in carry $0$. All-zero columns keep carry $0$ at $0$, so it is padding-invariant. (Rows other than $a, b, c$ are ignored.)
2. **$A_\ell$ for $\psi$.** $\psi$ is a Boolean combination of atomic formulas: use the product construction for $\land$ and $\lor$ and swap accepting states for $\neg$ (Ch. 1). Both preserve padding invariance.
3. **Existential step.** If $\phi_i = \exists x_{i+1}\, \phi_{i+1}$: build an NFA for $A_i$ that reads a column of $i$ bits and *guesses* the missing bit of row $i+1$, simulating $A_{i+1}$. One extra detail: the witness $x_{i+1}$ may need more bits than $a_1, \dots, a_i$. So also make accepting every state from which $A_{i+1}$ can reach an accepting state by reading columns that are $0$ in rows $1..i$ (a finite graph search). Convert the NFA to a DFA by the subset construction.
4. **Universal step.** $\forall x\, \phi \equiv \neg \exists x\, \neg \phi$: complement, apply step 3, complement.
5. **Final answer.** $A_0$ works over the one-letter alphabet $\Sigma_0$; the sentence $\phi$ is true iff $A_0$ accepts the empty string, i.e. iff its start state is accepting. Every step is an effective construction, so this is a decider. $\blacksquare$

*Cost remark (companion material):* each quantifier step can blow up the number of states exponentially (subset construction), so the method is decidable but very slow on deep quantifier alternations.

#### Worked example 3 — the addition automaton on $6 + 3 = 9$
Rows: $x_a = 6 = 110_2$, $x_b = 3 = 11_2$, $x_c = 9 = 1001_2$, written LSB first with padding to 4 columns:

| column (bit position) | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| row $a$ (6) | 0 | 1 | 1 | 0 |
| row $b$ (3) | 1 | 1 | 0 | 0 |
| row $c$ (9) | 1 | 0 | 0 | 1 |
| carry in | 0 | 0 | 1 | 1 |
| $s = u + v + \text{carry}$ | 1 | 2 | 2 | 1 |
| $s \bmod 2$ equals row $c$? | 1 = 1 ✓ | 0 = 0 ✓ | 0 = 0 ✓ | 1 = 1 ✓ |
| carry out | 0 | 1 | 1 | 0 |

The run ends in carry $0$: accept, confirming $6 + 3 = 9$. Changing row $c$ to $8$ (LSB first $0001$) fails already at column 0 ($s \bmod 2 = 1 \ne 0$) and goes dead.

Now **project away a variable**: apply the existential step to $\exists y\, [y + y = x]$. The adder with $a = b = y$ has $s = 2y_j + k$, so the check "$s \bmod 2 = x_j$" becomes $x_j = k$, and the new carry is $y_j$. Since the bits of $y$ are guessed freely, the only constraint left is at column 0, where the carry is $0$: the lowest bit of $x$ must be $0$. The projected automaton accepts exactly the even numbers. The following runnable sketch (standard library only) checks the adder and this projection:

```python
def add_ok(a, b, c):                     # run the carry DFA on LSB-first columns
    carry, n = 0, max(a.bit_length(), b.bit_length(), c.bit_length())
    for j in range(n):
        s = (a >> j & 1) + (b >> j & 1) + carry
        if s % 2 != (c >> j & 1):
            return False                 # dead state
        carry = s // 2
    return carry == 0

assert add_ok(6, 3, 9) and not add_ok(6, 3, 8)
assert all(add_ok(a, b, c) == (a + b == c)
           for a in range(16) for b in range(16) for c in range(33))
# exists y [y + y = x]: here a witness never exceeds x, so try y = 0..x
even = [x for x in range(12) if any(add_ok(y, y, x) for y in range(x + 1))]
print(even)                              # [0, 2, 4, 6, 8, 10]
```

A full implementation of steps 1–5 (written for these notes, not part of the repo) confirms, for example, that $\forall x\, \forall y\, \exists z\, [x + z = y \lor y + z = x]$ is **true** (any two naturals are comparable) while $\forall x\, \forall y\, \exists z\, [x + z = y]$ is **false** (take $x = 1, y = 0$).

#### Theorem 6.13 — why adding $\times$ makes the theory undecidable (proof sketch)
We give a mapping reduction $A_{\text{TM}} \le_m \text{Th}(\mathbb{N}, +, \times)$: from $\langle M, w \rangle$ compute a sentence $\phi_{M,w}$ that is true iff $M$ accepts $w$. Since $A_{\text{TM}}$ is undecidable, so is the theory.
1. Think of an accepting computation history $C_1 \# C_2 \# \cdots \# C_\ell$ (Ch. 5) as a string over an alphabet of size $b$, and read it as the base-$b$ digits of one huge natural number $x$. Choose $b$ prime.
2. With $+$ and $\times$ we can say "$d$ divides $p$" ($\exists e\, [d \times e = p]$), and therefore "$p$ is a power of the prime $b$": every divisor $d \ne 1$ of $p$ is divisible by $b$.
3. With powers of $b$ available, "the digit of $x$ at position $p = b^j$ is $d$" is expressible using division with remainder: $x = q \cdot (b p) + d \cdot p + r$ with $r < p$ and $d < b$.
4. Now $\phi_{M,w}$ says: there exists $x$ such that the first digits of $x$ spell the start configuration on $w$, some digit is $q_{\text{accept}}$, and for every position the local window of digits obeys $M$'s transition function relative to the digits one configuration-length later. Each of these is a first-order statement about digits.

Addition alone cannot express "$p$ is a power of $b$" or digit extraction at arbitrary positions — which is why Presburger arithmetic escapes this argument.

### Gödel's Incompleteness Theorem (Theorem 6.16)
A proof system is **sound** (proves only true statements) and **complete** (proves all true statements).

Precise setting. A *proof* of a sentence $\phi$ is a string $\pi$. We require two properties of the proof system:
1. **Checkability:** the set $\{\langle \phi, \pi \rangle \mid \pi \text{ is a proof of } \phi\}$ is decidable (a machine can mechanically verify a proof).
2. **Soundness:** if $\phi$ has a proof, then $\phi$ is true.

- **Provable statements are recognizable:** the set of provable sentences is Turing-recognizable. *Proof:* on input $\phi$, enumerate all strings $\pi$ in shortlex order and check each with the proof checker; accept if one is a proof of $\phi$. $\square$
- **Theorem 6.16:** Every sound, computably verifiable proof system for $\text{Th}(\mathbb{N}, +, \times)$ is **incomplete** — there exist true sentences in $\text{Th}(\mathbb{N}, +, \times)$ that have **no proof**!
- *Proof idea (2 lines):* If a sound proof system were complete, we could decide $\text{Th}(\mathbb{N}, +, \times)$ by enumerating all valid proofs until we find a proof of either $\phi$ or $\neg \phi$. That contradicts Theorem 6.13!
- *Full proof.* Suppose every true sentence is provable. Algorithm on input $\phi$: for each string $\pi$ in shortlex order, check whether $\pi$ proves $\phi$ (then accept) or proves $\neg \phi$ (then reject). *Termination:* exactly one of $\phi, \neg\phi$ is true, and the true one has a proof by completeness, so the search stops. *Correctness:* by soundness, a proof of $\phi$ means $\phi$ is true and a proof of $\neg\phi$ means $\phi$ is false. This decides $\text{Th}(\mathbb{N}, +, \times)$, contradicting Theorem 6.13. $\blacksquare$

**An explicit unprovable sentence.** The Recursion Theorem lets us *name* a true-but-unprovable sentence. Let $S$ be the TM:

> $S$ = "On any input: (1) Obtain own description $\langle S \rangle$. (2) Using the reduction of Theorem 6.13, construct the sentence $\psi = \neg \phi_{S, 0}$, which says '$S$ does not accept $0$'. (3) Search all strings for a proof of $\psi$. (4) If a proof is found, accept."

- *Claim 1: $\psi$ is unprovable.* If $\psi$ had a proof, $S$ would find it in step 3 and accept $0$ (in fact any input). Then "$S$ does not accept $0$" is false, so a false sentence was proved — contradicting soundness.
- *Claim 2: $\psi$ is true.* By Claim 1 the search in step 3 never succeeds, so $S$ never accepts $0$; that is exactly what $\psi$ asserts. $\blacksquare$

$\psi$ is the computability version of "this sentence is unprovable": it is about a machine that hunts for a proof of its own failure.

**Contrast with $\text{Th}(\mathbb{N}, +)$.** Because Presburger arithmetic is decidable, it *does* have a sound, complete, checkable proof system: let the "proof" of $\phi$ be the empty string, and let the checker run the Theorem 6.12 decider. Incompleteness is a consequence of undecidability, not of "logic in general".

**Exam traps for 6.2.**
- "Incomplete" here means *some true sentence has no proof*, not "the theory misses sentences" — $\text{Th}(\mathcal{M})$ itself always contains $\phi$ or $\neg\phi$.
- Gödel's theorem needs *both* checkability and soundness; drop checkability and the "proof system" that accepts exactly the true sentences is trivially complete.
- Theorem 6.12 works for $\mathbb{N}$ with $+$ only. Multiplying by a *constant* ($x \mapsto 3x$ is $x + x + x$) is harmless; multiplying two variables is what breaks decidability.
- In the existential step you must handle witnesses longer than the free variables (padding); without it, formulas such as $\exists y\, [x + x = y]$ get the wrong answer for inputs like $x = 1$, whose witness $y = 2$ has more bits than $x$.

---

## 6.3 Turing Reducibility ($\le_T$) and Oracles

### Why this exists and when to use it

- **Problem:** Undecidable problems are not all equally hard; oracles compare them.
- **Trade-off:** Oracles are not implementable, and Turing reductions do not preserve recognizability.
- **When:** Use $\le_T$ to ask what would be solvable given an answer box; use $\le_m$ when you care about recognizability.


- An **oracle** for language $B$ is a black-box device that answers membership queries "$x \in B$?" in a single step. Write $M^B$ for an oracle TM with oracle $B$.
- **$A$ is Turing reducible to $B$** ($A \le_T B$) if $A$ is **decidable relative to $B$** (some oracle decider $M^B$ decides $A$).

**Formal picture.** An *oracle Turing machine* has an extra *oracle tape* and three special states $q_{\text{query}}, q_{\text{yes}}, q_{\text{no}}$. When it enters $q_{\text{query}}$ with string $x$ on the oracle tape, its next state is $q_{\text{yes}}$ if $x \in B$ and $q_{\text{no}}$ otherwise, in one step. It may query as many times as it likes, adaptively (later queries can depend on earlier answers), and it must halt on every input to count as an oracle *decider*.

#### Worked example 4 — $E_{\text{TM}} \le_T A_{\text{TM}}$
Oracle machine $T^{A_{\text{TM}}}$ = "On input $\langle M \rangle$:
1. Construct the description of $N$ = 'On any input: run $M$ on all strings $s_1, s_2, s_3, \dots$ by dovetailing (in round $r$, run $r$ steps of $M$ on each of $s_1, \dots, s_r$); if $M$ accepts any of them, accept.'
2. Query the oracle: is $\langle N, 0 \rangle \in A_{\text{TM}}$?
3. If the oracle says yes, **reject**; if no, **accept**."

*Correctness.* If $L(M) \ne \emptyset$, the dovetailing eventually finds an accepted string, so $N$ accepts $0$, the oracle says yes, and we reject. If $L(M) = \emptyset$, $N$ never accepts, the oracle says no, and we accept. $T$ always halts (it only builds a description and makes one query). So $E_{\text{TM}}$ is decidable relative to $A_{\text{TM}}$, although it is not decidable — and not even recognizable.

**Theorem (decidability transfers down $\le_T$):** if $A \le_T B$ and $B$ is decidable, then $A$ is decidable. *Proof:* replace every oracle query in $M^B$ by a call to a decider for $B$. Each call halts, so the resulting ordinary TM halts and gives the same answers. $\square$ Contrapositive (the usable form): if $A \le_T B$ and $A$ is undecidable, then $B$ is undecidable.

- **Key Difference from Mapping Reducibility ($\le_m$):**
  - $A \le_m B \implies A \le_T B$, but the converse is **FALSE**!
  - Example: $\overline{A_{\text{TM}}} \le_T A_{\text{TM}}$ (query oracle once and flip the answer!), whereas $\overline{A_{\text{TM}}} \not\le_m A_{\text{TM}}$ (since $A_{\text{TM}}$ is recognizable and $\overline{A_{\text{TM}}}$ is not).
  - *Why $\le_m \Rightarrow \le_T$:* if $f$ is a mapping reduction, the oracle machine computes $f(w)$, asks one query "$f(w) \in B$?", and copies the answer. A mapping reduction is a Turing reduction that makes exactly one query and must output the oracle's answer unchanged.

| Property | $A \le_m B$ | $A \le_T B$ |
|---|---|---|
| Queries allowed | exactly one, answer copied | any number, adaptive, answers processed freely |
| $B$ decidable $\Rightarrow$ $A$ decidable | yes | yes |
| $B$ recognizable $\Rightarrow$ $A$ recognizable | yes | **no** ($\overline{A_{\text{TM}}} \le_T A_{\text{TM}}$) |
| $A \le B \iff \overline{A} \le \overline{B}$ | yes | yes; moreover $A \le_T \overline{A}$ always |
| Transitive | yes | yes |

- **The Arithmetic Hierarchy:** Even with an oracle for $A_{\text{TM}}$, the halting problem for oracle machines $A_{\text{TM}}^{A_{\text{TM}}}$ is still undecidable relative to $A_{\text{TM}}$: the diagonalization of Ch. 4 goes through unchanged when every machine carries the same oracle. Repeating the step gives an infinite hierarchy of strictly harder undecidable problems.
- *Companion remark:* not everything is decidable relative to $A_{\text{TM}}$. For example $\{\langle M \rangle \mid M \text{ halts on every input}\}$ needs "for all inputs, there exists a halting time" — two alternating unbounded quantifiers — and sits above $A_{\text{TM}}$ in that hierarchy.

**Exam traps for 6.3.**
- An oracle answers membership in $B$ only; it does not run machines or answer other questions unless you encode them as $B$-queries (as with machine $N$ above).
- To use an oracle for $A_{\text{TM}}$ to learn "does $M$ halt on $w$?", query a modified machine that accepts whenever $M$ halts. Querying $\langle M, w \rangle$ directly answers "accepts", not "halts".
- $\le_T$ results say nothing about recognizability. Use $\le_m$ for those.

---

## 6.4 A Definition of Information (Kolmogorov Complexity)

### Why this exists and when to use it

- **Problem:** Length does not measure information: a patterned string and a random one differ.
- **Trade-off:** The measure depends on the language only up to a constant, and it cannot be computed.
- **When:** Use it for counting arguments and to explain compression limits. A compressed size is an upper bound, never the true complexity.


Intuition: $0^{1000}$ has a short description ("a thousand zeros"); a string of 1000 fair coin flips probably has none shorter than itself. Kolmogorov complexity makes "shortest description" precise using Turing machines as the description language.

### Formal Definition (Sipser Def 6.23)
The **minimal description** $d(x)$ of a binary string $x$ is the shortest string $\langle M, w \rangle$ such that TM $M$ on input $w$ outputs $x$ and halts. The **descriptive (Kolmogorov) complexity** of $x$ is:
$$K(x) = |d(x)|$$

**Encoding convention.** If several descriptions tie for shortest, $d(x)$ is the first in lexicographic order. For lengths to be meaningful, the pair $\langle M, w \rangle$ is written as $\langle M \rangle$ followed directly by $w$, with $\langle M \rangle$ in a *self-delimiting* binary code so that a reader can tell where the machine part ends. One simple self-delimiting code, used throughout these notes: write each bit twice, then append $01$. The input $w$ goes last and needs no delimiter.

```python
def double(s):            # self-delimiting code: each bit twice, then "01"
    return "".join(b + b for b in s) + "01"

def split_double(t):      # inverse: recover s and the rest of the string
    i, s = 0, []
    while t[i:i + 2] != "01":
        s.append(t[i]); i += 2
    return "".join(s), t[i + 2:]

code = double("101") + "0011"
print(code, len(code))    # 110011010011 12   (= 2*3 + 2 + 4)
print(split_double(code)) # ('101', '0011')
```

Doubling costs a factor of 2 plus 2 bits; this is the source of the "2" in the $K(xy)$ bound below.

### Key Theorems (Exam Favorites!)
1. **Invariance / Upper Bound (Theorem 6.24):** $\exists c$ such that $\forall x,\; K(x) \le |x| + c$ (hardcode $x$ in a "print input" machine).  
   *Proof.* Let $M_{\text{id}}$ = "on input $w$, halt with $w$ on the tape". Then $\langle M_{\text{id}} \rangle x$ describes $x$, with length $|x| + c$ where $c = |\langle M_{\text{id}} \rangle|$ (self-delimited). $K(x)$ is the minimum over all descriptions, so $K(x) \le |x| + c$. The same $c$ works for every $x$. $\square$
2. **Repeated patterns compress (Theorem 6.25):** $K(xx) \le K(x) + c$.  
   *Proof.* Let $N$ = "On input $\langle M, w \rangle$: run $M$ on $w$ to get a string $s$; output $ss$." Then $\langle N \rangle d(x)$ describes $xx$, so $K(xx) \le |\langle N \rangle| + K(x)$. $\square$
   - **Concatenation bound (companion statement):** $K(xy) \le 2K(x) + K(y) + c$.  
     *Proof.* $P$ = "On input $\text{double}(d(x))\,d(y)$ (the doubled code ends in $01$): split off $d(x)$ using the self-delimiting code and run it to get $x$; run the remaining description $d(y)$ to get $y$; output $xy$." The description $\langle P \rangle\,\text{double}(d(x))\,d(y)$ has length $|\langle P \rangle| + 2K(x) + 2 + K(y)$. The doubling is needed because $d(x)$ and $d(y)$ are glued together and the reader must find the boundary. $\square$
   - **Optimality of the definition (companion statement):** let a *description language* be any computable function $p : \Sigma^* \to \Sigma^*$, with $K_p(x)$ the length of the shortest $s$ with $p(s) = x$. Then for every $p$ there is $c_p$ with $K(x) \le K_p(x) + c_p$ for all $x$. *Proof:* let $M_p$ compute $p$; then $\langle M_p \rangle s$ describes $p(s)$, so the TM description costs only $|\langle M_p \rangle|$ extra. This is why the TM-based $K$ is the "right" measure up to an additive constant: no programming language, compressor or clever notation beats it by more than a constant.
3. **Incompressible strings ALWAYS exist (Theorem 6.29):** A string $x$ is **$c$-compressible** if $K(x) \le |x| - c$, and **incompressible** if $K(x) \ge |x|$ (i.e. not compressible by even 1 bit).
   - *Pigeonhole proof:* There are $2^n$ binary strings of length $n$, but only $1 + 2 + 4 + \dots + 2^{n-1} = 2^n - 1$ descriptions of length $< n$. Each description describes at most one string, therefore at least one string of every length $n$ is **incompressible**!
   - *Precise count.* A $c$-compressible string of length $n$ needs a description of length $\le n - c$, and there are $1 + 2 + \dots + 2^{n-c} = 2^{n-c+1} - 1$ such strings. So **at least $2^n - 2^{n-c+1} + 1$ strings of length $n$ are not $c$-compressible**, a fraction above $1 - 2^{1-c}$. Equivalently, more than a $1 - 2^{-c}$ fraction satisfy $K(x) \ge n - c$ (there are only $2^{n-c} - 1$ descriptions of length $< n - c$).
4. **$K(x)$ is UNCOMPUTABLE:** If a TM could compute $K(x)$, we could write a short program that enumerates strings until it finds one with $K(x) > 1000000$ and prints it — giving a short description of a string with huge Kolmogorov complexity (Berry's Paradox)!
- *Code:* `binary_strings_up_to`, `cantor_pair`/`cantor_unpair`, and `run_length_encode` (an explicit computable *upper bound* on compressibility — NOT $K(x)$!) in [ch06.rs](../src/ch06.rs) and [ch06.py](../python/ch06.py).

#### Incompressible strings look random (companion statement with proof)
Say a property $f$ of strings (a computable predicate) holds for **almost all strings** if the fraction of length-$n$ strings on which $f$ fails tends to $0$ as $n \to \infty$.

**Theorem.** If $f$ is computable and holds for almost all strings, then for every constant $b$, $f$ fails on only finitely many strings that are not $b$-compressible.

*Proof.* Let $M$ = "On input $i$ (a binary number): list all strings in shortlex order, and output the $i$-th string on which $f$ fails." $M$ is a valid TM because $f$ is computable. Let $x$ be a string of length $n$ on which $f$ fails, and let $i$ be its index in that list. Then $\langle M \rangle i$ describes $x$, so $K(x) \le |i| + c_M$. The index $i$ is at most the number of failing strings of length $\le n$. Write that number as $\varepsilon_n (2^{n+1} - 1)$; then $\varepsilon_n \to 0$, because the failing fraction at each length tends to $0$ and the lengths close to $n$ carry almost all of the $2^{n+1} - 1$ strings. Hence $|i| \le n + 2 + \log_2 \varepsilon_n$, and since $\log_2 \varepsilon_n \to -\infty$, for all large $n$ we get $K(x) \le n - b$: $x$ is $b$-compressible. So only finitely many failing strings are not $b$-compressible. $\blacksquare$

Example consequence: "the numbers of 0s and 1s differ by at most $n^{2/3}$" holds for almost all strings (law of large numbers: the typical difference is about $\sqrt{n}$), so every sufficiently long incompressible string is balanced in that sense.

#### Worked example 5 — how short can a description be?
1. **$x = 1^n$.** Let $U$ = "on input $w$, read $w$ as a binary number $m$ and output $1^m$." Then $\langle U \rangle\,\text{bin}(n)$ describes $1^n$, so $K(1^n) \le \lfloor \log_2 n \rfloor + 1 + c_U$. For $n = 10^6$ this is $20 + c_U$ bits for a million-bit string.
2. **A typical string of length 20.** With $c = 5$: at least $2^{20} - 2^{16} + 1 = 1{,}048{,}576 - 65{,}536 + 1 = 983{,}041$ of the $1{,}048{,}576$ strings of length 20 are not 5-compressible, i.e. have $K(x) > 15$. That is at least $93.75\%$.
3. **Run-length as an upper bound.** `run_length_encode("0000000011110000")` returns `[('0', 8), ('1', 4), ('0', 4)]`. A machine that expands such a list gives a description whose length is roughly the total length of the counts; that is a computable *upper bound* on $K$ for strings with long runs, and says nothing useful about strings without them.

**Exam traps for 6.4.**
- $K(x)$ is defined up to the fixed encoding; statements are always "$\le \dots + c$" with $c$ independent of $x$. Never write $K(x) \le |x|$ without the constant.
- Counting: descriptions of length *exactly* $k$ number $2^k$; of length *at most* $k$ number $2^{k+1} - 1$; of length *less than* $k$ number $2^k - 1$. Pick the one matching the strict or non-strict inequality.
- A compressor (gzip, RLE) only gives an upper bound on $K$; no algorithm computes $K$ exactly.
- Incompressibility is a property of individual strings; "random" here does not mean "produced by a random process".

---

## Chapter 6 cheat sheet

| Topic | Statement | Proof engine |
|---|---|---|
| $q(w) = \langle P_w \rangle$ | computable | write a table that prints $w$ |
| `SELF` | prints $\langle \text{SELF} \rangle$ | $A = P_{\langle B \rangle}$; $B$ prints $q(\text{tape})$ then tape |
| Recursion Thm (6.3) | $R$ computes $t(\langle R \rangle, w)$ | $R = A B T$, $A = P_{\langle BT \rangle}$ |
| $A_{\text{TM}}$ (6.5) | undecidable | obtain $\langle B \rangle$, ask $H$, do the opposite |
| $MIN_{\text{TM}}$ (6.7) | not recognizable | obtain $\langle C \rangle$, find longer minimal $D$, imitate it |
| Fixed point (6.8) | $L(F) = L(t(\langle F \rangle))$ | obtain $\langle F \rangle$, simulate $t(\langle F \rangle)$ |
| $\text{Th}(\mathbb{N},+)$ (6.12) | decidable | carry DFA, product, complement, projection, test $\varepsilon$ |
| $\text{Th}(\mathbb{N},+,\times)$ (6.13) | undecidable | $A_{\text{TM}} \le_m$ via arithmetized histories |
| Provable sentences | recognizable | search proofs |
| Incompleteness (6.16) | true unprovable sentences exist | completeness would decide the theory |
| Explicit sentence | "$S$ does not accept 0" | $S$ searches for a proof of it |
| $\le_T$ | $A$ decidable with oracle $B$ | $\le_m \Rightarrow \le_T$; not conversely |
| $K(x) \le \lvert x \rvert + c$ | always | print-input machine |
| $K(xx) \le K(x) + c$; $K(xy) \le 2K(x) + K(y) + c$ | always | run and repeat; self-delimiting split |
| Incompressible strings | exist at every length; $\ge 2^n - 2^{n-c+1} + 1$ not $c$-compressible | pigeonhole |

## Common mistakes (all sections)
1. Reducing in the wrong direction in Turing-reduction questions: to show $B$ is undecidable, show (undecidable) $\le_T B$.
2. Claiming $\overline{A_{\text{TM}}} \le_m A_{\text{TM}}$ because "you can flip the answer" — flipping is allowed only in $\le_T$.
3. Treating Gödel's theorem as "some sentences are neither true nor false". Every sentence is true or false in $\mathbb{N}$; some true ones are unprovable.
4. Forgetting the additive constant, or using the wrong geometric-series count, in Kolmogorov arguments.
5. Using the Recursion Theorem but then assuming the input equals the machine's own description.

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Write a quine and label which part is data and which is code."
2. "Compress digits of pi, random bytes and repeated text." Predict the ratios and explain the pi result.
3. "State the first incompleteness theorem, then three common overstatements." Check them against §6.2.

## Practice Exam Questions (with Solution Outlines)

1. **Q:** Why does $\overline{A_{\text{TM}}} \le_T A_{\text{TM}}$ hold, while $\overline{A_{\text{TM}}} \le_m A_{\text{TM}}$ fails?  
   *Outline:* An oracle TM can call $A_{\text{TM}}$ and negate its answer. A mapping reduction cannot negate the answer; if $\overline{A_{\text{TM}}} \le_m A_{\text{TM}}$, then recognizability of $A_{\text{TM}}$ would force $\overline{A_{\text{TM}}}$ to be recognizable (contradiction).  
   **Solution.** *Turing reduction:* $T^{A_{\text{TM}}}$ = "On input $x$: if $x$ is not of the form $\langle M, w \rangle$, accept (such strings are in $\overline{A_{\text{TM}}}$). Otherwise query $x$; accept if the oracle says no, reject if it says yes." $T$ halts after at most one query and accepts exactly $\overline{A_{\text{TM}}}$. *No mapping reduction:* suppose $f$ were a computable function with $x \in \overline{A_{\text{TM}}} \iff f(x) \in A_{\text{TM}}$. Let $U$ recognize $A_{\text{TM}}$ (simulate $M$ on $w$). Then "on $x$, compute $f(x)$ and run $U$ on it" recognizes $\overline{A_{\text{TM}}}$. Together with $U$ itself, both $A_{\text{TM}}$ and its complement would be recognizable, so $A_{\text{TM}}$ would be decidable (Ch. 4) — contradiction.

2. **Q:** Use the Recursion Theorem to show that $E_{\text{TM}}$ is undecidable.  
   *Outline:* Suppose $R$ decides $E_{\text{TM}}$. Build TM $B$: obtain $\langle B \rangle$; run $R(\langle B \rangle)$; if $R$ accepts ($L(B)=\emptyset$), accept $w$; if $R$ rejects, reject $w$. If $L(B)=\emptyset$ then $B$ accepts everything (contradiction); if $L(B)\neq\emptyset$ then $B$ rejects everything (contradiction).  
   **Solution.** Assume decider $R$ for $E_{\text{TM}}$. By the Recursion Theorem the following is a TM: $B$ = "On input $w$: (1) obtain $\langle B \rangle$; (2) run $R$ on $\langle B \rangle$; (3) if $R$ accepts, accept $w$; if $R$ rejects, reject $w$." Step 2 always halts, and its outcome does not depend on $w$. *Case $R$ accepts $\langle B \rangle$:* then $R$ claims $L(B) = \emptyset$, but step 3 accepts every $w$, so $L(B) = \Sigma^* \ne \emptyset$; $R$ was wrong. *Case $R$ rejects:* $R$ claims $L(B) \ne \emptyset$, but $B$ rejects every $w$, so $L(B) = \emptyset$; $R$ was wrong again. Either way $R$ errs on $\langle B \rangle$, so no decider for $E_{\text{TM}}$ exists. $\blacksquare$

3. **Q:** At least what fraction of all $n$-bit strings satisfy $K(x) \ge n - 10$?  
   *Outline:* At most $2^{n-10} - 1$ descriptions have length $< n - 10$, so at least $1 - 2^{-10} > 99.9\%$ of $n$-bit strings cannot be compressed by even 10 bits!  
   **Solution.** A string with $K(x) < n - 10$ has a minimal description of length at most $n - 11$. The number of binary strings of length $0, 1, \dots, n-11$ is $2^{n-10} - 1$, and each is the minimal description of at most one string. So at most $2^{n-10} - 1$ strings of length $n$ have $K(x) < n - 10$, and at least $2^n - 2^{n-10} + 1$ have $K(x) \ge n - 10$. The fraction is at least $1 - 2^{-10} + 2^{-n} > 1 - 1/1024 \approx 0.99902$. (For $n \le 10$ the claim is trivial: every string satisfies $K(x) \ge 0 \ge n - 10$.)

4. **Q:** Show there is a Turing machine $R$ with $L(R) = \{\langle R \rangle\}$: it accepts its own description and nothing else.  
   **Solution.** Define $R$ = "On input $w$: (1) obtain own description $\langle R \rangle$; (2) if $w = \langle R \rangle$ accept, otherwise reject." Step 1 is legal by the Recursion Theorem (formally, $T$ on $\langle X \rangle, w$ accepts iff $w = \langle X \rangle$, and $R$ computes $t(\langle R \rangle, w)$). Step 2 is a string comparison, so $R$ halts on every input. It accepts $w$ iff $w = \langle R \rangle$, so $L(R) = \{\langle R \rangle\}$. Note $R$ is even a decider.

5. **Q:** Prove that some TM $F$ satisfies $L(F) = \{w \mid |w| \ge |\langle F \rangle|\}$, and explain why $F$ could not be written down by simply hard-coding the number $|\langle F \rangle|$.  
   **Solution.** Let $F$ = "On input $w$: (1) obtain $\langle F \rangle$; (2) compute $k = |\langle F \rangle|$; (3) accept iff $|w| \ge k$." All steps are computable, so $F$ is a TM (Recursion Theorem with $T(\langle X \rangle, w)$ = accept iff $|w| \ge |\langle X \rangle|$), and by construction $F$ accepts exactly the strings at least as long as its own description. A naive attempt hard-codes a number $k$ in the machine; but the digits of $k$ are part of the description, so $k$ would have to equal a length that depends on $k$ itself, and it is not clear such a $k$ exists. The Recursion Theorem removes this circularity: $F$ computes $k$ at run time from its own description.

6. **Q:** (a) Write first-order sentences over $(\mathbb{N}, +)$ for "every number is even or one more than an even number" and "for any two numbers, one is at most the other". (b) Decide their truth.  
   **Solution.** (a) Use the defined formulas from §6.2: $\text{ONE}(o) := \neg(o + o = o) \land \forall a\, \forall b\, [\neg(a + b = o) \lor a = o \lor b = o]$, where $u = v$ abbreviates $\exists z\, [z + z = z \land u + z = v]$.
   $$\phi_1 = \forall x\, \exists y\, [\, y + y = x \;\lor\; \exists t\, \exists o\, (y + y = t \land \text{ONE}(o) \land t + o = x)\,]$$
   $$\phi_2 = \forall x\, \forall y\, \exists z\, [\, x + z = y \;\lor\; y + z = x \,]$$
   (Expanding the abbreviations and moving quantifiers outward gives prenex form without changing truth.) (b) Both are true. For $\phi_1$: given $x$, take $y = \lfloor x/2 \rfloor$; if $x$ is even, $y + y = x$; if odd, $t = 2y$ and $o = 1$ give $t + o = x$. Check $\text{ONE}(1)$: $1 + 1 \ne 1$, and if $a + b = 1$ then one of $a, b$ is $1$. For $\phi_2$: given $x, y$, if $x \le y$ take $z = y - x$, otherwise $z = x - y$. Both answers also agree with an automaton decider built exactly as in the proof of Theorem 6.12 (the companion implementation mentioned after Worked example 3).

7. **Q:** Build the automaton of Theorem 6.12 for the 2-variable formula $y + y = x$ (rows $x$ then $y$, LSB first). Give its states and transitions, and trace it on $x = 12$, $y = 6$ and on $x = 12$, $y = 5$.  
   **Solution.** Specialize the carry automaton to $a = b = y$, $c = x$: in carry state $k$ reading column $(x_j, y_j)$, $s = 2y_j + k$, so the parity test is $x_j = k$ and the new carry is $y_j$. States: $0$ (start, accepting), $1$, dead.
   ```text
   state 0: column (0,0) -> 0   column (0,1) -> 1   columns (1,*) -> dead
   state 1: column (1,0) -> 0   column (1,1) -> 1   columns (0,*) -> dead
   ```
   The state remembers the previous bit of $y$, and the test says "bit $j$ of $x$ equals bit $j-1$ of $y$" — exactly "$x$ is $y$ shifted left by one". Trace $x = 12$ (LSB first $0011$), $y = 6$ (LSB first $0110$): columns $(0,0), (0,1), (1,1), (1,0)$; states $0 \to 0 \to 1 \to 1 \to 0$; accept. Trace $x = 12$ ($0011$), $y = 5$ ($1010$): column $(0,1)$ takes $0 \to 1$; then column $(0,0)$ in state 1 needs $x_j = 1$ but $x_j = 0$, so dead; reject. Correct, since $5 + 5 = 10 \ne 12$.

8. **Q:** Let $LOOP = \{\langle M, w \rangle \mid M \text{ does not halt on } w\}$. Give an oracle TM showing $LOOP \le_T A_{\text{TM}}$, and state whether $LOOP \le_m A_{\text{TM}}$.  
   **Solution.** $T^{A_{\text{TM}}}$ = "On input $x$: if $x$ is not of the form $\langle M, w \rangle$, reject. Otherwise build $M'$ = '$M$ with its reject state redirected to its accept state' (so $M'$ accepts exactly the inputs on which $M$ halts). Query $\langle M', w \rangle$. If the oracle says yes ($M$ halts on $w$), reject; if no, accept." $T$ halts after at most one query, and accepts iff $M$ does not halt on $w$. So $LOOP \le_T A_{\text{TM}}$. However $LOOP \not\le_m A_{\text{TM}}$: $LOOP$ is the complement of $HALT_{\text{TM}}$ (up to badly formed strings), and $HALT_{\text{TM}}$ is recognizable but undecidable, so $LOOP$ is not recognizable; a mapping reduction to the recognizable $A_{\text{TM}}$ would make it recognizable.

9. **Q:** Show $K(x^{\mathcal{R}}) \le K(x) + c$ for a constant $c$, where $x^{\mathcal{R}}$ is the reverse of $x$. Deduce that $x$ is "nearly incompressible" iff $x^{\mathcal{R}}$ is.  
   **Solution.** Let $V$ = "On input $\langle M, w \rangle$: run $M$ on $w$ to get $s$; output $s^{\mathcal{R}}$." Then $\langle V \rangle d(x)$ describes $x^{\mathcal{R}}$ and has length $|\langle V \rangle| + K(x)$, so $K(x^{\mathcal{R}}) \le K(x) + c$ with $c = |\langle V \rangle|$. Applying the same bound to $x^{\mathcal{R}}$ (whose reverse is $x$) gives $K(x) \le K(x^{\mathcal{R}}) + c$. Hence $|K(x) - K(x^{\mathcal{R}})| \le c$: if one has $K \ge n - b$, the other has $K \ge n - b - c$.

10. **Q:** Let $x$ be a string of length $n$ containing a run of $k$ consecutive 0s. Show $K(x) \le n - k + 4\log_2 n + c$. Conclude that for some constant $c'$, every incompressible string of length $n$ has no run of 0s longer than $4 \log_2 n + c'$.  
    **Solution.** Let $i$ be the position where the run starts and let $y$ be $x$ with the run deleted ($|y| = n - k$). Let $G$ = "On input $\text{double}(\text{bin}(i))\,\text{double}(\text{bin}(k))\,y$: decode $i$ and $k$ (each doubled code ends at its $01$ marker), then output $y$ with $0^k$ inserted at position $i$." Both $i$ and $k$ are at most $n$, so each binary numeral has at most $\log_2 n + 1$ bits and costs at most $2\log_2 n + 4$ bits after doubling and the $01$ marker. Thus $K(x) \le |\langle G \rangle| + (n - k) + 2(2\log_2 n + 4) = n - k + 4\log_2 n + c$ with $c = |\langle G \rangle| + 8$. If $x$ is incompressible, $n \le K(x) \le n - k + 4 \log_2 n + c$, so $k \le 4\log_2 n + c$; take $c' = c$. (A sharper encoding gets about $2\log_2 n$; the point is that long runs are a sign of compressibility.)
