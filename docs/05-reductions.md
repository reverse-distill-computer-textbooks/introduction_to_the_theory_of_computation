# Chapter 5 — Reducibility & Rice's Theorem

**All three editions (1e, 2e, 3e); 2nd edition adds important solved-problem coverage of Rice's Theorem.**  
**Code:** [src/ch05.rs](../src/ch05.rs) (Rust) · [python/ch05.py](../python/ch05.py) (Python)

> **Big Picture:** Once we know **one** problem is undecidable ($A_{\text{TM}}$), we don't need diagonalization ever again. Instead, we use **reducibility**: show that if you could solve a new problem $B$, you could use it to solve $A_{\text{TM}}$. Therefore $B$ must also be undecidable. **This is the single most tested proof technique on Theory of Computation finals.**

## Learning Outcomes

After this chapter you should be able to:

- Write complete reduction proofs (construction, halting, both cases of correctness) for $HALT_{\text{TM}}$, $E_{\text{TM}}$, $REGULAR_{\text{TM}}$, $EQ_{\text{TM}}$ and similar languages.
- Explain computation histories and use them to show $E_{\text{LBA}}$ and $ALL_{\text{CFG}}$ undecidable, while $A_{\text{LBA}}$ is decidable.
- Work with the Post Correspondence Problem: find matches, argue that none exists, and explain how dominoes simulate a TM.
- Define mapping reducibility, prove its transfer theorems, and use it to show languages are **not Turing-recognizable**.
- Apply Rice's theorem correctly — and recognise when it does not apply.

---

## 5.1 Undecidable Problems from Language Theory (Standard Reductions)

### Why this exists and when to use it

- **Problem:** Diagonalizing from scratch for every problem is unnecessary: transfer the difficulty instead.
- **Trade-off:** Reductions are easy to write backwards, and the built machine must be described without being run.
- **When:** Reduce *from* the known undecidable problem *to* yours. Use Rice for properties of the recognized language only, not of the code or its running.


**"Reduce $A$ to $B$"** means: a solver for $B$ could be used as a subroutine to solve $A$. So "$A$ undecidable $\Rightarrow$ $B$ undecidable", with the known-hard problem as $A$.

### The Golden Rule of Reductions (Never Get This Backwards)
To prove a target language $B$ is **undecidable**:
1. **Assume for contradiction** that a decider $R$ decides $B$.
2. **Construct a decider $S$ for a KNOWN undecidable problem** (usually $A_{\text{TM}}$, $HALT_{\text{TM}}$, or $E_{\text{TM}}$) using $R$ as a black-box subroutine.
3. Conclude $B$ must be undecidable.

> **Mnemonic:** Always reduce **KNOWN HARD $\longrightarrow$ TARGET** ($A_{\text{TM}} \le B$). Reducing $B \to A_{\text{TM}}$ proves NOTHING about $B$.

**A complete write-up always contains four parts:** (i) the description of $S$; (ii) any helper machine that $S$ *builds* (written out, with $M$ and $w$ hard-wired into it); (iii) **why $S$ halts** — it only *constructs* helper machines and calls the decider $R$, never runs $M$ unboundedly itself; (iv) **correctness in both cases**: "if $M$ accepts $w$ then … so $S$ accepts" and "if $M$ does not accept $w$ then … so $S$ rejects".

### Classic Undecidability Proofs (The Four to Know)

#### 1. $HALT_{\text{TM}} = \{\langle M, w \rangle \mid M \text{ halts on } w\}$ (Theorem 5.1)
Assume $R$ decides $HALT_{\text{TM}}$. Build decider $S$ for $A_{\text{TM}}$ on input $\langle M, w \rangle$:
1. Run $R$ on $\langle M, w \rangle$. If $R$ rejects (meaning $M$ loops on $w$), **reject**.
2. If $R$ accepts (meaning $M$ halts on $w$), **simulate $M$ on $w$** until it halts; accept if $M$ accepts, reject if $M$ rejects. $\blacksquare$

*Why $S$ halts:* stage 1 halts because $R$ is a decider; stage 2 is entered only when $M$ is known to halt on $w$, so the simulation finishes. *Correctness:* if $M$ accepts $w$, $M$ halts, $R$ accepts, and the simulation accepts. If $M$ rejects $w$, the simulation rejects. If $M$ loops on $w$, $R$ rejects. So $S$ decides $A_{\text{TM}}$ — impossible. (A mapping-reduction version of the same fact appears in 5.3.)

#### 2. $E_{\text{TM}} = \{\langle M \rangle \mid L(M) = \emptyset\}$ (Theorem 5.2)
Assume $R$ decides $E_{\text{TM}}$. Build decider $S$ for $A_{\text{TM}}$ on input $\langle M, w \rangle$:
1. Construct the description of a helper TM $M_1$ (with $M$ and $w$ hardcoded — **do NOT run $M$ yet**):
   - $M_1 = \text{"On input } x\text{:}$
     1. If $x \neq w$, **reject**.
     2. If $x = w$, run $M$ on $w$ and **accept** if $M$ accepts."
   - Notice: $L(M_1) = \{w\}$ if $M$ accepts $w$, and $L(M_1) = \emptyset$ otherwise.
2. Run $R$ on $\langle M_1 \rangle$. If $R$ accepts ($L(M_1) = \emptyset$), **reject**; if $R$ rejects ($L(M_1) \neq \emptyset$), **accept**. $\blacksquare$

*Why $S$ halts:* building $\langle M_1 \rangle$ is pure text manipulation (add a comparison phase in front of $M$'s table); $R$ always halts. $S$ never runs $M_1$ — only $R$ "thinks about" it. *Correctness:* $M$ accepts $w$ $\Rightarrow$ $L(M_1) = \{w\} \ne \emptyset$ $\Rightarrow$ $R$ rejects $\Rightarrow$ $S$ accepts. $M$ does not accept $w$ (rejects or loops) $\Rightarrow$ $M_1$ accepts nothing $\Rightarrow$ $R$ accepts $\Rightarrow$ $S$ rejects. Note the **flip** in stage 2: this matters in 5.3.

#### 3. $REGULAR_{\text{TM}} = \{\langle M \rangle \mid L(M) \text{ is regular}\}$ (Theorem 5.3)
Assume $R$ decides $REGULAR_{\text{TM}}$. Build decider $S$ for $A_{\text{TM}}$ on input $\langle M, w \rangle$:
1. Construct helper TM $M_2$:
   - $M_2 = \text{"On input } x\text{:}$
     1. If $x$ has the form $0^n 1^n$, **accept**.
     2. Otherwise, run $M$ on $w$ and **accept** if $M$ accepts."
   - Notice: If $M$ accepts $w$, $L(M_2) = \Sigma^*$ (**regular**). If $M$ does not accept $w$, $L(M_2) = \{0^n 1^n\}$ (**nonregular**).
2. Run $R$ on $\langle M_2 \rangle$ and output its answer. $\blacksquare$

*Correctness in detail:* if $M$ accepts $w$, every $x$ is accepted — those of the form $0^n1^n$ in stage 1, all others in stage 2 — so $L(M_2) = \Sigma^*$. If not, stage 2 never accepts, so $L(M_2) = \{0^n1^n \mid n \ge 0\}$, which is not regular (pumping lemma, Chapter 1). Halting of $S$: as before, $S$ only builds $\langle M_2 \rangle$ and calls $R$.

*Variants:* replace $\{0^n1^n\}$ by $\{0^n1^n2^n\}$ to show $CFL_{\text{TM}} = \{\langle M \rangle \mid L(M) \text{ is context-free}\}$ undecidable. Also, swapping the roles (stage 1: "if $x$ has the form $0^n1^n$, run $M$ on $w$ and accept if it accepts; otherwise reject") gives $L = \{0^n1^n\}$ when $M$ accepts $w$ and $L = \emptyset$ otherwise. Together the two constructions show $REGULAR_{\text{TM}}$ is **neither recognizable nor co-recognizable** (using 5.3: the first is $A_{\text{TM}} \le_m REGULAR_{\text{TM}}$, the second is $\overline{A_{\text{TM}}} \le_m REGULAR_{\text{TM}}$).

#### 4. $EQ_{\text{TM}} = \{\langle M_1, M_2 \rangle \mid L(M_1) = L(M_2)\}$ (Theorem 5.4)
Reduce from $E_{\text{TM}}$: let $M_\emptyset$ be a fixed TM that rejects every input ($L(M_\emptyset) = \emptyset$). Then $\langle M \rangle \in E_{\text{TM}} \iff \langle M, M_\emptyset \rangle \in EQ_{\text{TM}}$. $\blacksquare$

*Full form:* assume $R$ decides $EQ_{\text{TM}}$. $S$ = "On input $\langle M \rangle$: run $R$ on $\langle M, M_\emptyset \rangle$ and output its answer." $S$ halts because $R$ does, and $L(M) = L(M_\emptyset)$ exactly when $L(M) = \emptyset$, so $S$ decides $E_{\text{TM}}$, contradicting Theorem 5.2. Here the known-hard problem is $E_{\text{TM}}$, not $A_{\text{TM}}$ — any known undecidable language can be the source.

#### Worked Example — a non-semantic undecidable property

$ENTERS_{\text{TM}} = \{\langle M, q \rangle \mid q \text{ is a state of } M \text{ and } M \text{ enters } q \text{ when started on input } \varepsilon\}$.

This asks about a *state*, not about $L(M)$, so Rice's theorem (below) does not apply. Reduce from $A_{\text{TM}}$. Assume $R$ decides $ENTERS_{\text{TM}}$. $S$ = "On input $\langle M, w \rangle$:
1. Build $N$ = 'On any input: erase the tape, write $w$, return the head to the left end, then run a copy of $M$. Every transition of $M$ into $q_{\text{accept}}$ is redirected to a new state $q_{\text{win}}$; from $q_{\text{win}}$, go to $N$'s accept state.'
2. Run $R$ on $\langle N, q_{\text{win}} \rangle$ and output its answer."

*Correctness:* $q_{\text{win}}$ is reachable only through a redirected accepting transition of $M$. So on input $\varepsilon$, $N$ enters $q_{\text{win}}$ $\iff$ $M$ accepts $w$. *Halting:* $S$ edits a transition table and calls $R$. So $ENTERS_{\text{TM}}$ is undecidable. **Lesson:** a property that is not about $L(M)$ can still be undecidable; you just need a hand-made reduction instead of Rice.

---

## Linear Bounded Automata & Computation History Reductions

### Linear Bounded Automaton (LBA)
An **LBA** is a Turing Machine whose tape head is **never allowed to leave the $n$-cell region containing the input** (bounded by left/right endmarkers).

Formally it is an ordinary TM $(Q, \Sigma, \Gamma, \delta, q_0, q_{\text{accept}}, q_{\text{reject}})$ in which a move off either end of the input leaves the head in place; it may rewrite cells with any symbol of $\Gamma$, so its memory is linear in $n$.

- **Theorem 5.9 ($A_{\text{LBA}}$ is DECIDABLE):** An LBA with $q$ states, tape alphabet size $g$, and input length $n$ has at most $q \cdot n \cdot g^n$ distinct configurations. By the Pigeonhole Principle, if it runs for more than $q n g^n$ steps without halting, it **must** repeat a configuration and loop forever. Simulate for $q n g^n$ steps (or track visited configurations): if it repeats or times out, reject.  
  *Code:* `lba_accepts` in [ch05.rs](../src/ch05.rs) and [ch05.py](../python/ch05.py).
- **Theorem 5.10 ($E_{\text{LBA}}$ is UNDECIDABLE):** Proved using **accepting computation histories**.
  - An **accepting computation history** for $M$ on $w$ is a string $\# C_1 \# C_2 \# \dots \# C_\ell \#$ where $C_1 = q_0 w$, $C_\ell$ is an accepting configuration, and each $C_{i+1}$ legally follows from $C_i$ in one step of $M$.
  - Construct an LBA $B$ that accepts input $x$ iff $x$ is a valid accepting computation history for $M$ on $w$ (easy for an LBA to check locally). Then $L(B) = \emptyset \iff M$ does NOT accept $w$. Thus $E_{\text{LBA}}$ decides $A_{\text{TM}}$ — contradiction.
- **Theorem 5.13 ($ALL_{\text{CFG}} = \{\langle G \rangle \mid L(G) = \Sigma^*\}$ is UNDECIDABLE):**  
  Construct a CFG $G$ generating **all strings that are NOT valid accepting computation histories** for $M$ on $w$ (reverse every other configuration $C_2^{\mathcal{R}}, C_4^{\mathcal{R}}, \dots$ so a PDA/CFG can spot any mismatch between $C_i$ and $C_{i+1}^{\mathcal{R}}$ using its stack). Then $L(G) = \Sigma^* \iff M$ does NOT accept $w$.
  - **Immediate Corollary:** $EQ_{\text{CFG}}$ is also **UNDECIDABLE** (compare against a fixed CFG for $\Sigma^*$).

#### $A_{\text{LBA}}$ in full

*Counting configurations.* A configuration is (state, head position, tape contents): at most $q$ states $\times$ $n$ positions $\times$ $g^n$ tape contents. Example: $q = 5$, $g = 3$, $n = 4$ gives $5 \cdot 4 \cdot 3^4 = 1620$ configurations.

*Decider:* on $\langle B, w \rangle$, simulate $B$ on $w$ for $q n g^n$ steps (or until it halts). If it accepts, accept; if it rejects, reject; if it has not halted, reject. *Why the cut-off is safe:* a deterministic machine whose configuration repeats is in a cycle forever. A run of more than $q n g^n$ steps visits more than $q n g^n$ configurations, so one repeats, so $B$ never halts — "not halted yet" really means "never accepts". *Contrast with TMs:* a TM's tape can grow, so it has infinitely many configurations and no such bound exists.

#### A computation history, concretely

Let $T$ be the TM over $\{0, 1\}$ with tape alphabet $\{0, 1, x, \sqcup\}$ and transitions
$\delta(q_0, 0) = \delta(q_0, 1) = (q_1, x, \text{R})$, $\delta(q_1, 1) = (q_{\text{acc}}, 1, \text{R})$, and every other move goes to $q_{\text{rej}}$. So $T$ accepts exactly the strings whose second symbol is 1. On $w = 01$:

$$C_1 = q_0\,0\,1 \;\vdash\; C_2 = x\,q_1\,1 \;\vdash\; C_3 = x\,1\,q_{\text{acc}}$$

Accepting computation history: $\#\, q_0 01 \,\#\, x q_1 1 \,\#\, x 1 q_{\text{acc}} \,\#$. The form used for $ALL_{\text{CFG}}$ reverses the even-numbered configurations ($C_2 = x\,q_1\,1$ becomes $1\,q_1\,x$, treating $q_1$ as one symbol): $\#\, q_0 01 \,\#\, 1 q_1 x \,\#\, x 1 q_{\text{acc}} \,\#$. On $w = 00$, $T$ rejects, so no accepting history exists.

#### $E_{\text{LBA}}$ in full

Assume $R$ decides $E_{\text{LBA}}$. $S$ = "On input $\langle M, w \rangle$: build the LBA $B$ below, run $R$ on $\langle B \rangle$; if $R$ accepts, **reject**; if $R$ rejects, **accept**."

$B$ = "On input $x$:
1. Check that $x$ has the form $\# C_1 \# C_2 \# \cdots \# C_\ell \#$ where each $C_i$ contains exactly one state symbol of $M$.
2. Check that $C_1 = q_0 w$ ($w$ is wired into $B$).
3. Check that $C_\ell$ contains $q_{\text{accept}}$.
4. For each $i$, check that $C_{i+1}$ follows from $C_i$: zig-zag between them, marking matched cells; corresponding cells must be equal except in the window of at most three cells around the state symbol, which must change exactly as one application of $\delta$ prescribes (allow $C_{i+1}$ to be one cell longer when the head moves onto a fresh blank).
5. Accept iff all checks pass."

*Why $B$ is an LBA:* every check compares parts of $x$ itself, using marked copies of symbols (an enlarged tape alphabet); no extra space is needed. *Correctness:* $L(B)$ is the set of accepting histories of $M$ on $w$. $M$ is deterministic, so there is exactly one such history if $M$ accepts $w$ and none otherwise; hence $L(B) = \emptyset \iff M$ does not accept $w$, and $S$ decides $A_{\text{TM}}$. **Why a history, not a simulation:** $M$ may need far more space than $|w|$, but checking a *given* history needs no more space than the history itself — the input supplies the room.

#### $ALL_{\text{CFG}}$ in full

Given $\langle M, w \rangle$, build a PDA $D$ that accepts every string that is **not** an accepting history (in the alternately-reversed form). A string fails to be one if (a) it does not start with $\# q_0 w \#$, or (b) its last configuration is not accepting, or (c) some $C_i$ does not yield $C_{i+1}$ (or the format is wrong). $D$ nondeterministically guesses which failure to look for: (a) and (b) need only finite memory; for (c) it guesses where $C_i$ starts, pushes $C_i$, then pops while reading the next configuration and accepts if it finds a mismatch not allowed by $\delta$. Because a stack pops in reverse order, the next configuration must be written reversed — hence the alternate reversal. Convert $D$ to a CFG $G$.

$L(G) = \Sigma^*$ $\iff$ no string is an accepting history $\iff$ $M$ does not accept $w$. So a decider for $ALL_{\text{CFG}}$ would decide $A_{\text{TM}}$ (with a flip). For $EQ_{\text{CFG}}$: with a fixed grammar $G_{\text{all}}$ for $\Sigma^*$, $\langle G \rangle \in ALL_{\text{CFG}} \iff \langle G, G_{\text{all}} \rangle \in EQ_{\text{CFG}}$.

**Contrast to remember:** $E_{\text{CFG}}$ is decidable (Chapter 4) but $ALL_{\text{CFG}}$ is not; $A_{\text{LBA}}$ is decidable but $E_{\text{LBA}}$ is not.

---

## 5.2 A Simple Undecidable Problem: Post Correspondence Problem (PCP)

### Why this exists and when to use it

- **Problem:** Reductions to grammar questions need a hard problem that mentions no machines.
- **Trade-off:** Its encoding of computations is intricate.
- **When:** Choose PCP as the source for questions about strings and grammars, such as ambiguity. A bounded search can find a match but never prove there is none.


- **Problem:** Given a finite collection of dominoes $P = \left\{ \left[\frac{t_1}{b_1}\right], \dots, \left[\frac{t_k}{b_k}\right] \right\}$, does there exist a non-empty sequence of indices $i_1, \dots, i_m$ (repeats allowed) such that $t_{i_1} \dots t_{i_m} = b_{i_1} \dots b_{i_m}$?
- **Theorem 5.15:** $PCP$ is **UNDECIDABLE** (proved by reducing $A_{\text{TM}}$ via computation-history dominoes where the bottom string stays one configuration ahead of the top string, until $q_{\text{accept}}$ lets the top catch up).
- *Code:* `bounded_pcp` in [ch05.rs](../src/ch05.rs) and [ch05.py](../python/ch05.py) solves the **bounded** version (length $\le k$) to let you experiment with domino matches; remember that unbounded PCP has no algorithm.

#### Worked Example — finding a match by tracking the overhang

$P_1 = \left\{ d_1 = \left[\frac{bb}{b}\right],\ d_2 = \left[\frac{b}{abb}\right],\ d_3 = \left[\frac{a}{bb}\right] \right\}$.

A partial sequence can only be extended to a match if one of top/bottom is a prefix of the other; keep track of the unmatched **overhang**.

- Start: $d_2$ ($b$ vs $abb$) and $d_3$ ($a$ vs $bb$) disagree in the first symbol, so a match must start with $d_1$.
- $d_1$: top $bb$, bottom $b$ — top ahead by $b$.
- $d_1 d_1$: top $bbbb$, bottom $bb$ — top ahead by $bb$.
- $d_1 d_1 d_3$: top $bbbba$, bottom $bbbb$ — top ahead by $a$.
- $d_1 d_1 d_3 d_2$: top $bbbbab$, bottom $bbbbabb$ — bottom ahead by $b$.
- $d_1 d_1 d_3 d_2 d_1$: top $bbbbabbb$, bottom $bbbbabbb$ — **match**.

A breadth-first search over overhangs confirms that 5 is the shortest possible match length for $P_1$.

**Showing that no match exists** needs an argument, not a search. Two common ones:
- *Length:* in $\left\{ \left[\frac{ba}{b}\right], \left[\frac{aab}{aa}\right] \right\}$ every top is longer than its bottom, so any sequence has a strictly longer top string.
- *First symbol:* if no domino has top and bottom starting with the same symbol, no sequence can even begin.

A bounded search that finds nothing up to length $k$ proves nothing about longer sequences — that is exactly why `bounded_pcp` is not a decider.

#### How the undecidability proof works

Sipser's proof goes $A_{\text{TM}} \le$ MPCP $\le$ PCP, where **MPCP** ("modified PCP") requires the match to begin with the first domino. Given $\langle M, w \rangle$, the dominoes are:

| Kind | Domino(es) | Purpose |
|---|---|---|
| Start | $\left[\frac{\#}{\# q_0 w \#}\right]$ | bottom begins one configuration ahead |
| Right move $\delta(q, a) = (r, b, \text{R})$, $q \ne q_{\text{reject}}$ | $\left[\frac{qa}{br}\right]$ | update the head window |
| Left move $\delta(q, a) = (r, b, \text{L})$ | $\left[\frac{cqa}{rcb}\right]$ for every $c \in \Gamma$ | update the head window |
| Copy | $\left[\frac{a}{a}\right]$ for every $a \in \Gamma$ | copy cells away from the head |
| Separators | $\left[\frac{\#}{\#}\right]$, $\left[\frac{\#}{\sqcup \#}\right]$ | end a configuration (the second adds a blank when the head reaches the right end) |
| Eat | $\left[\frac{a q_{\text{acc}}}{q_{\text{acc}}}\right]$, $\left[\frac{q_{\text{acc}} a}{q_{\text{acc}}}\right]$ | after acceptance, shrink the configuration |
| Finish | $\left[\frac{q_{\text{acc}} \# \#}{\#}\right]$ | let the top catch up |

The top is always one configuration behind the bottom; to copy configuration $C_i$ on top, the dominoes are forced to write $C_{i+1}$ on the bottom. Only after $q_{\text{acc}}$ appears can the eat and finish dominoes close the gap. So a match exists $\iff$ $M$ accepts $w$.

**Carried out for the machine $T$ above on $w = 01$** (22 dominoes in all; the match uses 13, written top/bottom):

```text
#/#q0 01#  q0 0/x q1  1/1  #/#  x/x  q1 1/1 qacc  #/#  x/x  1 qacc/qacc  #/#  x qacc/qacc  #/#  qacc##/#
```

Both rows spell

$$\#\, q_0 0 1 \,\#\, x q_1 1 \,\#\, x 1 q_{\text{acc}} \,\#\, x q_{\text{acc}} \,\#\, q_{\text{acc}} \,\#\#$$

(checked by machine; on $w = 00$, where $T$ rejects, a search confirms there is no match).

**MPCP to PCP.** To force the first domino without the MPCP rule, insert a new symbol $\star$: tops get $\star$ *before* each symbol, bottoms get $\star$ *after* each symbol; the first domino gets $\star$ on both sides of its bottom; add a final domino $\left[\frac{\star \diamond}{\diamond}\right]$. Now the modified first domino is the only one whose top and bottom start with the same symbol, so every match must start with it.

---

## 5.3 Mapping Reducibility ($\le_m$)

### Why this exists and when to use it

- **Problem:** "Use a solver for B" may negate answers, which hides whether B is recognizable.
- **Trade-off:** Stricter: you may translate the question once and must keep the answer.
- **When:** Use $\le_m$ to prove non-recognizability, by reducing $\overline{A_{TM}}$ to the target. For plain undecidability any reduction will do.


### Formal Definition (Sipser Def 5.20)
Language $A$ is **mapping reducible** to language $B$ (written $A \le_m B$) if there exists a **computable function** $f : \Sigma^* \to \Sigma^*$ (computed by a TM that halts on every input) such that for every $w \in \Sigma^*$:
$$w \in A \iff f(w) \in B$$

$f$ is called the **reduction**. It must send yes-instances to yes-instances **and** no-instances to no-instances, and it must be total (defined on every string, including malformed ones). The machine computing $f$ halts with $f(w)$ on its tape; it never needs to know the answer to either question.

### Four Golden Theorems of Mapping Reducibility (Exam Gold)
1. **Theorem 5.22:** If $A \le_m B$ and $B$ is **decidable**, then $A$ is **decidable**.  
   *(Contrapositive — Cor 5.23):* If $A \le_m B$ and $A$ is **undecidable**, then $B$ is **undecidable**.
2. **Theorem 5.28:** If $A \le_m B$ and $B$ is **Turing-recognizable**, then $A$ is **Turing-recognizable**.  
   *(Contrapositive — Cor 5.29):* If $A \le_m B$ and $A$ is **NOT Turing-recognizable**, then $B$ is **NOT Turing-recognizable**.
3. **Complement preservation:** $A \le_m B \iff \overline{A} \le_m \overline{B}$ (using the **exact same function $f$**).
4. **Why $\le_m$ is stronger than ordinary Turing reduction:** In $E_{\text{TM}}$ above, we **flipped** the output of $R$, so we actually showed $\overline{A_{\text{TM}}} \le_m E_{\text{TM}}$. Since $\overline{A_{\text{TM}}}$ is NOT recognizable, this immediately proves **$E_{\text{TM}}$ is NOT Turing-recognizable**.
   - Even better: **Theorem 5.30:** Neither $EQ_{\text{TM}}$ nor $\overline{EQ_{\text{TM}}}$ is Turing-recognizable: we show $\overline{A_{\text{TM}}} \le_m EQ_{\text{TM}}$ and $\overline{A_{\text{TM}}} \le_m \overline{EQ_{\text{TM}}}$ (equivalently, $A_{\text{TM}} \le_m \overline{EQ_{\text{TM}}}$ and $A_{\text{TM}} \le_m EQ_{\text{TM}}$).

*Code:* `three_color_to_cnf` and `three_sat_to_clique` in [ch05.rs](../src/ch05.rs) and [ch05.py](../python/ch05.py) give concrete computable mapping reduction functions $f$.

#### Proofs of the transfer theorems

- **5.22:** let $M_B$ decide $B$. $M_A$ = "On input $w$: compute $f(w)$, run $M_B$ on it, output its answer." It halts (both parts halt) and accepts iff $f(w) \in B$ iff $w \in A$.
- **5.28:** the same machine with a recognizer $M_B$: it accepts exactly when $f(w) \in B$, i.e. $w \in A$; it may loop otherwise, which a recognizer is allowed to do.
- **Complements:** $w \in A \iff f(w) \in B$ is equivalent to $w \notin A \iff f(w) \notin B$.
- **Recipe for "not recognizable":** show $\overline{A_{\text{TM}}} \le_m B$, or equivalently $A_{\text{TM}} \le_m \overline{B}$.

#### Item 4 made precise — the $E_{\text{TM}}$ example

$f(\langle M, w \rangle) = \langle M_1 \rangle$ (from Theorem 5.2; malformed inputs go to a fixed TM with empty language) satisfies $\langle M, w \rangle \in \overline{A_{\text{TM}}} \iff \langle M_1 \rangle \in E_{\text{TM}}$, so $E_{\text{TM}}$ is not recognizable by Cor 5.29. And $A_{\text{TM}} \le_m E_{\text{TM}}$ is **impossible**: it would give $\overline{A_{\text{TM}}} \le_m \overline{E_{\text{TM}}}$, a recognizable language.

#### Theorem 5.30 in full

- **$EQ_{\text{TM}}$ is not recognizable.** $f(\langle M, w \rangle) = \langle M_1, M_2 \rangle$ where $M_1$ rejects everything and $M_2$ = "On input $x$: run $M$ on $w$; if it accepts, accept." If $M$ accepts $w$, $L(M_2) = \Sigma^* \ne \emptyset = L(M_1)$; otherwise both languages are empty. So $\langle M, w \rangle \in A_{\text{TM}} \iff f(\langle M, w \rangle) \in \overline{EQ_{\text{TM}}}$, i.e. $A_{\text{TM}} \le_m \overline{EQ_{\text{TM}}}$, equivalently $\overline{A_{\text{TM}}} \le_m EQ_{\text{TM}}$.
- **$\overline{EQ_{\text{TM}}}$ is not recognizable.** Same $M_2$, but now $M_1$ accepts everything. If $M$ accepts $w$, both languages are $\Sigma^*$ (equal); otherwise $L(M_2) = \emptyset \ne \Sigma^*$. So $A_{\text{TM}} \le_m EQ_{\text{TM}}$, equivalently $\overline{A_{\text{TM}}} \le_m \overline{EQ_{\text{TM}}}$.

#### Worked Example — $A_{\text{TM}} \le_m HALT_{\text{TM}}$ as an explicit function

$f$ = "On input $s$: if $s$ is not of the form $\langle M, w \rangle$, output $\langle M_{\text{loop}}, \varepsilon \rangle$ for a fixed machine $M_{\text{loop}}$ that loops on every input. Otherwise output $\langle M', w \rangle$, where $M'$ is $M$ with every transition into $q_{\text{reject}}$ redirected to a new state $q_{\text{loop}}$ that moves right forever."

| $M$ on $w$ | $M'$ on $w$ | $\langle M, w \rangle \in A_{\text{TM}}$? | $f(\cdot) \in HALT_{\text{TM}}$? |
|---|---|---|---|
| accepts | accepts (halts) | yes | yes |
| rejects | loops in $q_{\text{loop}}$ | no | no |
| loops | loops | no | no |
| (malformed input) | — | no | no ($M_{\text{loop}}$ never halts) |

$f$ is computable: it is a syntax check plus a rewrite of a transition table. Hence $A_{\text{TM}} \le_m HALT_{\text{TM}}$, so $HALT_{\text{TM}}$ is undecidable and — by complement preservation — $\overline{HALT_{\text{TM}}}$ is not recognizable.

#### Mapping vs. Turing reducibility

A **Turing reduction** may call the $B$-solver several times and post-process its answers (e.g. flip them). Every mapping reduction is a Turing reduction, but not conversely: $\overline{A_{\text{TM}}}$ Turing-reduces to $A_{\text{TM}}$ (ask, then flip), yet $\overline{A_{\text{TM}}} \not\le_m A_{\text{TM}}$, since otherwise $\overline{A_{\text{TM}}}$ would be recognizable. Undecidability transfers along both kinds; (non-)recognizability transfers only along $\le_m$.

#### A concrete reduction in the repo

`three_color_to_cnf` (repo module `python/ch05.py`) maps a graph to a CNF formula: per vertex one "some colour" clause and three "not two colours" clauses, per edge three "endpoints differ" clauses. A triangle gives $3 \cdot 4 + 3 \cdot 3 = 21$ clauses (satisfiable); $K_4$ gives $4 \cdot 4 + 6 \cdot 3 = 34$ (unsatisfiable) — yes-instances to yes-instances, no to no, exactly the $\le_m$ condition (Chapter 7 adds "in polynomial time").

---

## Rice's Theorem (2nd Edition Solved Problems — Do Not Skip)

### Statement (Sipser Problem 5.28)
Let $P$ be any language consisting of TM descriptions $\langle M \rangle$ that satisfies two conditions:
1. **Semantic (Language-Invariant):** Whenever $L(M_1) = L(M_2)$, we have $\langle M_1 \rangle \in P \iff \langle M_2 \rangle \in P$. (That is, $P$ depends *only* on the language $L(M)$, never on the syntax, state count, or runtime of $M$.)
2. **Nontrivial:** There exists at least one TM $M_{\text{in}}$ with $\langle M_{\text{in}} \rangle \in P$ AND at least one TM $M_{\text{out}}$ with $\langle M_{\text{out}} \rangle \notin P$.

**Conclusion:** $P$ is **UNDECIDABLE**.

### Proof Blueprint (5 Lines)
Assume $R$ decides $P$. Without loss of generality assume $\langle M_\emptyset \rangle \notin P$ (otherwise work with $\overline{P}$, which is also decidable, semantic, and nontrivial). Pick any fixed TM $T$ with $\langle T \rangle \in P$. Given $\langle M, w \rangle$, build $M'$:
- $M'(x)$: run $M$ on $w$; if $M$ accepts, run $T$ on $x$ and accept if $T$ accepts.
- Then $L(M') = L(T)$ (so $\langle M' \rangle \in P$) if $M$ accepts $w$, and $L(M') = \emptyset = L(M_\emptyset)$ (so $\langle M' \rangle \notin P$) otherwise. Run $R(\langle M' \rangle)$ to decide $A_{\text{TM}}$. Contradiction. $\blacksquare$

### Full proof
Fix $M_\emptyset$ with $L(M_\emptyset) = \emptyset$; by the semantic condition, either every TM with empty language is in $P$ or none is.

*Case 1: $\langle M_\emptyset \rangle \notin P$.* Pick $T$ with $\langle T \rangle \in P$ (nontriviality). $S$ = "On input $\langle M, w \rangle$: build $M'$ as in the blueprint, run $R$ on $\langle M' \rangle$, output its answer." *Halting:* $S$ only edits text and calls the decider $R$. *If $M$ accepts $w$:* on every $x$, $M'$ finishes the simulation and then acts like $T$, so $L(M') = L(T)$ and, by the semantic condition, $\langle M' \rangle \in P$: $S$ accepts. *If not:* $M'$ never reaches the $T$ phase, so $L(M') = \emptyset$ and $\langle M' \rangle \notin P$: $S$ rejects. So $S$ decides $A_{\text{TM}}$ — contradiction.

*Case 2: $\langle M_\emptyset \rangle \in P$.* The complement $P'$ (within TM descriptions) is semantic, nontrivial, excludes $\langle M_\emptyset \rangle$, and would be decidable if $P$ were; apply Case 1 to $P'$. $\blacksquare$

*Bonus (companion material):* Case 1 is a mapping reduction $A_{\text{TM}} \le_m P$, so such a $P$ is not co-recognizable; in Case 2, $A_{\text{TM}} \le_m P'$, so $P$ is not recognizable. E.g. "$\varepsilon \in L(M)$" is Case 1: undecidable and not co-recognizable (though recognizable).

### How to apply Rice on an exam (checklist)
(1) Write $P$ as a set of TM descriptions. (2) **Semantic:** the condition mentions only $L(M)$, so equal languages give equal answers. (3) **Nontrivial:** name a concrete TM inside and one outside. (4) Conclude undecidable — and nothing about recognizability. *Example:* "$L(M)$ contains a palindrome": semantic; the accept-everything TM is in, $M_\emptyset$ is out; so undecidable (yet recognizable: run $M$ on all palindromes in parallel).

### When Rice's Theorem APPLIES vs. FAILS (Classic Exam Trap)
- **Applies (Undecidable):** "$L(M)$ is empty", "$L(M)$ is finite", "$L(M)$ is regular/CFL", "$\varepsilon \in L(M)$", "$|L(M)| = 42$".
- **FAILS (Does NOT apply):**
  - "Does $M$ have at least 5 states?" — **NOT semantic** (syntactic property; actually **decidable**).
  - "Does $M$ halt on $w$ in $\le 100$ steps?" — **NOT semantic** (depends on step count; **decidable**).
  - "Does $M$ accept a Turing-recognizable language?" — **Trivial** (true of ALL TMs; **decidable**).
  - *Warning:* Rice's Theorem does NOT say a syntactic property is decidable (e.g., "Does $M$ ever enter state $q_5$ on input $\varepsilon$?" is non-semantic yet still undecidable via reduction — see the worked example in 5.1).
  - Another non-semantic trap: "$M$ halts on some input" talks about *halting*, not acceptance — two TMs with the same (empty) language can differ (one loops everywhere, one rejects everywhere). It is undecidable, but by reduction (Practice Question 5), not by Rice.

---

## Classification Table (Ch 5)

| Language | Decidable? | Recognizable? | co-Recognizable? |
|---|---|---|---|
| $A_{\text{TM}}$, $HALT_{\text{TM}}$ | No | **Yes** | No |
| $E_{\text{TM}}$ | No | No | **Yes** |
| $REGULAR_{\text{TM}}$, $EQ_{\text{TM}}$ | No | No | No |
| $A_{\text{LBA}}$ | **Yes** | Yes | Yes |
| $E_{\text{LBA}}$ | No | No | **Yes** (Practice Question 7) |
| $ALL_{\text{CFG}}$, $EQ_{\text{CFG}}$ | No | No | **Yes** |
| $PCP$ | No | **Yes** (try all sequences in order of length) | No |

---

## Common Mistakes & Exam Traps

1. **Wrong direction.** To show $B$ hard, reduce a known hard problem **to** $B$. Showing $B \le A_{\text{TM}}$ only shows $B$ is no harder than $A_{\text{TM}}$.
2. **$S$ runs $M$ on $w$ directly.** Then $S$ may loop and is not a decider. $S$ should *build* a helper machine whose language encodes the answer and hand it to $R$.
3. **One-sided correctness.** Always check both "$M$ accepts $w$" and "$M$ does not accept $w$" (which includes looping).
4. **Rice for non-semantic properties** (state counts, step bounds, halting, writing a symbol). Rice also never proves non-recognizability.
5. **Flipping inside a mapping reduction.** $f$ cannot negate; if your proof flips $R$'s answer, you have reduced to the complement ($\overline{A_{\text{TM}}} \le_m B$).
6. **Confusing $A_{\text{LBA}}$ (decidable) with $E_{\text{LBA}}$ (undecidable)**, and $E_{\text{CFG}}$ (decidable) with $ALL_{\text{CFG}}$ (undecidable).
7. **PCP details:** repeats are allowed, the sequence must be non-empty, and a failed bounded search is not a proof of "no match".
8. **Forgetting malformed inputs** when defining a mapping reduction $f$: they must go to a fixed non-member of $B$ (or member, if they are members of $A$).

---

## Cheat Sheet

- **Reduction template:** assume $R$ decides $B$ → $S$ builds helper $M'$ from $\langle M, w \rangle$ → feeds it to $R$ → argue halting + both cases.
- **Helper machines:** $E_{\text{TM}}$: accept only $w$, after $M$ accepts. $REGULAR_{\text{TM}}$: accept $0^n1^n$ always, everything else only if $M$ accepts $w$. $EQ_{\text{TM}}$: compare with $M_\emptyset$. Rice: run $M$ on $w$, then behave like $T$.
- **Histories:** $\# C_1 \# \cdots \# C_\ell \#$; LBA checks them ($E_{\text{LBA}}$); PDA finds errors with alternate reversal ($ALL_{\text{CFG}}$, $EQ_{\text{CFG}}$).
- **$A_{\text{LBA}}$:** at most $q n g^n$ configurations; run that long.
- **PCP:** recognizable, undecidable; MPCP dominoes keep the bottom one configuration ahead.
- **$\le_m$:** $w \in A \iff f(w) \in B$, $f$ total computable. Decidability and recognizability flow backwards along $\le_m$; $A \le_m B \iff \overline{A} \le_m \overline{B}$.
- **Not recognizable recipe:** $\overline{A_{\text{TM}}} \le_m B$ (equivalently $A_{\text{TM}} \le_m \overline{B}$).
- **Rice:** every nontrivial semantic property of TMs is undecidable.

---

### Experiments to run with your AI

Predict the outcome before you ask. You do not need to type any code yourself.

1. "Prove 'this program never accesses the network' undecidable with a wrapper function." Predict the wrapper.
2. "Show a reduction in each direction between HALT and acceptance, and say which proves what."
3. "Design a linter that finds all dead code exactly." Predict what the AI trades away.

## Practice Exam Questions (with Full Solutions)

1. **Q:** Prove $L = \{\langle M \rangle \mid M \text{ accepts at least two distinct strings}\}$ is undecidable and determine whether it is Turing-recognizable.

   **Solution.** *Undecidable (Rice):* membership depends only on $L(M)$ (two TMs with the same language accept the same strings), so $L$ is semantic. It is nontrivial: a TM accepting every input is in $L$; $M_\emptyset$ is not. By Rice, $L$ is undecidable.
   *Recognizable:* let $s_1, s_2, \dots$ be $\Sigma^*$ in shortlex order. Recognizer: "On input $\langle M \rangle$: for $i = 1, 2, 3, \dots$: run $M$ for $i$ steps on each of $s_1, \dots, s_i$; if at least two distinct strings have been accepted so far, accept." If $M$ accepts distinct $s_j$ and $s_k$ within $t_j$ and $t_k$ steps, the recognizer accepts by stage $i = \max(j, k, t_j, t_k)$; if $M$ accepts fewer than two strings it never accepts. Dovetailing is essential: running $M$ on $s_1$ to completion could loop forever.
   *Consequence:* $L$ is recognizable and undecidable, so $\overline{L}$ is not recognizable (Theorem 4.22).

2. **Q:** Prove $\overline{E_{\text{TM}}}$ IS Turing-recognizable, while $E_{\text{TM}}$ is NOT Turing-recognizable.

   **Solution.** $\overline{E_{\text{TM}}}$ (well-formed part: $L(M) \ne \emptyset$; malformed strings are also in the complement and can be accepted at once) is recognized by: "for $i = 1, 2, \dots$: run $M$ for $i$ steps on each of $s_1, \dots, s_i$; if any accepts, accept." If some $s_j$ is accepted after $t$ steps, this accepts by stage $\max(j, t)$; if $L(M) = \emptyset$ it runs forever, which is allowed.
   $E_{\text{TM}}$ is undecidable (Theorem 5.2) and co-recognizable. If it were also recognizable, Theorem 4.22 would make it decidable — contradiction. (Alternatively: $\overline{A_{\text{TM}}} \le_m E_{\text{TM}}$, see 5.3.)

3. **Q:** Is $L = \{\langle M \rangle \mid M \text{ moves its head left at least once on input } \varepsilon\}$ decidable?

   **Solution.** **Yes.** (Convention: "moves left" means takes a transition whose direction is L.) Let $k$ be the number of states of $M$. Decider: "Simulate $M$ on $\varepsilon$ for at most $k + 1$ steps. If it takes an L-transition, accept. If it halts, or completes $k + 1$ steps without moving left, reject."
   *Why $k + 1$ steps suffice:* as long as $M$ only moves right, every cell it reads is one it has never visited, so it always reads $\sqcup$. Its next state is then determined by its current state alone: $s_{i+1}$ is the state in $\delta(s_i, \sqcup)$. Among $s_0, \dots, s_{k}$ ($k+1$ states) two are equal, say $s_i = s_j$ with $i < j$. From then on the sequence repeats with period $j - i$, always reading blanks and always moving right — so $M$ never moves left and never halts. Hence if no left move happened in the first $k+1$ steps, none ever will. *Halting:* at most $k + 1$ simulated steps. The language is non-semantic, and Rice is irrelevant.

4. **Q:** Show that $FINITE_{\text{TM}} = \{\langle M \rangle \mid L(M) \text{ is finite}\}$ is neither Turing-recognizable nor co-Turing-recognizable.

   **Solution.** *Not recognizable:* map $\langle M, w \rangle$ to $\langle M_1 \rangle$, $M_1$ = "On input $x$: run $M$ on $w$; if it accepts, accept." If $M$ accepts $w$, $L(M_1) = \Sigma^*$ (infinite); otherwise $L(M_1) = \emptyset$ (finite). So $\langle M, w \rangle \in A_{\text{TM}} \iff \langle M_1 \rangle \in \overline{FINITE_{\text{TM}}}$, i.e. $A_{\text{TM}} \le_m \overline{FINITE_{\text{TM}}}$. By complement preservation $\overline{A_{\text{TM}}} \le_m FINITE_{\text{TM}}$, so $FINITE_{\text{TM}}$ is not recognizable (Cor 5.29).
   *Not co-recognizable:* now show $\overline{A_{\text{TM}}} \le_m \overline{FINITE_{\text{TM}}}$, i.e. find a map sending "M does not accept w" to an infinite language. $M_2$ = "On input $x$: run $M$ on $w$ for $|x|$ steps. If $M$ has accepted within those steps, reject; otherwise accept." If $M$ never accepts $w$, every $x$ is accepted: $L(M_2) = \Sigma^*$, infinite. If $M$ accepts $w$ after exactly $t$ steps, $M_2$ accepts exactly the strings with $|x| < t$: finite. So $\langle M, w \rangle \in \overline{A_{\text{TM}}} \iff \langle M_2 \rangle \in \overline{FINITE_{\text{TM}}}$, hence $\overline{FINITE_{\text{TM}}}$ is not recognizable, i.e. $FINITE_{\text{TM}}$ is not co-recognizable. Both maps are computable (they only write descriptions), and malformed inputs are mapped to a fixed TM with finite (first map) or infinite (second map) language. Note how $M_2$ uses a **step bound depending on the input $x$** to avoid ever looping.

5. **Q:** Let $HALTSOME_{\text{TM}} = \{\langle M \rangle \mid M \text{ halts on at least one input}\}$. Is Rice's theorem applicable? Classify the language.

   **Solution.** *Rice does not apply:* the property is about halting, not about $L(M)$. A TM that rejects every input and a TM that loops on every input both have language $\emptyset$, but the first is in the set and the second is not.
   *Undecidable:* $HALT_{\text{TM}} \le_m HALTSOME_{\text{TM}}$ via $\langle M, w \rangle \mapsto \langle N \rangle$, $N$ = "On any input: erase it, write $w$, run $M$ on $w$, and halt (accept) if $M$ halts." $N$ halts on some input $\iff$ $N$ halts on every input $\iff$ $M$ halts on $w$. (Malformed inputs go to a machine that loops everywhere.)
   *Recognizable:* dovetail $M$ over all inputs $s_1, s_2, \dots$ ($i$ steps on $s_1..s_i$ in stage $i$) and accept as soon as any run halts.
   *Hence* its complement ("$M$ loops on every input") is not recognizable.

6. **Q:** (a) Find a match for $P_2 = \left\{ \left[\frac{a}{aab}\right], \left[\frac{aa}{a}\right], \left[\frac{ab}{aa}\right] \right\}$. (b) Prove that $P_3 = \left\{ \left[\frac{ab}{b}\right], \left[\frac{a}{ab}\right] \right\}$ has no match, even though neither the length test nor the first-symbol test settles it on its own.

   **Solution.** (a) Call the dominoes $e_1, e_2, e_3$ and track the overhang. Start with $e_1$: top $a$, bottom $aab$ — bottom ahead by $ab$. The next top must begin with $ab$, so use $e_3$: top $aab$, bottom $aabaa$ — bottom ahead by $aa$. The next top must begin with $aa$: $e_2$ gives top $aabaa$, bottom $aabaaa$ — bottom ahead by $a$. Then $e_2$ again: top $aabaaaa$, bottom $aabaaaa$. **Match: $e_1 e_3 e_2 e_2$**, spelling $aabaaaa$ on both rows (a machine search confirms it is also a shortest match).
   (b) Suppose a match uses $\left[\frac{ab}{b}\right]$ $m$ times and $\left[\frac{a}{ab}\right]$ $n$ times. Equal lengths: $2m + n = m + 2n$, so $m = n$. Equal numbers of $a$'s: the top has $m + n$ of them, the bottom $n$, so $m = 0$. Hence $m = n = 0$, the empty sequence, which is not allowed. (Each test alone fails: lengths can balance with $m = n$, and $\left[\frac{a}{ab}\right]$ can start a sequence.) The method: find quantities that each domino changes in a fixed way and show they cannot all balance.

7. **Q:** Show that $E_{\text{LBA}}$ is co-Turing-recognizable and therefore not Turing-recognizable.

   **Solution.** $\overline{E_{\text{LBA}}}$ = $\{\langle B \rangle \mid L(B) \ne \emptyset\}$ plus malformed strings. Recognizer: "On input $\langle B \rangle$: for $i = 1, 2, \dots$, run the $A_{\text{LBA}}$ decider on $\langle B, s_i \rangle$; if it accepts, accept." Each call halts (Theorem 5.9), so no dovetailing is needed; if $L(B) \ne \emptyset$ some $s_i$ is eventually tested and accepted. So $E_{\text{LBA}}$ is co-recognizable. It is undecidable (Theorem 5.10), so by Theorem 4.22 it cannot also be recognizable.

8. **Q:** For each property decide whether Rice's theorem applies, and whether the language is decidable: (a) $L(M) = \{\varepsilon\}$; (b) $M$ has an even number of states; (c) on input $0$, $M$ writes the symbol $1$ somewhere on its tape; (d) $L(M)$ is Turing-recognizable.

   **Solution.** (a) Semantic (depends only on $L(M)$) and nontrivial (a TM accepting only $\varepsilon$ is in; $M_\emptyset$ is out): Rice applies, **undecidable**. (b) Syntactic: two TMs with the same language can have 2 or 3 states. **Decidable** — count the states in the encoding. Rice does not apply. (c) Not semantic (it is about the tape, not the language). **Undecidable** by reduction from $A_{\text{TM}}$: from $\langle M, w \rangle$ build $N$ that, on any input, erases it, writes $w$ with every $1$ replaced by a fresh symbol $\hat{1}$, simulates $M$ treating $\hat{1}$ as $1$ (so the simulation never writes a real $1$), and writes a real $1$ only if $M$ accepts. Then $N$ writes $1$ on input $0$ $\iff$ $M$ accepts $w$. (d) Every TM's language is recognizable, so the property is **trivial**: the language is all TM descriptions, **decidable** (just check the encoding). Rice requires nontriviality, so it does not apply.
