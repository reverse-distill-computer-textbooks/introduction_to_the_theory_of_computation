# Edition Coverage Audit — Sipser *Introduction to the Theory of Computation* (1st, 2nd, 3rd Editions)

This audit summarizes topic-by-topic coverage across all three published editions (1997, 2006, 2012/2013) and tracks every gap implemented in **both Rust (`src/ch*.rs`) and Python (`python/ch*.py`)** alongside the standalone undergraduate study notes (`docs/*.md`). See also [docs/edition-map.md](../docs/edition-map.md).

## Summary of Gaps Closed

| Gap Identified in Initial Audit | Resolution (Study Notes + Dual-Language Code) |
|---|---|
| **Ch 0:** Only BFS reachability existed | Added `power_set`, `is_equivalence_relation`, `equivalence_classes`, `cantor_diagonal_bitstring`, `has_cycle` in Rust & Python + full exam-ready notes in [docs/00-foundations.md](../docs/00-foundations.md) |
| **Ch 1 (2nd ed. Myhill–Nerode + core constructions):** Only hardcoded `contains_01` and `ends_ab_nfa` | Added general `Dfa` (accept, complement, product $\cup/\cap$, reachability), `Nfa` with $\varepsilon$-closure & subset construction (`to_dfa`), **Myhill–Nerode table-filling equivalence classes & DFA minimization**, and **Thompson's regex-to-NFA compiler** in Rust & Python + comprehensive notes in [docs/01-regular.md](../docs/01-regular.md) |
| **Ch 2 (3rd ed. §2.4 DPDA/DCFL/LR(k) + CFG/PDA):** Missing CFG→CNF, general PDA, general DPDA, and canonical LR(1) parser generator with conflict diagnostics | Added `Cfg::to_cnf`, `cyk_with_epsilon`, general nondeterministic `Pda`, deterministic `Dpda` with determinism verifier, and **canonical `Lr1Parser` generator with Shift/Reduce and Reduce/Reduce conflict diagnostics** in Rust & Python + full §2.1–2.4 study notes in [docs/02-context-free.md](../docs/02-context-free.md) |
| **Ch 3 (Turing Machines):** Only `unary_successor` | Added general single-tape `TuringMachine`, Sipser's classic $M_2$ (`tm_power_of_two_zeros`), and 2-tape `two_tape_ww_hash` in Rust & Python + full §3.1–3.3 study notes in [docs/03-turing.md](../docs/03-turing.md) |
| **Ch 4 (Decidability):** Only binary `dfa_equivalent` | Added general deciders `a_dfa`, `e_dfa`, `eq_dfa`, `e_cfg`, `a_cfg` in Rust & Python + full §4.1–4.2 study notes (diagonalization, $A_{\text{TM}}$, Theorem 4.22) in [docs/04-decidability.md](../docs/04-decidability.md) |
| **Ch 5 (Reducibility + 2nd ed. Rice's Theorem):** Only `three_color_to_cnf` | Added `lba_accepts` (cycle-detecting $A_{\text{LBA}}$ decider), `bounded_pcp`, and `three_sat_to_clique` in Rust & Python + full §5.1–5.3 & Rice's Theorem notes in [docs/05-reductions.md](../docs/05-reductions.md) |
| **Ch 6 (Advanced Computability):** Only shortlex enum & RLE | Added `cantor_pair`/`cantor_unpair`, `self_reproducing_string` (Recursion Theorem / `SELF`), and `eval_fo_mod` (first-order model checker over $(\mathbb{Z}_m, +)$) in Rust & Python + full §6.1–6.4 study notes in [docs/06-advanced-computability.md](../docs/06-advanced-computability.md) |
| **Ch 7 (Time Complexity):** Missing P algorithms (2-SAT), CLIQUE/HAMPATH verifiers, and classic NP-completeness reductions | Added `two_sat_solve` (Tarjan SCC), `verifies_clique`, `verifies_hampath`, `clique_to_vertex_cover`, and `three_sat_to_subset_sum` (Sipser Thm 7.56) in Rust & Python + full §7.1–7.5 study notes in [docs/07-time.md](../docs/07-time.md) |
| **Ch 8 (Space Complexity):** Only Savitch `reach_within` | Added `eval_tqbf` (PSPACE-complete) and `immerman_szelepcsenyi_non_reach` (inductive counting for $\text{NL} = \text{coNL}$) in Rust & Python + full §8.1–8.6 study notes in [docs/08-space.md](../docs/08-space.md) |
| **Ch 9 (Intractability):** Only truth-table count & XOR tuple | Added `BooleanCircuit` evaluator, `xor_circuit`, and `oracle_exists_of_length` (Baker–Gill–Solovay $U_B$) in Rust & Python + full §9.1–9.3 study notes in [docs/09-intractability.md](../docs/09-intractability.md) |
| **Ch 10 (Advanced Complexity + 2nd ed. Primality Repair):** Missing Miller–Rabin, ROBP, IP/GNI, NC, RSA | Added `is_probably_prime` (repaired Miller–Rabin analysis, catching Carmichael 561), `eval_robp`, `parallel_prefix_sum` (NC), `verify_graph_isomorphism` (GNI), and `rsa_roundtrip` in Rust & Python + full §10.1–10.6 study notes in [docs/10-advanced-complexity.md](../docs/10-advanced-complexity.md) |

## Verification Status

- **Rust:** `cargo test --all-targets` — 39 unit tests across `src/ch00.rs`–`src/ch10.rs`, zero external crate dependencies, zero compiler warnings.
- **Python:** `python3 -m unittest discover -s tests -v` — mirrored behavioral test suites across `python/ch00.py`–`python/ch10.py`, standard library only.
- **GitHub Pages:** `index.html` serves as an interactive study hub at `https://hevangel.github.io/introduction_to_the_theory_of_computation/` with in-browser rendering of all 11 chapter study guides.

---

# Sipser exam-preparation coverage review

Handoff to Luna for expanding the Markdown study notes used by undergraduate computer science students. The reviewed companion revision is `7e06dca2365541a10f0bc13a22fc0087157891cc`. The [README](../README.md) leads to eleven chapter lessons, an edition guide, and paired Python and Rust examples. The lessons cover the book's broad progression. They currently give students few opportunities to construct a machine, write a complete proof, follow a reduction, or grade their own answer. Completing those tasks in Markdown is the main work.

## Sources and scope

Michael Sipser, *Introduction to the Theory of Computation*. The local Markdown sources are in the umbrella workspace under `learning/textbooks/IntroductionToTheTheoryOfComputing/`. The table gives the local filenames for reviewers with that checkout. Use edition, section, and printed page citations in the public lessons.

| Edition | Local Markdown | How it was used |
| --- | --- | --- |
| First, ©1997, ISBN 0-534-94728-X | `Sipser_1st_Ed_1997.md` | Contents, chapter structure, and retained topics such as Rice's theorem |
| Second, ©2006, ISBN 0-534-95097-3 | `Sipser_2nd_Ed_2005.md` | Copyright page, contents, preface, and the addition of selected solutions and corrected primality analysis |
| Third, 2012 release, ©2013, ISBN 978-1-13318-779-0 | `Sipser_3rd_Ed_2012.md` | Main reference for the chapter-by-chapter audit, including examples, proofs, and representative end-of-chapter topics |

References below use printed pages in the third edition except where marked. The third-edition transcription's page comments count PDF leaves. For chapter pages the comment is 24 greater than the printed page, as confirmed by the chapter 9 opener. Verify low-confidence notation and diagrams against the printed page image. This compares section-level content and selected problem skills, with targeted checks across editions. The course syllabus, exam format, and assigned problem list were unspecified. Keep every chapter in scope and mark instructor-dependent sections so students can select their assigned material.

## Work order for Luna

1. Correct the mathematical and edition issues identified below. Align numbered headings with the book when using section numbers. For short lessons, keep the existing chapter files and add subsections inside them.
2. Build the common undergraduate exam path through chapters 0–5 and 7–8. Complete the explanations students need for a first attempt at the exercises. In chapter 2, keep the third-edition deterministic parsing block easy to find on its own.
3. Expand chapters 6, 9, and 10 as instructor-assigned modules with the same practice and solution standard. Finish the edition links and cumulative practice once the chapter notes have stable headings.

Use the current [edition guide](../docs/edition-map.md) and [README](../README.md) as the entry points. Keep the existing examples where they demonstrate a concept. A formal construction, a trace that can be completed on paper, or a proof is sufficient for a Markdown lesson. Each code link should identify the assumptions of the example and the claim it illustrates. Author fresh examples, practice prompts, hints, diagrams, and solutions using the book as a reference for concepts and theorem statements.

### Edition guide corrections

- The first and second editions both have §2.1–2.3. The third adds §2.4 on deterministic context-free languages and parsing (third-edition preface, pp. xxi–xxii). Add explicit chapter anchors for common §2.1–2.3 and third-edition §2.4. Both blocks belong in the companion. The latter can be marked course-dependent.
- The second-edition preface (pp. xvii–xviii) credits selected solutions in every chapter, added problems, expanded treatment of Myhill–Nerode and Rice in solved problems, and Victor Shoup's repair to the probabilistic primality analysis. The first edition already mentions Rice in the chapter 5 body (local Markdown line 5681) and gives it as Problem 5.22 (line 6371). Record the distinction between the theorem's presence and the later solved treatment.
- The local contents explicitly show **Additional NP-complete Problems** for §7.5 in all three editions (chapter section starts on pp. 260, 283, and 311 respectively). Remove the edition-specific rename claim in [the guide](../docs/edition-map.md) and [chapter 7](../docs/07-time.md) unless a different, clearly identified source justifies it. Likewise, all three supplied contents name chapter 9 **Intractability**. Ease edition lookup with a chapter landing-page table keyed by section and print edition.
- The first two editions label §4.2 **The Halting Problem** and describe the acceptance language as sometimes called the halting problem. The third labels the section **Undecidability**, states the central result for `A_TM`, and handles the stops-on-either-outcome language `HALT_TM` explicitly in §5.1. Show both language definitions and their distinct proofs. See first-edition §4.2 p. 159, second-edition §4.2 p. 173, and third-edition §§4.2 and 5.1 pp. 201, 216.

The three local contents place the chapters on the following printed pages. Use these as lookup points for course syllabi based on older editions.

| Chapter | First edition | Second edition | Third edition |
| --- | ---: | ---: | ---: |
| 0. Introduction | 1 | 1 | 1 |
| 1. Regular Languages | 31 | 31 | 31 |
| 2. Context-Free Languages | 91 | 99 | 101 |
| 3. The Church–Turing Thesis | 125 | 137 | 165 |
| 4. Decidability | 151 | 165 | 193 |
| 5. Reducibility | 171 | 187 | 215 |
| 6. Advanced Topics in Computability Theory | 197 | 217 | 245 |
| 7. Time Complexity | 225 | 247 | 275 |
| 8. Space Complexity | 277 | 303 | 331 |
| 9. Intractability | 305 | 335 | 363 |
| 10. Advanced Topics in Complexity Theory | 333 | 365 | 393 |

The lesson headings currently use several textbook section numbers for different material. For example, the companion's [chapter 5 §5.2](../docs/05-reductions.md#L11) is a polynomial reduction example where the book presents PCP, [chapter 7 §7.3](../docs/07-time.md#L15) covers the book's §7.4, and [chapter 8 §8.1](../docs/08-space.md#L5) is introductory space accounting where the book begins Savitch's theorem. Use the actual section numbers when reorganizing the lessons, and replace any stale anchors in the edition guide.

### Completion standard for a chapter

- Add observable objectives. Examples include drawing an automaton, deriving a bound, selecting a proof method, or finding the flaw in a reduction. List the prerequisite concepts and the relevant Sipser sections at the point where students need them.
- Supply precise definitions and theorem hypotheses. For central results, use a worked construction or proof with the invariant, the key case split, and the steps that the student must be able to reproduce. Give shorter proof roadmaps for advanced results, and name any lemmas treated as prerequisites.
- Provide independent practice covering construction or calculation, proof writing, and a misconception or boundary case. Separate hints from solutions so students can attempt the work from a blank page. Include reasoning, common wrong turns, and a short scoring guide. Provide a mixed review problem before each cumulative exam set.
- Keep one notation reference for encodings, complements, empty string and language, reduction arrows, and resource classes. Link from each new proof to the terms it actually uses.

## Chapter-by-chapter backlog

The companion links point to the current material to expand. A chapter's named topics count as covered for exam preparation once a student can perform the task in the acceptance check using the notes and then solve a fresh problem independently.

### 0. Mathematical and proof foundations

**Current evidence** · [Mathematical objects and proof forms](../docs/00-foundations.md#L9) fit in a few paragraphs. [The graph lab](../docs/00-foundations.md#L19) gives one concrete use of an invariant.

- **Correct first.** Every language has a mathematical characteristic function. The language is decidable exactly when that function is computable. Replace the current statement and identify the two distinct claims using a language whose undecidability will be proved in chapter 4. Cite §0.2, pp. 7–14, and §3.1, pp. 169–170.
- **Expand.** Cover powersets, products, domains and codomains, injection/surjection/bijection, equivalence relations, directed paths and trees, string operations, and Boolean implication and quantifier negation. Add proof templates for set equality, construction, contradiction, and induction with explicit base case and induction hypothesis. Use an original proof that reachability is preserved when building a graph search frontier, with a disconnected case. Cite §§0.2–0.4, pp. 3–24. Use the proof diagnosis and graph-counting skills in pp. 25–28 to guide new practice.
- **Acceptance.** A student can negate a quantified statement, give a counterexample to a proposed equivalence relation, and repair an induction proof by identifying exactly where its base case or hypothesis fails.

### 1. Regular languages

**Current evidence** · [DFA, NFA, and regex notes](../docs/01-regular.md#L5) are concise, and the [Python](../python/ch01.py) and [Rust](../src/ch01.rs) examples implement fixed machines.

- **Expand constructions.** Give the formal DFA/NFA definitions, acceptance semantics, and product construction invariant. Work through an epsilon-NFA with an epsilon cycle and an accepting start closure. Compute the start subset, symbol transitions with closure, the empty sink subset when reachable, and accepting subsets. Prove the simulation invariant on prefixes. Show union, concatenation, and star constructions and a recursive regex-to-NFA conversion. Work DFA-to-GNFA state elimination with incoming, loop, outgoing, and direct labels, including epsilon and empty-language labels. Cite §§1.1–1.3, pp. 31–76.
- **Expand proof practice.** State the pumping lemma and its negation with the full quantifier order. Cover both adversarial decomposition and closure-assisted nonregularity. Give a Myhill–Nerode lower bound with explicit distinguishing suffixes and a quotient construction for the matching upper bound. Teach how to tell the difference between a failed pumping argument and evidence of regularity. Cite §1.4, pp. 77–81, and Problems 1.39, 1.51–1.52, and 1.54, pp. 89–91, with selected solution p. 98 for Myhill–Nerode.
- **Acceptance.** Given an unseen automaton, produce a total equivalent DFA and justify it for every input. Given an independent language, select and complete a construction, pumping, closure, or distinguishability proof. Check the transition-table proof separately from any short-string test.

### 2. Context-free languages

**Current evidence** · [The chapter](../docs/02-context-free.md) summarizes CNF, PDA equivalence, pumping, and LR parsing. Its fixed recognizers and CYK example cover only specific instances.

- **Expand CFGs and PDAs.** Add formal grammar and PDA definitions, derivation and parse-tree traces, and two parse trees for one ambiguous string. Separate ambiguity of a grammar from inherent language ambiguity. Work a fresh CNF conversion with nullable start, unit rules, and a long right-hand side. Treat the epsilon exception explicitly and trace a CYK table on a related nonempty input. Develop both CFG-to-PDA and PDA-to-CFG proofs, including what a stack symbol means, the acceptance convention, and the balanced-stack invariant. Cite §§2.1–2.2, pp. 102–124.
- **Expand non-context-freeness.** Finish a full pumping argument with legal decompositions that stay in one block or cross a boundary, and show how pumping can change order as well as counts. Add closure under intersection with regular languages and distinguish it from closure under arbitrary intersection. Consider a challenge on languages that pass the pumping condition. Cite §2.3, pp. 125–129, and Problems 2.35–2.36, pp. 157–158.
- **Build the third-edition module.** State DPDA move restrictions, including input and stack epsilon moves, and distinguish acceptance conventions and endmarked languages. Explain closure and nonclosure with examples. Define handles and forced handles. Show the dotted-rule NFA and subset DFA, then test an accepting DK state for two completed rules or a completed rule alongside an item with a terminal immediately after the dot. Explain how these conditions obstruct forced handles. Outline DCFG–DPDA equivalence in its endmarked setting and trace a short shift/reduce parse with and without lookahead. The current LR(0) checkpoint should ask learners to advance beyond the initial item closure to locate the conflict. Cite §2.4, pp. 130–153, and Problems 2.51–2.53, p. 159.
- **Acceptance.** A student can convert a grammar and justify language preservation, distinguish PDA rejection from a single failed branch, produce a quantified non-CFL proof, and identify a genuine item-set conflict while distinguishing a grammar property from a language property.

### 3. Turing machines and the Church–Turing thesis

**Current evidence** · [The formal model and simulations](../docs/03-turing.md#L5) are described briefly. The [Python](../python/ch03.py) and [Rust](../src/ch03.rs) unary successor examples scan right with a budget.

- **Expand the model.** Write the seven-tuple, transition signature, blank and distinct halting states, one-sided tape convention, and legal configuration steps. Trace a fresh marking-and-return machine on accepted and rejected inputs. Explain accept/reject/loop and recognizer/decider separately from harness timeout. Explain why the input validation in the unary example sits outside the modeled step budget. Provide formal, implementation-level, and high-level descriptions of one construction. Cite §§3.1 and 3.3, pp. 165–175 and 182–186.
- **Expand simulations.** Show the marked-head sweep for multitape simulation, fairness in the breadth-first simulation of nondeterministic branches, and both directions of enumerator–recognizer equivalence, including finite and empty outputs. Explain why the Church–Turing thesis connects an informal notion to a mathematical model and why equivalence between formal models is provable. Add independent practice on dovetailing recognizers and propose a two-stack tape simulation as a challenge. Cite §3.2, pp. 176–181, and Problems 3.6, 3.9, and 3.11–3.16, pp. 188–189.
- **Acceptance.** A student can trace legal configurations, prove an invariant and termination separately, and explain why a scheduler eventually finds a finite accepting branch even when an earlier branch loops.

### 4. Decidability

**Current evidence** · [The decision results](../docs/04-decidability.md#L5) are listed in brief. The [DFA equivalence program](../python/ch04.py) is useful for one result. The [diagonal section](../docs/04-decidability.md#L13) works with halting and only states the separate acceptance result.

- **Expand positive results.** Add encoded decision languages and algorithms for DFA/NFA/regex membership, DFA emptiness and equivalence, and CFG membership and emptiness. In CFG membership derive the bound on derivation length in CNF for nonempty input and handle epsilon explicitly. Trace productive-variable marking to its fixed point. Derive decidability for every fixed CFL and flag the distinct general equivalence problem for chapter 5. Cite §4.1, pp. 194–200.
- **Expand diagonalization.** Show countability via explicit enumeration, diagonal disagreement, a universal recognizer for acceptance, the acceptance language's undecidability proof, and the theorem that a language is decidable iff both it and its complement are recognizable. Include the dovetailing algorithm and a table for acceptance, rejection, and looping. Apply the theorem to the complement of the acceptance language. Cite §4.2, pp. 201–209.
- **Acceptance.** A student can derive a shortest-witness bound for a fresh product DFA, trace a CFG decider, and reconstruct both the diagonal contradiction and the complement argument without assuming the recognizer halts on negative input. Use pp. 210–212 for practice skills such as accepting cycles, regular constraints on CFG membership, and projections.

### 5. Reducibility

**Current evidence** · [The lesson](../docs/05-reductions.md) names reductions and histories. The [3-coloring code](../python/ch05.py) demonstrates polynomial reduction to SAT and can cross-link to chapter 7.

- **Expand undecidability constructions.** Give the total computable mapping definition and a model answer from the acceptance language to the halting language. Build the wrapper-machine patterns for emptiness, regularity, and equivalence of TM languages. Explicitly separate the time at which the mapper writes a description from what the generated machine does later. Handle malformed encodings and all accept/reject/loop cases. Prove the transfer of decidability and recognizability, and explain the complementary mapping and consequences for co-recognizability. Cite §§5.1 and 5.3, pp. 216–220 and 234–238.
- **Expand histories and PCP.** Show configuration encoding, local successor checking, and the difference between finite configuration reachability for LBA acceptance and searching all candidate inputs for LBA emptiness. Explain alternating reversal of configurations for CFG universality. Define PCP and MPCP, with the start constraint and the mechanism used to remove it. Give an original small tile trace and a history that fails a single local condition. Cite §§5.1–5.2, pp. 220–234.
- **Clarify Rice.** Use recognized-language semantics for the book's formulation, and separately label any version for partial functions. Demonstrate why two machines recognizing the same language can differ on whether they halt on a fixed input. State semantic invariance and nontriviality, use witnesses from both sides, and address the empty language case. Cite Problem 5.28 and selected solution, pp. 241 and 243.
- **Acceptance.** Given a new undecidability target, choose a source, write a total mapper, prove the biconditional, and identify whether the result establishes undecidability, nonrecognizability, or non-co-recognizability. Add original repair problems for a reversed arrow, a mapper that can loop, and a syntactic property misclassified under Rice.

### 6. Advanced computability

**Current evidence** · [The four section summaries](../docs/06-advanced-computability.md) are brief. Enumeration and run-length encoding illustrate finite strings, while the text already distinguishes the compressor from Kolmogorov complexity.

- **Expand self-reference.** Show effective generation of a machine that prints a given string, then a self-printing construction. State the two-input recursion theorem, derive behavioral fixed points, and work through applications to acceptance undecidability and minimal-machine nonrecognizability. Include a diagram of how descriptions flow between machines. Cite §6.1, pp. 245–252.
- **Correct and expand logic.** Define a model's theory as its true sentences and distinguish truth in the model from derivability in a specified proof system. Introduce signatures, structures, assignments, and free/bound variables. Explain the automata decision procedure for true addition arithmetic using projection and complement, the contrasting undecidability of true addition-and-multiplication arithmetic, and how completeness of an axiomatization interacts with effective proof enumeration. State exact hypotheses for any incompleteness theorem used. Cite §6.2, pp. 252–259.
- **Expand oracle and information proofs.** Give an oracle algorithm for TM emptiness with an acceptance oracle and show why a Turing reduction to a complement can exist without a many-one reduction. Define shortest descriptions relative to a chosen universal decoder. Derive the description-length bound, include delimiter cost when combining descriptions, explain invariance up to an additive constant, and count compressible versus incompressible strings. Teach why the shortest-description length function cannot be computed, with the proof location labeled if drawn from the problem section. Cite §§6.3–6.4, pp. 260–269, and the problems on oracles and incompressibility, pp. 270–272.
- **Acceptance.** A student can identify each oracle query and bound its use, trace a self-reference construction without circular definitions, evaluate a sentence under two structures, and count all descriptions shorter than a fixed length including the empty description. A compressor example must specify its decoder and encoded bit cost.

### 7. Time complexity and NP-completeness

**Current evidence** · [The time chapter](../docs/07-time.md) has definitions and sketches. The [vertex cover and subset sum examples](../python/ch07.py) illustrate verification, exhaustive search, and pseudo-polynomial dynamic programming.

- **Expand time analysis and class definitions.** Work an asymptotic bound from a concrete step count. Include simulation overhead between deterministic machine models and explain how worst-case time is measured for nondeterministic branches. Give polynomial algorithms for PATH and a grammar membership problem, with correctness and encoded-input bounds. Prove the verifier/NTM equivalence in both directions. Define coNP, distinguish complements of languages from changing a verifier's answer, and label open class equalities. Cite §§7.1–7.3, pp. 275–298.
- **Develop the hardness proofs.** Define polynomial many-one reductions and composition. Develop Cook–Levin with variables, exactly-one constraints, initial and accepting conditions, and local legal-update windows. Prove that satisfying assignments and accepting tableaux imply each other and bound the formula generation time and size. Present SAT to 3SAT and the main §7.5 proof patterns for vertex cover, Hamiltonian path, and subset sum. Include a small graph gadget and an arithmetic encoding with an explicit no-carry argument. Cite §§7.4–7.5, pp. 299–321.
- **Acceptance.** A student can construct and verify certificates, apply a complete reduction proof template to two fresh instances, and analyze a subset sum runtime using the target's bit length. Include an exercise distinguishing decision from search or optimization, with a complement or restricted-instance variant guided by pp. 322–328. Use the existing exhaustive solvers to confirm tiny examples after deriving the mathematical answer.

### 8. Space complexity

**Current evidence** · [The space chapter](../docs/08-space.md) names the core classes and theorems. [Finite midpoint reachability](../python/ch08.py) illustrates the recurrence without accounting for Turing-machine configurations.

- **Expand resource accounting and Savitch.** Define work space and the nondeterministic space measure. State the read-only input convention where used for sublinear space, and distinguish it from a model that counts cells on a combined input/work tape. Count configurations, derive a sufficient path-length bound, and account for midpoint enumeration, recursion depth, and the bits per frame. For the finite-graph example include storage for the path bound if it is supplied independently of graph size. State Savitch's bound first under Sipser's chapter 8 single-tape convention, then explain the extension to logarithmic space using a separate input tape. The current notes assume space constructibility. Label that as a sufficient assumption for computing the bound first, and explain how Sipser's proof instead tries successively larger space budgets and checks whether a configuration beyond the current budget is reachable. Derive PSPACE = NPSPACE. Cite chapter introduction, §§8.1–8.2, pp. 331–336, and the extension at p. 351.
- **Develop PSPACE-completeness.** Walk through depth-first TQBF evaluation with reused space, then derive PSPACE-hardness by encoding configuration reachability. Explain how quantifiers reuse the recursive formula to avoid exponential formula growth. Convert a fresh QBF to a game tree, distinguish a winning strategy from a single winning play, and explain the variable and clause gadgets for Generalized Geography. Cite §8.3, pp. 337–347.
- **Develop log-space reductions.** Specify the read-only input, write-only output, work-tape accounting, and composition by recomputing intermediate output symbols. Show PATH membership and the configuration-graph construction for hardness, with an explicit log-space budget. Develop NL = coNL using inductive reachable counts and explain why an accepting branch cannot undercount or double-count vertices. Cite §§8.4–8.6, pp. 348–356.
- **Acceptance.** A student can budget storage bit by bit, derive the configuration graph and the midpoint recursion for a tiny example, evaluate a QBF and give its winning strategy when true, and repair an invalid proof based on flipping nondeterministic accept and reject states. Use pp. 357–359 to guide practice on closure, graph encodings, or a machine-model variant.

### 9. Intractability

**Current evidence** · [The hierarchy and circuit notes](../docs/09-intractability.md) are qualitative. The implementations give a truth table and a function count.

- **Develop hierarchy proofs.** Define constructibility and give the space separation at smaller order and the time separation with the logarithmic simulation overhead. Show the resource clock, universal simulation, padding, and the diagonal disagreement that establishes a strict inclusion. Work through a concrete class separation and diagnose a proposed separation of P and NP that uses a fixed exponent for all polynomial algorithms. Cite §9.1, pp. 364–370.
- **Add the omitted EXPSPACE-completeness application.** Define regular expressions with binary-encoded exponentiation and their equivalence language. Compare expanded and succinct sizes on a fresh expression, derive the upper bound and outline the history-based hardness proof. Cross-link regular-language equivalence in chapter 4 and computation histories in chapter 5. Cite §9.1, pp. 371–375.
- **Develop relativization and circuits.** Present the equality-oracle construction and outline the staged inequality-oracle construction. Identify the simulation steps that relativize. Define circuit size, depth, and family uniformity, and explain how a time-bounded computation yields a circuit family. Give a circuit-encoding count with explicit fan-in assumptions. Work a fresh CIRCUIT-SAT to 3SAT instance using gate variables and an output constraint. Distinguish a general existential counting bound, an explicit lower bound on a named function, and the CIRCUIT-VALUE problem in chapter 10. Cite §§9.2–9.3, pp. 376–388.
- **Acceptance.** A student can state the hierarchy bounds with their hypotheses, trace a valid padding argument, explain how a succinct exponent changes the input size, and prove the gate encoding is equisatisfiable and grows linearly. Choose independent practice using the padding, oracle, and small-circuit skills on pp. 389–390.

### 10. Advanced complexity

**Current evidence** · [The chapter](../docs/10-advanced-complexity.md) gives the vertex-cover approximation proof and surveys the remaining topics. The [examples](../python/ch10.py) demonstrate approximation, sampling, and modular arithmetic.

- **Approximation (§10.1, pp. 393–395).** Keep the matching-based vertex-cover proof and add MAX-CUT. Use an original local-improvement trace and prove termination, polynomial work, feasibility, and a bound compared with OPT. State the ratio convention for both minimization and maximization.
- **Probability (§10.2, pp. 396–407).** Define the probabilistic model and quantitative bounded-error amplification. Work a fresh finite decision experiment and compute both error bounds, then compare one-sided and two-sided error. Teach the repaired primality witness analysis using the revised edition and explain the role of modular exponentiation. Cover read-once branching-program equivalence through finite-field polynomial fingerprinting, including multilinearity, field size, and the error bound. Give a pair of small branching programs whose disagreements are rare under uniform Boolean sampling. The existing pi estimate is a sampling illustration.
- **Alternation (§10.3, pp. 408–414).** Define existential and universal configurations and trace an alternating computation tree. Teach the containments yielding AP = PSPACE and AL = P. Separate unbounded alternation from bounded quantifier blocks and introduce the polynomial hierarchy with examples of the first levels and a collapse implication.
- **Interactive proofs (§10.4, pp. 415–426).** Give the graph nonisomorphism protocol, with completeness and soundness quantified over prover strategies. Show amplification and outline the arithmetization behind IP = PSPACE. Include a small polynomial-checking exchange with a deliberate dishonest response so the student computes the verifier's error bound.
- **Parallel computation (§10.5, pp. 427–432).** Compare serial and balanced circuits using depth and size, define the chosen uniformity convention, and explain why CIRCUIT-VALUE is P-complete under log-space reductions. Derive what its inclusion in NC would imply and distinguish it from circuit satisfiability.
- **Cryptography (§10.6, pp. 433–439).** Cover secret-key and public-key models and the definitions of one-way and trapdoor functions. Work a tiny modular example with all parameters, inversion correctness, and the assumptions the example illustrates. Explain the distinction between an invertibility calculation and a security argument.
- **Acceptance.** A student can prove the MAX-CUT bound, calculate amplification and fingerprinting error, evaluate an alternating tree, analyze a cheating prover, derive the parallel consequence of a P-completeness result, and state the assumptions in a toy public-key calculation. Use pp. 439–440 for optional exercises on class containments, alternation collapse, and branching-program size.

## Example contracts and verification

- **Graph inputs.** The [Python reachability example](../python/ch00.py) permits Python's negative indexing, whereas the [Rust example](../src/ch00.rs) checks the start index. The [space example](../python/ch08.py) takes an integer step bound and assumes it is nonnegative. State finite indexed-graph, valid vertex, and nonnegative bound preconditions beside the examples. If a follow-up changes validation, use matching valid and invalid cases in both languages.
- **Vertex cover.** The [Rust exhaustive solver](../src/ch07.rs#L8) can return its initial full set on an edge with an out-of-range endpoint, while [Python](../python/ch07.py#L11) cannot find a cover and raises. State the graph contract in Markdown before using the code as an answer key. The core proof exercises need finite graphs with specified vertex sets and valid endpoints.
- **Boundary cases.** Label the fixed automata, unit examples, and toy encodings at the point of use. For example, the [CYK implementation](../python/ch02.py#L17) is for nonempty strings under its stated rule representation. A CNF proof or a CFG membership decider in the notes still has to cover epsilon.

## Final checks for the study notes

- Link each assigned section from the chapter and the edition guide. Make sure topic names, problem numbers, and page references refer to the cited edition. Verify any OCR-derived formula against the page image and check every new Markdown link and equation in rendered form.
- Add three original mixed review sets for automata and languages, computability, and complexity. Each should include a construction or trace, a proof or reduction, and a proof-diagnosis item. Give a solution and scoring criteria for each question. Add a short cumulative set requiring students to choose between methods across chapters. Mark advanced items with their prerequisite sections.
- Test each set by solving it independently from its prompt and then comparing with the rubric. Verify that essential assumptions appear in the relevant chapter or a linked prerequisite and that each proof's stated hypotheses support its conclusion.

The review changes Markdown only. Baseline example checks passed with `py -3 -B -m unittest discover -s tests -v` (11 tests in the companion checkout) and `cargo test --all-targets --offline --manifest-path <temporary-copy>/Cargo.toml` (16 tests against a copy of the companion's manifest and Rust sources). The results verify the existing runnable examples on their tested cases.
