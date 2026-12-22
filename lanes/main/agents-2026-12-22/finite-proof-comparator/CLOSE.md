# FINITE PROOF, closing note — (S2) proved on paper at the notation level; the coding written out with elementary bounds; the two ends of the chain sit at the same arity level but the chain is not shown tight

22 December 2026 · Claude lane finite-proof-comparator, fifth round (Fable 5.2) · [hand] §1–§3 with tests; [Lean] `RoadFiniteProofUpType` (the order type is above ε₀) · Candidate A · Components 5, 8 · Roadmap Queue FINITE PROOF

Continues [UPPER.md](UPPER.md) and [NOTE.md](NOTE.md). Nothing here is a derivation in the formal theory RCA₀, and no independence, consistency-strength or exact-strength statement is made.

## 1. (S2): one printed term compiles to one term

**Statement.** For every notation f below ε₀ in normal form, every d, k < d and kids K:
`scriptToCnf d K (Script.read d (digit d k f)) = [(some (K k), f)]`.
Here `digit d k f = k :: (powerWord f.val).map (target d)`.

Terms used. A *pure word* has at each position j the letter 0 or a pointer p with 3 ≤ p < 3 + j. The *base letters* of a script are its `say` letters outside exponents. sk(s) is s with every exponent replaced by its notation `cnf`. `app` is as in UPPER.md §4.

**Lemmas** (each a Π⁰₁ statement with primitive recursive matrix; the induction is named; all tested, `step9-7-5-6.log`, `step9b.log`):

| | statement | induction on | test, 0 failures |
|---|---|---|---|
| (BL) | for a word scoped at i, the base letters of `read i a` are below i; for a pure word they are within {0} | the word; `process` by cases (the first half is the repository's `bound_free`) | 3 983 scoped words; 5 914 pure words |
| (REN) | if on the letters of a, f p = j+m ⇔ p = i+m, then sk(`read j (a.map f)`) is sk(`read i a`) with f applied to the base letters | the word, i and j generalized; inside, the script, for `process j x′ S′` against `process i x S` (the tests p = i and `select` commute with f; liveness and `cnf` are preserved) | f = `target d`, d = 1, 2, 4, all 8 868 words scoped at 3 of length ≤ 5; f = `high 4`, all 874 pure words of length ≤ 6 |
| (PROC) | if every base letter of Z is i and `scriptToCnf d K x = [(o, e)]`, then `scriptToCnf d K (process i x Z) = [(o, e + cnf Z)]` | the script Z, x generalized | 6 288 instances, Z of size ≤ 7 |
| (PROC-N) | if every base letter of Z is i, then `cnf (process i x Z) = cnf x · ω^(cnf Z)` | the script Z, x generalized | 33 012 |
| (APP-N) | `cnf (app x Z) = cnf x + cnf Z` | the script Z | 73 017 |
| (JOIN) | for pure words u, v: `cnf (read 3 (join u v)) = cnf (read 3 u) + cnf (read 3 v)` | — | 1 156 pairs |
| (RAISE) | for a pure word u: `cnf (read 3 (0 :: rise 4 u)) = ω^(cnf (read 3 u))`, and `0 :: rise 4 u` is pure | — | 874 |
| (PW) | `cnf (read 3 (powerWord f)) = f` and `powerWord f` is a pure word | the notation f | all 11 785 notations of size ≤ 6 with coefficients ≤ 3 |

**Proofs [hand].**
- (PROC), by the cases of `process i x Z`. `nil`: x, and e + 0 = e. `say i`: `loop x (say 0)`, compiled to [(o, e + 1)]. `seq s t`: the hypothesis on s gives one term again, then on t, and (e + a) + b = e + (a + b). `loop s a` with a live: every base letter of s is i, so `select i true s = s` and `select i false s` is dead and compiles to []; if s is live the result is `loop (seq x c) (loop s a)`, compiled to `cnfMulPow [(o,e)] (cnf s · ω^(cnf a))`, which is [(o, e + cnf Z)]; if s is dead the result is `seq x (loop c a)`, compiled to [(o,e)], and cnf Z = 0. `loop s a` with a dead: `process i x s`, and cnf Z = cnf s · ω⁰ = cnf s.
- (PROC-N): the same cases with `cnf` in place of `scriptToCnf`; uses (a·ω^b)·ω^c = a·ω^(b+c), a·ω⁰ = a, a + 0 = a.
- (APP-N): cases of `app`; uses associativity and a·ω⁰ = a for a dead exponent.
- (JOIN): `join u v` is `plus 3 u v`. For u ≠ [] use (S3) of UPPER.md, then (APP-N); shifting letters does not change `cnf`. For u = [] the word is v.
- (RAISE): `read 3 (0 :: rise 4 u) = process 3 (say 0) (read 4 (rise 4 u))`. By (REN) with f = `high 4` (on a pure word: 0 ↦ 3, p ↦ p+1), `read 4 (rise 4 u)` has the `cnf` of `read 3 u` and, by (BL), all its base letters equal to 3. (PROC-N) gives 1 · ω^(cnf (read 3 u)).
- (PW): f = ω^a·k + b with b below ω^a. `powerWord f = join (copies (0 :: rise 4 (powerWord a)) k) (powerWord b)`. By the hypothesis on a and (RAISE) each block has `cnf` ω^a; by (JOIN) k times the copies have ω^a·k; by (JOIN) and the hypothesis on b the whole has ω^a·k + b, which is f because f is in normal form.
- **(S2).** `read d (k :: w′) = process d (say k) Z` with Z = `read (d+1) w′`, w′ = `(powerWord f).map (target d)`. `target d` sends letters below 3 to d and 3+m to d+1+m, so (REN) applies with i = 3, j = d+1. Hence cnf Z = cnf (read 3 (powerWord f)) = f by (PW), and by (BL) every base letter of Z is d. (PROC) with i = d and x = `say k`, which compiles to [(some (K k), 0)], gives [(some (K k), 0 + f)].

**Facts about notations used**: a + 0 = a, 0 + a = a, (a + b) + c = a + (b + c), a·ω⁰ = a, 0·ω^c = 0, (a·ω^b)·ω^c = a·ω^(b+c), 1·ω^g = ω^g, ω^a·n + ω^a = ω^a·(n+1), ω^a·k + b is the notation with head (a, k) and tail b when b is below ω^a, and a script is dead exactly when its `cnf` is 0. These are identities of the operations on Cantor normal forms; no well-foundedness. [Lean, by evaluation only: the first seven hold on all triples from 10 notations up to ω^(ω+1)+ω·3 in Mathlib's `NONote`, `S2Check.lean`; port: 300 763 triples.] In Mathlib they are theorems through `repr` (ordinals below ε₀); a proof by induction on normal forms was not written.

**Formula class.** Every lemma and (S2) itself is Π⁰₁ with primitive recursive matrix; the inductions are on a script, a word or a notation with the other parameters universally quantified. No comprehension.

**Lean.** Not attempted as a proof: five inductions over scripts and words plus the notation identities is not short. Checked by evaluation in Lean on Mathlib's notations: (PW) on 10 notations, and (S2) on those 10 notations for d = 3 and each k (exponent equal, atom comparator-equal) — `S2Check.lean`, `S2Check.out`, all true.

With this, (8b) of UPPER.md §4 has no test-only step. Its status is [hand, every lemma tested].

## 2. The number coding, once

**Strings.** Symbols `0 1 [ ] ,` with digit values 1 to 5; a string σ₀…σ_{L−1} has code Σ value(σᵢ)·6^i. So 6^(L−1) ≤ code < 6^L and L ≤ 1 + log₆(code). A number is written in binary; a list as `[x₀,…,x_{k−1}]`.
- **Tape** U: the list of its rows, a row (xs, m) written `[[e₀,…,e_{r−1}],m]`. Full row data.
- **Source**: seed `[0]`, raise t `[1,t]`, move p q d kids w `[10,p,q,[kid₀,…,kid_{d−1}],[w₀,…]]`; d is the length of the kid list.
- **Tree**: atom i `[0,i]`, branch i x y z `[1,i,x,y,z]`, i < 4 in binary.
- **Script**: nil `[0]`, say p `[1,p]`, seq `[10,s,t]`, loop `[11,s,a]`.

Well-formedness of each kind and all the maps below are primitive recursive on codes (recursion on the string). Write N = ⌜U⌝ and ℓ for the number of rows of U; ℓ ≤ 1 + log₆ N.

**Bounds on codes** [hand, from the node and row bounds of UPPER.md §2–§3]:
- Source of the parse. |source U| ≤ 3ℓ nodes, kid counts ≤ ℓ, letters < 2ℓ. A node costs at most 13 symbols besides its letters, and a letter at most 2 + log₂(2ℓ). So ⌜source U⌝ < 6^(24·ℓ·(2 + log₂ ℓ)): quasi-polynomial in N.
- Shape of a source p of size m: at most 8^m nodes, at most 9 symbols per node, and m ≤ 1 + log₆⌜p⌝. So ⌜shape p⌝ < 6^(9·8^m) ≤ 6^(72·⌜p⌝^1.17).
- Tree of a tape: at most 8^(3ℓ) ≤ 512·N^3.5 nodes. So ⌜tree U⌝ < 6^(4608·N^3.5): one exponential of a polynomial in N.
- Running length of the parser: at most (2ℓ+2)^((ℓ+4)(ℓ+1)) calls, each a list operation on at most 7ℓ + 2 rows with entries bounded by the largest entry of U plus a multiple of ℓ: quasi-polynomial in N.

All bounds are elementary (a fixed number of exponentials). Nothing was implemented; the string coding replaces the abstract sequence coding of UPPER.md §1 and changes nothing else there.

## 3. Distance between the two bounds

Grades: [Lean]; [hand]; [test]; [source] = Buriola–Weiermann, arXiv 2511.11196v2, Theorems 3.1 and 3.2 as reported to me by the coordinating thread, read there in part, not read by me; [recalled] = from memory, not checked.

### (a) The upper benchmark against the cited theorem

KT_ℓ(3), as reported [source]: finite ordered trees, labels in a wqo Q, branching at most 3; s embeds in t if both are leaves with p ≤ q, or s embeds in a child of t, or the root labels compare and the children of s embed into an increasing subsequence of the children of t.

Our KT(Σ) (UPPER.md §2) against it, clause by clause [hand, against `Four.Emb`]:
- Take Q the 8-element antichain {a₀,…,a₃, b₀,…,b₃} and the subclass T_Σ of trees in which a's label leaves and b's label nodes with exactly three children.
- Leaves: aᵢ ⊴ aⱼ iff i = j. Same as p ≤ q in an antichain.
- Into a child: `one`, `two`, `three`, no label condition. Same.
- Root labels compare: in an antichain, equal labels; on T_Σ both nodes then have three children, and an increasing subsequence of length 3 of three children is all of them in place. Same as `match3`.
- A leaf against an internal node can only dive, in both.
So on T_Σ the two embeddings coincide, **provided the reported clauses are the definition** [hand].

Containments:
- **KT_ℓ(3) ⇒ KT(Σ)**, trivially: a sequence in T_Σ is a sequence of Q-labelled trees of branching ≤ 3, and a finite antichain is a wqo. [hand] The converse is not claimed, even for this Q: KT_ℓ(3) also allows b-labelled leaves, nodes with one or two children, and matching across different numbers of children.
- **KT(Σ) ⇒ Kruskal's theorem for unlabelled ordered trees of branching ≤ 3**, hence also for branching ≤ 2, by padding with a constant: leaf ↦ a₀; (x) ↦ b₀(x′, a₁, a₁); (x, y) ↦ b₁(x′, y′, a₁); (x, y, z) ↦ b₂(x′, y′, z′). If enc s ⊴ enc t then s embeds in t: a₁ is not the code of a tree, so a dive never ends in padding; `match3` forces the same number of children, embedded in place. [hand; test: all 26 244 pairs of the 162 ordered trees with ≤ 7 nodes, 0 failures; ⊴ on codes is strictly finer, 1 315 embedded pairs against 2 185] The map is primitive recursive; one Δ⁰₁-comprehension.
- So **KT(Σ) lies between the unlabelled and the wqo-labelled principle for n = 3.**
- From the cited Theorem 3.1 and the first containment: RCA₀ + ∀X (WO(X) → WO(ϑ(Ω³·X))) proves KT(Σ). [source + hand] This bounds the benchmark from above. No ordinal for KT(Σ) itself, for a finite label set, or for the unlabelled n = 3 principle is stated in the part of the source that was read.

### (b) The lower end

- **[Lean] `Calibration.qi_type`**: `Ordinal.type (before (B := epsStep 5)) = Ordinal.deriv (FiniteArityVeblen.V (fun x => ω^x) [1,0,0]) 0`. With `V f [a_k,…,a_1] x = φ_f(a_k,…,a_1,x)` (the repository's docstring; `V_single : V (ω^·) [a] x = veblen a x`), τ is **the least fixed point of ξ ↦ φ(1,0,0,ξ)**. `supported_type` gives the same for every supported base. A-R2306 writes G(ξ) = φ(1,0,0,ξ) and τ = sup Gⁿ(0).
- **[Lean, new] `RoadFiniteProofUpType.gate_zero_lt_type`, `eps_lt_type`**: ε₀ ≤ φ(1,0,0,0) < τ. Proof: `FiniteArityVeblen.base_fixes` (the value is a fixed point of ω^·), Mathlib's `epsilon_zero_le_of_omega0_opow_le`, and `iterate_le_nfp`.
- In the usual notation τ = φ(1,0,1,0): the function φ(1,0,1,·) enumerates the fixed points of φ(1,0,0,·). [hand, from the standard definition; the repository has no four-argument notation with this name]
- Against Γ₀: Γ₀ = φ(1,0,0) < φ(1,0,0,0) < τ. [hand] The repository's `lt_of_lexLt` and `V_pad` give the comparison of `V root [1,0] 0` with `V root [1,0,0] 0`; I found no repository theorem identifying Mathlib's `Γ₀` (`Ordinal.gamma 0`) with `V root [1,0] 0`, and did not prove one. So "τ is above Γ₀" is [hand], "τ is above ε₀" is [Lean].
- φ(1,0,0,0) is the Ackermann ordinal [recalled]; τ is the next fixed-point level above it.

### (c) Close or far

- What the chain gives: **KT(Σ) ⇒ well-ordering of the canonical order, an order of type τ = least fixed point of φ(1,0,0,·)** (the order type is [Lean]; the implication is the chain of UPPER.md §5, [hand] in its lower part).
- [recalled, not checked] In the ϑ notation of the source, ϑ(Ω²) = Γ₀, ϑ(Ω³) = φ(1,0,0,0), ϑ(Ω^ω) is the small Veblen ordinal. On this dictionary τ would be ϑ(Ω³ + Ω), strictly between ϑ(Ω³) and ϑ(Ω³·2).
- **Both ends are at the level of Ω³, the four-argument Veblen functions.** That is the same arity: ternary symbols on one side, `move` with a stage and three operands on the other. In this coarse sense the ends are close. The lower end is not at ε₀ or Γ₀ while the benchmark is at the small Veblen ordinal; it is in the same segment. [hand + recalled]
- **The chain is not shown tight.** No arrow is reversed: nothing here derives KT(Σ), or the tape principle, from the well-ordering of τ.
- **Against the one calibration that was cited, the benchmark is much stronger than the lower bound needs.** KT_ℓ(3) is equivalent to a preservation statement for all well-orders X; already X = ω gives WO(ϑ(Ω³·ω)), far above τ, and X arbitrary gives more. [source + recalled dictionary] But KT_ℓ(3) is only an upper bound for our benchmark; KT(Σ) has a fixed finite label set.
- **Against KT(Σ) itself the gap is unknown.** If the cited equivalence specializes to a one-point label set as WO(ϑ(Ω³)) — which the part read does not state — then the unlabelled principle that KT(Σ) implies would sit just *below* τ, and KT(Σ), with four ternary and four constant symbols, somewhere from there up to the labelled principle. I make no claim about where.
- For the roadmap: the credit is two relative bounds — tape covering principle ≤ KT(Σ), and tape covering principle ⇒ WO(τ) — with KT(Σ) between unlabelled and wqo-labelled Kruskal for branching ≤ 3, and τ the least fixed point of φ(1,0,0,·). Not an exact strength, and not a tight pair.

## 4. Assembly (replaces UPPER.md §5)

KT(Σ) ⇒(U1) WQO of sources under `Mixed.Cover` ⇒(U2) WQO of recognized tapes under `Parse.covers` ⇒(L) no infinite descent in the canonical `QiCode` order, of type τ.

| arrow or fact | grade | base-theory resources |
|---|---|---|
| U1: map `shape` | [Lean, ordinal-free] `source_wqo_of_tree_wqo`; [hand] code bound ⌜shape p⌝ < 6^(72·⌜p⌝^1.17), node bound tested on 16 712 + 9 841 sources | totality of an elementary function; one Δ⁰₁-comprehension; no induction |
| U2: map `source` | [Lean, ordinal-free] `converse`, `tape_wqo_of_struct_wqo`, `cover_iff_covers`, `source_legal`; [hand] ⌜source U⌝ quasi-polynomial in ⌜U⌝ (row bound checked on 12 tapes), running length quasi-polynomial (not measured) | totality; one Δ⁰₁-comprehension; bounded induction for legality of the parse |
| U1 and U2 together: map `tree` | [Lean, ordinal-free] `tape_wqo_of_tree_wqo`; [hand] ⌜tree U⌝ < 6^(4608·⌜U⌝^3.5) | totality; one Δ⁰₁-comprehension; no induction |
| L: identity map | [Lean through ranks] `forward`, `wo_of_tape_wqo`; reduction `chain`, `bad_of_descending` [Lean, ordinal-free] | induction on j − i, formula Δ⁰₁ in the sequence |
| L1 (transitivity of `before`) | [hand, tested to weight 9 on all raw terms] NOTE.md §5 | Π⁰₁-induction; linear order of notations |
| L2 (`Covers u v → ¬ before v u`) | [hand, tested on all legal sources of size ≤ 9 and all pairs of subterms of their shapes] NOTE.md §6 | Π⁰₁-induction; Cantor-normal-form arithmetic, no well-foundedness |
| in L2: (6), (7) | [Lean through ranks] `exponent_below`, `stage_step`; [hand] rank-free sketch; [test] | — |
| in L2: (8a) `tidy e ≡ e` | [hand, tested on 16 712 legal sources] | Π⁰₁-induction |
| in L2: (8b) print-then-compile is the identity on chain-sorted printable expressions | [hand, every lemma tested], including (S2) by §1 | Π⁰₁-induction on weight, word, script, notation |
| in L2: `Covers` ⇒ `Cover` of the parses; legality of the parse | [Lean, ordinal-free], read in UPPER.md §3 | bounded induction |
| type of the canonical order | [Lean] `qi_type`: least fixed point of φ(1,0,0,·); [Lean] above ε₀ (`eps_lt_type`); [hand] above Γ₀ | (meta-theory; not a base-theory step) |
| KT(Σ) between unlabelled and wqo-labelled Kruskal for branching ≤ 3 | [hand]; padding reduction [test, 26 244 pairs]; identification with the cited clauses [hand, against a reported definition] | one Δ⁰₁-comprehension each way |
| KT_ℓ(3) ⇔ ∀X (WO(X) → WO(ϑ(Ω³·X))) | [source, read in part by the coordinating thread] | — |

**Not claimed.**
- No formal derivation in RCA₀: no object theory, no arithmetization, no `Primrec` certificates.
- No independence result and no consistency strength for any principle in the chain.
- No exact strength of KT(Σ), of the tape covering principle, or of the well-ordering of τ as a statement over RCA₀.
- No tightness: no arrow is reversed, and the upper benchmark is not shown equivalent to, or close to, the lower bound.
- The ϑ-to-Veblen dictionary and the name "Ackermann ordinal" are recalled, not checked. "τ above Γ₀" is by hand.
- The identification of KT(Σ) with a subclass of the cited principle rests on the clauses as reported to me.
- Both ends of the chain are true, so in ω-models every arrow is vacuous; the content is the labelled resources.

## 5. Not done

- (S2) and (8b) are paper proofs with tested lemmas; none is formalized. The notation identities are checked by evaluation and are Mathlib theorems through `repr`; no induction on normal forms was written.
- `descend_complete` / `decode_spec` (recognized ⇔ legal tape) not read line by line; no arrow uses them.
- The parser's running length is a hand recurrence.
- No repository theorem identifies Mathlib's Γ₀ with the three-argument value; not proved here.
- The source paper was not read by me.

## Checks

`lake build LogicUnity.CrossRepo.RoadFiniteProofUpType`: `Built LogicUnity.CrossRepo.RoadFiniteProofUpType (3.8s)`, `Build completed successfully (5854 jobs).` (`build-uptype.tail.log`). `#print axioms`: `gate_zero_lt_type`, `eps_lt_type` depend on [propext, Classical.choice, Quot.sound]. No `sorry`, no `native_decide`. Logs: `step9-7-5-6.log`, `step9-6-5-6.log`, `step9b.log`, `S2Check.out`.
