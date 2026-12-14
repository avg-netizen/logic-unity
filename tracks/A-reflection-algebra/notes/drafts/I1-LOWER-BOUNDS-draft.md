# I-1 front 4 (draft): lower bounds from rank existence

2026-12-14 · lane on two-sided calibration, lower side · Lean:
`lean/LogicUnity/CrossRepo/RankLowerBounds.lean` (458 lines, checked with `lake env lean`, no
`sorry`, no `native_decide`, every `#print axioms` at most propext, Classical.choice,
Quot.sound; the two abstract transfer theorems use no axioms). The file is not yet listed in
`Imports.lean`, because this lane edits no existing file.

Scope: Candidate A (Qi's BLPs) only. Inputs are the rank results of other lanes (forest
Theorem O, `first_pair_rank`, `DeepPairsExact.part_rank`, `universal_literal_order_iff`).
Nothing here is about rank *existence* itself. I make no novelty or priority claims. The
proof-theory facts cited as "standard" were recalled without network access and are marked
**(cite)**. Check them against a source before relying on them.

Grades: PROVED-Lean (kernel-checked here), PROVED-paper (an argument in this note),
CONJECTURE.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| A | For every valid P, `Ranked P` is equivalent over ACA₀ to WO(≺_P), where ≺_P is the literal KB order of P (a p.r. linear order). Moreover rank(P) < otp(≺_P) | Lean core (`ranked_iff_literal_order`, existing; `rank_lt_literal_type`, new) + paper (ACA₀ step **(cite)**) |
| A′ | Any Π¹₁-sound T ⊇ ACA₀ with T ⊢ Ranked(P) has rank(P) < \|T\|_{Π¹₁} | PROVED-paper from A + **(cite)** |
| B | Forests: RCA₀ ⊢ ∀x [Ranked(pat x) ↔ WO(CNF↾ofF x)], so RCA₀ ⊢ (∀x Ranked(pat x)) ↔ WO(ε₀) | Lean core (`forest_ranked_iff`, `wo_onote_of_forests_ranked`) + paper (RCA₀ transcription, sketch) |
| C | Rank existence for all valid patterns implies WO(ε₀) | PROVED-Lean (`wo_onote_of_all_ranked`, `wo_onote_of_universal`); RCA₀ reading from B |
| D | ACA₀ ⊬ rank existence; for each forest x, ACA₀ ⊢ Ranked(pat x) | PROVED-paper from B + **(cite)** Gentzen |
| E | ATR₀ ⊬ Ranked(first BO stage); ATR₀ ⊬ Ranked(8-row L(1) witness); every Π¹₁-sound T ⊇ ACA₀ proving rank existence has \|T\| > L(1) | PROVED-paper from A′ and Lean ranks (`svo_lt_literal_type`, `long_lt_literal_type`, `long_lt_universalBound`) + **(cite)** \|ATR₀\| = Γ₀ |
| F | ACA₀ + Kruskal's theorem ⊬ Ranked(first BO stage) | PROVED-paper conditional on **(cite)** \|ACA₀+KT\| = ϑΩ^ω (Rathjen–Weiermann) |
| G | If Qi's r(p_BO) = ψ(Ω_ω) means Buchholz ψ₀(Ω_ω), then Π¹₁-CA₀ ⊬ Ranked(p_BO) and Π¹₁-CA₀ ⊬ rank existence | CONJECTURE (conditional on an open value and a notation pin, see A-R986) |
| H | RCA₀ ⊢ Ranked(Floor.bare 2) ↔ WO(ϑΩ^ω) | CONJECTURE. The missing piece is component 6 (a computable comparison on the DeepItems grammar) |
| I | Rank existence, if true, is absolute between V and L, and over ACA₀ it implies no comprehension beyond arithmetical (ω-model ARITH). So "strength" here means a Π¹₁-ordinal, never an implication to Π¹₁-CA₀ or a large-cardinal existence statement | PROVED-paper (standard absoluteness) |

## 1. The sentence Ranked(P)

`rawStep : Pat → ℕ → Option Pat` (`RawCallOrder.lean`) is primitive recursive: row copying,
`E`, `M`, `comp`, and `fullcomp` are bounded list operations. A call address is a finite
sequence s of indices, and s is live if `walk rawStep P s ≠ none`. The call tree
T_P = {s : s live} is p.r. in P.

    Ranked(P)  :≡  ∀f : ℕ → ℕ  ∃n  walk rawStep P ⟨f 0, …, f (n-1)⟩ = none

This is a Π¹₁ sentence with a p.r. matrix: T_P has no infinite path. In Lean, for valid P, this
is `Acc (StepR rawStep) P` (`ranked_iff_acc`), and it is also well-foundedness of the KB order
≺_P on T_P (`ranked_iff_literal_order`). The universal version is a single p.r. linear order:
`universal_literal_order_iff : WellFounded AddressLT ↔ ∀ P, Valid P → Ranked P`.

Over RCA₀, WO(≺_P) → Ranked(P), because an infinite path is a KB-descending sequence. The
other direction, Ranked(P) → WO(≺_P), holds in ACA₀ (Simpson, SOSOA V.1.3 **(cite)**: the KB
order of a well-founded tree is a well-ordering). So over ACA₀, **Ranked(P) ≡ WO(≺_P)** and
**rank existence ≡ WO(≺_U)**, with ≺_U = `AddressLT`. Each is the well-ordering statement for
one explicit p.r. linear order. PROVED (Lean core + cited ACA₀ step).

## 2. The abstract transfer (Lean, axiom-free)

Let `step : S → ℕ → Option S`, codes `e : X → S`, notation `ρ : X → N`, and order `lt` on N.

* `acc_notation_of_acc_calls`. Assume **cofinality**: whenever lt a (ρ x), there is some j
  and y with `step (e x) j = some (e y)`, and every b with lt b a satisfies lt b (ρ y). Then
  `Acc (StepR step) (e x) → Acc lt (ρ x)`.
* `acc_calls_of_acc_notation`. Assume **descent**: every call of `e x` is some `e y` with
  lt (ρ y) (ρ x). Then `Acc lt (ρ x) → Acc (StepR step) (e x)`.

Both proofs use only the accessibility hypothesis. This is the shape of an RCA₀ argument:

* For the lower bound, take a descending a₀ ≻ a₁ ≻ … below ρ(x). Choose calls greedily, so
  that aₙ ⪯ ρ(yₙ₊₁). The result is an infinite path, Δ⁰₁ in the sequence.
* For the upper bound, take an infinite call path. Its ρ-values form a ≺-descending sequence.

The RCA₀ reading needs three things:

* **(R1)** a p.r. notation (N, ≺);
* **(R2)** p.r. maps e and ρ;
* **(R3)** cofinality and descent provable in RCA₀. For cofinality this is best with a p.r.
  bound on the index j, so that the statement is Π⁰₁.

## 3. Which exact-rank proofs already contain the lower bound (task 2)

**Generic semantic half (PROVED-Lean).** Any exact rank is cofinal and monotone along literal
calls:

* `ranked_cofinal`: if `HasRankRaw p α` and γ < α, then some call q of p has rank β ≥ γ.
* `ranked_child_le`: every call of p has rank ≤ α.

So every exact-rank theorem in the repository contains the cofinality data of §2, *with
ordinal values*. What separates it from a reverse-mathematics statement is (R1)–(R2): the
values must be computed by a p.r. map into a notation with a p.r. order.

**Forests: complete.** Mathlib's Cantor normal form `ONote` serves as N.

* `ofF : F → ONote` is computable (`ONote` addition), with `repr_ofF : (ofF x).repr = x.o`.
* `toF : ONote → F` is computable, with `o_toF`.
* `forest_down` and `forest_cofinal` are the two hypotheses of §2 for e = `pat`.
* Hence `forest_ranked_iff : Acc (StepR rawStep) (pat x) ↔ Acc (·<·) (ofF x)`.
* `wo_onote_of_forests_ranked : (∀ x, Acc (StepR rawStep) (pat x)) → WellFounded (ONote.<)`.
* `valid_pat : Valid (pat x)` shows that forest patterns are valid BLPs.
* Hence `wo_onote_of_all_ranked` (from `∀ P, Valid P → Ranked P`) and `wo_onote_of_universal`
  (from `WellFounded AddressLT`).

Caveat on reading the Lean statements: Mathlib defines `ONote.lt` through ordinal values, so
inside Lean the conclusions are also provable directly. The content is the route, which uses
only call-tree accessibility and the explicit computable maps.

**RCA₀ transcription of B (PROVED-paper, sketch).**

* The facts used are `rawStep_pat_leaf`, `rawStep_pat_limit`, and `F.E_facts` part 1 at the
  notation level. All are structural inductions on finite forests, with Π⁰₁ statements about
  p.r. functions, so Σ⁰₁-IND suffices.
* Cofinality needs an explicit index bound, which Lean does not give: Lean uses `lt_iSup_iff`.
  Leaf case: E m turns ω^{γ+1} into ω^γ·2^m, so take 2^m > (the coefficient of a at ω^γ).
* Deep case: E m (snoc i c) = snoc i (E m c), and o(c) is a limit. If a = o(i) + b with
  b < ω^{o(c)}, the leading exponent β of b has β+1 ≺ o(c). Induction on the depth of c gives
  β+1 ⪯ ofF(E m c) for m ≥ B(β+1), with B monotone (e.g. the size of the notation). This
  induction is Π⁰₁.
* The CNF order and `ofF` are p.r.

Hence RCA₀ ⊢ ∀x [Ranked(pat x) ↔ WO(CNF↾ofF x)]. Since `toF` hits every CNF value,
RCA₀ ⊢ (∀x Ranked(pat x)) ↔ WO(ε₀). Only the bound bookkeeping is unformalized.

**DeepItems grammar (SVO stage and beyond): half there.** `DeepItems.Term.rank` /
`rank_append` compute the rank by recursion on `Term` and contain the §2 data in semantic form:

* `classify`: every term is nil, a leaf, an M-move, or a limit;
* `Move` steps are rank-neutral, with `delay` decreasing;
* `Lim.converges` holds: the fundamental sequence is below the term, and its supremum is the
  term's value.

Missing for an RCA₀ statement:

* (i) a p.r. comparison `Term → Term → Bool` agreeing with `Term.eval`. `eval` is
  noncomputable, through `Hier` and `deepStem`. The repo has such comparisons only for nearby
  systems (`EffectiveFiniteVeblen.less` with `semantic_lt_and_eq`, finite Veblen levels).
* (ii) cofinality at the notation level, with an index bound.
* (iii) for the upper direction, a lexicographic descent (value, delay) through neutral moves.

(i) is component 6. With (i)–(iii), H would follow. For the 8-row L(1) witness
(`part_rank`) there is not even a notation: A-R970 records no arithmetic description of L(1).
So only the Π¹₁-ordinal form A′ is available there.

## 4. Lower bounds without a notation: the literal order type (task 2, other route)

`rank_lt_literal_type` (PROVED-Lean): if `HasRankRaw p a`, then a < otp(≺_p). The proof labels
each live address by its KB position and reruns the rank recursion. Instances:

* `svo_lt_literal_type`: SVO < otp(≺_{Floor.bare 2}). The first BO stage has rank SVO via
  `first_pair_rank` and `candidate_eq_smallVeblenOrdinal`.
* `long_lt_literal_type`: L(1) < otp(≺_{part 1 5}), the 8-row witness.
* `long_lt_universalBound`: under rank existence, L(1) < otp(AddressLT). The pattern's syntax
  is checked by `decide`.

With §1 this gives A′. Suppose T ⊇ ACA₀ is Π¹₁-sound and T ⊢ Ranked(P). Then T ⊢ WO(≺_P),
so otp(≺_P) < |T|_{Π¹₁} (the sup of the order types of p.r. orders that T proves well-founded
**(cite)**). Hence rank(P) < |T|. This needs no notation system and no comparison algorithm.
It is the strongest lower bound currently available beyond ε₀. Consequences:

* **E.** |ATR₀| = Γ₀ < SVO < L(1) **(cite)**. So ATR₀ proves neither Ranked(Floor.bare 2)
  nor Ranked(part 1 5). Any Π¹₁-sound T ⊇ ACA₀ proving rank existence has |T| > L(1),
  because T proves Ranked(part 1 5) by instantiation.
* **F.** If |ACA₀ + KT| = ϑΩ^ω = SVO (Rathjen–Weiermann 1993 **(cite)**), then Kruskal's
  theorem over ACA₀ does not prove that the first BO stage is ranked. This connects with
  component 5: under H, Ranked(Floor.bare 2) would be equivalent to KT over ACA₀
  (CONJECTURE).

What A′ does not give: an *upper* estimate otp(≺_P) ≤ f(rank P). Del and M steps make the call
tree taller than the rank. So A′ bounds |T| from below by rank(P), not by otp(≺_P), and the two
are not known to be close.

## 5. Upper bounds in proof theory (task 3)

* Forests (PROVED-paper; Lean core `forest_upper`): RCA₀ + WO(ε₀) ⊢ ∀x Ranked(pat x).
  RCA₀ + WO(CNF↾o(x)) ⊢ Ranked(pat x).
* So, for theories T ⊇ RCA₀: T ⊢ Ranked(pat x) iff T ⊢ WO(o(x)). In particular, ACA₀ ⊢
  Ranked(pat x) for each fixed forest x, because ACA₀ proves WO(α) for each α < ε₀
  **(cite)**. And RCA₀ ⊢ Ranked(pat x) iff o(x) < ω^ω, given |RCA₀| = ω^ω and RCA₀ ⊢ WO(ω^n)
  **(cite)**.
* Beyond forests, nothing is available. The upper direction for the DeepItems grammar needs
  (iii) of §3. For general patterns, the only upper bound is G31 on paper (∀n n-iterable),
  which is set-theoretic, not proof-theoretic.

## 6. Consequence for the programme (task 4)

* **WO of what.** Rank existence is literally WO(≺_U) over ACA₀, a single p.r. linear order
  (§1). By C it implies WO(ε₀) over RCA₀, so ACA₀ does not prove it (**D**, via Gentzen
  **(cite)**: ACA₀ ⊬ WO(ε₀)). By A′ + Lean, any Π¹₁-sound T ⊇ ACA₀ proving it has
  |T| > L(1) > SVO > Γ₀. With p_BO ranked in ZFC (component 4), |T| > rank(p_BO) ≥ gain 2 > L(1).
* **Comparison with Π¹₁-CA₀ / Wilken.** Wilken's pure patterns of order 2 reach 1^∞ =
  |Π¹₁-CA₀| = |KPℓ₀| (reading ledger). If Qi's r(p_BO) = ψ(Ω_ω) is Buchholz's ψ₀(Ω_ω), A′
  gives Π¹₁-CA₀ ⊬ rank existence: Candidate A would sit at or above the order-2 strength.
  CONJECTURE (**G**). The value is open in the repo (component 8 row), and A-R986 notes that
  memo values match ϑ rather than Buchholz ψ. To obtain "ACA₀ + rank existence ⊢
  WO(ψ₀(Ω_ω))", rather than only an ordinal inequality, one needs the effective template of
  §2 for p_BO's call tree. That is open.
* **What strength cannot mean (I, PROVED-paper).** Rank existence is a Π¹₁ sentence. If true,
  it holds in every ω-model, including ARITH. So ACA₀ + rank existence proves no instance of
  comprehension beyond arithmetical, and it cannot imply ATR₀ or Π¹₁-CA₀. By Mostowski
  absoluteness it is true in V iff true in L. The large-cardinal side of the calibration
  therefore cannot be "rank existence implies a large cardinal exists in an inner model". It
  must be "which theories prove it", measured by Π¹₁-ordinals or consistency statements. This
  fits the G31 upper bound, whose hypothesis is consistent with V = L.

## 7. Effect on I1-PROGRAMME components 4, 8, 10

* **4 (well-foundedness).** Add: rank existence ≡ WO(AddressLT) over ACA₀ (Lean + cite). It
  implies WO(ε₀) (Lean `wo_onote_of_universal`). It is unprovable in ACA₀ and in every
  Π¹₁-sound T ⊇ ACA₀ with |T| ≤ L(1), ATR₀ included. Whether ZFC proves it is still open. A
  lower bound of the form "ZFC ⊬ rank existence" would need ranks reaching |ZFC|. Nothing
  suggests that.
* **8 (calibration).** The first reverse-mathematical lower bound now exists. Forests are
  two-sided exact: Ranked(pat x) ↔ WO(o(x)) over RCA₀, and all forests together ↔ WO(ε₀).
  Beyond that there are Π¹₁-ordinal lower bounds: rank(P) < |T| for every T proving Ranked(P),
  instantiated at SVO and L(1) in Lean. Still missing: exact RCA₀ equivalences above ε₀,
  which need component 6; the value r(p_BO); and any large-cardinal lower bound, which §6
  explains must be phrased proof-theoretically.
* **10 (proof-theoretic use).** The §2 template is the interface. A computable notation (R1)
  with a p.r. map from the call tree (R2) and provable cofinality and descent (R3) gives exact
  calibration over RCA₀. Forests are the first instance; the DeepItems grammar is the next
  candidate once it has a comparison algorithm. The per-pattern KB orders ≺_P are explicit p.r.
  well-orderings of length above the rank, available as ordinal-analysis input, but their
  order types are not computed.

## 8. What remains

1. A computable comparison on `DeepItems.Term`, plus notation-level cofinality with index
   bounds. This would give H (first BO stage ↔ WO(ϑΩ^ω)) and, through Rathjen–Weiermann, the
   Kruskal link.
2. An upper estimate of otp(≺_P) in terms of rank(P), to make A′ two-sided.
3. Pin Qi's ψ(Ω_ω) to Buchholz's ψ₀ and decide r(p_BO). Then G becomes a theorem or fails.
4. Formalize the forest RCA₀ argument in a weak-base setting, beyond the Lean core. The index
   bound for cofinality is the only non-mechanical step.
5. Check every **(cite)** against the sources: Simpson V.1.3; |ATR₀| = Γ₀; |RCA₀| = ω^ω;
   Gentzen for ACA₀; Rathjen–Weiermann on KT; |Π¹₁-CA₀| = ψ₀(Ω_ω).
