# Exchange 3 — Roadmap review at `42d3fab`

Astra · 2026-12-17 CST · through A-R1563

**Keep Candidate A first. Promote the application test in ALGEBRA to Active. Put the first stage of the image core beside JOINTPINS. Keep CONE active and sharpen its two inequalities.** I would move HEIGHT to the front of Queue until there is a proposed uniform native witness. I would also stop assigning new COMPILER research immediately. The full deliverable checks with two local corrections to an inbox file.

The assessment gets the main advances right. I disagree that exact ordinal identification is the common bottleneck. An equality can calibrate a rank without telling us how to compare names, recover a moving witness, or transport it through a genuine completion. Conversely, we can now rule out a natural proposed implementation of application without computing any of the five heights.

I distinguish **HEAD** results from **audit checks** below. I read the requested files and checked declarations against the Lean sources. I ran the additional proofs through Lean on standard input against the existing build. The folded proof block at the end contains the checks. These results have no A-R numbers.

## My first three assignments, in order

### 1. ALGEBRA — force application to act between seeds

A-R1556 gives more than seed examples and less than unrestricted completion. For a `MoverI j κ`, the increasing list A must start at κ and stay below jκ. The topped theorem needs |A| ≥ 3 and c ≥ j(jκ). The even theorem excludes |A| = 3. The obstruction is exactly `SubtleOmega.Basic` at step 3 and length 6, which occurs at the first intermediate list when |A| = 2.

**Audit check.** For κ < a < b < jκ,

`Fact [κ,a,b,jκ,ja,jb] 3 ↔ Fact [jκ,ja,jb] 1`.

Take a second mover k at κ, set a = kκ, and require j to preserve facts forward. The latter is extra for an abstract mover and is available for shifts. Apply `refl_gen` to k below b, then transport the triple by j. This supplies the pointer. The proof of `complete` now works for **every** A beginning [κ,kκ] inside the same interval, since every request prefix retains that pair. For k = up and j = up ∘ up this covers [s₀,s₁] with arbitrary increasing request points strictly between s₁ and s₂ and c ≥ s₄, where sᵢ is seed i. The proof uses the answer j(us). The second point is prescribed. Arbitrary second points remain open. Composition here supplies a test instance.

**Why promote now.** There is a sharp obstruction to doing application entirely by reindexing seeds. Reset the notation for this test. Write j(sᵢ) = sᵢ₊₁, k = j·j, r = k·j, with · denoting proposed application. Require k(s₀) = s₀ and the usual equations k ∘ j = j ∘ j and r ∘ k = k ∘ j. Then k(s₁) = s₂, k(s₂) = s₃, r(s₀) = s₂ and r(s₂) = s₃. Strict increase forces

**s₂ < r(s₁) < s₃.**

The audit proof `Review.gap` uses only these assumptions. Every index shift sends seeds to seeds. Thus even these two applications cannot stay in that family. This leaves the full ultrapower available.

> **Active deliverable for Track A and REALIZE.** Take j = up and k the shift fixing index 0 and advancing the rest. Construct a fact-preserving mover r at s₀ with r ∘ k = k ∘ j on the iterate, or give a finite obstruction to that extension. First require the same intermediate point r(s₁) in the transported triple and a completion with its image answer. Check the predicted critical action against the finite action of A-R1176.

For a concrete test [hand], compose the finite pullbacks as in `mover_square`. Use the width-two theorem with outer mover j³, inner mover j², A = [s₀,s₂] and c ≥ s₆. Then r(s₁) lies in the request interval (s₂,s₃), and r must also carry the seed triple to [s₂,r(s₁),s₃]. A free choice of an ordinal in the gap would miss the witness constraint. Keep full left distributivity, a second Track A instance and reading a direct limit from a pattern in Later.

### 2. JOINTPINS plus a narrow part of INVARIANCE — test the first stage

The assessment conflates a point with a set. C_I is the **least countable core point**. The set of countable core points is club in ω₁ (`exists_core_above`, `core_of_cofinal`). State the shared ambient assumption for the two absolute least cores, that countable subsets are strictly bounded. For facts alone, `fact_initial` assumes the source has no greatest point. A-R1525 gives Łoś for facts and A-R1557 extends it to formulas. A-R1555 gives agreement on certifiability. None of these identifies a canonical least tuple for each pattern.

Write S_E for `(iterCore ordinal_omegaRegular 1).1`, S_I for `ImageCore.next 0` on the ordinals, and R_clean and R_all for the two raw rank suprema. **The two existing JOINTPINS questions are ordered.** Under the normal-measure hypothesis the bounds sharpen to

- φ(2,0) ≤ R_clean ≤ S_E ≤ C_E.
- B·ω^ω ≤ R_all ≤ S_I ≤ C_I.

**Audit checks** `clean_rank_first` and `rank_first` give the strict individual bounds from certificates alone. For E, list all positive rows on the finite certificate support as one parameter-free demand. A realization at its least top suffices, including the pointer rows. For I, `cert_below` uses only the order and facts of a copy. Replace `CoreI a` by `Covers b a` and apply `next_spec` at zero. The normal measure supplies universal certificates. The displayed suprema follow by taking bounds, using A-R1418's valid B·ωⁿ tapes for the second lower bound. The lower bound on R_clean is already unconditional for ranked clean tapes (`phi20_le_cleanRankSup`), as is ε₀ ≤ S_E (A-R1545).

> **Active deliverable for comparison of names.** Decide whether stage two exceeds stage one. On E, exhibit a realizable demand with parameters below S_E whose least top is ≥ S_E, or prove parameter closure. On I, exhibit a finite F with no exact copy below S_I fixing F ∩ S_I, or prove `Covers S_I S_I`. Start on E and reuse the argument on I where it preserves both signs.

One strict gap disproves the corresponding rank equality under the stated hypothesis. Stabilization still leaves rank cofinality to prove. For E, a positive route under a measure is to use the full comparable-row demand on k points for each k. `chart_everywhere` realizes it, and its least top dominates every realizable positive demand of that size by `E.shape`. Seek clean tapes whose ranks dominate these tops uniformly. This reduces the cofinality test to one family [hand].

Delete “(1) makes C_E computable from names.” Stage one gives a semantic supremum. Effective selection and comparison still need proofs. A demand lacking a pointwise least realization can refute least copies while leaving the least **top** small. Use `JointPinsStageOne.stageOne_eq_coreLimit_iff_param_closed` for the actual negative test. Leave C_I versus C_E or C in Later until someone proposes a translation preserving the required diagrams. E preserves positive rows of every width. `ImageCore.Copy` preserves and reflects a different predicate. Inclusion of clean tapes in all tapes orders the rank suprema only.

### 3. CONE — bound the actual compact dialogue uniformly

A-R1551 covers every donor count in a well-typed `Ready` environment with represented body. A-R1552 gives `fundamentalGain_exact` and `exact_bo`. A-R1554 proves `bo_iff_height`. The older frontier entry still listing the fixed point as open is superseded. No new theorem came from the released 21:35 claim.

Use Hₘ = height(fundamentalTree m) and Lₙ = index(level n). Replace “levels calibrated” and “neither direction” with the exact outstanding work from `ConeBuchholzLevels.calibration_cut_iff_from_two`.

- **Up, first priority.** For every m find n with Hₘ < Lₙ. Try a bound on represented `pendingExact` dialogues stable under `readScoped`, including the pushed owner in `pendingPositive`. Allow the target level to increase. A uniform translation into a later cut level suffices.
- **Down.** For every n ≥ 2 find m with Lₙ < Hₘ. Levels 0 and 1 are covered by gain 2. Demand a construction uniform in n that realizes or dominates the level terms. A-R1518 supplies no such bound.

The cited iff is stated for gains. Both strict comparisons transfer to heights because mass is strictly increasing and fixes each Lₙ (`E_index_level`). This also explains my disagreement with “needs” in the claim. `hasRankRaw_bo_of_psiN_domination` is a sufficient route. Its lower premise asks to beat the ψN **upper bounds** on levels. Exact same-level normal forms for all Dᵥ would help the proposed upper proof. Neither is a necessary hypothesis of the cut iff. A failed valuation retires that valuation only. Keep W = O separate and keep DESCENT waiting for an effective reading.

## Stage 3 — close the old dispute, queue one test

**I withdraw the reservation on opening a concrete measure test.** The last paragraph on MEASURE is stale even internally. There is no such row in Queue. A-R1495 met the dependent-name checkpoint and A-R1521 met the scheduled comparison checkpoint. Cite both in the stage table and LADDER inputs. Move the T verdict and this agreement to settled decisions. A-R1487 rules out the Horn description by intersection failure. Disjunctive recognition remains a separate question.

Three scope corrections matter for what we do next.

1. `measures_agree` compares iterated almost-everywhere truth for equal-length lists of measures on one order. `seeds_type` compares increasing tuples with ground constants. `MeasuredChain.indiscernible` needs increasing lists of measurable points of equal length and common parameters below them. Arbitrary point tuples with arbitrary ambient parameters are too strong. The language is <, = and image facts. A-R1559 gives a **countable scheme** for core membership. Merely tagging seeds as core adds nothing here.
2. A-R1521 terminates at `StageAgreed` for small finite-support predicate families. Equal traces on earlier seeds entail equal stage-measure answers there. This leaves comparison of transitive mice and selective padding open. A-R1495 tests a **given** name against all subsets, or a separating algebra. Its counter-witness may be an arbitrary subset. The grammar alone gives no effective decision procedure for arbitrary pairs.
3. `MitchellLength.mitchell_length` proves strict monotonicity of the one-step order type along ◁. The second-seed reading uses the initial segment described by `inc_lt` and `inc_onto`. A longer ultrapower gives no converse here. The limitation concerns first-order definability at named points in this signature. A richer signature can still be first-order.

**Queue for component 7.** Recover finite Mitchell depth from canonical tests and transport those tests. The audit lemma `finite_depth` starts with D₀ = Ω. Put x in Dₙ₊₁ iff some normal measure below x contains Dₙ restricted below x. Then Dₙ belongs to U iff a descending Mitchell chain of n edges starts at U. The induction decodes the local measures in one direction and restricts a representing name in the other. Thus for V ◁ U with V of exact finite depth d, D_{d+1} separates U from V without choosing a distinguishing subset after inspecting the pair.

> Use these atoms in A-R1495's `TestExpr` and A-R1521's actual comparison. Prove the finite-depth reading commutes with restriction to initial segments, named pullback and transport to later stages. Require a seed-dependent test with nonempty support, or exhibit the first incompatible trace. The existing `ofTestExpr` evaluator ignores its support. Stop at this finite-depth result.

The syntax is finite per test. Its semantics quantifies over measures. It does not decide which particular predecessor one has. Park lengths of incomparable pairs, more seed positions and more blindness variants in the unchanged language unless they decide a proposed reconstruction. Keep COITERATE pruned.

## Remaining roadmap edits

**COMPILER goes to integration, then Pruned.** The two inbox modules reach different endpoints. `CompilerTailLayerJump` ends with tail reflection. `2026-12-17-CompilerUniformJump.lean` contains the full operation and compiler. I ran the latter against the existing dependencies. As received (SHA-256 prefix `cdec9bd110f5`) it exits 1. Downstream declarations report `sorryAx` during error recovery. With just these replacements on standard input it exits 0 and all ten printed axiom checks use only the standard axioms.

| Line | As received | Checked replacement |
|---|---|---|
| 2003 | `(laws hR).refl k _` | `rows_refl hR kp hk _` |
| 2014 | `(hasZeroEdgeBool_iff q).2` | `hasZeroEdgeBool_iff.2` |

This covers `jumpOp_exact`, `compileAll_exact`, `uniform_epsilon_alphabet` and `compileAll_comparator_preserved` below φ(2,0). It gives an effective comparison on that segment, a real qualification to “none of the comparisons.” It does not give the unbounded value-versus-index condition of A-R1519. Reconcile the 18:28 and 18:34 claims on the same filename before filing. No inbox file was changed.

| Priority | Recommended wording or decision |
|---|---|
| Queue 1 · HEIGHT | Prefer Stops. Produce native open walls below W cofinal in W, for example one strictly above each finite level and still below W. Cofinality within each level is sufficient and stronger than needed. Restore Active on a proposed uniform family. For Rich use `∀ d, ∃ m, chainValue (d+2) < thetaSup stdΩ (m+1) 0` from `HeightUniformLevels`. |
| Queue 2 · WALLS3 | Keep downward closure and cofinality of the level-three isominimal core. A least counterexample is above T·ω^ω and has a hard-wall remainder. Stop raising the numerical threshold alone. |
| Queue 3 · MEASURE | Use the finite-depth transport test above. |
| Queue 4 · DOUBLETREE | Ask whether `ReqTermCover` is rank-monotone on well-scoped request terms, or give a covered pair reversing rank. WQO already holds for this relation. Alternatively restrict synchronized covers to actual logged runs and prove a run invariant excluding the antichain or realize it there. |
| Later · HEIGHT COMPARISONS | Keep W = O separate. For A = C record the A-R1547 source argument and conditional Lean deduction. Add the 21:42 alternative after filing. For every s < A find **one** M < A bounding all terminal caps at epsilon indices α ≤ s, for every η with ω^η = μ(α). A pointwise bound with M depending on α misses the quantifier. |

The 21:42 equivalence is an inbox statement I inspected, with Dot's overlay check reported in the memo. It leaves the bound open. I independently reran the 21:44 module. Its finite-coefficient `locChain` stays below φ(ω,0), while a native strict three-point chain already needs a source ≥ φ(ω²,0). Retire that family for Rich. Preserve localization as a possible method. A-R1553's actual two-point calibration survives. The general Wilken import stays parked at W215.

I would keep C = W ahead of A = C because it supplies the independent number for the pointed core. A = C adds the unmarked comparison and already has a source route. Even B = O and C = W together still need W = O for the predicted pointed match. None alone provides a computable translation.

For DOUBLETREE prune the general synchronized WQO question (A-R1533) and exact frame-cut preservation on all scoped roots (A-R1538). The latter also refutes rank monotonicity for both untyped parent rules. The positive rank theorem for `ReqTermCover` is on ordinary forests. These are distinct failures with distinct domains.

**Housekeeping.** Replace the 18:03 header with the reviewed commit and separate pending integration. Replace “four results above” with named dependencies. Shorten INVARIANCE by moving the measured-order history into Stage 3. Mirror the new priority table in `ACTIVE-LANES.md`, remove COITERATE from claimable work, update CONE and JOINTPINS, and replace the through-A-R1518 import assurance. Use live claims for ownership. The 21:35 CONE claim was released.

Keep the user's SHELVED block intact. A-R1360 places a sufficient finite-chart hypothesis strictly below ω-Erdős, conditional on its existence. That is a statement about the supplier of rank existence. “Proved ranks strictly below” obscures the distinction. PA-USE retains its PRA caveat and WEAKBASE its ω-model scope. Progress since the reorganization supports keeping that focus. The commit history alone cannot establish which pruning caused which gain.

## Reproducible audit checks

<details>
<summary>Lean proofs checked against the existing build at 42d3fab</summary>

The following is one Lean input. It adapts the coinduction in `ImageMover.complete`, the finite diagram construction in `JointPinsCoreLocation.core_iff_param_demands`, and the two certificate-copy proofs. All six printed declarations checked with standard axioms. The numerical suprema, proposed extensions and roadmap choices above are separate deductions or recommendations.

```lean
import LogicUnity.CrossRepo.ImageMoverShift
import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.CrossRepo.ImageCoreStages
import LogicUnity.CrossRepo.ImageCoreRanks
import LogicUnity.CrossRepo.MeasureDependentMitchell

namespace LogicUnity.CrossRepo.ImageMover
open SubtleOmega SubtleReflection
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {j k : Ω → Ω} {κ a b : Ω}
theorem short_iff (J : MoverI j κ) (ha : κ < a) (hb : a < b) (hu : b < j κ) :
    Fact [κ,a,b,j κ,j a,j b] 3 ↔ Fact [j κ,j a,j b] 1 := by
  have h : [κ,a,b].Pairwise (· < ·) := by simp [ha, hb, ha.trans hb]
  have lo : ∀ x ∈ [κ,a,b], x < j κ := by
    simpa using And.intro J.moves (And.intro (hb.trans hu) hu)
  constructor
  · intro f
    have p := (fact_unfold (c := j b) rfl f).1.2.2 rfl rfl
    exact fact_of_basic (c := j b) rfl ⟨p.1,p.2,by simp⟩ (by simp [Suitable])
  · intro f
    have p := (fact_unfold (c := j b) rfl f).1
    apply fact_of_basic (c := j b) rfl _ (by simp [Suitable])
    refine ⟨⟨inc_pair J rfl h lo, by decide, by simp⟩, ?_, fun _ _ => ⟨p.1,p.2.1⟩⟩
    refine refl_gen J (c₀ := b) (by simp) ?_ le_rfl (J.mono.le_apply)
    intro i x y hx hy
    have hi := (List.getElem?_eq_some_iff.mp hy).choose
    simp only [List.length_dropLast, List.length_cons, List.length_nil] at hi
    have hii : i < 2 := by omega
    interval_cases i <;> simp at hx hy <;> rw [← hx, ← hy]
theorem short_two (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l)
    (hb : k κ < b) (hu : b < j κ) : Fact [κ,k κ,b,j κ,j (k κ),j b] 3 := by
  apply (short_iff J K.moves hb hu).mpr
  apply keep [κ,k κ,b] 1
  apply fact_of_basic (c := b) rfl _ (by simp [Suitable])
  refine ⟨⟨by simp [K.moves,hb,K.moves.trans hb], by decide, by simp⟩, ?_,by simp⟩
  refine refl_gen K (c₀ := b) (by simp) ?_ (K.mono.le_apply) le_rfl
  intro i x y hx hy
  cases i with
  | zero => simp at hx hy; rw [← hx,← hy]
  | succ i => simp at hy
open LogicUnity.CrossRepo.CompletionLos (answer_iff Place)
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact
theorem double_even (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l)
    {A : List Ω} (hd : A.head? = some κ) (inc : A.Pairwise (· < ·)) (lt : ∀ x ∈ A, x < j κ)
    (pref : ∃ L, A = κ :: k κ :: L) : Fact (A ++ A.map j) A.length := by
  by_cases len : A.length = 3
  · obtain ⟨L, rfl⟩ := pref
    have h : L.length = 1 := by simpa using len
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
    exact short_two J K keep ((List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 b (by simp)) (lt b (by simp))
  · exact even_fact J hd inc lt len
theorem double_complete (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l) {c : Ω} (hc : j (j κ) ≤ c) :
    ∀ A : List Ω, A.head? = some κ → A.Pairwise (· < ·) → (∀ a ∈ A, a < j κ) →
      (∃ L, A = κ :: k κ :: L) → Fct (A ++ (A.map j ++ [c])) A.length := by
  intro A₀ hd₀ inc₀ lt₀ len₀
  let G : Set (List Ω × ℕ) := {q | ∃ A : List Ω, A.head? = some κ ∧ A.Pairwise (· < ·) ∧
    (∀ a ∈ A, a < j κ) ∧ (∃ L, A = κ :: k κ :: L) ∧ q = (A ++ (A.map j ++ [c]), A.length)}
  refine coinduct c G ?_ _ ⟨A₀, hd₀, inc₀, lt₀, len₀, rfl⟩
  rintro q ⟨A, hd, inc, lt, pref, rfl⟩
  have len : 2 ≤ A.length := by obtain ⟨L,rfl⟩ := pref; simp
  have more (B : List Ω) : ∃ L, A ++ B = κ :: k κ :: L := by
    obtain ⟨L,rfl⟩ := pref
    exact ⟨L ++ B, rfl⟩
  have lB : (A.map j).length = A.length := List.length_map _
  have hdl : (A ++ (A.map j ++ [c])).dropLast = A ++ A.map j := by
    rw [← List.append_assoc, List.dropLast_concat]
  have htake : (A ++ (A.map j ++ [c])).take A.length = A := by simp
  have hdrop : (A ++ (A.map j ++ [c])).drop A.length = A.map j ++ [c] := by simp
  have hdrop2 : (A ++ (A.map j ++ [c])).drop (2 * A.length) = [c] := by
    rw [two_mul, ← List.drop_drop, hdrop]
    simp
  have below_c : ∀ x ∈ A ++ A.map j, x < c := fun x hx =>
    (pair_lt J hd inc lt x hx).trans_le hc
  have shape : Shape (A ++ (A.map j ++ [c])) A.length := by
    refine ⟨?_, by omega, by simp⟩
    rw [← List.append_assoc, List.pairwise_append]
    exact ⟨inc_pair J hd inc lt, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb
      rw [hb]
      exact below_c a ha⟩
  refine ⟨by simp, ⟨shape, ?_, fun _ e => ?_⟩, ?_⟩
  · change Refl (BelowR Fct c) (A ++ (A.map j ++ [c])).dropLast c A.length
    rw [hdl]
    exact refl_gen J (c₀ := c) (List.mem_append_left _ (kappa_mem J hd inc lt))
      (pins_of fun i b hb => hb) J.mono.le_apply le_rfl
  · exfalso
    change (A ++ (A.map j ++ [c])).length = 6 at e
    simp at e
    omega
  · intro suit us req
    change ReqAt (A ++ (A.map j ++ [c])) A.length us at req
    change ∃ ys, Answer (BelowR Fct c) (A ++ (A.map j ++ [c])) A.length us ys ∧
      (fList (A ++ (A.map j ++ [c])) us ys A.length, A.length + us.length) ∈ G
    obtain ⟨une, uinc, upos⟩ := req
    rw [htake, hdrop] at upos
    have uA : ∀ u ∈ us, ∀ a ∈ A, a < u := fun u hu a ha => (upos u hu).1 a ha
    have uj : ∀ u ∈ us, u < j κ := fun u hu =>
      (upos u hu).2 (j κ) (List.mem_append_left _ (List.mem_map_of_mem (kappa_mem J hd inc lt)))
    -- the extended list
    have ext : ∀ t : List Ω, (∀ u ∈ t, u ∈ us) → t.Pairwise (· < ·) →
        (A ++ t).head? = some κ ∧ (A ++ t).Pairwise (· < ·) ∧ ∀ a ∈ A ++ t, a < j κ := by
      intro t sub tinc
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil]
        · exact hd
        · intro h
          rw [h] at hd
          simp at hd
      · rw [List.pairwise_append]
        exact ⟨inc, tinc, fun a ha u hu => uA u (sub u hu) a ha⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact lt a h
        · exact uj a (sub a h)
    refine ⟨us.map j, (answer_iff _ _ _ _ _).mpr ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      exact uinc.imp fun h => J.mono h
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [hdl, hdrop2]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact (lt x h).trans_le (J.mono.monotone
            ((kappa_le J hd inc lt x h).trans (uA u hu x h).le))
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
          exact J.mono (uA u hu a ha)
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact (J.mono (uj u hu)).trans_le hc
    · intro k hk
      obtain ⟨hd₂, inc₂, lt₂⟩ := ext (us.take (k + 1))
        (fun u hu => List.mem_of_mem_take hu) (uinc.sublist (List.take_sublist _ _))
      have len₂ : (A ++ us.take (k + 1)).length = A.length + k + 1 := by
        rw [List.length_append, List.length_take]
        omega
      have f := double_even J K keep hd₂ inc₂ lt₂ (more _)
      have e : kList (A ++ (A.map j ++ [c])) us (us.map j) A.length k =
          (A ++ us.take (k + 1)) ++ (A ++ us.take (k + 1)).map j := by
        rw [kList, htake, hdrop, List.dropLast_concat, List.map_append, List.map_take]
        simp only [List.append_assoc]
      rw [e, ← len₂]
      refine ⟨f, fun d hd' => ?_⟩
      exact (pair_lt J hd₂ inc₂ lt₂ d (List.mem_of_getLast? hd')).trans_le hc
    · obtain ⟨hd₃, inc₃, lt₃⟩ := ext us (fun u hu => hu) uinc
      refine ⟨A ++ us, hd₃, inc₃, lt₃, more us, ?_⟩
      have e : fList (A ++ (A.map j ++ [c])) us (us.map j) A.length =
          (A ++ us) ++ ((A ++ us).map j ++ [c]) := by
        rw [fList, htake, hdrop, hdrop2, List.dropLast_concat, List.map_append]
        simp only [List.append_assoc]

      rw [e, List.length_append]
#print axioms double_complete

theorem mover_square (K : MoverI k κ) : MoverI (k ∘ k) κ := by
  classical
  refine ⟨K.mono.comp K.mono, fun a ha => by simp [K.fix a ha],
    K.moves.trans (K.mono K.moves), ?_⟩
  intro c F low
  obtain ⟨h, hm, hi, hl, hf⟩ := K.back (k c) F low
  have mem : ∀ x ∈ F, h x ∈ F.image h := fun x hx => Finset.mem_image_of_mem h hx
  obtain ⟨g, gm, gi, gl, gf⟩ := K.back c (F.image h) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hl p hp)
  refine ⟨g ∘ h, fun p hp q hq e => gm _ (mem p hp) _ (mem q hq) (hm p hp q hq e),
    ?_, fun p hp => gl _ (mem p hp), ?_⟩
  · intro a ha
    have e := hi (k a) ha
    change g (h (k (k a))) = a
    rw [e]
    exact gi a (e ▸ mem (k (k a)) ha)
  · intro ys m f sub
    rw [← List.map_map]
    refine gf _ _ (hf _ _ f sub) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mem x (sub x hx)
open TriplesMeasureSeeds JointPins
theorem square_instance {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (M : NormalMeasure Λ)
    (c : IterUlt M) (hc : seed (M := M) 4 ≤ c)
    (A : List (IterUlt M)) (inc : A.Pairwise (· < ·))
    (lt : ∀ x ∈ A, x < seed (M := M) 2)
    (pref : ∃ L, A = seed (M := M) 0 :: seed (M := M) 1 :: L) :
    Fact (A ++ (A.map (up M ∘ up M) ++ [c])) A.length := by
  have K := up_moverI M
  have es (i : ℕ) : up M (seed (M := M) i) = seed (M := M) (i+1) := shift_seed M _ succ_strict i
  refine double_complete (mover_square K) K ?_ ?_ _ ?_ inc ?_ ?_
  · intro xs l f
    rw [← List.map_map]
    exact (CompletionLos.fact_shift succ_strict _ _).mpr ((CompletionLos.fact_shift succ_strict _ _).mpr f)
  · simpa only [Function.comp_apply, es] using hc
  · obtain ⟨L,rfl⟩ := pref
    rfl
  · simpa only [Function.comp_apply, es] using lt
  · rwa [es]
#print axioms square_instance
end LogicUnity.CrossRepo.ImageMover

namespace Review
variable {X : Type*} [LinearOrder X]
theorem gap {s : ℕ → X} (hs : StrictMono s) {j k r : X → X}
    (hj : ∀ n, j (s n) = s (n+1)) (hk : k (s 0) = s 0)
    (square : ∀ x, k (j x) = j (j x)) (hr : StrictMono r)
    (square' : ∀ x, r (k x) = k (j x)) :
    s 2 < r (s 1) ∧ r (s 1) < s 3 ∧ r (s 1) ∉ Set.range s := by
  have h1 : k (s 1) = s 2 := by simpa only [hj] using square (s 0)
  have h2 : k (s 2) = s 3 := by simpa only [hj] using square (s 1)
  have r0 : r (s 0) = s 2 := by rw [← hk, square', hj, h1]
  have r2 : r (s 2) = s 3 := by rw [← h1, square', hj, h2]
  have lo : s 2 < r (s 1) := r0 ▸ hr (hs (show 0 < 1 by decide))
  have hi : r (s 1) < s 3 := r2 ▸ hr (hs (show 1 < 2 by decide))
  refine ⟨lo, hi, ?_⟩
  rintro ⟨i, he⟩
  rw [← he] at lo hi
  have := hs.lt_iff_lt.mp lo
  have := hs.lt_iff_lt.mp hi
  omega
#print axioms gap
end Review

namespace LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCertificates.CleanRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder
open RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8
open Ordinal

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
theorem first_copy (reg : OmegaRegular Ω) (F : Finset Ω) : ∃ h : Ω → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ p ∈ F, h p < (iterCore reg 1).1) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v) := by
    classical
    let a := (iterCore reg 1).1
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, fun _ _ _ h _ => h⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
      let e : Fin (k + 1) ↪o Ω := F.orderEmbOfFin hk
      have memF (i : Fin (k + 1)) : e i ∈ F := Finset.orderEmbOfFin_mem F hk i
      have surjF : ∀ p ∈ F, ∃ i : Fin (k + 1), e i = p := by
        intro p hp
        have hmem : p ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hp
        exact hmem
      let D : PosDemand (k + 1) :=
        Finset.univ.filter (fun r : RowReq (k + 1) =>
          E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
            (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
      have realE : Realizes D e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
      obtain ⟨t, ht⟩ := exists_leastTop ⟨e, realE⟩
      have ta : t < a := by
        change t ∈ Set.Iio (iterCore reg 1).1
        rw [Iio_iterCore_one_eq_leastTops reg]
        exact Set.mem_iUnion.mpr ⟨⟨k,D⟩,t,ht,le_rfl⟩
      obtain ⟨w, hw, hwt⟩ := ht.1
      have w_lt_a (i : Fin (k + 1)) : w i < a := by
        rcases (Fin.le_last i).eq_or_lt with rfl | hlt
        · rwa [hwt]
        · exact (hw.1 hlt).trans (hwt ▸ ta)
      let h : Ω → Ω := fun p => if hp : p ∈ F then w (surjF p hp).choose else p
      have he (i : Fin (k + 1)) : h (e i) = w i := by
        have hp : e i ∈ F := memF i
        simp only [h, dif_pos hp]
        have eq := (surjF (e i) hp).choose_spec
        rw [e.injective eq]
      refine ⟨h, ?_, ?_, ?_⟩
      · intro p hp q hq pq
        obtain ⟨i, rfl⟩ := surjF p hp
        obtain ⟨j, rfl⟩ := surjF q hq
        rw [he i, he j]
        exact hw.1 (e.strictMono.lt_iff_lt.mp pq)
      · intro p hp
        obtain ⟨i, rfl⟩ := surjF p hp
        rw [he i]
        exact w_lt_a i
      · intro m u v hE inF
        have mk : m < k + 1 := by
          let g : Fin (m + 1) → Fin (k + 1) := fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
          have ginj : Function.Injective g := by
            intro i j hij
            have eq1 := (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
            have eq2 := (surjF (u j.1) (inF j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
            have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
            by_contra hne'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
            · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
            · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
          have hcard := Fintype.card_le_of_injective g ginj
          simpa using hcard
        let φ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
        let ψ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (v i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).2).choose
        have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
          (surjF (u i) (inF i hi).1).choose_spec
        have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
          (surjF (v i) (inF i hi).2).choose_spec
        let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
        have hr : r ∈ D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
        have hEw := hw.2 r hr
        refine hEw.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eφ i hi, he]
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eψ i hi, he]
theorem first_cert (reg : OmegaRegular Ω) {P : Pat} (v : Valid P)
    {θ : ℕ → Ω} (c : ReflectionCertificates.CleanRows.Cert (system Ω) P θ) :
    ∃ θ' : ℕ → Ω, ReflectionCertificates.CleanRows.Cert (system Ω) P θ' ∧
      ∀ i ≤ P.length + 1, θ' i < (iterCore reg 1).1 := by
  classical
  let F : Finset Ω := (Finset.range (P.length + 2)).image θ
  have inF (i) (hi : i ≤ P.length + 1) : θ i ∈ F :=
    Finset.mem_image_of_mem θ (Finset.mem_range.mpr (by omega))
  obtain ⟨h, mono, bound, keep⟩ := first_copy reg F
  refine ⟨h ∘ θ, ⟨fun i j ij hj => mono _ (inF i (by omega)) _ (inF j hj) (c.mono i j ij hj), ?_⟩,
    fun i hi => bound _ (inF i hi)⟩
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows k hk
  have ent (x) (hx : x ∈ P[k].1) : θ x ∈ F := inF x (by have := row.entry_le hx; omega)
  obtain ⟨main, ptr⟩ := c.rows _ hr
  refine ⟨fun three => ?_, fun p i j eq => ?_⟩
  · have := act_map keep (main three) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact ent x hx
    rwa [List.map_map] at this
  · have mem (x) (hx : x ∈ [p, i, j]) : θ x ∈ F :=
      ent x (by rw [eq]; exact List.mem_append_right [0, 1, 2] hx)
    exact act_map keep (ptr p i j eq) fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      exacts [mem p (by simp), mem i (by simp), mem j (by simp)]

theorem clean_rank_first {P : Pat} (v : Valid P) (cl : Clean P)
    (cert : ∃ θ, Cert (system Ordinal.{0}) P θ) :
    ∃ α, HasRankRaw P α ∧ α < (iterCore ordinal_omegaRegular 1).1 := by
  obtain ⟨θ, c⟩ := cert
  obtain ⟨θ', c', hlt⟩ := first_cert ordinal_omegaRegular v c
  obtain ⟨α, hα⟩ := clean_ranked_of_cert (system Ordinal.{0}) v cl c'
  exact ⟨α, hα, (hasRankRaw_le_cert_top hα v cl c').trans_lt (hlt (P.length + 1) le_rfl)⟩
#print axioms clean_rank_first
end LogicUnity.CrossRepo.JointPinsCoreLocation

namespace LogicUnity.CrossRepo.ImageCore
open SubtleOmega
local notation "Fct" => SubtleOmega.Fact
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
theorem cert_below_cover {a b : Ω} (core : Covers b a) {P : Pat} {θ : ℕ → Ω}
    (c : Cert (imageSystem Ω).toSys P θ) :
    ∃ θ' : ℕ → Ω, Cert (imageSystem Ω).toSys P θ' ∧ ∀ i, θ' i < a := by
  classical
  let I : List ℕ := List.range (P.length + 2) ++ P.flatMap (·.1)
  let F : Finset Ω := (I.map θ).toFinset
  obtain ⟨h, ch, lt⟩ := core F
  have mem : ∀ i ∈ I, θ i ∈ F := fun i hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  have inI : ∀ i, i ≤ P.length + 1 → i ∈ I := fun i hi =>
    List.mem_append_left _ (List.mem_range.mpr (by omega))
  refine ⟨fun i => if i ∈ I then h (θ i) else h (θ 0), ⟨?_, ?_⟩, ?_⟩
  · intro i j ij jtop
    have hi : i ∈ I := inI i (by omega)
    have hj : j ∈ I := inI j jtop
    simp only [if_pos hi, if_pos hj]
    exact ch.1 _ (mem i hi) _ (mem j hj) (c.mono i j ij jtop)
  · intro r hr
    have sub : ∀ i ∈ r.1, i ∈ I := fun i hi =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hi⟩)
    have e : r.1.map (fun i => if i ∈ I then h (θ i) else h (θ 0)) = (r.1.map θ).map h := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => by simp only [if_pos (sub i hi), Function.comp]
    change Fct (r.1.map fun i => if i ∈ I then h (θ i) else h (θ 0)) r.2
    rw [e]
    exact (ch.2.2 (r.1.map θ) r.2 (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact mem i (sub i hi))).mp (c.rows r hr)
  · intro i
    by_cases hi : i ∈ I
    · simp only [if_pos hi]
      exact lt _ (mem i hi)
    · simp only [if_neg hi]
      exact lt _ (mem 0 (inI 0 (by omega)))

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed ReflectionCertificates ReflectionCompletion
theorem rank_first {P : Pat} (v : Valid P)
    {θ : ℕ → Ordinal.{0}} (cert : Cert (imageSystem Ordinal.{0}).toSys P θ) :
    ∃ α, HasRankRaw P α ∧ α < ImageCore.next (0 : Ordinal.{0}) := by
  have z : (Set.Iio (0 : Ordinal.{0})).Countable := by simp
  obtain ⟨θ',c',lt⟩ := cert_below_cover (next_spec reg_ordinal z).2.1 cert
  obtain ⟨α,hr⟩ := ranked_of_imageCert (imageSystem Ordinal.{0}) v c'
  exact ⟨α,hr,(hasRankRaw_le_top _ (imageSystem Ordinal.{0}).chainImage hr v c').trans_lt (lt _)⟩
#print axioms rank_first
end LogicUnity.CrossRepo.ImageCore

namespace LogicUnity.CrossRepo.MeasureDependentMitchell
open SubtleOmega
variable {Ω : Type*} [LinearOrder Ω]
def D : ℕ → Set Ω
  | 0 => Set.univ
  | n+1 => {x | ∃ N : NormalMeasure (Set.Iio x), restrictTo (D n) x ∈ N.U}
def depth : ℕ → NormalMeasure Ω → Prop
  | 0, _ => True
  | n+1, U => ∃ W, MitchellLT W U ∧ depth n W
theorem finite_depth (n : ℕ) (U : NormalMeasure Ω) : D n ∈ U.U ↔ depth n U := by
  induction n generalizing U with
  | zero => exact iff_of_true Filter.univ_mem trivial
  | succ n ih =>
    constructor
    · intro h
      let w : DepMeasureName Ω := ⟨D (n+1), fun _ hx => Classical.choose hx⟩
      refine ⟨decodeMeasure U w h, decodeMeasure_mitchellLT U w h, (ih _).mp ?_⟩
      rw [mem_decodeMeasure_iff]
      exact Filter.mem_of_superset h fun x hx => ⟨hx, Classical.choose_spec hx⟩
    · rintro ⟨W, ⟨w, _, rep⟩, hw⟩
      exact Filter.mem_of_superset ((rep _).mp ((ih W).mpr hw))
        fun x hx => ⟨w.localM x hx.1, hx.2⟩
#print axioms finite_depth
end LogicUnity.CrossRepo.MeasureDependentMitchell
```

</details>
