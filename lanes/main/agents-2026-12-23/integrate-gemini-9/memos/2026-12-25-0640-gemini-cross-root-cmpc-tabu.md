# Row 17 (`CROSS-ROOT`): `cmpC` and `Wide.cmpJ` on `tabU` (Mixed Pairs and Gap Silence)

**Module**: `LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootCmpCTabU.lean`, 683 lines, `lean -j2` exit `0`) [Lean].

## Main Lean Statements (All Hypotheses Included)

```lean
def CoversBands (A : ℕ → Pat) : Prop :=
  ∀ a : O, ε_ a < height εF → (ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a) → Cl A (ε_ a)

def AvoidsGap (A : ℕ → Pat) : Prop :=
  ∀ k a, Block (A k) (ε_ a) → ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a

-- General cover law & tabU mixed-pair completeness
theorem tabU_coversBands : CoversBands tabU
theorem ordP_sub_namedC_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P : Pat} (h : OrdP P) : NamedC A P
theorem cmpC_mixed_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P Q : Pat} (hP : HasT P) (hQ : HasN A Q) :
    ∃ f, (cmpC A f P Q).isSome = true
theorem cmpC_iff_hasN_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P Q : Pat} :
    (∃ f, (cmpC A f P Q).isSome = true) ↔ HasN A P ∧ HasN A Q
theorem ordP_sub_namedC_tabU {P : Pat} (h : OrdP P) : NamedC tabU P
theorem cmpC_tabU_mixed {P Q : Pat} (hP : HasT P) (hQ : HasN tabU Q) :
    ∃ f, (cmpC tabU f P Q).isSome = true
theorem cmpC_tabU_iff_hasN {P Q : Pat} :
    (∃ f, (cmpC tabU f P Q).isSome = true) ↔ HasN tabU P ∧ HasN tabU Q

-- General gap law & silence of cmpC tabU / Wide.cmpJ tabU on badC
theorem cl_gap_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    {x : O} (hi : x < coreBound) (c : Cl A x) : x < ε_ (ε₀)
theorem badC_not_hasN_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A) :
    ¬ HasN A badC
theorem cmpC_none_badC_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    (f : ℕ) (Q : Pat) : cmpC A f badC Q = none ∧ cmpC A f Q badC = none
theorem cmpJ_none_badC_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    (f : ℕ) (Q : Pat) : Wide.cmpJ A f badC Q = none ∧ Wide.cmpJ A f Q badC = none
theorem tabU_avoids_gap : AvoidsGap tabU
theorem badC_not_hasN_tabU : ¬ HasN tabU badC
theorem cmpC_tabU_none_badC (f : ℕ) (Q : Pat) :
    cmpC tabU f badC Q = none ∧ cmpC tabU f Q badC = none
theorem cmpJ_tabU_none_badC (f : ℕ) (Q : Pat) :
    Wide.cmpJ tabU f badC Q = none ∧ Wide.cmpJ tabU f Q badC = none
theorem not_compareC_tabU :
    ¬ ∀ P Q, OrdC P → OrdC Q → ∃ f, (cmpC tabU f P Q).isSome = true
theorem not_compareA_tabU :
    ¬ ∀ P Q, Wide.OrdA P → Wide.OrdA Q → ∃ f, (Wide.cmpJ tabU f P Q).isSome = true

-- Equal-rank mixed-pair criterion (general A and tabS)
theorem cmpC_mixed_same_rank {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P Q : Pat} {x : O}
    (hPT : HasT P) (hPN : ¬ HasN A P) (hQN : HasN A Q) (hQT : ¬ HasT Q)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q x) :
    (∃ f, (cmpC A f P Q).isSome = true) ↔ ∃ R, OrdP R ∧ HasN A R ∧ HasRankRaw R x
theorem cmpC_tabS_mixed_same_rank {P Q : Pat} {x : O}
    (hPT : HasT P) (hPN : ¬ HasN tabS P) (hQN : HasN tabS Q) (hQT : ¬ HasT Q)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q x) :
    (∃ f, (cmpC tabS f P Q).isSome = true) ↔ ∃ R, OrdP R ∧ HasN tabS R ∧ HasRankRaw R x
```

## Scope Verdict

This **settles the chosen narrow question** for `tabU` and any `AtomsOk epsStep A` satisfying `CoversBands A` and `AvoidsGap A` — answering **YES** on `cmpC tabU` mixed pairs (in fact `OrdP ⊆ NamedC tabU`, so no term-only `HasT` tape exists for `tabU` and `cmpC tabU` answers iff `HasN tabU P ∧ HasN tabU Q`) and **NO** on `CompareC` / `CompareA` for `tabU` (both `cmpC tabU` and `Wide.cmpJ tabU` return `none` on `(badC, Q)` and `(Q, badC)`) — while settling **only part** of Row 17 (`CROSS-ROOT`) as a whole [Lean].

## What Is Still Open

1. **`cmpC tabS` on mixed pairs** (`N:check-compare-gap` §1.3): `tabS` does not satisfy `CoversBands tabS` because `tabS` only seeds `ε_(ε₀ + 1)` and above (omitting `< ε_(ε₀)` and `[coreBound, ε_(ε₀ + 1))`) [source]. Whether there exists a silent mixed pair `(P, Q)` in `OrdC` with `HasT P`, `¬ HasN tabS P`, `HasN tabS Q`, `¬ HasT Q` remains open; `cmpC_tabS_mixed_same_rank` reduces the equal-rank case to whether `x` is realized by an `OrdP` tape that also has `HasN tabS` [Lean].
2. **Existence of an `AtomsOk epsStep A` table bridging the gap `[ε_(ε₀), coreBound)`**: `NamesC` and `NamesA` remain open; by `badC_not_hasN_of_avoid`, any table witnessing `HasN A badC` (or `CompareC`/`CompareA` on `badC`) must place at least one atom block inside `[ε_(ε₀), coreBound)` [Lean].
3. **Wider Row 17 (`CROSS-ROOT`) questions**: `NamesJ`, `CompareJ`, and the non-`badC` obstructions in `N:check-compare-gap` remain open [source].

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.ordP_sub_namedC_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_mixed_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_iff_hasN_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.ordP_sub_namedC_tabU' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.no_term_only_tabU' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_iff_hasN' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cl_gap_of_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.badC_not_hasN_of_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_none_badC_of_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpJ_none_badC_of_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.tabU_avoids_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.badC_not_hasN_tabU' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_none_badC' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpJ_tabU_none_badC' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.not_compareC_tabU' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.not_compareA_tabU' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabS_mixed_same_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Mechanism & Context

- **General Cover Law (`ordP_sub_namedC_of_cover`)**: Every `OrdP` tape `P` has `HasT P` (`hasT_of_ordP`) and therefore a valid term description `t` with rank `< height εF`. By `TreeBase` (`descT_class`) and structural induction on `t`, every epsilon-node of `t` lies either below `ε_(ε₀)` or in `[coreBound, height εF)` (never inside the gap `[ε_(ε₀), coreBound)`), so `CoversBands A` puts `rank P` in `Cl A` and hence `NamedC A P` (`HasN A P`) [Lean].
- **Why `tabU` satisfies `CoversBands tabU` and `AvoidsGap tabU`**: For `a : O` with `ε_ a < height εF`, if `ε_ a < ε_(ε₀)` then `a < ε₀` is built by `tabU`'s lower-band atoms (from `0` up via `ω`-powers and `+`, matching `tabU`'s construction below `ε_(ε₀)`); if `coreBound ≤ ε_ a`, `tabU`'s upper-band atoms cover `[coreBound, height εF)` [Lean]. Conversely, every atom `tabU k` has its `Block` ordinal outside `[ε_(ε₀), coreBound)`, giving `AvoidsGap tabU` [Lean].
- **General Gap Law (`cl_gap_of_avoid`, `badC_not_hasN_of_avoid`)**: Under `AvoidsGap A`, closure `Cl A` is closed under `+` and `ω^` on `< ε_(ε₀)` (since `ε_(ε₀)` is an epsilon number, hence additively and `ω^`-indecomposable) and never introduces a value in `[ε_(ε₀), coreBound)` via `Block` [Lean]. Since `badC` has `HasRankRaw badC x` with `ε_(ε₀) ≤ x < coreBound` (`badC_rank`), `badC` cannot have `HasN A badC` (nor `HasT badC`, since `OrdP` avoids the gap), forcing both `cmpC A f badC Q = none` and `Wide.cmpJ A f badC Q = none` (and symmetric arguments) [Lean].
- **Relation to abandoned draft `GeminiCrossRootCmpCMixed.lean`** (`N:integrate-gemini-6`): That earlier draft failed to compile and only aimed at `cmpC_of_mid` / `cmpC_tabS_mixed_same_rank` [source]. `GeminiCrossRootCmpCTabU.lean` fixes and proves both cleanly in Section 3, and proves the full `tabU` mixed-pair and gap-silence laws in Sections 1–2 [Lean].
