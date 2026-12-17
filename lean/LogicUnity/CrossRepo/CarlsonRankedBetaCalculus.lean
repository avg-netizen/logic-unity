import LogicUnity.CrossRepo.RnGammaZero
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge

/-!
# Carlson (2006) Ranked β-Calculi I: Framework — Pseudoderivability, Inversion,
# Direct Sums, Ranked Products `C ⊗ W`, and Predicative Veblen Cut Elimination

Formalizes unconditionally in Lean 4 (zero `sorry`, zero `native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]`) the proof-theoretic framework of
Timothy J. Carlson, *Ranked β-Calculi I: Framework* (2006, §§2, 5, 8, 11, 12),
advancing Component 10 of the I-1 programme (`I1-FRONTIER.md`, `I1-PROGRAMME.md`):

1. **§2 General Rule Systems, Derivations, Pseudoderivations, Derivatives & Inversion:**
   - `RuleSystem`, `Phi`, `Closed`, `Deriv` (`X' = Φ_C(X) ∩ X`), `Derivable` (least fixed
     point), `PseudoderivableSet` (greatest fixed point).
   - **Lemmas 2.1, 2.2, 2.3:** coinductive characterization `s ∈ PseudoderivableSet C ↔
     ∃ X, Deriv C X = X ∧ s ∈ X` and closure/maximality of `Deriv`.
   - **Lemma 2.4:** inversion (`Inverts C1 C2 C`) characterizes preservation of closure under
     `Deriv`; if `C*` inverts with `C`, `PseudoderivableSet C` is closed under `C*`.
   - **Waiting-Rule Counterexample:** `WaitRules S` inverts with every `C`, yet
     `PseudoderivableSet (C ∪ WaitRules S) = Set.univ` (in contrast with `DerivableSet`).
   - **Well-Foundedness & Ranked Products `C ⊗ W`:** `WellFounded (ImmediateDesc C) →
     PseudoderivableSet C = DerivableSet C`, and `WellFounded lt → WellFounded (ImmediateDesc
     (RankedProd C lt))`, instantiated for `Ordinal`, `R1Calculator`'s `ONote` (below `ε₀`),
     and `TransfiniteVeblenCode` (below `L(1)` via `orderIsoL1`).
2. **§11 Families of Calculi (`DirectSum`) & Lemma 11.1:**
   - Exact rule characterization, closure equivalence, slice derivative, and equivalence of
     pseudoderivability and derivability for `⊕_{k∈K} C_k`.
3. **§§5 & 8 Infinitary Propositional Calculus `C_Σ`:**
   - Countable infinitary propositional formulas `IFormula` with De Morgan negation and
     ordinal rank (`rank_neg`, `rank_lt_conj`, `rank_lt_disj`).
   - **Lemma 5.1 (`WEAK`)**, **Lemma 5.2 (`⋀-INV`)**, **Lemma 8.1 (Rank Monotonicity)**,
     and **Lemma 8.3 (Cut Reduction)** (`⊢^{α₁}_Σ Γ, ∼A` and `⊢^{α₂}_Σ Γ, A` imply
     `⊢^{α₁ + α₂}_Σ Γ` for atomic, negated atomic, or `⋁`-formulas with subformulas in `Σ`).
4. **§12 Abstract Predicative Elimination (Lemma 12.1) & Full Veblen Cut Elimination:**
   - **Lemma 12.1 (`abstract_elim_deriv_closed`):** for any continuous increasing hierarchy
     `C_ξ` with `WaitRules ⊆ C 0` and finite-premise rules outside `C 0`, if `X` is closed
     under `C^∞`, single-step reduction `(RED)`, and `(ELIM)` (`(ξ + ω^ρ, α) ↦ (ξ, φ(ρ, α))`),
     then `Deriv C^∞ X` is closed under `(ELIM)`.
   - **Main Theorem (`cut_elimination_veblen`):** for all ordinals `ξ, ρ, α` and sequent `Γ`,
     `Derivable (CInfOrd (Σ_(ξ + ω ^ ρ))) (Γ, α) → Derivable (CInfOrd (Σ_ξ)) (Γ, veblen ρ α)`.
   - **Corollaries:** single-step `ω^α`, finite-cut tower `ω↑↑n(α)`, cut-free consistency
     `¬ Derivable (CInfOrd ∅) (∅, α)`, and full transfinite-cut consistency
     `¬ Derivable (CInfOrd (Σ_ξ)) (∅, α)`, plus `R1Calculator` `by decide` checks below `ε₀`.
-/

namespace LogicUnity.CrossRepo.CarlsonRankedBetaCalculus

open Classical Ordinal
open Order (IsSuccLimit)
open OriginalProblems.Patterns (Ord)
open LogicUnity.CrossRepo.RnGammaZero (veblen_pos_all omega0_opow_veblen_of_pos)
open R1Calculator
open scoped Ordinal

/-! ## Section 1: Carlson (2006) §2 — Rule Systems, Derivations, Pseudoderivations & Inversion -/

section GeneralRuleSystems

variable {S : Type*}

/-- A rule over `S` consists of a set of premises `P ⊆ S` and a conclusion `c ∈ S`. -/
abbrev Rule (S : Type*) := Set S × S

/-- A rule system over `S` is a set of rules. -/
abbrev RuleSystem (S : Type*) := Set (Rule S)

/-- An element `s ∈ S` is an axiom of `C` if `(∅, s) ∈ C`. -/
def IsAxiom (C : RuleSystem S) (s : S) : Prop := (∅, s) ∈ C

/-- The monotone consequence operator `Φ_C(X)`. -/
def Phi (C : RuleSystem S) (X : Set S) : Set S :=
  {s | ∃ P, (P, s) ∈ C ∧ P ⊆ X}

/-- `X` is closed under `C` iff `Φ_C(X) ⊆ X`. -/
def Closed (C : RuleSystem S) (X : Set S) : Prop :=
  Phi C X ⊆ X

/-- The derivative `X' = Φ_C(X) ∩ X` with respect to `C`. -/
def Deriv (C : RuleSystem S) (X : Set S) : Set S :=
  Phi C X ∩ X

/-- Well-founded derivability in `C` (least fixed point of `Φ_C`). -/
inductive Derivable (C : RuleSystem S) : S → Prop
  | step {P : Set S} {s : S} : (P, s) ∈ C → (∀ p ∈ P, Derivable C p) → Derivable C s

/-- The set of elements derivable in `C`. -/
def DerivableSet (C : RuleSystem S) : Set S :=
  {s | Derivable C s}

/-- The set of elements pseudoderivable in `C` (greatest fixed point of `Φ_C`). -/
def PseudoderivableSet (C : RuleSystem S) : Set S :=
  ⋃₀ {X : Set S | X ⊆ Phi C X}

theorem phi_mono (C : RuleSystem S) {X Y : Set S} (h : X ⊆ Y) : Phi C X ⊆ Phi C Y := by
  rintro s ⟨P, hR, hP⟩
  exact ⟨P, hR, hP.trans h⟩

theorem deriv_mono (C : RuleSystem S) {X Y : Set S} (h : X ⊆ Y) : Deriv C X ⊆ Deriv C Y :=
  Set.inter_subset_inter (phi_mono C h) h

theorem deriv_subset (C : RuleSystem S) (X : Set S) : Deriv C X ⊆ X :=
  Set.inter_subset_right

theorem deriv_eq_self_iff (C : RuleSystem S) (X : Set S) : Deriv C X = X ↔ X ⊆ Phi C X := by
  constructor
  · intro h
    have h' : Deriv C X ⊆ Phi C X := Set.inter_subset_left
    rwa [h] at h'
  · intro h
    exact Set.inter_eq_right.mpr h

theorem axiom_mem_deriv {C : RuleSystem S} {X : Set S} {s : S}
    (hax : IsAxiom C s) (hs : s ∈ X) : s ∈ Deriv C X :=
  ⟨⟨∅, hax, Set.empty_subset X⟩, hs⟩

theorem derivable_closed (C : RuleSystem S) : Closed C (DerivableSet C) := by
  rintro s ⟨P, hR, hP⟩
  exact Derivable.step hR (fun p hp => hP hp)

theorem derivableSet_subset_of_closed {C : RuleSystem S} {X : Set S} (hX : Closed C X) :
    DerivableSet C ⊆ X := by
  intro s hs
  induction hs with
  | step hR _ ih => exact hX ⟨_, hR, fun p hp => ih p hp⟩

theorem phi_derivableSet (C : RuleSystem S) : Phi C (DerivableSet C) = DerivableSet C := by
  apply Set.Subset.antisymm (derivable_closed C)
  intro s hs
  cases hs with
  | step hR hP => exact ⟨_, hR, fun p hp => hP p hp⟩

theorem derivableSet_subset_pseudoderivableSet (C : RuleSystem S) :
    DerivableSet C ⊆ PseudoderivableSet C := by
  intro s hs
  refine ⟨DerivableSet C, ?_, hs⟩
  show DerivableSet C ⊆ Phi C (DerivableSet C)
  rw [phi_derivableSet]

/-- **Carlson (2006) Lemma 2.1(2):** if every element of `X` is the conclusion of a rule in `C`
    whose premises lie in `X`, then every element of `X` is pseudoderivable in `C`. -/
theorem lemma_2_1_part2 {C : RuleSystem S} {X : Set S} (hX : X ⊆ Phi C X) :
    X ⊆ PseudoderivableSet C :=
  Set.subset_sUnion_of_mem hX

/-- **Carlson (2006) Lemma 2.2(2):** `s` is pseudoderivable in `C` iff `s ∈ X` for some
    `X` with `X' = X`. -/
theorem lemma_2_2_part2 {C : RuleSystem S} {s : S} :
    s ∈ PseudoderivableSet C ↔ ∃ X, Deriv C X = X ∧ s ∈ X := by
  constructor
  · rintro ⟨X, hX, hs⟩
    exact ⟨X, (deriv_eq_self_iff C X).mpr hX, hs⟩
  · rintro ⟨X, hX, hs⟩
    exact ⟨X, (deriv_eq_self_iff C X).mp hX, hs⟩

/-- **Carlson (2006) Lemma 2.3(1):** if `X` is closed under `C`, then `X'` is closed under `C`. -/
theorem lemma_2_3_part1 {C : RuleSystem S} {X : Set S} (hX : Closed C X) :
    Closed C (Deriv C X) := by
  rintro s ⟨P, hR, hP⟩
  have hPX : P ⊆ X := hP.trans (deriv_subset C X)
  have hsPhi : s ∈ Phi C X := ⟨P, hR, hPX⟩
  exact ⟨hsPhi, hX hsPhi⟩

/-- **Carlson (2006) Lemma 2.3(2) (general form):** if `Y ⊆ X` and `Y' = Y`, then `Y ⊆ X'`. -/
theorem lemma_2_3_part2_gen {C : RuleSystem S} {X Y : Set S}
    (hYX : Y ⊆ X) (hY : Deriv C Y = Y) : Y ⊆ Deriv C X := by
  rw [← hY]
  exact deriv_mono C hYX

/-- **Carlson (2006) Lemma 2.3(3):** if `X' = X`, then every element of `X` is pseudoderivable. -/
theorem lemma_2_3_part3 {C : RuleSystem S} {X : Set S} (hX : Deriv C X = X) :
    X ⊆ PseudoderivableSet C :=
  lemma_2_1_part2 ((deriv_eq_self_iff C X).mp hX)

/-- **Carlson (2006) Lemma 2.3(4):** `PseudoderivableSet C` is a fixed point of `Deriv C`
    (and of `Phi C`), and is the greatest set with `X' = X`. -/
theorem lemma_2_3_part4 (C : RuleSystem S) :
    Deriv C (PseudoderivableSet C) = PseudoderivableSet C ∧
    ∀ X, Deriv C X = X → X ⊆ PseudoderivableSet C := by
  refine ⟨(deriv_eq_self_iff C _).mpr ?_, fun X hX => lemma_2_3_part3 hX⟩
  rintro s ⟨X, hX, hs⟩
  exact phi_mono C (Set.subset_sUnion_of_mem hX) (hX hs)

theorem phi_pseudoderivableSet (C : RuleSystem S) :
    Phi C (PseudoderivableSet C) = PseudoderivableSet C := by
  have h4 := (lemma_2_3_part4 C).1
  apply Set.Subset.antisymm
  · intro s hs
    have hsub : insert s (PseudoderivableSet C) ⊆ Phi C (insert s (PseudoderivableSet C)) := by
      intro x hx
      rcases hx with rfl | hx
      · exact phi_mono C (Set.subset_insert _ _) hs
      · exact phi_mono C (Set.subset_insert _ _) (((deriv_eq_self_iff C _).mp h4) hx)
    exact lemma_2_1_part2 hsub (Set.mem_insert _ _)
  · exact (deriv_eq_self_iff C _).mp h4

/-- **Carlson (2006) Lemma 2.3(2):** if `X` contains all pseudoderivable elements, so does `X'`. -/
theorem lemma_2_3_part2 {C : RuleSystem S} {X : Set S} (hX : PseudoderivableSet C ⊆ X) :
    PseudoderivableSet C ⊆ Deriv C X :=
  lemma_2_3_part2_gen hX (lemma_2_3_part4 C).1

/-- Closure of `X` under a rule system `C*`: elements derivable from `X` using `C*`. -/
def Closure (Cstar : RuleSystem S) (X : Set S) : Set S :=
  DerivableSet (Cstar ∪ {R | ∃ x ∈ X, R = (∅, x)})

theorem subset_closure (Cstar : RuleSystem S) (X : Set S) : X ⊆ Closure Cstar X := by
  intro x hx
  exact Derivable.step (Or.inr ⟨x, hx, rfl⟩) (by simp)

theorem closure_closed (Cstar : RuleSystem S) (X : Set S) : Closed Cstar (Closure Cstar X) := by
  rintro s ⟨P, hR, hP⟩
  exact Derivable.step (Or.inl hR) (fun p hp => hP hp)

theorem closure_minimal {Cstar : RuleSystem S} {X Y : Set S}
    (hXY : X ⊆ Y) (hY : Closed Cstar Y) : Closure Cstar X ⊆ Y := by
  apply derivableSet_subset_of_closed
  rintro s ⟨P, hR | ⟨x, hx, hEq⟩, hP⟩
  · exact hY ⟨P, hR, hP⟩
  · cases hEq
    exact hXY hx

theorem closure_eq_self_of_closed {Cstar : RuleSystem S} {X : Set S} (hX : Closed Cstar X) :
    Closure Cstar X = X :=
  Set.Subset.antisymm (closure_minimal Set.Subset.rfl hX) (subset_closure Cstar X)

/-- Carlson's inversion condition from Lemma 2.4(1a): `C2` inverts with `C` modulo `C1`. -/
def Inverts (C1 C2 C : RuleSystem S) : Prop :=
  ∀ P s, (P, s) ∈ C2 →
    ∀ PR : S → Set S, (∀ r ∈ P, (PR r, r) ∈ C) →
      ∃ Q, (Q, s) ∈ C ∧ Q ⊆ Closure C1 ((⋃ r ∈ P, PR r) ∪ P ∪ {s})

/-- **Carlson (2006) Lemma 2.4(1):** for `C2 ⊆ C1`, `Inverts C1 C2 C` iff the `C`-derivative
    of every `C1`-closed set is `C2`-closed. -/
theorem lemma_2_4_part1 {C1 C2 C : RuleSystem S} (hsub : C2 ⊆ C1) :
    Inverts C1 C2 C ↔ ∀ X, Closed C1 X → Closed C2 (Deriv C X) := by
  constructor
  · intro hInv X hX s ⟨P, hPs, hP⟩
    have hPsubX : P ⊆ X := hP.trans (deriv_subset C X)
    have hsX : s ∈ X := hX ⟨P, hsub hPs, hPsubX⟩
    have hPR_ex : ∀ r ∈ P, ∃ PR, (PR, r) ∈ C ∧ PR ⊆ X := fun r hr => (hP hr).1
    have hPR_all : ∀ r, ∃ PR, r ∈ P → (PR, r) ∈ C ∧ PR ⊆ X := fun r => by
      by_cases hr : r ∈ P
      · obtain ⟨PR, h1, h2⟩ := hPR_ex r hr
        exact ⟨PR, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hr⟩
    choose PR hPR_rule using hPR_all
    obtain ⟨Q, hQs, hQcl⟩ := hInv P s hPs PR (fun r hr => (hPR_rule r hr).1)
    have hbase : (⋃ r ∈ P, PR r) ∪ P ∪ {s} ⊆ X := by
      intro x hx
      rcases hx with (hx | hx) | rfl
      · rcases Set.mem_iUnion₂.mp hx with ⟨r, hr, hxr⟩
        exact (hPR_rule r hr).2 hxr
      · exact hPsubX hx
      · exact hsX
    have hQX : Q ⊆ X := hQcl.trans (closure_minimal hbase hX)
    exact ⟨⟨Q, hQs, hQX⟩, hsX⟩
  · intro hCl P s hPs PR hPR
    let B : Set S := (⋃ r ∈ P, PR r) ∪ P ∪ {s}
    let X : Set S := Closure C1 B
    have hXcl : Closed C1 X := closure_closed C1 B
    have hBsub : B ⊆ X := subset_closure C1 B
    have hP_deriv : P ⊆ Deriv C X := by
      intro r hr
      refine ⟨⟨PR r, hPR r hr, ?_⟩, hBsub (Or.inl (Or.inr hr))⟩
      intro x hx
      exact hBsub (Or.inl (Or.inl (Set.mem_biUnion hr hx)))
    have hs_deriv : s ∈ Deriv C X := hCl X hXcl ⟨P, hPs, hP_deriv⟩
    exact hs_deriv.1

/-- **Carlson (2006) Lemma 2.4(2a):** if `C*` inverts with `C` and `X' = X`, then
    `(Closure C* X)' = Closure C* X`. -/
theorem lemma_2_4_part2a {Cstar C : RuleSystem S} (hInv : Inverts Cstar Cstar C)
    {X : Set S} (hX : Deriv C X = X) :
    Deriv C (Closure Cstar X) = Closure Cstar X := by
  apply Set.Subset.antisymm (deriv_subset C _)
  have h1 : X ⊆ Deriv C (Closure Cstar X) :=
    lemma_2_3_part2_gen (subset_closure Cstar X) hX
  have h2 : Closed Cstar (Deriv C (Closure Cstar X)) :=
    (lemma_2_4_part1 Set.Subset.rfl).mp hInv _ (closure_closed Cstar X)
  exact closure_minimal h1 h2

/-- **Carlson (2006) Lemma 2.4(2b):** if `C*` inverts with `C`, then `PseudoderivableSet C`
    is closed under `C*`. -/
theorem lemma_2_4_part2b {Cstar C : RuleSystem S} (hInv : Inverts Cstar Cstar C) :
    Closed Cstar (PseudoderivableSet C) := by
  have hfp := (lemma_2_3_part4 C).1
  have hcl := lemma_2_4_part2a hInv hfp
  have hsub : Closure Cstar (PseudoderivableSet C) ⊆ PseudoderivableSet C :=
    lemma_2_3_part3 hcl
  intro s hs
  exact hsub (closure_closed Cstar _ (phi_mono Cstar (subset_closure Cstar _) hs))

/-- The waiting rules `({s}, s)` on `S`. -/
def WaitRules (S : Type*) : RuleSystem S :=
  {R | ∃ s : S, R = ({s}, s)}

theorem inverts_waitRules (C : RuleSystem S) : Inverts (WaitRules S) (WaitRules S) C := by
  intro P s hPs PR hPR
  rcases hPs with ⟨t, hEq⟩
  injection hEq with hP ht
  subst hP; subst ht
  refine ⟨PR s, hPR s (Set.mem_singleton s), ?_⟩
  intro x hx
  exact subset_closure _ _ (Or.inl (Or.inl (Set.mem_biUnion (Set.mem_singleton s) hx)))

/-- **Carlson (2006) §2 waiting-rule counterexample:** every element of `S` is pseudoderivable
    in `C ∪ WaitRules S`, even when `PseudoderivableSet C = ∅`. -/
theorem pseudoderivableSet_union_waitRules (C : RuleSystem S) :
    PseudoderivableSet (C ∪ WaitRules S) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro s
  refine lemma_2_1_part2 (X := Set.univ) ?_ (Set.mem_univ s)
  intro x _
  exact ⟨{x}, Or.inr ⟨x, rfl⟩, Set.subset_univ _⟩

theorem pseudoderivableSet_empty : PseudoderivableSet (∅ : RuleSystem S) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro s ⟨X, hX, hs⟩
  obtain ⟨P, hP, _⟩ := hX hs
  exact hP

/-- Contrast for well-founded `DerivableSet`: if `DerivableSet C` is closed under `C*`,
    then `DerivableSet (C ∪ C*) = DerivableSet C`. -/
theorem derivableSet_union_eq_of_closed {C Cstar : RuleSystem S}
    (hCl : Closed Cstar (DerivableSet C)) :
    DerivableSet (C ∪ Cstar) = DerivableSet C := by
  apply Set.Subset.antisymm
  · apply derivableSet_subset_of_closed
    rintro s ⟨P, hR | hR, hP⟩
    · exact derivable_closed C ⟨P, hR, hP⟩
    · exact hCl ⟨P, hR, hP⟩
  · apply derivableSet_subset_of_closed
    rintro s ⟨P, hR, hP⟩
    exact Derivable.step (Or.inl hR) (fun p hp => hP hp)

/-- Immediate descendant relation in a rule system `C`: `a` is a premise of a rule concluding `b`. -/
def ImmediateDesc (C : RuleSystem S) (a b : S) : Prop :=
  ∃ P, (P, b) ∈ C ∧ a ∈ P

/-- **Carlson (2006) §2:** if `C` is well-founded, every pseudoderivable element is derivable. -/
theorem pseudoderivableSet_eq_derivableSet_of_wf {C : RuleSystem S}
    (hwf : WellFounded (ImmediateDesc C)) :
    PseudoderivableSet C = DerivableSet C := by
  apply Set.Subset.antisymm _ (derivableSet_subset_pseudoderivableSet C)
  intro s hs
  induction s using hwf.induction with
  | h s ih =>
    have hphi : s ∈ Phi C (PseudoderivableSet C) := by
      rw [phi_pseudoderivableSet]
      exact hs
    rcases hphi with ⟨P, hR, hP⟩
    exact Derivable.step hR (fun p hp => ih p ⟨P, hR, hp⟩ (hP hp))

/-- Carlson's ranked product `C ⊗ W`: rules `(P', (s, α))` projecting onto `(P, s) ∈ C`
    with every premise rank strictly below `α`. -/
def RankedProd (C : RuleSystem S) {W : Type*} (lt : W → W → Prop) : RuleSystem (S × W) :=
  {R | ∃ P, (P, R.2.1) ∈ C ∧ Prod.fst '' R.1 = P ∧ ∀ q ∈ R.1, lt q.2 R.2.2}

theorem wf_immediateDesc_rankedProd (C : RuleSystem S) {W : Type*} {lt : W → W → Prop}
    (hwf : WellFounded lt) : WellFounded (ImmediateDesc (RankedProd C lt)) := by
  refine Subrelation.wf (r := InvImage lt Prod.snd) ?_ (InvImage.wf Prod.snd hwf)
  rintro a b ⟨P', ⟨P, _, _, hlt⟩, ha⟩
  exact hlt a ha

theorem pseudoderivableSet_rankedProd_eq_derivableSet (C : RuleSystem S) {W : Type*}
    {lt : W → W → Prop} (hwf : WellFounded lt) :
    PseudoderivableSet (RankedProd C lt) = DerivableSet (RankedProd C lt) :=
  pseudoderivableSet_eq_derivableSet_of_wf (wf_immediateDesc_rankedProd C hwf)

/-! ### Component 10 Notation Instantiations of `C ⊗ W` -/

/-- `C ⊗ Ordinal` is always well-founded, so pseudoderivability equals derivability. -/
theorem rankedProd_ordinal_wf (C : RuleSystem S) :
    PseudoderivableSet (RankedProd C (· < · : Ordinal → Ordinal → Prop)) =
      DerivableSet (RankedProd C (· < · : Ordinal → Ordinal → Prop)) :=
  pseudoderivableSet_rankedProd_eq_derivableSet C wellFounded_lt

/-- `C ⊗ ONote` (below `ε₀`, via `R1Calculator`'s `ONote.repr`) is well-founded. -/
theorem rankedProd_onote_wf (C : RuleSystem S) :
    PseudoderivableSet (RankedProd C (fun a b : ONote => a.repr < b.repr)) =
      DerivableSet (RankedProd C (fun a b : ONote => a.repr < b.repr)) :=
  pseudoderivableSet_rankedProd_eq_derivableSet C (InvImage.wf ONote.repr wellFounded_lt)

/-- `C ⊗ TransfiniteVeblenCode` (below `L(1)`, via A-R1024 `orderIsoL1`) is well-founded. -/
theorem rankedProd_L1_wf (C : RuleSystem S) :
    PseudoderivableSet
      (RankedProd C (fun a b : {c : TransfiniteVeblenCode.Code // c.Good} =>
        TransfiniteVeblenCode.less a.1 b.1 = true)) =
    DerivableSet
      (RankedProd C (fun a b : {c : TransfiniteVeblenCode.Code // c.Good} =>
        TransfiniteVeblenCode.less a.1 b.1 = true)) := by
  apply pseudoderivableSet_rankedProd_eq_derivableSet
  have hwf : WellFounded (fun a b : {c : TransfiniteVeblenCode.Code // c.Good} =>
      TransfiniteVeblenCodeBridge.orderIsoL1 a < TransfiniteVeblenCodeBridge.orderIsoL1 b) :=
    InvImage.wf TransfiniteVeblenCodeBridge.orderIsoL1 wellFounded_lt
  refine Subrelation.wf (r := _) ?_ hwf
  intro a b hab
  exact TransfiniteVeblenCodeBridge.orderIsoL1_less.mp hab

end GeneralRuleSystems

/-! ## Section 2: Carlson (2006) §11 — Families of Calculi (`DirectSum`) -/

section FamiliesOfCalculi

variable {S K : Type*}

/-- Tag a rule `R` with index `k`: `R@k`. -/
def tagRule (k : K) (R : Rule S) : Rule (S × K) :=
  ((fun s => (s, k)) '' R.1, (R.2, k))

/-- Direct sum `⊕_{k∈K} C_k` of an indexed family of rule systems. -/
def DirectSum (C : K → RuleSystem S) : RuleSystem (S × K) :=
  {R' | ∃ k R, R ∈ C k ∧ R' = tagRule k R}

/-- Slice `(Y)_k = {x | (x, k) ∈ Y}`. -/
def slice (Y : Set (S × K)) (k : K) : Set S :=
  {x | (x, k) ∈ Y}

/-- **Carlson (2006) Lemma 11.1(1):** every rule in `⊕ C_k` with conclusion `(x, k₀)`
    has the form `R@k₀` for some `R ∈ C_{k₀}`. -/
theorem lemma_11_1_part1 (C : K → RuleSystem S) (P' : Set (S × K)) (x : S) (k₀ : K) :
    (P', (x, k₀)) ∈ DirectSum C ↔
      ∃ P, (P, x) ∈ C k₀ ∧ P' = (fun s => (s, k₀)) '' P := by
  constructor
  · rintro ⟨k, ⟨P, y⟩, hR, hEq⟩
    dsimp [tagRule] at hEq
    injection hEq with hP hy
    injection hy with hxy hk
    subst hxy; subst hk
    exact ⟨P, hR, hP⟩
  · rintro ⟨P, hR, rfl⟩
    exact ⟨k₀, (P, x), hR, rfl⟩

/-- Slice of `Phi (DirectSum C) Y` at `k` equals `Phi (C k) (slice Y k)`. -/
theorem slice_phi_directSum (C : K → RuleSystem S) (Y : Set (S × K)) (k : K) :
    slice (Phi (DirectSum C) Y) k = Phi (C k) (slice Y k) := by
  ext x
  constructor
  · rintro ⟨P', hR', hP'⟩
    rw [lemma_11_1_part1] at hR'
    rcases hR' with ⟨P, hR, rfl⟩
    exact ⟨P, hR, fun p hp => hP' ⟨p, hp, rfl⟩⟩
  · rintro ⟨P, hR, hP⟩
    refine ⟨(fun s => (s, k)) '' P, (lemma_11_1_part1 C _ x k).mpr ⟨P, hR, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hP hp

/-- Slice of `Deriv (DirectSum C) Y` at `k` equals `Deriv (C k) (slice Y k)`. -/
theorem slice_deriv_directSum (C : K → RuleSystem S) (Y : Set (S × K)) (k : K) :
    slice (Deriv (DirectSum C) Y) k = Deriv (C k) (slice Y k) := by
  ext x
  change x ∈ slice (Phi (DirectSum C) Y) k ∧ (x, k) ∈ Y ↔ _
  rw [slice_phi_directSum]
  rfl

/-- **Carlson (2006) Lemma 11.1(2):** `Y` is closed under `⊕ C_k` iff each slice `(Y)_k`
    is closed under `C_k`. -/
theorem lemma_11_1_part2 (C : K → RuleSystem S) (Y : Set (S × K)) :
    Closed (DirectSum C) Y ↔ ∀ k, Closed (C k) (slice Y k) := by
  constructor
  · intro hY k x hx
    rw [← slice_phi_directSum] at hx
    exact hY hx
  · rintro hY ⟨x, k⟩ hx
    have hx' : x ∈ slice (Phi (DirectSum C) Y) k := hx
    rw [slice_phi_directSum] at hx'
    exact hY k hx'

/-- **Carlson (2006) Lemma 11.1(3):** `(x, k₀)` is pseudoderivable in `⊕ C_k` iff
    `x` is pseudoderivable in `C_{k₀}`. -/
theorem lemma_11_1_part3 (C : K → RuleSystem S) (x : S) (k₀ : K) :
    (x, k₀) ∈ PseudoderivableSet (DirectSum C) ↔ x ∈ PseudoderivableSet (C k₀) := by
  constructor
  · intro h
    obtain ⟨Y, hY, hxY⟩ := lemma_2_2_part2.mp h
    refine lemma_2_2_part2.mpr ⟨slice Y k₀, ?_, hxY⟩
    rw [← slice_deriv_directSum, hY]
  · intro h
    obtain ⟨X, hX, hxX⟩ := lemma_2_2_part2.mp h
    let Y : Set (S × K) := {p | p.2 = k₀ ∧ p.1 ∈ X}
    refine lemma_2_2_part2.mpr ⟨Y, ?_, rfl, hxX⟩
    apply (deriv_eq_self_iff _ _).mpr
    rintro ⟨y, k⟩ ⟨hk, hyX⟩
    dsimp only at hk
    rw [hk]
    have hyPhi : y ∈ Phi (C k₀) X := ((deriv_eq_self_iff _ _).mp hX) hyX
    rcases hyPhi with ⟨P, hR, hPX⟩
    refine ⟨(fun s => (s, k₀)) '' P, (lemma_11_1_part1 C _ y k₀).mpr ⟨P, hR, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨rfl, hPX hp⟩

/-- Direct-sum equivalence also holds for well-founded `Derivable`. -/
theorem directSum_derivable_iff (C : K → RuleSystem S) (x : S) (k₀ : K) :
    Derivable (DirectSum C) (x, k₀) ↔ Derivable (C k₀) x := by
  constructor
  · intro h
    generalize hp : (x, k₀) = p at h
    induction h generalizing x k₀ with
    | step hR _ ih =>
      subst hp
      rw [lemma_11_1_part1] at hR
      rcases hR with ⟨P, hP, rfl⟩
      exact Derivable.step hP (fun q hq => ih (q, k₀) ⟨q, hq, rfl⟩ q k₀ rfl)
  · intro h
    induction h with
    | step hR _ ih =>
      exact Derivable.step ((lemma_11_1_part1 C _ _ k₀).mpr ⟨_, hR, rfl⟩)
        (by rintro _ ⟨p, hp, rfl⟩; exact ih p hp)

/-- Well-foundedness of every `C_k` implies well-foundedness of `⊕ C_k`. -/
theorem wf_directSum (C : K → RuleSystem S) (hwf : ∀ k, WellFounded (ImmediateDesc (C k))) :
    WellFounded (ImmediateDesc (DirectSum C)) := by
  constructor
  rintro ⟨x, k⟩
  induction x using (hwf k).induction with
  | h x ih =>
    constructor
    rintro ⟨y, k'⟩ ⟨P', hR', hy⟩
    rw [lemma_11_1_part1] at hR'
    rcases hR' with ⟨P, hP, rfl⟩
    rcases hy with ⟨p, hp, hEq⟩
    injection hEq with hpy hk
    subst hpy; subst hk
    exact ih p ⟨P, hP, hp⟩

end FamiliesOfCalculi

/-! ## Section 3: Carlson (2006) §§5 & 8 — Infinitary Propositional Calculus `C_Σ`,
    Weakening, `⋀`-Inversion, and Cut Reduction -/

section InfinitaryPropositional

/-- Countable infinitary propositional formulas (Tait negation-normal form). -/
inductive IFormula : Type
  | atom : ℕ → IFormula
  | negAtom : ℕ → IFormula
  | conj : (ℕ → IFormula) → IFormula
  | disj : (ℕ → IFormula) → IFormula

/-- De Morgan negation on `IFormula`. -/
def IFormula.neg : IFormula → IFormula
  | .atom n => .negAtom n
  | .negAtom n => .atom n
  | .conj f => .disj (fun i => (f i).neg)
  | .disj f => .conj (fun i => (f i).neg)

@[simp]
theorem IFormula.neg_neg : ∀ A : IFormula, A.neg.neg = A
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .conj f => by
    simp only [IFormula.neg]
    congr 1
    funext i
    exact IFormula.neg_neg (f i)
  | .disj f => by
    simp only [IFormula.neg]
    congr 1
    funext i
    exact IFormula.neg_neg (f i)

/-- Ordinal rank of an infinitary propositional formula. -/
noncomputable def IFormula.rank : IFormula → Ord
  | .atom _ => 0
  | .negAtom _ => 0
  | .conj f => ⨆ i : ℕ, (f i).rank + 1
  | .disj f => ⨆ i : ℕ, (f i).rank + 1

@[simp]
theorem IFormula.rank_neg : ∀ A : IFormula, A.neg.rank = A.rank
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .conj f => by
    simp only [IFormula.neg, IFormula.rank]
    congr 1
    funext i
    rw [IFormula.rank_neg (f i)]
  | .disj f => by
    simp only [IFormula.neg, IFormula.rank]
    congr 1
    funext i
    rw [IFormula.rank_neg (f i)]

theorem IFormula.rank_lt_conj (f : ℕ → IFormula) (i : ℕ) :
    (f i).rank < (IFormula.conj f).rank := by
  have hbdd : BddAbove (Set.range (fun j : ℕ => (f j).rank + 1)) :=
    Ordinal.bddAbove_of_small
  exact lt_of_lt_of_le (Order.lt_succ (f i).rank) (le_ciSup hbdd i)

theorem IFormula.rank_lt_disj (f : ℕ → IFormula) (i : ℕ) :
    (f i).rank < (IFormula.disj f).rank := by
  have hbdd : BddAbove (Set.range (fun j : ℕ => (f j).rank + 1)) :=
    Ordinal.bddAbove_of_small
  exact lt_of_lt_of_le (Order.lt_succ (f i).rank) (le_ciSup hbdd i)

/-- A sequent is a finite set of infinitary propositional formulas. -/
abbrev Sequent := Finset IFormula

/-- Carlson's infinitary propositional calculus `C_Sgm` (Tait-style with `WAIT` and `CUT` on `Sgm`). -/
inductive CInfRule (Sgm : Set IFormula) : Set Sequent → Sequent → Prop
  | ax {Γ : Sequent} (n : ℕ) :
      IFormula.atom n ∈ Γ → IFormula.negAtom n ∈ Γ → CInfRule Sgm ∅ Γ
  | disj {Γ : Sequent} (f : ℕ → IFormula) (i : ℕ) :
      IFormula.disj f ∈ Γ → CInfRule Sgm {insert (f i) Γ} Γ
  | conj {Γ : Sequent} (f : ℕ → IFormula) :
      IFormula.conj f ∈ Γ → CInfRule Sgm ((fun i => insert (f i) Γ) '' Set.univ) Γ
  | wait {Γ : Sequent} : CInfRule Sgm {Γ} Γ
  | cut {Γ : Sequent} (A : IFormula) :
      A ∈ Sgm → CInfRule Sgm {insert A.neg Γ, insert A Γ} Γ

/-- Rule system `C_Sgm` over `Sequent`. -/
def CInf (Sgm : Set IFormula) : RuleSystem Sequent :=
  {R | CInfRule Sgm R.1 R.2}

/-- Ranked infinitary propositional calculus `C_Sgm ⊗ Ord`. -/
def CInfOrd (Sgm : Set IFormula) : RuleSystem (Sequent × Ord) :=
  RankedProd (CInf Sgm) (· < ·)

theorem waitRules_subset_CInf (Sgm : Set IFormula) : WaitRules Sequent ⊆ CInf Sgm := by
  rintro R ⟨Γ, rfl⟩
  exact CInfRule.wait

/-- Helper to unpack a premise of a rule in `RankedProd C (· < ·)`. -/
theorem rankedProd_premise_exists {S : Type*} {C : RuleSystem S} {P' : Set (S × Ord)}
    {s : S} {α : Ord} {X : Set (S × Ord)}
    (hR : (P', (s, α)) ∈ RankedProd C (· < ·)) (hPX : P' ⊆ X) :
    ∃ P, (P, s) ∈ C ∧ ∀ p ∈ P, ∃ β < α, (p, β) ∈ X := by
  rcases hR with ⟨P, hPs, hfst, hlt⟩
  refine ⟨P, hPs, fun p hp => ?_⟩
  rw [← hfst] at hp
  rcases hp with ⟨⟨p', β⟩, hmem, hpEq⟩
  dsimp only at hpEq
  subst hpEq
  exact ⟨β, hlt _ hmem, hPX hmem⟩

/-- Helper to pack a rule in `RankedProd C (· < ·)` from witness ranks below `α`. -/
theorem mem_phi_rankedProd_of_witness {S : Type*} {C : RuleSystem S} {X : Set (S × Ord)}
    {P : Set S} {s : S} {α : Ord}
    (hPs : (P, s) ∈ C) (hW : ∀ p ∈ P, ∃ β < α, (p, β) ∈ X) :
    (s, α) ∈ Phi (RankedProd C (· < ·)) X := by
  have hall : ∀ p, ∃ β, p ∈ P → β < α ∧ (p, β) ∈ X := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨β, h1, h2⟩ := hW p hp
      exact ⟨β, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose rk hrk using hall
  refine ⟨(fun p => (p, rk p)) '' P, ⟨P, hPs, ?_, ?_⟩, ?_⟩
  · ext x
    simp
  · rintro _ ⟨p, hp, rfl⟩
    exact (hrk p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hrk p hp).2

/-- Weakening rule system `(WEAK)` on ranked sequents. -/
def WeakClosed (X : Set (Sequent × Ord)) : Prop :=
  ∀ Γ Δ α, Γ ⊆ Δ → (Γ, α) ∈ X → (Δ, α) ∈ X

/-- Conjunction-inversion closure `(⋀-INV)` on ranked sequents. -/
def ConjInvClosed (X : Set (Sequent × Ord)) : Prop :=
  ∀ Γ f i α, (insert (IFormula.conj f) Γ, α) ∈ X → (insert (f i) Γ, α) ∈ X

/-- **Carlson (2006) Lemma 5.1 (Weakening):** if `X` is closed under `(WEAK)`, then its
    `C_Sgm ⊗ Ord`-derivative `X'` is closed under `(WEAK)`. -/
theorem lemma_5_1_deriv {Sgm : Set IFormula} {X : Set (Sequent × Ord)}
    (hW : WeakClosed X) : WeakClosed (Deriv (CInfOrd Sgm) X) := by
  intro Γ Δ α hsub ⟨⟨P', hR', hPX⟩, hΓX⟩
  refine ⟨?_, hW Γ Δ α hsub hΓX⟩
  obtain ⟨P, hPs, hPrem⟩ := rankedProd_premise_exists hR' hPX
  change CInfRule Sgm P Γ at hPs
  cases hPs with
  | ax n h1 h2 =>
    exact mem_phi_rankedProd_of_witness (CInfRule.ax n (hsub h1) (hsub h2)) (by simp)
  | disj f i hf =>
    obtain ⟨β, hβα, hmem⟩ := hPrem (insert (f i) Γ) (Set.mem_singleton _)
    refine mem_phi_rankedProd_of_witness (CInfRule.disj f i (hsub hf)) ?_
    rintro _ rfl
    exact ⟨β, hβα, hW _ _ β (Finset.insert_subset_insert _ hsub) hmem⟩
  | conj f hf =>
    refine mem_phi_rankedProd_of_witness (CInfRule.conj f (hsub hf)) ?_
    rintro _ ⟨i, _, rfl⟩
    obtain ⟨β, hβα, hmem⟩ := hPrem (insert (f i) Γ) ⟨i, trivial, rfl⟩
    exact ⟨β, hβα, hW _ _ β (Finset.insert_subset_insert _ hsub) hmem⟩
  | wait =>
    obtain ⟨β, hβα, hmem⟩ := hPrem Γ (Set.mem_singleton _)
    refine mem_phi_rankedProd_of_witness CInfRule.wait ?_
    rintro _ rfl
    exact ⟨β, hβα, hW _ _ β hsub hmem⟩
  | cut A hA =>
    obtain ⟨β₁, h1, hm1⟩ := hPrem (insert A.neg Γ) (by simp)
    obtain ⟨β₂, h2, hm2⟩ := hPrem (insert A Γ) (by simp)
    refine mem_phi_rankedProd_of_witness (CInfRule.cut A hA) ?_
    rintro _ (rfl | rfl)
    · exact ⟨β₁, h1, hW _ _ β₁ (Finset.insert_subset_insert _ hsub) hm1⟩
    · exact ⟨β₂, h2, hW _ _ β₂ (Finset.insert_subset_insert _ hsub) hm2⟩

/-- **Carlson (2006) Lemma 5.2 (`⋀`-Inversion):** if `X` is closed under `(⋀-INV)`, then its
    `C_Σ ⊗ Ord`-derivative `X'` is closed under `(⋀-INV)`. -/
theorem lemma_5_2_deriv {Sgm : Set IFormula} {X : Set (Sequent × Ord)}
    (hI : ConjInvClosed X) : ConjInvClosed (Deriv (CInfOrd Sgm) X) := by
  intro Γ f i α ⟨⟨P', hR', hPX⟩, hΓX⟩
  refine ⟨?_, hI Γ f i α hΓX⟩
  obtain ⟨P, hPs, hPrem⟩ := rankedProd_premise_exists hR' hPX
  change CInfRule Sgm P (insert (IFormula.conj f) Γ) at hPs
  cases hPs with
  | ax n h1 h2 =>
    have h1' : IFormula.atom n ∈ Γ := by
      rcases Finset.mem_insert.mp h1 with hEq | hmem
      · cases hEq
      · exact hmem
    have h2' : IFormula.negAtom n ∈ Γ := by
      rcases Finset.mem_insert.mp h2 with hEq | hmem
      · cases hEq
      · exact hmem
    exact mem_phi_rankedProd_of_witness
      (CInfRule.ax n (Finset.mem_insert_of_mem h1') (Finset.mem_insert_of_mem h2')) (by simp)
  | disj g j hg =>
    have hg' : IFormula.disj g ∈ Γ := by
      rcases Finset.mem_insert.mp hg with hEq | hmem
      · cases hEq
      · exact hmem
    obtain ⟨β, hβα, hmem⟩ := hPrem (insert (g j) (insert (IFormula.conj f) Γ)) (Set.mem_singleton _)
    rw [Finset.insert_comm] at hmem
    have hinv := hI (insert (g j) Γ) f i β hmem
    rw [Finset.insert_comm] at hinv
    refine mem_phi_rankedProd_of_witness (CInfRule.disj g j (Finset.mem_insert_of_mem hg')) ?_
    rintro _ rfl
    exact ⟨β, hβα, hinv⟩
  | conj g hg =>
    rcases Finset.mem_insert.mp hg with hEq | hg'
    · injection hEq with hgf
      subst hgf
      obtain ⟨β, hβα, hmem⟩ := hPrem (insert (g i) (insert (IFormula.conj g) Γ)) ⟨i, trivial, rfl⟩
      rw [Finset.insert_comm] at hmem
      have hinv := hI (insert (g i) Γ) g i β hmem
      rw [Finset.insert_idem] at hinv
      refine mem_phi_rankedProd_of_witness CInfRule.wait ?_
      rintro _ rfl
      exact ⟨β, hβα, hinv⟩
    · refine mem_phi_rankedProd_of_witness (CInfRule.conj g (Finset.mem_insert_of_mem hg')) ?_
      rintro _ ⟨j, _, rfl⟩
      obtain ⟨β, hβα, hmem⟩ := hPrem (insert (g j) (insert (IFormula.conj f) Γ)) ⟨j, trivial, rfl⟩
      rw [Finset.insert_comm] at hmem
      have hinv := hI (insert (g j) Γ) f i β hmem
      rw [Finset.insert_comm] at hinv
      exact ⟨β, hβα, hinv⟩
  | wait =>
    obtain ⟨β, hβα, hmem⟩ := hPrem (insert (IFormula.conj f) Γ) (Set.mem_singleton _)
    refine mem_phi_rankedProd_of_witness CInfRule.wait ?_
    rintro _ rfl
    exact ⟨β, hβα, hI Γ f i β hmem⟩
  | cut A hA =>
    obtain ⟨β₁, h1, hm1⟩ := hPrem (insert A.neg (insert (IFormula.conj f) Γ)) (by simp)
    obtain ⟨β₂, h2, hm2⟩ := hPrem (insert A (insert (IFormula.conj f) Γ)) (by simp)
    rw [Finset.insert_comm] at hm1 hm2
    have hm1' := hI (insert A.neg Γ) f i β₁ hm1
    have hm2' := hI (insert A Γ) f i β₂ hm2
    rw [Finset.insert_comm] at hm1' hm2'
    refine mem_phi_rankedProd_of_witness (CInfRule.cut A hA) ?_
    rintro _ (rfl | rfl)
    · exact ⟨β₁, h1, hm1'⟩
    · exact ⟨β₂, h2, hm2'⟩

/-- **Carlson (2006) Lemma 8.1 (Rank Monotonicity):** if `(Γ, α) ∈ X'` and `(Γ, α') ∈ X`
    with `α ≤ α'`, then `(Γ, α') ∈ X'`. -/
theorem lemma_8_1_deriv {Sgm : Set IFormula} {X : Set (Sequent × Ord)}
    {Γ : Sequent} {α α' : Ord}
    (h1 : (Γ, α) ∈ Deriv (CInfOrd Sgm) X) (h2 : (Γ, α') ∈ X) (hle : α ≤ α') :
    (Γ, α') ∈ Deriv (CInfOrd Sgm) X := by
  refine ⟨?_, h2⟩
  obtain ⟨P, hPs, hPrem⟩ := rankedProd_premise_exists h1.1.choose_spec.1 h1.1.choose_spec.2
  exact mem_phi_rankedProd_of_witness hPs (fun p hp =>
    let ⟨β, hβα, hmem⟩ := hPrem p hp
    ⟨β, lt_of_lt_of_le hβα hle, hmem⟩)

/-- A formula `A` is reducible over `Sgm` (Carlson Lemma 8.3) if `A` is atomic, negated atomic,
    or a disjunction whose disjuncts all belong to `Sgm`. -/
def IsReducible (Sgm : Set IFormula) : IFormula → Prop
  | .atom _ => True
  | .negAtom _ => True
  | .conj _ => False
  | .disj f => ∀ i, f i ∈ Sgm

/-- Cut-reduction closure `CR(A)` on ranked sequents. -/
def CutRedClosed (A : IFormula) (X : Set (Sequent × Ord)) : Prop :=
  ∀ Γ α₁ α₂, (insert A.neg Γ, α₁) ∈ X → (insert A Γ, α₂) ∈ X → (Γ, α₁ + α₂) ∈ X

/-- **Carlson (2006) Lemma 8.3 (Cut Reduction):** if `A` is reducible over `Sgm` and `X` is
    closed under `(WEAK)`, `(⋀-INV)`, and `CR(A)`, then `Deriv (C_Sgm ⊗ Ord) X` is closed
    under `CR(A)`. -/
theorem lemma_8_3_deriv {Sgm : Set IFormula} {A : IFormula} (hRed : IsReducible Sgm A)
    {X : Set (Sequent × Ord)}
    (hW : WeakClosed X) (hI : ConjInvClosed X) (hCR : CutRedClosed A X) :
    CutRedClosed A (Deriv (CInfOrd Sgm) X) := by
  intro Γ α₁ α₂ h1 h2
  have hΓX : (Γ, α₁ + α₂) ∈ X := hCR Γ α₁ α₂ h1.2 h2.2
  by_cases hneg : A.neg ∈ Γ
  · have heq : insert A.neg Γ = Γ := Finset.insert_eq_of_mem hneg
    rw [heq] at h1
    exact lemma_8_1_deriv h1 hΓX le_self_add
  by_cases hpos : A ∈ Γ
  · have heq : insert A Γ = Γ := Finset.insert_eq_of_mem hpos
    rw [heq] at h2
    exact lemma_8_1_deriv h2 hΓX le_add_self
  refine ⟨?_, hΓX⟩
  obtain ⟨P, hPs, hPrem⟩ := rankedProd_premise_exists h2.1.choose_spec.1 h2.1.choose_spec.2
  change CInfRule Sgm P (insert A Γ) at hPs
  cases hPs with
  | ax n ha hn =>
    have ha' : IFormula.atom n ∈ Γ := by
      rcases Finset.mem_insert.mp ha with hEq | hmem
      · exfalso
        have hn' : IFormula.negAtom n ∈ Γ := by
          rcases Finset.mem_insert.mp hn with hEq2 | hm2
          · rw [← hEq] at hEq2; cases hEq2
          · exact hm2
        have : A.neg = IFormula.negAtom n := by rw [← hEq]; rfl
        exact hneg (this ▸ hn')
      · exact hmem
    have hn' : IFormula.negAtom n ∈ Γ := by
      rcases Finset.mem_insert.mp hn with hEq | hmem
      · exfalso
        have : A.neg = IFormula.atom n := by rw [← hEq]; rfl
        exact hneg (this ▸ ha')
      · exact hmem
    exact mem_phi_rankedProd_of_witness (CInfRule.ax n ha' hn') (by simp)
  | disj f i hf =>
    rcases Finset.mem_insert.mp hf with hEq | hf'
    · subst hEq
      obtain ⟨β, hβα₂, hmem⟩ := hPrem (insert (f i) (insert (IFormula.disj f) Γ)) (Set.mem_singleton _)
      have h1' : (insert (IFormula.conj (fun k => (f k).neg)) Γ, α₁) ∈ X := h1.2
      have hPrem1 : (insert (f i).neg Γ, α₁) ∈ X := hI Γ (fun k => (f k).neg) i α₁ h1'
      have h1w : (insert (IFormula.disj f).neg (insert (f i) Γ), α₁) ∈ X :=
        hW _ _ α₁ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h1.2
      rw [Finset.insert_comm] at hmem
      have hPrem2 : (insert (f i) Γ, α₁ + β) ∈ X := hCR (insert (f i) Γ) α₁ β h1w hmem
      have hα₁_lt : α₁ < α₁ + α₂ := by
        have h0 : (0 : Ord) < α₂ := lt_of_le_of_lt zero_le hβα₂
        simpa using (Ordinal.isNormal_add_right α₁).strictMono h0
      have hsum_lt : α₁ + β < α₁ + α₂ := (Ordinal.isNormal_add_right α₁).strictMono hβα₂
      refine mem_phi_rankedProd_of_witness (CInfRule.cut (f i) (hRed i)) ?_
      rintro _ (rfl | rfl)
      · exact ⟨α₁, hα₁_lt, hPrem1⟩
      · exact ⟨α₁ + β, hsum_lt, hPrem2⟩
    · obtain ⟨β, hβα₂, hmem⟩ := hPrem (insert (f i) (insert A Γ)) (Set.mem_singleton _)
      have h1w : (insert A.neg (insert (f i) Γ), α₁) ∈ X :=
        hW _ _ α₁ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h1.2
      rw [Finset.insert_comm] at hmem
      have hPrem' : (insert (f i) Γ, α₁ + β) ∈ X := hCR (insert (f i) Γ) α₁ β h1w hmem
      refine mem_phi_rankedProd_of_witness (CInfRule.disj f i hf') ?_
      rintro _ rfl
      exact ⟨α₁ + β, (Ordinal.isNormal_add_right α₁).strictMono hβα₂, hPrem'⟩
  | conj f hf =>
    have hf' : IFormula.conj f ∈ Γ := by
      rcases Finset.mem_insert.mp hf with hEq | hmem
      · subst hEq; exact False.elim hRed
      · exact hmem
    refine mem_phi_rankedProd_of_witness (CInfRule.conj f hf') ?_
    rintro _ ⟨i, _, rfl⟩
    obtain ⟨β, hβα₂, hmem⟩ := hPrem (insert (f i) (insert A Γ)) ⟨i, trivial, rfl⟩
    have h1w : (insert A.neg (insert (f i) Γ), α₁) ∈ X :=
      hW _ _ α₁ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h1.2
    rw [Finset.insert_comm] at hmem
    exact ⟨α₁ + β, (Ordinal.isNormal_add_right α₁).strictMono hβα₂, hCR (insert (f i) Γ) α₁ β h1w hmem⟩
  | wait =>
    obtain ⟨β, hβα₂, hmem⟩ := hPrem (insert A Γ) (Set.mem_singleton _)
    refine mem_phi_rankedProd_of_witness CInfRule.wait ?_
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact ⟨α₁ + β, (Ordinal.isNormal_add_right α₁).strictMono hβα₂, hCR Γ α₁ β h1.2 hmem⟩
  | cut B hB =>
    obtain ⟨β₁, hβ₁, hm1⟩ := hPrem (insert B.neg (insert A Γ)) (by simp)
    obtain ⟨β₂, hβ₂, hm2⟩ := hPrem (insert B (insert A Γ)) (by simp)
    have h1w1 : (insert A.neg (insert B.neg Γ), α₁) ∈ X :=
      hW _ _ α₁ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h1.2
    have h1w2 : (insert A.neg (insert B Γ), α₁) ∈ X :=
      hW _ _ α₁ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h1.2
    rw [Finset.insert_comm] at hm1 hm2
    refine mem_phi_rankedProd_of_witness (CInfRule.cut B hB) ?_
    rintro _ (rfl | rfl)
    · exact ⟨α₁ + β₁, (Ordinal.isNormal_add_right α₁).strictMono hβ₁, hCR (insert B.neg Γ) α₁ β₁ h1w1 hm1⟩
    · exact ⟨α₁ + β₂, (Ordinal.isNormal_add_right α₁).strictMono hβ₂, hCR (insert B Γ) α₁ β₂ h1w2 hm2⟩

end InfinitaryPropositional

/-! ## Section 4: Carlson (2006) §12 — Abstract Predicative Elimination (Lemma 12.1)
    and Full Veblen Cut Elimination for `C_Σ` -/

section PredicativeCutElimination

/-! ### Ordinal & Veblen arithmetic lemmas for §12 -/

theorem add_opow_eq_of_lt {η ρ : Ord} (h : η < (ω : Ord) ^ ρ) :
    η + (ω : Ord) ^ ρ = (ω : Ord) ^ ρ := by
  have hpr := Ordinal.isPrincipal_add_omega0_opow ρ
  apply le_antisymm _ le_add_self
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [opow_zero, Order.lt_one_iff] at h
    simp [h]
  · have hlim : IsSuccLimit ((ω : Ord) ^ ρ) :=
      Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hρ
    rw [(Ordinal.isNormal_add_right η).apply_of_isSuccLimit hlim]
    exact ciSup_le' (fun ⟨γ, hγ⟩ => (hpr h hγ).le)

theorem veblen_add_one_lt_of_pos {ρ α γ : Ord} (hρ : 0 < ρ)
    (hγ : γ < veblen ρ α) : γ + 1 < veblen ρ α := by
  have hfix : (ω : Ord) ^ veblen ρ α = veblen ρ α := omega0_opow_veblen_of_pos hρ α
  have hpos : 0 < veblen ρ α := veblen_pos_all ρ α
  have h1 : (1 : Ord) < veblen ρ α := by
    by_contra! hle
    have : veblen ρ α = 1 := le_antisymm hle (Order.one_le_iff_pos.mpr hpos)
    rw [this, opow_one] at hfix
    exact (Ordinal.one_lt_omega0).ne' hfix
  have hpr := Ordinal.isPrincipal_add_omega0_opow (veblen ρ α)
  rw [hfix] at hpr
  exact hpr hγ h1

/-- For any `S`, a continuous increasing hierarchy of rule systems `C : Ord → RuleSystem S`
    with `WaitRules S ⊆ C 0` and finite-premise rules outside `C 0`. -/
structure RuleHierarchy (S : Type*) where
  C : Ord → RuleSystem S
  mono : ∀ {ξ η}, ξ ≤ η → C ξ ⊆ C η
  cont : ∀ {lam}, IsSuccLimit lam → ∀ R, R ∈ C lam → ∃ η < lam, R ∈ C η
  wait : WaitRules S ⊆ C 0
  fin_nonbase : ∀ ξ P s, (P, s) ∈ C ξ → (P, s) ∉ C 0 → P.Finite

/-- The direct sum `C^∞ = ⊕_{ξ : Ord} (C_ξ ⊗ Ord)`. -/
def RuleHierarchy.sum {S : Type*} (H : RuleHierarchy S) :
    RuleSystem ((S × Ord) × Ord) :=
  DirectSum (fun ξ => RankedProd (H.C ξ) (· < ·))

/-- Elimination closure `(ELIM)` on `(S × Ord) × Ord`:
    `((s, α), ξ + ω^ρ) ∈ X → ((s, veblen ρ α), ξ) ∈ X`. -/
def ElimClosed {S : Type*} (X : Set ((S × Ord) × Ord)) : Prop :=
  ∀ (ξ ρ α : Ord) (s : S), ((s, α), ξ + (ω : Ord) ^ ρ) ∈ X → ((s, veblen ρ α), ξ) ∈ X

/-- Single-step reduction `(RED)` on `X` for a `RuleHierarchy`:
    for every finite-premise rule `(P, s) ∈ C_{ξ+1} \ C_ξ`, if every premise `p ∈ P` appears in
    `X` at level `ξ` with rank `< ω^α`, then `s` appears in `X` at level `ξ` with rank `< ω^α`. -/
def RedClosed {S : Type*} (H : RuleHierarchy S) (X : Set ((S × Ord) × Ord)) : Prop :=
  ∀ (ξ α : Ord) (P : Set S) (s : S), (P, s) ∈ H.C (ξ + 1) → (P, s) ∉ H.C ξ → P.Finite →
    (∀ p ∈ P, ∃ β < (ω : Ord) ^ α, ((p, β), ξ) ∈ X) →
    ∃ γ < (ω : Ord) ^ α, ((s, γ), ξ) ∈ X

/-- Iterating `(ELIM)` along the Cantor normal form of any `η < ω^ρ` (`ρ > 0`) preserves
    the bound `< veblen ρ α`. -/
theorem elim_lower_lt_opow {S : Type*} {X : Set ((S × Ord) × Ord)}
    (hE : ElimClosed X) {ρ α : Ord} :
    ∀ η < (ω : Ord) ^ ρ, ∀ ξ s δ,
      δ < veblen ρ α → ((s, δ), ξ + η) ∈ X →
      ∃ γ < veblen ρ α, ((s, γ), ξ) ∈ X := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη ξ s δ hδ hmem
    by_cases h0 : η = 0
    · subst h0
      rw [add_zero] at hmem
      exact ⟨δ, hδ, hmem⟩
    · let ρ₁ : Ord := Ordinal.log ω η
      have hpow_le : (ω : Ord) ^ ρ₁ ≤ η := Ordinal.opow_log_le_self ω h0
      have hρ₁_lt : ρ₁ < ρ := by
        by_contra! hle
        exact not_lt_of_ge
          (le_trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle) hpow_le) hη
      have hpow_pos : (0 : Ord) < (ω : Ord) ^ ρ₁ :=
        Ordinal.opow_pos ρ₁ Ordinal.omega0_pos
      have hpow_ne : (ω : Ord) ^ ρ₁ ≠ 0 := hpow_pos.ne'
      have hlt_succ : η < (ω : Ord) ^ Order.succ ρ₁ :=
        Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 η
      rw [opow_succ] at hlt_succ
      have hdiv_lt : η / (ω : Ord) ^ ρ₁ < ω :=
        (Ordinal.lt_mul_iff_div_lt hpow_ne).mp hlt_succ
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv_lt
      have hk_pos : 0 < k := by
        by_contra! hk0
        have hk0' : k = 0 := Nat.le_zero.mp hk0
        rw [hk0', Nat.cast_zero] at hk
        have hlt_pow : η < (ω : Ord) ^ ρ₁ := by
          have := Ordinal.div_add_mod η ((ω : Ord) ^ ρ₁)
          rw [hk, mul_zero, zero_add] at this
          rw [← this]
          exact Ordinal.mod_lt η hpow_ne
        exact not_lt_of_ge hpow_le hlt_pow
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      let r : Ord := η % (ω : Ord) ^ ρ₁
      let η' : Ord := (ω : Ord) ^ ρ₁ * (m : Ord) + r
      have hη_decomp : η = (ω : Ord) ^ ρ₁ * ((m + 1 : ℕ) : Ord) + r := by
        have := (Ordinal.div_add_mod η ((ω : Ord) ^ ρ₁)).symm
        rwa [hk] at this
      have hη_eq : (ω : Ord) ^ ρ₁ + η' = η := by
        rw [hη_decomp]
        have h1 : (ω : Ord) ^ ρ₁ * ((m + 1 : ℕ) : Ord) =
            (ω : Ord) ^ ρ₁ + (ω : Ord) ^ ρ₁ * (m : Ord) := by
          have hm1 : ((m + 1 : ℕ) : Ord) = 1 + (m : Ord) := by
            rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]
          rw [hm1, mul_add, mul_one]
        rw [h1, add_assoc]
      have hη'_lt : η' < η := by
        rw [hη_decomp]
        have hlt_add : (ω : Ord) ^ ρ₁ * (m : Ord) + r <
            (ω : Ord) ^ ρ₁ * (m : Ord) + (ω : Ord) ^ ρ₁ :=
          (Ordinal.isNormal_add_right _).strictMono (Ordinal.mod_lt η hpow_ne)
        have hle_rhs : (ω : Ord) ^ ρ₁ * (m : Ord) + (ω : Ord) ^ ρ₁ ≤
            (ω : Ord) ^ ρ₁ * ((m + 1 : ℕ) : Ord) + r := by
          rw [Nat.cast_succ, mul_add, mul_one]
          exact le_self_add
        exact lt_of_lt_of_le hlt_add hle_rhs
      have hη'_lt_pow : η' < (ω : Ord) ^ ρ := lt_trans hη'_lt hη
      rw [← hη_eq, ← add_assoc] at hmem
      obtain ⟨γ', hγ'_lt, hmem'⟩ := ih η' hη'_lt hη'_lt_pow (ξ + (ω : Ord) ^ ρ₁) s δ hδ hmem
      have hmem'' : ((s, veblen ρ₁ γ'), ξ) ∈ X := hE ξ ρ₁ γ' s hmem'
      have hγ''_lt : veblen ρ₁ γ' < veblen ρ α := by
        rw [← veblen_veblen_of_lt hρ₁_lt α]
        exact (isNormal_veblen ρ₁).strictMono hγ'_lt
      exact ⟨veblen ρ₁ γ', hγ''_lt, hmem''⟩

/-- **Carlson (2006) Lemma 12.1 (Abstract Predicative Elimination, all `ρ : Ord`):**
    if `X` is closed under `H.sum`, `(RED)`, and `(ELIM)`, then `Deriv H.sum X` is closed
    under `(ELIM)`. -/
theorem lemma_12_1_abstract {S : Type*} (H : RuleHierarchy S)
    {X : Set ((S × Ord) × Ord)}
    (hCl : Closed H.sum X) (hRed : RedClosed H X) (hE : ElimClosed X) :
    ElimClosed (Deriv H.sum X) := by
  intro ξ ρ α s hs
  have hsX : ((s, veblen ρ α), ξ) ∈ X := hE ξ ρ α s hs.2
  refine ⟨?_, hsX⟩
  have hsPhi : (s, α) ∈ Phi (RankedProd (H.C (ξ + (ω : Ord) ^ ρ)) (· < ·))
      (slice X (ξ + (ω : Ord) ^ ρ)) :=
    (Set.ext_iff.mp (slice_phi_directSum (fun k => RankedProd (H.C k) (· < ·)) X
      (ξ + (ω : Ord) ^ ρ)) (s, α)).mp hs.1
  obtain ⟨P, hPs, hPrem⟩ := rankedProd_premise_exists hsPhi.choose_spec.1 hsPhi.choose_spec.2
  have hgoal_slice : (s, veblen ρ α) ∈ Phi (RankedProd (H.C ξ) (· < ·)) (slice X ξ) →
      ((s, veblen ρ α), ξ) ∈ Phi H.sum X := fun h =>
    (Set.ext_iff.mp (slice_phi_directSum (fun k => RankedProd (H.C k) (· < ·)) X ξ)
      (s, veblen ρ α)).mpr h
  apply hgoal_slice
  by_cases hbase : (P, s) ∈ H.C ξ
  · -- Case 1: rule already lies in `C_ξ`
    refine mem_phi_rankedProd_of_witness hbase ?_
    intro p hp
    obtain ⟨β, hβα, hmem⟩ := hPrem p hp
    exact ⟨veblen ρ β, (isNormal_veblen ρ).strictMono hβα, hE ξ ρ β p hmem⟩
  · -- Case 2: rule lies outside `C_ξ`, hence outside `C_0`, so `P` is finite
    have hnot0 : (P, s) ∉ H.C 0 := fun h0 => hbase (H.mono zero_le h0)
    have hPfin : P.Finite := H.fin_nonbase _ P s hPs hnot0
    by_cases hρ0 : ρ = 0
    · -- Subcase `ρ = 0`: `ξ + ω^0 = ξ + 1`, `veblen 0 α = ω^α`
      subst hρ0
      rw [opow_zero] at hPs
      rw [veblen_zero_apply]
      have hPrem' : ∀ p ∈ P, ∃ β < (ω : Ord) ^ α, ((p, β), ξ) ∈ X := by
        intro p hp
        obtain ⟨αp, hαp, hmem⟩ := hPrem p hp
        refine ⟨(ω : Ord) ^ αp, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαp, ?_⟩
        rw [← veblen_zero_apply]
        have hmem' : ((p, αp), ξ + (ω : Ord) ^ (0 : Ord)) ∈ X := hmem
        exact hE ξ 0 αp p hmem'
      obtain ⟨γ, hγ, hsγ⟩ := hRed ξ α P s hPs hbase hPfin hPrem'
      refine mem_phi_rankedProd_of_witness (H.mono zero_le (H.wait ⟨s, rfl⟩)) ?_
      rintro _ rfl
      exact ⟨γ, hγ, hsγ⟩
    · -- Subcase `ρ > 0`: `ω^ρ` is a limit ordinal, use continuity + CNF lowering
      have hρpos : 0 < ρ := pos_iff_ne_zero.mpr hρ0
      have hlim_pow : IsSuccLimit ((ω : Ord) ^ ρ) :=
        Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hρ0
      have hlim_sum : IsSuccLimit (ξ + (ω : Ord) ^ ρ) := by
        rw [Order.isSuccLimit_iff]
        refine ⟨not_isMin_iff_ne_bot.mpr (ne_of_gt (lt_of_lt_of_le (Ordinal.opow_pos ρ Ordinal.omega0_pos) le_add_self)), ?_⟩
        intro b hb
        have hsub : b - ξ < (ω : Ord) ^ ρ :=
          Ordinal.sub_lt_of_lt_add hb.lt (Ordinal.opow_pos ρ Ordinal.omega0_pos)
        have hsucc_lt : Order.succ (b - ξ) < (ω : Ord) ^ ρ := hlim_pow.succ_lt hsub
        have hle1 : Order.succ b ≤ ξ + Order.succ (b - ξ) := by
          rw [Order.succ_le_iff]
          exact lt_of_le_of_lt (Ordinal.le_add_sub b ξ)
            ((Ordinal.isNormal_add_right ξ).strictMono (Order.lt_succ _))
        exact hb.2 (Order.lt_succ b)
          (lt_of_le_of_lt hle1 ((Ordinal.isNormal_add_right ξ).strictMono hsucc_lt))
      obtain ⟨μ, hμ_lt, hRμ⟩ := H.cont hlim_sum (P, s) hPs
      -- Take `η < ω^ρ` such that `μ ≤ ξ + η`, so `(P, s) ∈ C_{ξ + η}`
      let η : Ord := μ - ξ
      have hη_lt : η < (ω : Ord) ^ ρ :=
        Ordinal.sub_lt_of_lt_add hμ_lt (Ordinal.opow_pos ρ Ordinal.omega0_pos)
      have hμ_le : μ ≤ ξ + η := Ordinal.le_add_sub μ ξ
      have hRη : (P, s) ∈ H.C (ξ + η) := H.mono hμ_le hRμ
      have hshift : (ξ + η) + (ω : Ord) ^ ρ = ξ + (ω : Ord) ^ ρ := by
        rw [add_assoc, add_opow_eq_of_lt hη_lt]
      -- Lower every premise from `ξ + ω^ρ` to `ξ + η` using `(ELIM)` at `(ξ + η, ρ)`
      have hPrem_η : ∀ p ∈ P, ∃ β < veblen ρ α, ((p, β), ξ + η) ∈ X := by
        intro p hp
        obtain ⟨αp, hαp, hmem⟩ := hPrem p hp
        have hmem' : ((p, αp), (ξ + η) + (ω : Ord) ^ ρ) ∈ X := by
          change ((p, αp), ξ + (ω : Ord) ^ ρ) ∈ X at hmem
          rwa [hshift]
        exact ⟨veblen ρ αp, (isNormal_veblen ρ).strictMono hαp, hE (ξ + η) ρ αp p hmem'⟩
      -- Since `P` is finite, find a single bound `δ < veblen ρ α` strictly above all premise ranks
      have hbound : ∃ δ < veblen ρ α, ∀ p ∈ P, ∃ β < δ, ((p, β), ξ + η) ∈ X := by
        classical
        obtain ⟨T, hT⟩ := hPfin.exists_finset_coe
        rw [← hT] at hPrem_η ⊢
        clear hT
        induction T using Finset.induction_on with
        | empty =>
          exact ⟨0, veblen_pos_all ρ α, by simp⟩
        | @insert a T ha ih =>
          obtain ⟨δ₁, hδ₁, hT₁⟩ := ih (fun p hp => hPrem_η p (by simp [hp]))
          obtain ⟨βa, hβa, hma⟩ := hPrem_η a (by simp)
          let δ := max δ₁ (βa + 1)
          have hδ_lt : δ < veblen ρ α :=
            max_lt hδ₁ (veblen_add_one_lt_of_pos hρpos hβa)
          refine ⟨δ, hδ_lt, ?_⟩
          intro p hp
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hp
          rcases hp with rfl | hp'
          · exact ⟨βa, lt_of_lt_of_le (Order.lt_succ βa) (le_max_right _ _), hma⟩
          · obtain ⟨β, hβ, hm⟩ := hT₁ p hp'
            exact ⟨β, lt_of_lt_of_le hβ (le_max_left _ _), hm⟩
      obtain ⟨δ, hδ_lt, hPrem_δ⟩ := hbound
      -- Apply `R ∈ C_{ξ + η}` to get `((s, δ), ξ + η) ∈ X`
      have hmem_η : ((s, δ), ξ + η) ∈ X := by
        have hcl_η : Closed (RankedProd (H.C (ξ + η)) (· < ·)) (slice X (ξ + η)) :=
          (lemma_11_1_part2 _ X).mp hCl (ξ + η)
        exact hcl_η (mem_phi_rankedProd_of_witness hRη hPrem_δ)
      -- Lower from `ξ + η` to `ξ` along CNF of `η < ω^ρ`
      obtain ⟨γ, hγ_lt, hmem_ξ⟩ := elim_lower_lt_opow hE η hη_lt ξ s δ hδ_lt hmem_η
      -- Conclude with one `WAIT` step at level `ξ`
      refine mem_phi_rankedProd_of_witness (H.mono zero_le (H.wait ⟨s, rfl⟩)) ?_
      rintro _ rfl
      exact ⟨γ, hγ_lt, hmem_ξ⟩

/-! ### Full Predicative Veblen Cut Elimination for `C_Σ` -/

/-- Formulas of rank `< ξ`. -/
def SigmaAt (ξ : Ord) : Set IFormula :=
  {A | A.rank < ξ}

/-- The cut-rank hierarchy `ξ ↦ CInf (SigmaAt ξ)` for infinitary propositional logic. -/
def CInfHierarchy : RuleHierarchy Sequent where
  C ξ := CInf (SigmaAt ξ)
  mono := by
    intro ξ η hle ⟨P, s⟩ hR
    change CInfRule (SigmaAt ξ) P s at hR
    cases hR with
    | ax n h1 h2 => exact CInfRule.ax n h1 h2
    | disj f i hf => exact CInfRule.disj f i hf
    | conj f hf => exact CInfRule.conj f hf
    | wait => exact CInfRule.wait
    | cut A hA => exact CInfRule.cut A (lt_of_lt_of_le hA hle)
  cont := by
    intro lam hlam ⟨P, s⟩ hR
    change CInfRule (SigmaAt lam) P s at hR
    cases hR with
    | ax n h1 h2 => exact ⟨0, hlam.pos, CInfRule.ax n h1 h2⟩
    | disj f i hf => exact ⟨0, hlam.pos, CInfRule.disj f i hf⟩
    | conj f hf => exact ⟨0, hlam.pos, CInfRule.conj f hf⟩
    | wait => exact ⟨0, hlam.pos, CInfRule.wait⟩
    | cut A hA =>
      exact ⟨A.rank + 1, hlam.succ_lt hA, CInfRule.cut A (Order.lt_succ A.rank)⟩
  wait := waitRules_subset_CInf (SigmaAt 0)
  fin_nonbase := by
    intro ξ P s hR hnot0
    change CInfRule (SigmaAt ξ) P s at hR
    cases hR with
    | ax n h1 h2 => exact False.elim (hnot0 (CInfRule.ax n h1 h2))
    | disj f i hf => exact False.elim (hnot0 (CInfRule.disj f i hf))
    | conj f hf => exact False.elim (hnot0 (CInfRule.conj f hf))
    | wait => exact False.elim (hnot0 CInfRule.wait)
    | cut A _ => exact Set.toFinite _

/-- The combined rule system `C_inf^∞ = ⊕_ξ (CInf (SigmaAt ξ) ⊗ Ord)`. -/
def CInfSum : RuleSystem ((Sequent × Ord) × Ord) :=
  CInfHierarchy.sum

theorem wf_CInfSum : WellFounded (ImmediateDesc CInfSum) :=
  wf_directSum _ (fun _ => wf_immediateDesc_rankedProd _ wellFounded_lt)

/-- Auxiliary closure rules for the simultaneous fixed-point proof of Cut Elimination:
    `CInfSum`, `(WEAK)∞`, `(⋀-INV)∞`, `CR(A)@ξ` (for reducible `A` with `A.rank ≤ ξ`), and `(ELIM)`. -/
inductive CutElimAux : Set ((Sequent × Ord) × Ord) → ((Sequent × Ord) × Ord) → Prop
  | base {P x} : (P, x) ∈ CInfSum → CutElimAux P x
  | weak {Γ Δ α ξ} : Γ ⊆ Δ → CutElimAux {((Γ, α), ξ)} ((Δ, α), ξ)
  | conjInv {Γ f i α ξ} :
      CutElimAux {((insert (IFormula.conj f) Γ, α), ξ)} ((insert (f i) Γ, α), ξ)
  | cutRed {A Γ α₁ α₂ ξ} : IsReducible (SigmaAt ξ) A →
      CutElimAux {((insert A.neg Γ, α₁), ξ), ((insert A Γ, α₂), ξ)} ((Γ, α₁ + α₂), ξ)
  | elim {ξ ρ α Γ} :
      CutElimAux {((Γ, α), ξ + (ω : Ord) ^ ρ)} ((Γ, veblen ρ α), ξ)

def CutElimAuxSys : RuleSystem ((Sequent × Ord) × Ord) :=
  {R | CutElimAux R.1 R.2}

/-- **Carlson (2006) Theorem 12.4 / Lemma 12.3 (Full Predicative Veblen Cut Elimination):**
    for all ordinals `ξ, ρ, α` and every sequent `Γ`, if `⊢^α_{ξ + ω^ρ} Γ`, then
    `⊢^{φ(ρ, α)}_ξ Γ`. -/
theorem cut_elimination_veblen (ξ ρ α : Ord) (Γ : Sequent)
    (h : Derivable (CInfOrd (SigmaAt (ξ + (ω : Ord) ^ ρ))) (Γ, α)) :
    Derivable (CInfOrd (SigmaAt ξ)) (Γ, veblen ρ α) := by
  let X : Set ((Sequent × Ord) × Ord) :=
    Closure CutElimAuxSys (PseudoderivableSet CInfSum)
  have hXcl : Closed CutElimAuxSys X := closure_closed CutElimAuxSys _
  have hX_sum : Closed CInfSum X := by
    rintro x ⟨P, hR, hP⟩
    exact hXcl ⟨P, CutElimAux.base hR, hP⟩
  have hX_weak : ∀ η, WeakClosed (slice X η) := by
    intro η Γ' Δ' β hsub hmem
    change ((Γ', β), η) ∈ X at hmem
    exact hXcl ⟨{((Γ', β), η)}, CutElimAux.weak hsub, by simpa using hmem⟩
  have hX_conj : ∀ η, ConjInvClosed (slice X η) := by
    intro η Γ' f i β hmem
    change ((insert (IFormula.conj f) Γ', β), η) ∈ X at hmem
    exact hXcl ⟨{((insert (IFormula.conj f) Γ', β), η)}, CutElimAux.conjInv, by simpa using hmem⟩
  have hX_cr : ∀ η A, IsReducible (SigmaAt η) A → CutRedClosed A (slice X η) := by
    intro η A hRed Γ' α₁ α₂ h1 h2
    refine hXcl ⟨{((insert A.neg Γ', α₁), η), ((insert A Γ', α₂), η)},
      CutElimAux.cutRed hRed, ?_⟩
    rintro _ (rfl | rfl)
    · exact h1
    · exact h2
  have hX_elim : ElimClosed X := by
    intro ξ' ρ' α' Γ' hmem
    exact hXcl ⟨{((Γ', α'), ξ' + (ω : Ord) ^ ρ')}, CutElimAux.elim, by simpa using hmem⟩
  have hX_red : RedClosed CInfHierarchy X := by
    intro ξ' α' P s hR hnotξ _ hPrem
    change CInfRule (SigmaAt (ξ' + 1)) P s at hR
    cases hR with
    | ax n h1 h2 => exact False.elim (hnotξ (CInfRule.ax n h1 h2))
    | disj f i hf => exact False.elim (hnotξ (CInfRule.disj f i hf))
    | conj f hf => exact False.elim (hnotξ (CInfRule.conj f hf))
    | wait => exact False.elim (hnotξ CInfRule.wait)
    | cut A hA =>
      obtain ⟨β₁, hβ₁, hm1⟩ := hPrem (insert A.neg s) (by simp)
      obtain ⟨β₂, hβ₂, hm2⟩ := hPrem (insert A s) (by simp)
      have hrank : A.rank ≤ ξ' := Order.lt_succ_iff.mp hA
      have hpr := Ordinal.isPrincipal_add_omega0_opow α'
      cases A with
      | atom n =>
        exact ⟨β₁ + β₂, hpr hβ₁ hβ₂, hX_cr ξ' (.atom n) trivial s β₁ β₂ hm1 hm2⟩
      | negAtom n =>
        exact ⟨β₁ + β₂, hpr hβ₁ hβ₂, hX_cr ξ' (.negAtom n) trivial s β₁ β₂ hm1 hm2⟩
      | disj f =>
        have hRed : IsReducible (SigmaAt ξ') (.disj f) := fun i =>
          lt_of_lt_of_le (IFormula.rank_lt_disj f i) hrank
        exact ⟨β₁ + β₂, hpr hβ₁ hβ₂, hX_cr ξ' (.disj f) hRed s β₁ β₂ hm1 hm2⟩
      | conj f =>
        have hRed : IsReducible (SigmaAt ξ') (IFormula.conj f).neg := fun i => by
          change (f i).neg.rank < ξ'
          rw [IFormula.rank_neg]
          exact lt_of_lt_of_le (IFormula.rank_lt_conj f i) hrank
        have hm2' : ((insert (IFormula.conj f).neg.neg s, β₂), ξ') ∈ X := by
          simpa [IFormula.neg_neg] using hm2
        exact ⟨β₂ + β₁, hpr hβ₂ hβ₁, hX_cr ξ' (IFormula.conj f).neg hRed s β₂ β₁ hm2' hm1⟩
  -- Now show `Deriv CInfSum X = X`!
  have hDeriv_eq : Deriv CInfSum X = X := by
    apply Set.Subset.antisymm (deriv_subset CInfSum X)
    have h1 : PseudoderivableSet CInfSum ⊆ Deriv CInfSum X :=
      lemma_2_3_part2 (subset_closure CutElimAuxSys _)
    have h2 : Closed CutElimAuxSys (Deriv CInfSum X) := by
      rintro x ⟨P, hR, hP⟩
      cases hR with
      | base hS => exact lemma_2_3_part1 hX_sum ⟨P, hS, hP⟩
      | @weak Γ' Δ' β η hsub =>
        have hm : (Γ', β) ∈ slice (Deriv (DirectSum (fun k => CInfOrd (SigmaAt k))) X) η :=
          hP (Set.mem_singleton _)
        rw [slice_deriv_directSum] at hm
        have hres := lemma_5_1_deriv (hX_weak η) Γ' Δ' β hsub hm
        exact (Set.ext_iff.mp (slice_deriv_directSum (fun k => CInfOrd (SigmaAt k)) X η) _).mpr hres
      | @conjInv Γ' f i β η =>
        have hm : (insert (IFormula.conj f) Γ', β) ∈
            slice (Deriv (DirectSum (fun k => CInfOrd (SigmaAt k))) X) η :=
          hP (Set.mem_singleton _)
        rw [slice_deriv_directSum] at hm
        have hres := lemma_5_2_deriv (hX_conj η) Γ' f i β hm
        exact (Set.ext_iff.mp (slice_deriv_directSum (fun k => CInfOrd (SigmaAt k)) X η) _).mpr hres
      | @cutRed A Γ' α₁ α₂ η hRed =>
        have hm1 : (insert A.neg Γ', α₁) ∈
            slice (Deriv (DirectSum (fun k => CInfOrd (SigmaAt k))) X) η :=
          hP (Or.inl rfl)
        have hm2 : (insert A Γ', α₂) ∈
            slice (Deriv (DirectSum (fun k => CInfOrd (SigmaAt k))) X) η :=
          hP (Or.inr rfl)
        rw [slice_deriv_directSum] at hm1 hm2
        have hres := lemma_8_3_deriv hRed (hX_weak η) (hX_conj η) (hX_cr η A hRed) Γ' α₁ α₂ hm1 hm2
        exact (Set.ext_iff.mp (slice_deriv_directSum (fun k => CInfOrd (SigmaAt k)) X η) _).mpr hres
      | @elim ξ' ρ' α' Γ' =>
        exact lemma_12_1_abstract CInfHierarchy hX_sum hX_red hX_elim ξ' ρ' α' Γ'
          (hP (Set.mem_singleton _))
    exact closure_minimal h1 h2
  have hX_sub : X ⊆ PseudoderivableSet CInfSum := lemma_2_3_part3 hDeriv_eq
  have hmem0 : ((Γ, α), ξ + (ω : Ord) ^ ρ) ∈ PseudoderivableSet CInfSum := by
    rw [pseudoderivableSet_eq_derivableSet_of_wf wf_CInfSum]
    exact (directSum_derivable_iff (fun k => CInfOrd (SigmaAt k)) (Γ, α) (ξ + (ω : Ord) ^ ρ)).mpr h
  have hmem1 : ((Γ, veblen ρ α), ξ) ∈ PseudoderivableSet CInfSum :=
    hX_sub (hX_elim ξ ρ α Γ (subset_closure _ _ hmem0))
  rw [pseudoderivableSet_eq_derivableSet_of_wf wf_CInfSum] at hmem1
  exact (directSum_derivable_iff (fun k => CInfOrd (SigmaAt k)) (Γ, veblen ρ α) ξ).mp hmem1

/-! ### Corollaries: Single-Step, Finite-Cut Tower, and Consistency -/

/-- Single-step cut elimination: `⊢^α_{ξ + 1} Γ ⇒ ⊢^{ω^α}_ξ Γ`. -/
theorem cut_elimination_single (ξ α : Ord) (Γ : Sequent)
    (h : Derivable (CInfOrd (SigmaAt (ξ + 1))) (Γ, α)) :
    Derivable (CInfOrd (SigmaAt ξ)) (Γ, (ω : Ord) ^ α) := by
  have h' : Derivable (CInfOrd (SigmaAt (ξ + (ω : Ord) ^ (0 : Ord)))) (Γ, α) := by
    simpa [opow_zero] using h
  simpa [veblen_zero_apply] using cut_elimination_veblen ξ 0 α Γ h'

/-- Finite-cut elimination: `⊢^α_n Γ ⇒ ⊢^{ω↑↑n(α)}_0 Γ`. -/
theorem cut_elimination_finite : ∀ (n : ℕ) (α : Ord) (Γ : Sequent),
    Derivable (CInfOrd (SigmaAt (n : Ord))) (Γ, α) →
    Derivable (CInfOrd (SigmaAt 0)) (Γ, (fun x : Ord => (ω : Ord) ^ x)^[n] α)
  | 0, α, Γ, h => h
  | n + 1, α, Γ, h => by
    have h1 : Derivable (CInfOrd (SigmaAt (n : Ord))) (Γ, (ω : Ord) ^ α) := by
      have h' : Derivable (CInfOrd (SigmaAt ((n : Ord) + 1))) (Γ, α) := by
        simpa [Nat.cast_succ] using h
      exact cut_elimination_single (n : Ord) α Γ h'
    have h2 := cut_elimination_finite n ((ω : Ord) ^ α) Γ h1
    simpa [Function.iterate_succ_apply] using h2

/-- Cut elimination down to cut-free (`Σ_0 = ∅`): `⊢^α_{ω^ρ} Γ ⇒ ⊢^{φ(ρ, α)}_0 Γ`. -/
theorem cut_elimination_zero (ρ α : Ord) (Γ : Sequent)
    (h : Derivable (CInfOrd (SigmaAt ((ω : Ord) ^ ρ))) (Γ, α)) :
    Derivable (CInfOrd (SigmaAt 0)) (Γ, veblen ρ α) := by
  have h' : Derivable (CInfOrd (SigmaAt (0 + (ω : Ord) ^ ρ))) (Γ, α) := by
    simpa using h
  exact cut_elimination_veblen 0 ρ α Γ h'

/-- `SigmaAt 0 = ∅` (no formula has rank `< 0`). -/
theorem sigmaAt_zero_eq_empty : SigmaAt 0 = ∅ := by
  ext A
  simp [SigmaAt]

/-- **Consistency of cut-free `C_inf`:** the empty sequent is not derivable at any rank `α`. -/
theorem cut_free_consistent (α : Ord) :
    ¬ Derivable (CInfOrd (SigmaAt 0)) (∅, α) := by
  have haux : ∀ p, Derivable (CInfOrd (SigmaAt 0)) p → p.1 ≠ ∅ := by
    intro p hp
    induction hp with
    | @step P' s hR _ ih =>
      rcases s with ⟨Γ, β⟩
      rcases hR with ⟨P, hPs, hfst, hlt⟩
      change CInfRule (SigmaAt 0) P Γ at hPs
      cases hPs with
      | ax n h1 _ =>
        intro hempty
        dsimp only at hempty
        subst hempty
        simp at h1
      | disj f i hf =>
        intro hempty
        dsimp only at hempty
        subst hempty
        simp at hf
      | conj f hf =>
        intro hempty
        dsimp only at hempty
        subst hempty
        simp at hf
      | wait =>
        intro hempty
        have hmem : (∅ : Sequent) ∈ Prod.fst '' P' := by
          rw [hfst, ← hempty]
          exact Set.mem_singleton _
        rcases hmem with ⟨q, hq, hEq⟩
        exact ih q hq hEq
      | cut A hA =>
        rw [sigmaAt_zero_eq_empty] at hA
        exact False.elim hA
  intro h
  exact haux (∅, α) h rfl

/-- **Consistency of `C_inf` with arbitrary transfinite cut rank `ξ`:**
    by predicative Veblen cut elimination, `∅` is never derivable in `C_inf (SigmaAt ξ) ⊗ Ord`. -/
theorem cinf_consistent (ξ α : Ord) :
    ¬ Derivable (CInfOrd (SigmaAt ξ)) (∅, α) := by
  intro h
  have hle : ξ ≤ (ω : Ord) ^ ξ := Ordinal.right_le_opow ξ Ordinal.one_lt_omega0
  have hmono : ∀ p, Derivable (CInfOrd (SigmaAt ξ)) p →
      Derivable (CInfOrd (SigmaAt ((ω : Ord) ^ ξ))) p := by
    intro p hp
    induction hp with
    | step hR _ ih =>
      rcases hR with ⟨P, hPs, hfst, hlt⟩
      exact Derivable.step ⟨P, CInfHierarchy.mono hle hPs, hfst, hlt⟩ ih
  exact cut_free_consistent (veblen ξ α) (cut_elimination_zero ξ α ∅ (hmono _ h))

end PredicativeCutElimination

/-! ## Section 5: `R1Calculator` `< ε₀` Finite Cut-Elimination Tower Verification (`by decide`) -/

section R1CalculatorChecks

private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaP1 : ONote := .oadd nOne 1 nOne
private def nOmegaP2 : ONote := .oadd nOne 1 nTwo
private def nOmegaPowOmega : ONote := .oadd nOmega 1 .zero
private def nOmegaPowOmegaEnd : ONote := .oadd nOmega 1 nOmegaP1
private def nOmegaPowOmegaOver : ONote := .oadd nOmega 1 nOmegaP2
private def nOmegaTower3 : ONote := .oadd nOmegaPowOmega 1 .zero
private def nOmegaTower3End : ONote := .oadd nOmegaPowOmega 1 nOmegaPowOmegaEnd
private def nOmegaTower3Over : ONote := .oadd nOmegaPowOmega 1 nOmegaPowOmegaOver

/-- `R1Calculator` checks for finite cut-elimination tower heights below `ε₀`:
    `ω` (`endpoint(ω) = ω + 1`), `ω^ω` (`endpoint(ω^ω) = ω^ω + ω + 1`),
    and `ω^(ω^ω)` (`endpoint(ω^(ω^ω)) = ω^(ω^ω) + ω^ω + ω + 1`). -/
theorem r1calc_cut_elim_towers :
    endpoint nOmega = nOmegaP1 ∧
    intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaP1, by decide⟩ = true ∧
    intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaP2, by decide⟩ = false ∧
    endpoint nOmegaPowOmega = nOmegaPowOmegaEnd ∧
    intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaOver, by decide⟩ = false ∧
    endpoint nOmegaTower3 = nOmegaTower3End ∧
    intervalCheck ⟨nOmegaTower3, by decide⟩ ⟨nOmegaTower3End, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaTower3, by decide⟩ ⟨nOmegaTower3Over, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.CarlsonRankedBetaCalculus

#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_2_1_part2
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_2_2_part2
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_2_3_part4
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_2_4_part1
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_2_4_part2b
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.pseudoderivableSet_union_waitRules
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.pseudoderivableSet_rankedProd_eq_derivableSet
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.rankedProd_onote_wf
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.rankedProd_L1_wf
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_11_1_part3
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_5_1_deriv
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_5_2_deriv
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_8_3_deriv
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.lemma_12_1_abstract
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.cut_elimination_veblen
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.cut_elimination_finite
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.cut_free_consistent
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.cinf_consistent
#print axioms LogicUnity.CrossRepo.CarlsonRankedBetaCalculus.r1calc_cut_elim_towers

