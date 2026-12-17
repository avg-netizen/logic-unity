import LogicUnity.CrossRepo.SubtleOmegaMeasurable
import LogicUnity.CrossRepo.RoadmapTriples

/-!
# Iterated Normal Measure Seeds Form a Full `T`-Clique & Named-Subset Separation

For any well-order `Ω` equipped with a `SubtleOmega.NormalMeasure M`, we construct the
finite-support iterated ultrapower `IterUlt M` (the direct limit of the finite product
ultrapowers `Ω^n / U^n` along coordinate-prefix projections) and prove:

1. `IterUlt M` is a well-order (`LinearOrder` and `WellFoundedLT`).
2. **Normality support reduction**: every element strictly below the `i`-th canonical seed
   `seed M i` has a representative depending only on the first `i` coordinates.
3. **Łoś transfer for `RecursiveTriples.T`**: the ultraproduct relation `TStar M` coincides
   with the canonical recursive `RecursiveTriples.T` on `IterUlt M`.
4. **Seed clique theorem**: for every `i`, `T (seed M i) (seed M (i + 1)) (seed M (i + 2))`
   holds in `IterUlt M`, and therefore `T (seed M i) (seed M j) (seed M k)` holds for all
   `i < j < k` (the seeds form a full `T`-clique).
5. **Factor maps**: every strictly increasing slot reindexing `σ : ℕ → ℕ` induces an
   embedding `shiftMap M σ hσ : IterUlt M → IterUlt M` that sends `seed M i ↦ seed M (σ i)`,
   fixes every element below `seed M i` whenever `σ` fixes `{0, …, i - 1}`, and preserves
   and reflects both `T` and every lifted named subset `liftSet M A`.
6. **Named-subset separation**: pure `T`-tables on seeds are identical for any two normal
   measures on `Ω`, while single-seed named-subset tests `seed M 0 ∈ liftSet M A` (and
   equivalently `seed M i ∈ liftSet M A` for any `i`) exactly separate distinct normal
   measures on `Ω`.
-/

namespace LogicUnity.CrossRepo.NormalMeasureSeedClique

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-! ### Part 1: Finite Product Ultrafilter Quantifier `ForAllAE` -/

/-- The `n`-fold Fubini product ultrafilter quantifier on `Fin n → Ω`,
ordered so that coordinate `0` is outermost and coordinate `n - 1` is innermost. -/
def ForAllAE (M : NormalMeasure Ω) : (n : ℕ) → ((Fin n → Ω) → Prop) → Prop
  | 0, P => P Fin.elim0
  | n + 1, P => {x : Ω | ForAllAE M n (fun xs => P (Fin.cons x xs))} ∈ M.U

namespace ForAllAE

variable {M : NormalMeasure Ω}

theorem univ (n : ℕ) : ForAllAE M n (fun _ => True) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change {x : Ω | ForAllAE M n (fun _ => True)} ∈ M.U
    have : {x : Ω | ForAllAE M n (fun _ => True)} = Set.univ := by
      ext x; simp [ih]
    rw [this]
    exact Filter.univ_mem

theorem mono {n : ℕ} {P Q : (Fin n → Ω) → Prop}
    (hPQ : ∀ xs, P xs → Q xs) (hP : ForAllAE M n P) : ForAllAE M n Q := by
  induction n with
  | zero => exact hPQ Fin.elim0 hP
  | succ n ih =>
    exact Filter.mem_of_superset hP fun x hx => ih (fun xs => hPQ (Fin.cons x xs)) hx

theorem of_forall {n : ℕ} {P : (Fin n → Ω) → Prop} (h : ∀ xs, P xs) : ForAllAE M n P :=
  mono (fun xs _ => h xs) (univ n)

theorem and {n : ℕ} {P Q : (Fin n → Ω) → Prop}
    (hP : ForAllAE M n P) (hQ : ForAllAE M n Q) :
    ForAllAE M n (fun xs => P xs ∧ Q xs) := by
  induction n with
  | zero => exact ⟨hP, hQ⟩
  | succ n ih =>
    exact Filter.mem_of_superset (M.U.inter_mem hP hQ) fun x ⟨hxP, hxQ⟩ => ih hxP hxQ

theorem and_iff {n : ℕ} {P Q : (Fin n → Ω) → Prop} :
    ForAllAE M n (fun xs => P xs ∧ Q xs) ↔ ForAllAE M n P ∧ ForAllAE M n Q :=
  ⟨fun h => ⟨mono (fun _ hx => hx.1) h, mono (fun _ hx => hx.2) h⟩, fun ⟨hP, hQ⟩ => and hP hQ⟩

theorem not_iff {n : ℕ} {P : (Fin n → Ω) → Prop} :
    ForAllAE M n (fun xs => ¬ P xs) ↔ ¬ ForAllAE M n P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change {x : Ω | ForAllAE M n (fun xs => ¬ P (Fin.cons x xs))} ∈ M.U ↔
      {x : Ω | ForAllAE M n (fun xs => P (Fin.cons x xs))} ∉ M.U
    have hset : {x : Ω | ForAllAE M n (fun xs => ¬ P (Fin.cons x xs))} =
        {x : Ω | ForAllAE M n (fun xs => P (Fin.cons x xs))}ᶜ := by
      ext x
      simp [ih]
    rw [hset]
    exact Ultrafilter.compl_mem_iff_notMem

theorem nonempty {n : ℕ} {P : (Fin n → Ω) → Prop} (h : ForAllAE M n P) :
    ∃ xs : Fin n → Ω, P xs := by
  induction n with
  | zero => exact ⟨Fin.elim0, h⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := M.U.nonempty_of_mem h
    obtain ⟨xs, hxs⟩ := ih hx
    exact ⟨Fin.cons x xs, hxs⟩

theorem const_iff (n : ℕ) (p : Prop) :
    ForAllAE M n (fun _ => p) ↔ p := by
  constructor
  · intro h
    obtain ⟨_, hp⟩ := nonempty h
    exact hp
  · intro hp
    exact of_forall (fun _ => hp)

theorem countable {n : ℕ} {P : ℕ → (Fin n → Ω) → Prop}
    (h : ∀ k, ForAllAE M n (P k)) :
    ForAllAE M n (fun xs => ∀ k, P k xs) := by
  induction n with
  | zero => exact fun k => h k
  | succ n ih =>
    exact Filter.mem_of_superset (M.countable _ h) fun x hx =>
      ih (fun k => Set.mem_iInter.mp hx k)

theorem finset_forall {ι : Type*} {n : ℕ} (S : Finset ι) {P : ι → (Fin n → Ω) → Prop}
    (h : ∀ i ∈ S, ForAllAE M n (P i)) :
    ForAllAE M n (fun xs => ∀ i ∈ S, P i xs) := by
  classical
  induction S using Finset.induction with
  | empty => exact of_forall (fun _ _ hi => False.elim (Finset.notMem_empty _ hi))
  | @insert a S ha ih =>
    have h1 : ForAllAE M n (P a) := h a (Finset.mem_insert_self a S)
    have h2 : ForAllAE M n (fun xs => ∀ i ∈ S, P i xs) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact mono (fun xs ⟨haP, hSP⟩ i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact haP
      · exact hSP i hiS) (and h1 h2)

theorem const_nat {n : ℕ} (f : (Fin n → Ω) → ℕ) :
    ∃ k : ℕ, ForAllAE M n (fun xs => f xs = k) := by
  by_contra h
  push Not at h
  have hall : ForAllAE M n (fun xs => ∀ k, f xs ≠ k) :=
    countable (fun k => not_iff.mpr (h k))
  obtain ⟨xs, hxs⟩ := nonempty hall
  exact hxs (f xs) rfl

/-- Order-preserving reindexing preserves and reflects `ForAllAE`. -/
theorem comp_strictMono : ∀ {n m : ℕ} (σ : Fin m → Fin n) (_hσ : StrictMono σ)
    (P : (Fin m → Ω) → Prop),
    ForAllAE M n (fun xs => P (xs ∘ σ)) ↔ ForAllAE M m P
  | 0, m, σ, _, P => by
    cases m with
    | zero =>
      have : (Fin.elim0 : Fin 0 → Ω) ∘ σ = Fin.elim0 := funext fun i => i.elim0
      simp [ForAllAE, this]
    | succ m' => exact (σ 0).elim0
  | n + 1, 0, σ, _, P => by
    have : ∀ xs : Fin (n + 1) → Ω, xs ∘ σ = Fin.elim0 :=
      fun xs => funext fun i => i.elim0
    simp only [this]
    exact const_iff (n + 1) (P Fin.elim0)
  | n + 1, m + 1, σ, hσ, P => by
    by_cases h0 : σ 0 = 0
    · let σ' : Fin m → Fin n := fun i =>
        (σ i.succ).pred (by
          intro heq
          have hlt : σ 0 < σ i.succ := hσ (Fin.succ_pos i)
          rw [h0, heq] at hlt
          exact lt_irrefl _ hlt)
      have hσ' : StrictMono σ' := fun i j hij =>
        Fin.pred_lt_pred_iff.mpr (hσ (Fin.succ_lt_succ_iff.mpr hij))
      have hcomp : ∀ (x : Ω) (xs : Fin n → Ω),
          (Fin.cons x xs) ∘ σ = Fin.cons x (xs ∘ σ') := by
        intro x xs
        funext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j =>
          simp only [Function.comp_apply, Fin.cons_succ]
          have hne : σ j.succ ≠ 0 := by
            intro heq
            have hlt : σ 0 < σ j.succ := hσ (Fin.succ_pos j)
            rw [h0, heq] at hlt
            exact lt_irrefl _ hlt
          have hsucc : (σ' j).succ = σ j.succ := Fin.succ_pred _ hne
          rw [← hsucc, Fin.cons_succ]
      change {x : Ω | ForAllAE M n (fun xs => P ((Fin.cons x xs) ∘ σ))} ∈ M.U ↔
        {x : Ω | ForAllAE M m (fun zs => P (Fin.cons x zs))} ∈ M.U
      have hset : {x : Ω | ForAllAE M n (fun xs => P ((Fin.cons x xs) ∘ σ))} =
          {x : Ω | ForAllAE M m (fun zs => P (Fin.cons x zs))} := by
        ext x
        simp only [Set.mem_setOf_eq, hcomp]
        exact comp_strictMono σ' hσ' (fun zs => P (Fin.cons x zs))
      rw [hset]
    · let σ' : Fin (m + 1) → Fin n := fun i =>
        (σ i).pred (by
          intro heq
          rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
          · exact h0 heq
          · have hlt : σ 0 < σ i := hσ hpos
            rw [heq] at hlt
            exact absurd hlt (Fin.not_lt_zero _))
      have hσ' : StrictMono σ' := fun i j hij =>
        Fin.pred_lt_pred_iff.mpr (hσ hij)
      have hcomp : ∀ (x : Ω) (xs : Fin n → Ω),
          (Fin.cons x xs) ∘ σ = xs ∘ σ' := by
        intro x xs
        funext i
        simp only [Function.comp_apply]
        have hne : σ i ≠ 0 := by
          intro heq
          rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
          · exact h0 heq
          · have hlt : σ 0 < σ i := hσ hpos
            rw [heq] at hlt
            exact absurd hlt (Fin.not_lt_zero _)
        have hsucc : (σ' i).succ = σ i := Fin.succ_pred _ hne
        rw [← hsucc, Fin.cons_succ]
      change {x : Ω | ForAllAE M n (fun xs => P ((Fin.cons x xs) ∘ σ))} ∈ M.U ↔
        ForAllAE M (m + 1) P
      have hset : {x : Ω | ForAllAE M n (fun xs => P ((Fin.cons x xs) ∘ σ))} =
          {x : Ω | ForAllAE M n (fun xs => P (xs ∘ σ'))} := by
        ext x
        simp only [Set.mem_setOf_eq, hcomp]
      rw [hset]
      have hconst : {x : Ω | ForAllAE M n (fun xs => P (xs ∘ σ'))} ∈ M.U ↔
          ForAllAE M n (fun xs => P (xs ∘ σ')) := by
        by_cases hp : ForAllAE M n (fun xs => P (xs ∘ σ'))
        · simp only [hp, Set.setOf_true, iff_true]
          exact Filter.univ_mem
        · simp only [hp, Set.setOf_false, iff_false]
          exact Ultrafilter.empty_notMem
      rw [hconst]
      exact comp_strictMono σ' hσ' P

theorem castLE_iff {n m : ℕ} (h : m ≤ n) (P : (Fin m → Ω) → Prop) :
    ForAllAE M n (fun xs => P (xs ∘ Fin.castLE h)) ↔ ForAllAE M m P :=
  comp_strictMono (Fin.castLE h) (fun _ _ hij => hij) P

theorem coord_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    ForAllAE M n (fun xs => xs i < xs j) := by
  let σ : Fin 2 → Fin n := ![i, j]
  have hσ : StrictMono σ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [σ]
  have h2 : ForAllAE M 2 (fun ys => ys 0 < ys 1) := by
    change {x : Ω | {y : Ω | x < y} ∈ M.U} ∈ M.U
    have : {x : Ω | {y : Ω | x < y} ∈ M.U} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact M.tail x
    rw [this]
    exact Filter.univ_mem
  have h := (comp_strictMono σ hσ (fun ys => ys 0 < ys 1)).mpr h2
  simpa [σ] using h

end ForAllAE

/-! ### Part 2: Finite-Support Iterated Ultrapower `IterUlt M` -/

/-- A raw finite-support representative: a function on `Fin arity → Ω`. -/
structure Raw (Ω : Type u) where
  arity : ℕ
  fn : (Fin arity → Ω) → Ω

namespace Raw

def evalAt (a : Raw Ω) {N : ℕ} (h : a.arity ≤ N) (xs : Fin N → Ω) : Ω :=
  a.fn (xs ∘ Fin.castLE h)

omit [LinearOrder Ω] in
@[simp] theorem evalAt_comp_castLE (a : Raw Ω) {N₁ N₂ : ℕ}
    (h₁ : a.arity ≤ N₁) (h₁₂ : N₁ ≤ N₂) (xs : Fin N₂ → Ω) :
    a.evalAt h₁ (xs ∘ Fin.castLE h₁₂) = a.evalAt (h₁.trans h₁₂) xs := rfl

def Equiv (M : NormalMeasure Ω) (a b : Raw Ω) : Prop :=
  ForAllAE M (max a.arity b.arity)
    (fun xs => a.evalAt (le_max_left _ _) xs = b.evalAt (le_max_right _ _) xs)

def Lt (M : NormalMeasure Ω) (a b : Raw Ω) : Prop :=
  ForAllAE M (max a.arity b.arity)
    (fun xs => a.evalAt (le_max_left _ _) xs < b.evalAt (le_max_right _ _) xs)

theorem equiv_iff_at {M : NormalMeasure Ω} {a b : Raw Ω} {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) :
    Equiv M a b ↔ ForAllAE M N (fun xs => a.evalAt ha xs = b.evalAt hb xs) := by
  have hmax : max a.arity b.arity ≤ N := max_le ha hb
  exact (ForAllAE.castLE_iff hmax _).symm

theorem lt_iff_at {M : NormalMeasure Ω} {a b : Raw Ω} {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) :
    Lt M a b ↔ ForAllAE M N (fun xs => a.evalAt ha xs < b.evalAt hb xs) := by
  have hmax : max a.arity b.arity ≤ N := max_le ha hb
  exact (ForAllAE.castLE_iff hmax _).symm

def setoid (M : NormalMeasure Ω) : Setoid (Raw Ω) where
  r := Equiv M
  iseqv := {
    refl := fun a => (equiv_iff_at le_rfl le_rfl).mpr (ForAllAE.of_forall fun _ => rfl)
    symm := fun {a b} h => by
      rw [equiv_iff_at (le_max_left a.arity b.arity) (le_max_right a.arity b.arity)] at h
      rw [equiv_iff_at (le_max_right a.arity b.arity) (le_max_left a.arity b.arity)]
      exact ForAllAE.mono (fun _ hx => hx.symm) h
    trans := fun {a b c} hab hbc => by
      let N := max (max a.arity b.arity) c.arity
      have ha : a.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      have hb : b.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      have hc : c.arity ≤ N := le_max_right _ _
      rw [equiv_iff_at ha hb] at hab
      rw [equiv_iff_at hb hc] at hbc
      rw [equiv_iff_at ha hc]
      exact ForAllAE.mono (fun _ ⟨h1, h2⟩ => h1.trans h2) (ForAllAE.and hab hbc)
  }

end Raw

/-- The finite-support iterated ultrapower of `Ω` by the normal measure `M`. -/
def IterUlt (M : NormalMeasure Ω) : Type u :=
  Quotient (Raw.setoid M)

namespace IterUlt

variable {M : NormalMeasure Ω}

def mk (a : Raw Ω) : IterUlt M := Quotient.mk (Raw.setoid M) a

theorem mk_eq_iff {a b : Raw Ω} :
    (mk a : IterUlt M) = mk b ↔ Raw.Equiv M a b :=
  Quotient.eq (r := Raw.setoid M)

def lt (x y : IterUlt M) : Prop :=
  Quotient.lift₂ (Raw.Lt M) (by
    intro a₁ b₁ a₂ b₂ ha hb
    change Raw.Equiv M a₁ a₂ at ha
    change Raw.Equiv M b₁ b₂ at hb
    let N := max (max a₁.arity b₁.arity) (max a₂.arity b₂.arity)
    have ha₁ : a₁.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hb₁ : b₁.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have ha₂ : a₂.arity ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hb₂ : b₂.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    rw [Raw.equiv_iff_at ha₁ ha₂] at ha
    rw [Raw.equiv_iff_at hb₁ hb₂] at hb
    rw [Raw.lt_iff_at ha₁ hb₁, Raw.lt_iff_at ha₂ hb₂]
    exact propext ⟨
      fun h => ForAllAE.mono (fun _ ⟨⟨e1, e2⟩, hlt⟩ => by rwa [← e1, ← e2])
        (ForAllAE.and (ForAllAE.and ha hb) h),
      fun h => ForAllAE.mono (fun _ ⟨⟨e1, e2⟩, hlt⟩ => by rwa [e1, e2])
        (ForAllAE.and (ForAllAE.and ha hb) h)⟩) x y

instance : LT (IterUlt M) := ⟨lt⟩

theorem mk_lt_mk {a b : Raw Ω} :
    (mk a : IterUlt M) < mk b ↔ Raw.Lt M a b := Iff.rfl

theorem lt_irrefl' (x : IterUlt M) : ¬ (x < x) := by
  induction x using Quotient.ind with
  | _ a =>
    intro h
    obtain ⟨xs, hxs⟩ := ForAllAE.nonempty h
    exact lt_irrefl _ hxs

theorem lt_trans' {x y z : IterUlt M} (hxy : x < y) (hyz : y < z) : x < z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change Raw.Lt M a b at hxy
  change Raw.Lt M b c at hyz
  change Raw.Lt M a c
  let N := max (max a.arity b.arity) c.arity
  have ha : a.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c.arity ≤ N := le_max_right _ _
  rw [Raw.lt_iff_at ha hb] at hxy
  rw [Raw.lt_iff_at hb hc] at hyz
  rw [Raw.lt_iff_at ha hc]
  exact ForAllAE.mono (fun _ ⟨h1, h2⟩ => h1.trans h2) (ForAllAE.and hxy hyz)

theorem lt_trichotomy' (x y : IterUlt M) : x < y ∨ x = y ∨ y < x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  by_cases hlt : ForAllAE M N (fun xs => a.evalAt ha xs < b.evalAt hb xs)
  · exact Or.inl ((Raw.lt_iff_at ha hb).mpr hlt)
  · by_cases heq : ForAllAE M N (fun xs => a.evalAt ha xs = b.evalAt hb xs)
    · exact Or.inr (Or.inl (mk_eq_iff.mpr ((Raw.equiv_iff_at ha hb).mpr heq)))
    · refine Or.inr (Or.inr ((Raw.lt_iff_at hb ha).mpr ?_))
      have h1 : ForAllAE M N (fun xs => ¬ a.evalAt ha xs < b.evalAt hb xs) :=
        ForAllAE.not_iff.mpr hlt
      have h2 : ForAllAE M N (fun xs => ¬ a.evalAt ha xs = b.evalAt hb xs) :=
        ForAllAE.not_iff.mpr heq
      exact ForAllAE.mono (fun xs ⟨hnl, hne⟩ =>
        (lt_trichotomy (a.evalAt ha xs) (b.evalAt hb xs)).resolve_left hnl |>.resolve_left hne)
        (ForAllAE.and h1 h2)

noncomputable instance : LinearOrder (IterUlt M) :=
  letI : DecidableEq (IterUlt M) := Classical.decEq _
  letI : LE (IterUlt M) := ⟨fun x y => x < y ∨ x = y⟩
  letI : DecidableLE (IterUlt M) := fun _ _ => Classical.propDecidable _
  letI : DecidableLT (IterUlt M) := fun _ _ => Classical.propDecidable _
  { le := fun x y => x < y ∨ x = y
    lt := (· < ·)
    le_refl := fun _ => Or.inr rfl
    le_trans := fun _ _ _ h1 h2 => by
      rcases h1 with h1 | rfl
      · rcases h2 with h2 | rfl
        · exact Or.inl (lt_trans' h1 h2)
        · exact Or.inl h1
      · exact h2
    lt_iff_le_not_ge := fun x y => by
      constructor
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (h' | rfl)
        · exact lt_irrefl' _ (lt_trans' h h')
        · exact lt_irrefl' _ h
      · rintro ⟨h | rfl, hnot⟩
        · exact h
        · exact False.elim (hnot (Or.inr rfl))
    le_antisymm := fun x y h1 h2 => by
      rcases h1 with h1 | rfl
      · rcases h2 with h2 | rfl
        · exact False.elim (lt_irrefl' _ (lt_trans' h1 h2))
        · rfl
      · rfl
    le_total := fun x y => by
      rcases lt_trichotomy' x y with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h)
    toDecidableLE := fun _ _ => Classical.propDecidable _
    toDecidableEq := Classical.decEq _
    toDecidableLT := fun _ _ => Classical.propDecidable _ }

/-! ### Part 3: Well-Foundedness of `IterUlt M` -/

/-- Remaining-coordinates `ForAllAE` evaluation after fixing a prefix `p : Fin m → Ω`. -/
def GoodPrefix (M : NormalMeasure Ω) :
    (n : ℕ) → ((Fin n → Ω) → Prop) → (m : ℕ) → (Fin m → Ω) → Prop
  | 0, P, _, _ => P Fin.elim0
  | n + 1, P, 0, _ => ForAllAE M (n + 1) P
  | n + 1, P, m + 1, p =>
      GoodPrefix M n (fun xs => P (Fin.cons (p 0) xs)) m (p ∘ Fin.succ)

theorem goodPrefix_zero (n : ℕ) (P : (Fin n → Ω) → Prop) :
    GoodPrefix M n P 0 Fin.elim0 ↔ ForAllAE M n P := by
  cases n <;> rfl

theorem goodPrefix_snoc_mem : ∀ (n : ℕ) (P : (Fin n → Ω) → Prop) (m : ℕ) (p : Fin m → Ω),
    GoodPrefix M n P m p →
    {x : Ω | GoodPrefix M n P (m + 1) (Fin.snoc (α := fun _ => Ω) p x)} ∈ M.U
  | 0, P, m, p, hp => by
    have : {x : Ω | GoodPrefix M 0 P (m + 1) (Fin.snoc (α := fun _ => Ω) p x)} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, GoodPrefix]
      exact hp
    rw [this]; exact Filter.univ_mem
  | n + 1, P, 0, p, hp => by
    have hset : {x : Ω | GoodPrefix M (n + 1) P 1 (Fin.snoc (α := fun _ => Ω) p x)} =
        {x : Ω | ForAllAE M n (fun xs => P (Fin.cons x xs))} := by
      ext x
      simp only [Set.mem_setOf_eq, GoodPrefix]
      have h0 : Fin.snoc (α := fun _ => Ω) p x 0 = x := by simp [Fin.snoc]
      have hs : Fin.snoc (α := fun _ => Ω) p x ∘ Fin.succ = Fin.elim0 := funext fun i => i.elim0
      rw [h0, hs]
      exact goodPrefix_zero (M := M) n _
    rw [hset]
    exact hp
  | n + 1, P, m + 1, p, hp => by
    have hset : {x : Ω | GoodPrefix M (n + 1) P (m + 2) (Fin.snoc (α := fun _ => Ω) p x)} =
        {x : Ω | GoodPrefix M n (fun xs => P (Fin.cons (p 0) xs)) (m + 1)
          (Fin.snoc (α := fun _ => Ω) (p ∘ Fin.succ) x)} := by
      ext x
      simp only [Set.mem_setOf_eq, GoodPrefix]
      have h0 : Fin.snoc (α := fun _ => Ω) p x 0 = p 0 := by simp [Fin.snoc]; rfl
      have hs : (Fin.snoc (α := fun _ => Ω) p x) ∘ Fin.succ =
          Fin.snoc (α := fun _ => Ω) (p ∘ Fin.succ) x := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [Fin.snoc]
        | cast j => simp [Fin.snoc]; rfl
      rw [h0, hs]
    rw [hset]
    exact goodPrefix_snoc_mem n (fun xs => P (Fin.cons (p 0) xs)) m (p ∘ Fin.succ) hp

theorem goodPrefix_of_ge : ∀ (n : ℕ) (P : (Fin n → Ω) → Prop) (m : ℕ) (h : n ≤ m) (p : Fin m → Ω),
    GoodPrefix M n P m p ↔ P (p ∘ Fin.castLE h)
  | 0, P, m, h, p => by
    have : p ∘ Fin.castLE h = Fin.elim0 := funext fun i => i.elim0
    simp [GoodPrefix, this]
  | n + 1, P, 0, h, _ => by omega
  | n + 1, P, m + 1, h, p => by
    simp only [GoodPrefix]
    have h' : n ≤ m := Nat.le_of_succ_le_succ h
    rw [goodPrefix_of_ge n _ m h' (p ∘ Fin.succ)]
    have hcomp : Fin.cons (p 0) ((p ∘ Fin.succ) ∘ Fin.castLE h') = p ∘ Fin.castLE h := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcomp]

theorem no_descending_seq [WellFoundedLT Ω] :
    ¬ ∃ f : ℕ → IterUlt M, ∀ k, f (k + 1) < f k := by
  rintro ⟨f, hdec⟩
  choose r hr using fun k => Quotient.exists_rep (f k)
  let N : ℕ → ℕ := fun k => max (r k).arity (r (k + 1)).arity
  let P : (k : ℕ) → (Fin (N k) → Ω) → Prop := fun k xs =>
    (r (k + 1)).evalAt (le_max_right _ _) xs < (r k).evalAt (le_max_left _ _) xs
  have hP : ∀ k, ForAllAE M (N k) (P k) := fun k => by
    have hk := hdec k
    rw [← hr k, ← hr (k + 1)] at hk
    exact (Raw.lt_iff_at (le_max_right (r k).arity (r (k + 1)).arity)
      (le_max_left (r k).arity (r (k + 1)).arity)).mp hk
  have step : ∀ (m : ℕ) (p : Fin m → Ω), (∀ k, GoodPrefix M (N k) (P k) m p) →
      ∃ x : Ω, ∀ k, GoodPrefix M (N k) (P k) (m + 1) (Fin.snoc (α := fun _ => Ω) p x) := by
    intro m p hp
    have hmem : (⋂ k, {x : Ω | GoodPrefix M (N k) (P k) (m + 1)
        (Fin.snoc (α := fun _ => Ω) p x)}) ∈ M.U :=
      M.countable _ (fun k => goodPrefix_snoc_mem (N k) (P k) m p (hp k))
    obtain ⟨x, hx⟩ := M.U.nonempty_of_mem hmem
    exact ⟨x, fun k => Set.mem_iInter.mp hx k⟩
  let seq : (m : ℕ) → {p : Fin m → Ω // ∀ k, GoodPrefix M (N k) (P k) m p} :=
    Nat.rec ⟨Fin.elim0, fun k => (goodPrefix_zero (N k) (P k)).mpr (hP k)⟩
      (fun m prev =>
        ⟨Fin.snoc (α := fun _ => Ω) prev.val (Classical.choose (step m prev.val prev.property)),
          Classical.choose_spec (step m prev.val prev.property)⟩)
  let α : ℕ → Ω := fun i => (seq (i + 1)).val (Fin.last i)
  have hseq : ∀ (m : ℕ) (i : Fin m), (seq m).val i = α i.val := by
    intro m
    induction m with
    | zero => intro i; exact i.elim0
    | succ m ih =>
      intro i
      cases i using Fin.lastCases with
      | last => rfl
      | cast j =>
        change Fin.snoc (α := fun _ => Ω) (seq m).val _ (Fin.castSucc j) = α j.val
        rw [Fin.snoc_castSucc]
        exact ih j
  have hchain : ∀ k : ℕ, (r (k + 1)).fn (fun i => α i.val) < (r k).fn (fun i => α i.val) := by
    intro k
    have hk := (goodPrefix_of_ge (N k) (P k) (N k) le_rfl (seq (N k)).val).mp
      ((seq (N k)).property k)
    have h1 : (seq (N k)).val ∘ Fin.castLE le_rfl = fun i => α i.val := by
      funext i; exact hseq (N k) i
    rw [h1] at hk
    exact hk
  let g : ℕ → Ω := fun k => (r k).fn (fun i => α i.val)
  have hwf : ∀ x : Ω, ∀ k : ℕ, g k = x → False := fun x =>
    WellFoundedLT.induction (motive := fun x => ∀ k, g k = x → False) x fun x ih k hkx =>
      ih (g (k + 1)) (hkx ▸ hchain k) (k + 1) rfl
  exact hwf (g 0) 0 rfl

instance [WellFoundedLT Ω] : WellFoundedLT (IterUlt M) := by
  refine ⟨⟨fun x₀ => ?_⟩⟩
  by_contra hnot
  have step : ∀ x : IterUlt M, ¬ Acc (· < ·) x → ∃ y : IterUlt M, y < x ∧ ¬ Acc (· < ·) y := by
    intro x hx
    by_contra hall
    push Not at hall
    exact hx (Acc.intro x hall)
  let f : ℕ → {x : IterUlt M // ¬ Acc (· < ·) x} :=
    Nat.rec ⟨x₀, hnot⟩ fun _ prev =>
      ⟨Classical.choose (step prev.val prev.property),
        (Classical.choose_spec (step prev.val prev.property)).2⟩
  exact no_descending_seq ⟨fun k => (f k).val, fun k =>
    (Classical.choose_spec (step (f k).val (f k).property)).1⟩

end IterUlt

/-! ### Part 4: Normality Support-Reduction Lemma -/

/-- Diagonal intersection implies `< Ω`-completeness. -/
theorem normal_lt_complete (M : NormalMeasure Ω) (a : Ω) (H : Ω → Set Ω)
    (hH : ∀ c < a, H c ∈ M.U) :
    {x : Ω | ∀ c < a, x ∈ H c} ∈ M.U := by
  let H' : Ω → Set Ω := fun c => if c < a then H c else Set.univ
  have hH' : ∀ c, H' c ∈ M.U := fun c => by
    dsimp [H']
    split_ifs with h
    · exact hH c h
    · exact Filter.univ_mem
  have hD := M.diag H' hH'
  exact Filter.mem_of_superset (M.U.inter_mem hD (M.tail a)) fun x ⟨hxD, hxa⟩ c hca => by
    have hcx : c < x := hca.trans hxa
    have := hxD c hcx
    simpa [H', hca] using this

/-- Every function bounded by `a` a.e. is constant a.e. -/
theorem normal_const_of_lt (M : NormalMeasure Ω) (a : Ω) (g : Ω → Ω)
    (hg : {x : Ω | g x < a} ∈ M.U) :
    ∃ c < a, {x : Ω | g x = c} ∈ M.U := by
  by_contra h
  push Not at h
  have hne : ∀ c < a, {x : Ω | g x ≠ c} ∈ M.U := fun c hca =>
    Ultrafilter.compl_mem_iff_notMem.mpr (h c hca)
  have hall := normal_lt_complete M a (fun c => {x : Ω | g x ≠ c}) hne
  obtain ⟨x, hxa, hne_x⟩ := M.U.nonempty_of_mem (M.U.inter_mem hg hall)
  exact hne_x (g x) hxa rfl

/-- Every regressive function on a measure-one set is constant a.e. -/
theorem normal_const_of_regressive (M : NormalMeasure Ω) (g : Ω → Ω)
    (hg : {x : Ω | g x < x} ∈ M.U) :
    ∃ c : Ω, {x : Ω | g x = c} ∈ M.U := by
  by_contra h
  push Not at h
  have hne : ∀ c : Ω, {x : Ω | g x ≠ c} ∈ M.U := fun c =>
    Ultrafilter.compl_mem_iff_notMem.mpr (h c)
  have hD := M.diag (fun c => {x : Ω | g x ≠ c}) hne
  obtain ⟨x, hgx, hne_x⟩ := M.U.nonempty_of_mem (M.U.inter_mem hg hD)
  exact hne_x (g x) hgx rfl

namespace ForAllAE

variable {M : NormalMeasure Ω}

theorem const_of_lt : ∀ (n : ℕ) (a : Ω) (g : (Fin n → Ω) → Ω),
    ForAllAE M n (fun xs => g xs < a) →
    ∃ c < a, ForAllAE M n (fun xs => g xs = c)
  | 0, a, g, hg => ⟨g Fin.elim0, hg, rfl⟩
  | n + 1, a, g, hg => by
    classical
    let c : Ω → Ω := fun x =>
      if h : ForAllAE M n (fun ys => g (Fin.cons x ys) < a) then
        Classical.choose (const_of_lt n a (fun ys => g (Fin.cons x ys)) h)
      else a
    have hc_lt : {x : Ω | c x < a} ∈ M.U :=
      Filter.mem_of_superset hg fun x hx => by
        have hx' : ForAllAE M n (fun ys => g (Fin.cons x ys) < a) := hx
        dsimp only [Set.mem_setOf_eq, c]
        rw [dif_pos hx']
        exact (Classical.choose_spec (const_of_lt n a (fun ys => g (Fin.cons x ys)) hx')).1
    obtain ⟨c₀, hc₀a, hc₀_eq⟩ := normal_const_of_lt M a c hc_lt
    refine ⟨c₀, hc₀a, ?_⟩
    exact Filter.mem_of_superset (M.U.inter_mem hg hc₀_eq) fun x ⟨hx, hxeq⟩ => by
      have hx' : ForAllAE M n (fun ys => g (Fin.cons x ys) < a) := hx
      have hspec := (Classical.choose_spec (const_of_lt n a (fun ys => g (Fin.cons x ys)) hx')).2
      have hcx : Classical.choose (const_of_lt n a (fun ys => g (Fin.cons x ys)) hx') = c₀ := by
        dsimp only [Set.mem_setOf_eq, c] at hxeq
        rwa [dif_pos hx'] at hxeq
      rwa [hcx] at hspec

/-- Normality support reduction: if `f xs < xs i` a.e., then `f xs` depends only on
the first `i` coordinates `0, …, i - 1`. -/
theorem support_reduce_at_seed : ∀ (i n : ℕ) (h : i < n) (f : (Fin n → Ω) → Ω),
    ForAllAE M n (fun xs => f xs < xs ⟨i, h⟩) →
    ∃ g : (Fin i → Ω) → Ω, ForAllAE M n (fun xs => f xs = g (xs ∘ Fin.castLE h.le))
  | 0, 0, h, _, _ => absurd h (Nat.not_lt_zero 0)
  | 0, m + 1, _, f, hf => by
    classical
    let c : Ω → Ω := fun x =>
      if h : ForAllAE M m (fun ys => f (Fin.cons x ys) < x) then
        Classical.choose (const_of_lt m x (fun ys => f (Fin.cons x ys)) h)
      else x
    have hc_lt : {x : Ω | c x < x} ∈ M.U :=
      Filter.mem_of_superset hf fun x hx => by
        have hx' : ForAllAE M m (fun ys => f (Fin.cons x ys) < x) := hx
        dsimp only [Set.mem_setOf_eq, c]
        rw [dif_pos hx']
        exact (Classical.choose_spec (const_of_lt m x (fun ys => f (Fin.cons x ys)) hx')).1
    obtain ⟨c₀, hc₀⟩ := normal_const_of_regressive M c hc_lt
    refine ⟨fun _ => c₀, ?_⟩
    exact Filter.mem_of_superset (M.U.inter_mem hf hc₀) fun x ⟨hx, hxeq⟩ => by
      have hx' : ForAllAE M m (fun ys => f (Fin.cons x ys) < x) := hx
      have hspec := (Classical.choose_spec (const_of_lt m x (fun ys => f (Fin.cons x ys)) hx')).2
      have hcx : Classical.choose (const_of_lt m x (fun ys => f (Fin.cons x ys)) hx') = c₀ := by
        dsimp only [Set.mem_setOf_eq, c] at hxeq
        rwa [dif_pos hx'] at hxeq
      rwa [hcx] at hspec
  | i + 1, 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, m + 1, h, f, hf => by
    classical
    have hi : i < m := Nat.lt_of_succ_lt_succ h
    have hnonempty : Nonempty Ω := ⟨(M.U.nonempty_of_mem Filter.univ_mem).choose⟩
    let dflt : Ω := Classical.arbitrary Ω
    let gx : Ω → (Fin i → Ω) → Ω := fun x =>
      if hx : ForAllAE M m (fun ys => f (Fin.cons x ys) < ys ⟨i, hi⟩) then
        Classical.choose (support_reduce_at_seed i m hi (fun ys => f (Fin.cons x ys)) hx)
      else fun _ => dflt
    refine ⟨fun ps => gx (ps 0) (ps ∘ Fin.succ), ?_⟩
    exact Filter.mem_of_superset hf fun x hx => by
      have hx' : ForAllAE M m (fun ys => f (Fin.cons x ys) < ys ⟨i, hi⟩) := hx
      have hspec := Classical.choose_spec
        (support_reduce_at_seed i m hi (fun ys => f (Fin.cons x ys)) hx')
      refine ForAllAE.mono (fun ys hys => ?_) hspec
      change f (Fin.cons x ys) = gx x (ys ∘ Fin.castLE hi.le)
      dsimp only [gx]
      rw [dif_pos hx']
      exact hys

end ForAllAE

/-! ### Part 5: Canonical Seeds & Support Reduction in `IterUlt M` -/

namespace IterUlt

variable {M : NormalMeasure Ω}

/-- The `i`-th canonical seed `κ_i` in the finite-support iterated ultrapower `IterUlt M`,
represented by the projection onto coordinate `i`. -/
def seed (M : NormalMeasure Ω) (i : ℕ) : IterUlt M :=
  mk ⟨i + 1, fun xs => xs (Fin.last i)⟩

theorem seed_strictMono (M : NormalMeasure Ω) : StrictMono (seed M) := by
  intro i j hij
  change Raw.Lt M ⟨i + 1, fun xs => xs (Fin.last i)⟩ ⟨j + 1, fun xs => xs (Fin.last j)⟩
  rw [Raw.lt_iff_at (N := j + 1) (by dsimp; omega) le_rfl]
  exact ForAllAE.coord_lt (show (⟨i, by omega⟩ : Fin (j + 1)) < Fin.last j by
    exact Fin.mk_lt_mk.mpr hij)

/-- Every element strictly below `seed M i` has a representative of arity `i`. -/
theorem lt_seed_support {x : IterUlt M} {i : ℕ} (hx : x < seed M i) :
    ∃ g : (Fin i → Ω) → Ω, x = mk ⟨i, g⟩ := by
  induction x using Quotient.ind with
  | _ a =>
    change Raw.Lt M a ⟨i + 1, fun xs => xs (Fin.last i)⟩ at hx
    let N := max a.arity (i + 1)
    have ha : a.arity ≤ N := le_max_left _ _
    have hi : i + 1 ≤ N := le_max_right _ _
    rw [Raw.lt_iff_at ha hi] at hx
    have hlt : ForAllAE M N (fun xs => a.evalAt ha xs < xs ⟨i, by omega⟩) := hx
    obtain ⟨g, hg⟩ := ForAllAE.support_reduce_at_seed i N (by omega) (a.evalAt ha) hlt
    refine ⟨g, ?_⟩
    change (mk a : IterUlt M) = mk ⟨i, g⟩
    rw [mk_eq_iff, Raw.equiv_iff_at ha (by omega : i ≤ N)]
    exact hg

/-! ### Part 6: Łoś Transfer for `RecursiveTriples.T` -/

section LosT

variable [WellFoundedLT Ω]

/-- Ultraproduct lift of `RecursiveTriples.T` on raw representatives. -/
def TStarRaw (M : NormalMeasure Ω) (a b c : Raw Ω) : Prop :=
  ForAllAE M (max (max a.arity b.arity) c.arity) (fun xs =>
    T (a.evalAt ((le_max_left _ _).trans (le_max_left _ _)) xs)
      (b.evalAt ((le_max_right _ _).trans (le_max_left _ _)) xs)
      (c.evalAt (le_max_right _ _) xs))

theorem TStarRaw_iff_at {a b c : Raw Ω} {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) (hc : c.arity ≤ N) :
    TStarRaw M a b c ↔
      ForAllAE M N (fun xs => T (a.evalAt ha xs) (b.evalAt hb xs) (c.evalAt hc xs)) := by
  have hmax : max (max a.arity b.arity) c.arity ≤ N := max_le (max_le ha hb) hc
  exact (ForAllAE.castLE_iff hmax _).symm

private theorem TStarRaw_congr {a₁ b₁ c₁ a₂ b₂ c₂ : Raw Ω}
    (ha : Raw.Equiv M a₁ a₂) (hb : Raw.Equiv M b₁ b₂) (hc : Raw.Equiv M c₁ c₂) :
    TStarRaw M a₁ b₁ c₁ = TStarRaw M a₂ b₂ c₂ := by
  let N := max (max (max a₁.arity b₁.arity) c₁.arity)
               (max (max a₂.arity b₂.arity) c₂.arity)
  have ha₁ : a₁.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb₁ : b₁.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hc₁ : c₁.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have ha₂ : a₂.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hb₂ : b₂.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hc₂ : c₂.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  rw [Raw.equiv_iff_at ha₁ ha₂] at ha
  rw [Raw.equiv_iff_at hb₁ hb₂] at hb
  rw [Raw.equiv_iff_at hc₁ hc₂] at hc
  rw [TStarRaw_iff_at ha₁ hb₁ hc₁, TStarRaw_iff_at ha₂ hb₂ hc₂]
  exact propext ⟨
    fun h => ForAllAE.mono (fun _ ⟨⟨⟨ea, eb⟩, ec⟩, ht⟩ => by rwa [← ea, ← eb, ← ec])
      (ForAllAE.and (ForAllAE.and (ForAllAE.and ha hb) hc) h),
    fun h => ForAllAE.mono (fun _ ⟨⟨⟨ea, eb⟩, ec⟩, ht⟩ => by rwa [ea, eb, ec])
      (ForAllAE.and (ForAllAE.and (ForAllAE.and ha hb) hc) h)⟩

omit [WellFoundedLT Ω] in
private theorem Raw.equiv_refl_local (a : Raw Ω) : Raw.Equiv M a a :=
  (Raw.equiv_iff_at le_rfl le_rfl).mpr (ForAllAE.of_forall fun _ => rfl)

/-- Ultraproduct lift of `RecursiveTriples.T` on `IterUlt M`. -/
def TStar (M : NormalMeasure Ω) (x y z : IterUlt M) : Prop :=
  Quotient.lift (fun a =>
    Quotient.lift (fun b =>
      Quotient.lift (fun c => TStarRaw M a b c)
        (fun _ _ hc => TStarRaw_congr (Raw.equiv_refl_local a) (Raw.equiv_refl_local b) hc) z)
      (fun b₁ b₂ hb => by
        induction z using Quotient.ind with | _ c =>
        exact TStarRaw_congr (Raw.equiv_refl_local a) hb (Raw.equiv_refl_local c)) y)
    (fun a₁ a₂ ha => by
      induction y using Quotient.ind with | _ b =>
      induction z using Quotient.ind with | _ c =>
      exact TStarRaw_congr ha (Raw.equiv_refl_local b) (Raw.equiv_refl_local c)) x

theorem TStar_mk {a b c : Raw Ω} :
    TStar M (mk a) (mk b) (mk c) ↔ TStarRaw M a b c := Iff.rfl

/-- `TStar M` satisfies the exact recursive equation of `RecursiveTriples.T` on `IterUlt M`. -/
theorem TStar_iff_EarlierReflect (x y z : IterUlt M) :
    TStar M x y z ↔ EarlierReflect x y z (fun u v w => w < z ∧ TStar M u v w) := by
  classical
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have hnonempty : Nonempty Ω := ⟨(M.U.nonempty_of_mem Filter.univ_mem).choose⟩
  let dflt : Ω := Classical.arbitrary Ω
  constructor
  · intro hT
    change TStarRaw M a b c at hT
    have hab : (mk a : IterUlt M) < mk b := by
      change Raw.Lt M a b
      let N₀ := max (max a.arity b.arity) c.arity
      have ha₀ : a.arity ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
      have hb₀ : b.arity ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
      have hc₀ : c.arity ≤ N₀ := le_max_right _ _
      rw [Raw.lt_iff_at ha₀ hb₀]
      rw [TStarRaw_iff_at ha₀ hb₀ hc₀] at hT
      exact ForAllAE.mono (fun xs hxs => ((unfold_T _ _ _).mp hxs).1) hT
    have hbc : (mk b : IterUlt M) < mk c := by
      change Raw.Lt M b c
      let N₀ := max (max a.arity b.arity) c.arity
      have ha₀ : a.arity ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
      have hb₀ : b.arity ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
      have hc₀ : c.arity ≤ N₀ := le_max_right _ _
      rw [Raw.lt_iff_at hb₀ hc₀]
      rw [TStarRaw_iff_at ha₀ hb₀ hc₀] at hT
      exact ForAllAE.mono (fun xs hxs => ((unfold_T _ _ _).mp hxs).2.1) hT
    refine ⟨hab, hbc, ?_⟩
    intro F hF
    choose rep hrep using fun u : IterUlt M => Quotient.exists_rep u
    let N : ℕ := max (max (max a.arity b.arity) c.arity) (F.sup (fun u => (rep u).arity))
    have haN : a.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hbN : b.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hcN : c.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have huN : ∀ u ∈ F, (rep u).arity ≤ N := fun u hu =>
      (Finset.le_sup (f := fun u => (rep u).arity) hu).trans (le_max_right _ _)
    have hT_N : ForAllAE M N (fun xs => T (a.evalAt haN xs) (b.evalAt hbN xs) (c.evalAt hcN xs)) :=
      (TStarRaw_iff_at haN hbN hcN).mp hT
    have hlt_c : ForAllAE M N (fun xs => ∀ (u : IterUlt M) (hu : u ∈ F),
        (rep u).evalAt (huN u hu) xs < c.evalAt hcN xs) := by
      have h1 : ForAllAE M N (fun xs => ∀ u ∈ F.attach,
          (rep u.1).evalAt (huN u.1 u.2) xs < c.evalAt hcN xs) := by
        refine ForAllAE.finset_forall F.attach fun ⟨u, hu⟩ _ => ?_
        have huc : (mk (rep u) : IterUlt M) < mk c := by
          have hru : (mk (rep u) : IterUlt M) = u := hrep u
          rw [hru]
          exact hF u hu
        exact (Raw.lt_iff_at (huN u hu) hcN).mp huc
      exact ForAllAE.mono (fun xs hxs u hu => hxs ⟨u, hu⟩ (Finset.mem_attach _ _)) h1
    have hord : ForAllAE M N (fun xs => ∀ (u : IterUlt M) (hu : u ∈ F) (v : IterUlt M) (hv : v ∈ F),
        u < v → (rep u).evalAt (huN u hu) xs < (rep v).evalAt (huN v hv) xs) := by
      have h1 : ForAllAE M N (fun xs => ∀ p ∈ F.attach ×ˢ F.attach,
          p.1.1 < p.2.1 → (rep p.1.1).evalAt (huN p.1.1 p.1.2) xs <
            (rep p.2.1).evalAt (huN p.2.1 p.2.2) xs) := by
        refine ForAllAE.finset_forall (F.attach ×ˢ F.attach) fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ _ => ?_
        by_cases huv : u < v
        · have huv' : (mk (rep u) : IterUlt M) < mk (rep v) := by
            have hru : (mk (rep u) : IterUlt M) = u := hrep u
            have hrv : (mk (rep v) : IterUlt M) = v := hrep v
            rwa [hru, hrv]
          exact ForAllAE.mono (fun xs hxs _ => hxs) ((Raw.lt_iff_at (huN u hu) (huN v hv)).mp huv')
        · exact ForAllAE.of_forall fun _ h => absurd h huv
      exact ForAllAE.mono (fun xs hxs u hu v hv huv =>
        hxs (⟨u, hu⟩, ⟨v, hv⟩) (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩) huv) h1
    have hlt_a : ForAllAE M N (fun xs => ∀ (u : IterUlt M) (hu : u ∈ F), u < mk a →
        (rep u).evalAt (huN u hu) xs < a.evalAt haN xs) := by
      have h1 : ForAllAE M N (fun xs => ∀ u ∈ F.attach, u.1 < mk a →
          (rep u.1).evalAt (huN u.1 u.2) xs < a.evalAt haN xs) := by
        refine ForAllAE.finset_forall F.attach fun ⟨u, hu⟩ _ => ?_
        by_cases hua : u < mk a
        · have hua' : (mk (rep u) : IterUlt M) < mk a := by
            have hru : (mk (rep u) : IterUlt M) = u := hrep u
            rwa [hru]
          exact ForAllAE.mono (fun xs hxs _ => hxs) ((Raw.lt_iff_at (huN u hu) haN).mp hua')
        · exact ForAllAE.of_forall fun _ h => absurd h hua
      exact ForAllAE.mono (fun xs hxs u hu => hxs ⟨u, hu⟩ (Finset.mem_attach _ _)) h1
    have hpin_b : ForAllAE M N (fun xs => ∀ (u : IterUlt M) (hu : u ∈ F), u = mk b →
        (rep u).evalAt (huN u hu) xs = b.evalAt hbN xs) := by
      have h1 : ForAllAE M N (fun xs => ∀ u ∈ F.attach, u.1 = mk b →
          (rep u.1).evalAt (huN u.1 u.2) xs = b.evalAt hbN xs) := by
        refine ForAllAE.finset_forall F.attach fun ⟨u, hu⟩ _ => ?_
        by_cases hub : u = mk b
        · have hub' : (mk (rep u) : IterUlt M) = mk b := by
            change (⟦rep u⟧ : IterUlt M) = mk b
            rwa [hrep u]
          exact ForAllAE.mono (fun xs hxs _ => hxs)
            ((Raw.equiv_iff_at (huN u hu) hbN).mp (mk_eq_iff.mp hub'))
        · exact ForAllAE.of_forall fun _ h => absurd h hub
      exact ForAllAE.mono (fun xs hxs u hu => hxs ⟨u, hu⟩ (Finset.mem_attach _ _)) h1
    have hT_old : ForAllAE M N (fun xs => ∀ (u : IterUlt M) (hu : u ∈ F)
        (v : IterUlt M) (hv : v ∈ F) (w : IterUlt M) (hw : w ∈ F), TStar M u v w →
        T ((rep u).evalAt (huN u hu) xs)
          ((rep v).evalAt (huN v hv) xs)
          ((rep w).evalAt (huN w hw) xs)) := by
      have h1 : ForAllAE M N (fun xs => ∀ t ∈ (F.attach ×ˢ F.attach) ×ˢ F.attach,
          TStar M t.1.1.1 t.1.2.1 t.2.1 →
          T ((rep t.1.1.1).evalAt (huN t.1.1.1 t.1.1.2) xs)
            ((rep t.1.2.1).evalAt (huN t.1.2.1 t.1.2.2) xs)
            ((rep t.2.1).evalAt (huN t.2.1 t.2.2) xs)) := by
        refine ForAllAE.finset_forall ((F.attach ×ˢ F.attach) ×ˢ F.attach)
          fun ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨w, hw⟩⟩ _ => ?_
        by_cases hTuvw : TStar M u v w
        · have hTuvw' : TStar M (mk (rep u)) (mk (rep v)) (mk (rep w)) := by
            change TStar M ⟦rep u⟧ ⟦rep v⟧ ⟦rep w⟧
            rwa [hrep u, hrep v, hrep w]
          exact ForAllAE.mono (fun xs hxs _ => hxs)
            ((TStarRaw_iff_at (huN u hu) (huN v hv) (huN w hw)).mp hTuvw')
        · exact ForAllAE.of_forall fun _ h => absurd h hTuvw
      exact ForAllAE.mono (fun xs hxs u hu v hv w hw =>
        hxs ((⟨u, hu⟩, ⟨v, hv⟩), ⟨w, hw⟩)
          (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, Finset.mem_attach _ _⟩)) h1
    let Good (xs : Fin N → Ω) : Prop :=
      T (a.evalAt haN xs) (b.evalAt hbN xs) (c.evalAt hcN xs) ∧
      (∀ (u : IterUlt M) (hu : u ∈ F), (rep u).evalAt (huN u hu) xs < c.evalAt hcN xs)
    have hGood : ForAllAE M N Good := ForAllAE.and hT_N hlt_c
    have hresp_ex : ∀ xs, Good xs → ∃ φ : Ω → Ω,
        (∀ x ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          ∀ y ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs), x < y → φ x < φ y) ∧
        (∀ x ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          x < a.evalAt haN xs → φ x = x) ∧
        (b.evalAt hbN xs ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs) →
          φ (b.evalAt hbN xs) = a.evalAt haN xs) ∧
        (∀ x ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          φ x < b.evalAt hbN xs) ∧
        (∀ x ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          ∀ y ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          ∀ z ∈ F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs),
          (z < c.evalAt hcN xs ∧ T x y z) → (φ z < c.evalAt hcN xs ∧ T (φ x) (φ y) (φ z))) := by
      intro xs ⟨hTxs, hlt_xs⟩
      refine ((unfold_T _ _ _).mp hTxs).2.2
        (F.attach.image (fun u => (rep u.1).evalAt (huN u.1 u.2) xs)) ?_
      intro z hz
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hz
      exact hlt_xs u hu
    let φ (xs : Fin N → Ω) : Ω → Ω :=
      if h : Good xs then Classical.choose (hresp_ex xs h) else fun _ => dflt
    have hφ_eq : ∀ (xs : Fin N → Ω) (hG : Good xs) (x : Ω),
        φ xs x = Classical.choose (hresp_ex xs hG) x := fun xs hG x => by
      simp only [φ, dif_pos hG]
    let h (u : IterUlt M) : IterUlt M :=
      if hu : u ∈ F then mk ⟨N, fun xs => φ xs ((rep u).evalAt (huN u hu) xs)⟩ else u
    refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [h, dif_pos hu, dif_pos hv]
      change Raw.Lt M _ _
      rw [Raw.lt_iff_at (N := N) le_rfl le_rfl]
      exact ForAllAE.mono (fun xs ⟨hG, hO⟩ => by
        have hspec := Classical.choose_spec (hresp_ex xs hG)
        change φ xs ((rep u).evalAt (huN u hu) xs) < φ xs ((rep v).evalAt (huN v hv) xs)
        rw [hφ_eq xs hG, hφ_eq xs hG]
        exact hspec.1 _ (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
          _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩) (hO u hu v hv huv))
        (ForAllAE.and hGood hord)
    · intro u hu hua
      simp only [h, dif_pos hu]
      trans (mk (rep u) : IterUlt M)
      · rw [mk_eq_iff, Raw.equiv_iff_at (N := N) le_rfl (huN u hu)]
        exact ForAllAE.mono (fun xs ⟨hG, hA⟩ => by
          have hspec := Classical.choose_spec (hresp_ex xs hG)
          change φ xs ((rep u).evalAt (huN u hu) xs) = (rep u).evalAt (huN u hu) xs
          rw [hφ_eq xs hG]
          exact hspec.2.1 _ (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩) (hA u hu hua))
          (ForAllAE.and hGood hlt_a)
      · exact hrep u
    · intro hbF
      simp only [h, dif_pos hbF]
      change (mk _ : IterUlt M) = mk a
      rw [mk_eq_iff, Raw.equiv_iff_at (N := N) le_rfl haN]
      exact ForAllAE.mono (fun xs ⟨hG, hP⟩ => by
        have hspec := Classical.choose_spec (hresp_ex xs hG)
        have hbeq : (rep (mk b)).evalAt (huN (mk b) hbF) xs = b.evalAt hbN xs := hP (mk b) hbF rfl
        change φ xs ((rep (mk b)).evalAt (huN (mk b) hbF) xs) = a.evalAt haN xs
        rw [hφ_eq xs hG, hbeq]
        exact hspec.2.2.1 (hbeq ▸ Finset.mem_image.mpr ⟨⟨mk b, hbF⟩, Finset.mem_attach _ _, rfl⟩))
        (ForAllAE.and hGood hpin_b)
    · intro u hu
      simp only [h, dif_pos hu]
      change Raw.Lt M _ b
      rw [Raw.lt_iff_at (N := N) le_rfl hbN]
      exact ForAllAE.mono (fun xs hG => by
        have hspec := Classical.choose_spec (hresp_ex xs hG)
        change φ xs ((rep u).evalAt (huN u hu) xs) < b.evalAt hbN xs
        rw [hφ_eq xs hG]
        exact hspec.2.2.2.1 _ (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)) hGood
    · intro u hu v hv w hw ⟨_, hTuvw⟩
      have hwc : h w < mk c := by
        have hwb : h w < mk b := by
          simp only [h, dif_pos hw]
          change Raw.Lt M _ b
          rw [Raw.lt_iff_at (N := N) le_rfl hbN]
          exact ForAllAE.mono (fun xs hG => by
            have hspec := Classical.choose_spec (hresp_ex xs hG)
            change φ xs ((rep w).evalAt (huN w hw) xs) < b.evalAt hbN xs
            rw [hφ_eq xs hG]
            exact hspec.2.2.2.1 _ (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩)) hGood
        exact hwb.trans hbc
      refine ⟨hwc, ?_⟩
      simp only [h, dif_pos hu, dif_pos hv, dif_pos hw]
      change TStarRaw M _ _ _
      rw [TStarRaw_iff_at (N := N) le_rfl le_rfl le_rfl]
      exact ForAllAE.mono (fun xs ⟨hG, hTO⟩ => by
        have hspec := Classical.choose_spec (hresp_ex xs hG)
        change T (φ xs ((rep u).evalAt (huN u hu) xs))
          (φ xs ((rep v).evalAt (huN v hv) xs))
          (φ xs ((rep w).evalAt (huN w hw) xs))
        rw [hφ_eq xs hG, hφ_eq xs hG, hφ_eq xs hG]
        exact (hspec.2.2.2.2
          _ (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
          _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)
          _ (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩)
          ⟨hG.2 w hw, hTO u hu v hv w hw hTuvw⟩).2)
        (ForAllAE.and hGood hT_old)
  · rintro ⟨hab, hbc, href⟩
    by_contra hnotT
    let N := max (max a.arity b.arity) c.arity
    have haN : a.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hbN : b.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hcN : c.arity ≤ N := le_max_right _ _
    have habN : ForAllAE M N (fun xs => a.evalAt haN xs < b.evalAt hbN xs) :=
      (Raw.lt_iff_at haN hbN).mp hab
    have hbcN : ForAllAE M N (fun xs => b.evalAt hbN xs < c.evalAt hcN xs) :=
      (Raw.lt_iff_at hbN hcN).mp hbc
    have hnotTN : ForAllAE M N (fun xs => ¬ T (a.evalAt haN xs) (b.evalAt hbN xs) (c.evalAt hcN xs)) :=
      ForAllAE.not_iff.mpr (mt (TStarRaw_iff_at haN hbN hcN).mpr hnotT)
    let Bad (xs : Fin N → Ω) : Prop :=
      a.evalAt haN xs < b.evalAt hbN xs ∧
      b.evalAt hbN xs < c.evalAt hcN xs ∧
      ¬ T (a.evalAt haN xs) (b.evalAt hbN xs) (c.evalAt hcN xs)
    have hBad : ForAllAE M N Bad := ForAllAE.and habN (ForAllAE.and hbcN hnotTN)
    have hbad_ex : ∀ xs, Bad xs → ∃ F₀ : Finset Ω, (∀ u ∈ F₀, u < c.evalAt hcN xs) ∧
        ¬ ∃ φ : Ω → Ω,
          (∀ x ∈ F₀, ∀ y ∈ F₀, x < y → φ x < φ y) ∧
          (∀ x ∈ F₀, x < a.evalAt haN xs → φ x = x) ∧
          (b.evalAt hbN xs ∈ F₀ → φ (b.evalAt hbN xs) = a.evalAt haN xs) ∧
          (∀ x ∈ F₀, φ x < b.evalAt hbN xs) ∧
          (∀ x ∈ F₀, ∀ y ∈ F₀, ∀ z ∈ F₀,
            (z < c.evalAt hcN xs ∧ T x y z) → (φ z < c.evalAt hcN xs ∧ T (φ x) (φ y) (φ z))) := by
      intro xs ⟨habx, hbcx, hnt⟩
      by_contra h
      push Not at h
      exact hnt ((unfold_T _ _ _).mpr ⟨habx, hbcx, h⟩)
    let Fbad (xs : Fin N → Ω) : Finset Ω :=
      if h : Bad xs then Classical.choose (hbad_ex xs h) else ∅
    obtain ⟨k, hk⟩ := ForAllAE.const_nat (M := M) (fun xs => (Fbad xs).card)
    let fraw (r : Fin k) : Raw Ω :=
      ⟨N, fun xs =>
        if h : (Fbad xs).card = k then ((Fbad xs).orderIsoOfFin h r).1 else dflt⟩
    let F : Finset (IterUlt M) := Finset.univ.image (fun r : Fin k => mk (fraw r))
    have hF_lt : ∀ u ∈ F, u < mk c := by
      intro u hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
      change Raw.Lt M (fraw r) c
      rw [Raw.lt_iff_at (N := N) le_rfl hcN]
      exact ForAllAE.mono (fun xs ⟨hB, hcard⟩ => by
        have hspec := (Classical.choose_spec (hbad_ex xs hB)).1
        have hmem : ((Fbad xs).orderIsoOfFin hcard r).1 ∈ Classical.choose (hbad_ex xs hB) := by
          have hm : ((Fbad xs).orderIsoOfFin hcard r).1 ∈ Fbad xs :=
            ((Fbad xs).orderIsoOfFin hcard r).2
          have hFeq : Fbad xs = Classical.choose (hbad_ex xs hB) := dif_pos hB
          rwa [← hFeq]
        change (if h : (Fbad xs).card = k then ((Fbad xs).orderIsoOfFin h r).1 else dflt) < _
        rw [dif_pos hcard]
        exact hspec _ hmem) (ForAllAE.and hBad hk)
    obtain ⟨h, hmono, hfix, hpin, hbnd, hkeep⟩ := href F hF_lt
    choose g hg using fun r : Fin k => Quotient.exists_rep (h (mk (fraw r)))
    let N' : ℕ := max N (Finset.univ.sup (fun r : Fin k => (g r).arity))
    have hNN' : N ≤ N' := le_max_left _ _
    have haN' : a.arity ≤ N' := haN.trans hNN'
    have hbN' : b.arity ≤ N' := hbN.trans hNN'
    have hcN' : c.arity ≤ N' := hcN.trans hNN'
    have hgN' : ∀ r : Fin k, (g r).arity ≤ N' := fun r =>
      (Finset.le_sup (f := fun r : Fin k => (g r).arity) (Finset.mem_univ r)).trans (le_max_right _ _)
    have hBad' : ForAllAE M N' (fun xs => Bad (xs ∘ Fin.castLE hNN') ∧ (Fbad (xs ∘ Fin.castLE hNN')).card = k) :=
      (ForAllAE.castLE_iff hNN' _).mpr (ForAllAE.and hBad hk)
    have hmono' : ForAllAE M N' (fun xs => ∀ r s : Fin k, r < s →
        (g r).evalAt (hgN' r) xs < (g s).evalAt (hgN' s) xs) := by
      have h1 : ForAllAE M N' (fun xs => ∀ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
          p.1 < p.2 → (g p.1).evalAt (hgN' p.1) xs < (g p.2).evalAt (hgN' p.2) xs) := by
        refine ForAllAE.finset_forall (Finset.univ ×ˢ Finset.univ) fun ⟨r, s⟩ _ => ?_
        by_cases hrs : r < s
        · have hfrs : (mk (fraw r) : IterUlt M) < mk (fraw s) := by
            change Raw.Lt M (fraw r) (fraw s)
            rw [Raw.lt_iff_at (N := N) le_rfl le_rfl]
            exact ForAllAE.mono (fun xs hcard => by
              change (if h : (Fbad xs).card = k then ((Fbad xs).orderIsoOfFin h r).1 else dflt) <
                (if h : (Fbad xs).card = k then ((Fbad xs).orderIsoOfFin h s).1 else dflt)
              rw [dif_pos hcard, dif_pos hcard]
              exact ((Fbad xs).orderIsoOfFin hcard).strictMono hrs) hk
          have hgrs : (mk (g r) : IterUlt M) < mk (g s) := by
            have hgr : (mk (g r) : IterUlt M) = h (mk (fraw r)) := hg r
            have hgs : (mk (g s) : IterUlt M) = h (mk (fraw s)) := hg s
            rw [hgr, hgs]
            exact hmono _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
              _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩) hfrs
          exact ForAllAE.mono (fun xs hxs _ => hxs) ((Raw.lt_iff_at (hgN' r) (hgN' s)).mp hgrs)
        · exact ForAllAE.of_forall fun _ h => absurd h hrs
      exact ForAllAE.mono (fun xs hxs r s => hxs (r, s) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)) h1
    have hfix' : ForAllAE M N' (fun xs => ∀ r : Fin k,
        (fraw r).evalAt hNN' xs < a.evalAt haN' xs → (g r).evalAt (hgN' r) xs = (fraw r).evalAt hNN' xs) := by
      have h1 : ForAllAE M N' (fun xs => ∀ r ∈ (Finset.univ : Finset (Fin k)),
          (fraw r).evalAt hNN' xs < a.evalAt haN' xs → (g r).evalAt (hgN' r) xs = (fraw r).evalAt hNN' xs) := by
        refine ForAllAE.finset_forall Finset.univ fun r _ => ?_
        by_cases hra : (mk (fraw r) : IterUlt M) < mk a
        · have hgr : (mk (g r) : IterUlt M) = mk (fraw r) := by
            have hgr0 : (mk (g r) : IterUlt M) = h (mk (fraw r)) := hg r
            rw [hgr0]
            exact hfix _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩) hra
          exact ForAllAE.mono (fun xs hxs _ => hxs) ((Raw.equiv_iff_at (hgN' r) hNN').mp (mk_eq_iff.mp hgr))
        · have hge : ForAllAE M N' (fun xs => ¬ (fraw r).evalAt hNN' xs < a.evalAt haN' xs) :=
            ForAllAE.not_iff.mpr (mt (Raw.lt_iff_at hNN' haN').mpr hra)
          exact ForAllAE.mono (fun xs hxs hlt => absurd hlt hxs) hge
      exact ForAllAE.mono (fun xs hxs r => hxs r (Finset.mem_univ r)) h1
    have hpin' : ForAllAE M N' (fun xs => ∀ r : Fin k,
        (fraw r).evalAt hNN' xs = b.evalAt hbN' xs → (g r).evalAt (hgN' r) xs = a.evalAt haN' xs) := by
      have h1 : ForAllAE M N' (fun xs => ∀ r ∈ (Finset.univ : Finset (Fin k)),
          (fraw r).evalAt hNN' xs = b.evalAt hbN' xs → (g r).evalAt (hgN' r) xs = a.evalAt haN' xs) := by
        refine ForAllAE.finset_forall Finset.univ fun r _ => ?_
        by_cases hrb : (mk (fraw r) : IterUlt M) = mk b
        · have hbF : mk b ∈ F := hrb ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
          have hgr : (mk (g r) : IterUlt M) = mk a := by
            have hgr0 : (mk (g r) : IterUlt M) = h (mk (fraw r)) := hg r
            rw [hgr0, hrb]
            exact hpin hbF
          exact ForAllAE.mono (fun xs hxs _ => hxs) ((Raw.equiv_iff_at (hgN' r) haN').mp (mk_eq_iff.mp hgr))
        · have hne : ForAllAE M N' (fun xs => (fraw r).evalAt hNN' xs ≠ b.evalAt hbN' xs) :=
            ForAllAE.not_iff.mpr (mt (fun h => mk_eq_iff.mpr ((Raw.equiv_iff_at hNN' hbN').mpr h)) hrb)
          exact ForAllAE.mono (fun xs hxs heq => absurd heq hxs) hne
      exact ForAllAE.mono (fun xs hxs r => hxs r (Finset.mem_univ r)) h1
    have hbnd' : ForAllAE M N' (fun xs => ∀ r : Fin k, (g r).evalAt (hgN' r) xs < b.evalAt hbN' xs) := by
      have h1 : ForAllAE M N' (fun xs => ∀ r ∈ (Finset.univ : Finset (Fin k)),
          (g r).evalAt (hgN' r) xs < b.evalAt hbN' xs) := by
        refine ForAllAE.finset_forall Finset.univ fun r _ => ?_
        have hgb : (mk (g r) : IterUlt M) < mk b := by
          have hgr0 : (mk (g r) : IterUlt M) = h (mk (fraw r)) := hg r
          rw [hgr0]
          exact hbnd _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        exact (Raw.lt_iff_at (hgN' r) hbN').mp hgb
      exact ForAllAE.mono (fun xs hxs r => hxs r (Finset.mem_univ r)) h1
    have hkeep' : ForAllAE M N' (fun xs => ∀ r s t : Fin k,
        T ((fraw r).evalAt hNN' xs) ((fraw s).evalAt hNN' xs) ((fraw t).evalAt hNN' xs) →
        T ((g r).evalAt (hgN' r) xs) ((g s).evalAt (hgN' s) xs) ((g t).evalAt (hgN' t) xs)) := by
      have h1 : ForAllAE M N' (fun xs => ∀ p ∈ ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ) ×ˢ Finset.univ,
          T ((fraw p.1.1).evalAt hNN' xs) ((fraw p.1.2).evalAt hNN' xs) ((fraw p.2).evalAt hNN' xs) →
          T ((g p.1.1).evalAt (hgN' p.1.1) xs) ((g p.1.2).evalAt (hgN' p.1.2) xs) ((g p.2).evalAt (hgN' p.2) xs)) := by
        refine ForAllAE.finset_forall ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ) fun ⟨⟨r, s⟩, t⟩ _ => ?_
        by_cases hTrst : TStar M (mk (fraw r)) (mk (fraw s)) (mk (fraw t))
        · have hgt : TStar M (mk (g r)) (mk (g s)) (mk (g t)) := by
            change TStar M ⟦g r⟧ ⟦g s⟧ ⟦g t⟧
            rw [hg r, hg s, hg t]
            exact (hkeep
              _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
              _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
              _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
              ⟨hF_lt _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩), hTrst⟩).2
          exact ForAllAE.mono (fun xs hxs _ => hxs)
            ((TStarRaw_iff_at (hgN' r) (hgN' s) (hgN' t)).mp hgt)
        · have hnot : ForAllAE M N' (fun xs => ¬ T ((fraw r).evalAt hNN' xs)
              ((fraw s).evalAt hNN' xs) ((fraw t).evalAt hNN' xs)) :=
            ForAllAE.not_iff.mpr (mt (TStarRaw_iff_at hNN' hNN' hNN').mpr hTrst)
          exact ForAllAE.mono (fun xs hxs ht => absurd ht hxs) hnot
      exact ForAllAE.mono (fun xs hxs r s t =>
        hxs ((r, s), t) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩)) h1
    have hall := ForAllAE.and hBad' (ForAllAE.and hmono' (ForAllAE.and hfix'
      (ForAllAE.and hpin' (ForAllAE.and hbnd' hkeep'))))
    obtain ⟨xs, ⟨hB, hcard⟩, hM, hFx, hPn, hBd, hKp⟩ := ForAllAE.nonempty hall
    let xs₀ : Fin N → Ω := xs ∘ Fin.castLE hNN'
    have hFbad_eq : Fbad xs₀ = Classical.choose (hbad_ex xs₀ hB) := dif_pos hB
    have hno := (Classical.choose_spec (hbad_ex xs₀ hB)).2
    rw [← hFbad_eq] at hno
    let e : Fin k ≃o Fbad xs₀ := (Fbad xs₀).orderIsoOfFin hcard
    have hfr_eq : ∀ r : Fin k, (fraw r).evalAt hNN' xs = (e r).1 := fun r => by
      dsimp only [Raw.evalAt, fraw, xs₀, e]
      exact dif_pos hcard
    let φ : Ω → Ω := fun u =>
      if hu : u ∈ Fbad xs₀ then (g (e.symm ⟨u, hu⟩)).evalAt (hgN' _) xs else u
    have hφ_at : ∀ r : Fin k, φ (e r).1 = (g r).evalAt (hgN' r) xs := fun r => by
      dsimp only [φ]
      rw [dif_pos (e r).2]
      have : e.symm ⟨(e r).1, (e r).2⟩ = r := e.symm_apply_apply r
      rw [this]
    apply hno
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      let rx := e.symm ⟨x, hx⟩
      let ry := e.symm ⟨y, hy⟩
      have hrx : (e rx).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      have hry : (e ry).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      rw [← hrx, ← hry, hφ_at rx, hφ_at ry]
      apply hM rx ry
      by_contra hge
      have hle : ry ≤ rx := le_of_not_gt hge
      have : (e ry).1 ≤ (e rx).1 := e.monotone hle
      rw [hrx, hry] at this
      exact not_lt_of_ge this hxy
    · intro x hx hxa
      let rx := e.symm ⟨x, hx⟩
      have hrx : (e rx).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hrx, hφ_at rx, ← hfr_eq rx]
      exact hFx rx (by rwa [hfr_eq rx, hrx])
    · intro hbm
      let rb := e.symm ⟨b.evalAt hbN xs₀, hbm⟩
      have hrb : (e rb).1 = b.evalAt hbN xs₀ :=
        congrArg Subtype.val (e.apply_symm_apply ⟨b.evalAt hbN xs₀, hbm⟩)
      rw [← hrb, hφ_at rb]
      exact hPn rb (by rw [hfr_eq rb, hrb]; rfl)
    · intro x hx
      let rx := e.symm ⟨x, hx⟩
      have hrx : (e rx).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hrx, hφ_at rx]
      exact hBd rx
    · intro x hx y hy z hz ⟨_, hTxyz⟩
      let rx := e.symm ⟨x, hx⟩
      let ry := e.symm ⟨y, hy⟩
      let rz := e.symm ⟨z, hz⟩
      have hrx : (e rx).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      have hry : (e ry).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      have hrz : (e rz).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      rw [← hrx, ← hry, ← hrz, hφ_at rx, hφ_at ry, hφ_at rz]
      refine ⟨(hBd rz).trans hB.2.1, ?_⟩
      apply hKp rx ry rz
      rwa [hfr_eq rx, hfr_eq ry, hfr_eq rz, hrx, hry, hrz]

/-- **Łoś Transfer Theorem for `T`**: on `IterUlt M`, the ultraproduct relation `TStar M`
coincides with the canonical recursive `RecursiveTriples.T`. -/
theorem TStar_iff_T (a b c : IterUlt M) : TStar M a b c ↔ T a b c :=
  unique (TStar M) TStar_iff_EarlierReflect a b c

/-! ### Part 7: Seeds Form a Full `T`-Clique, Factor Maps, and Named-Subset Separation -/

/-- Every consecutive seed triple `(κ_i, κ_{i+1}, κ_{i+2})` satisfies `RecursiveTriples.T`. -/
theorem seed_window (M : NormalMeasure Ω) (i : ℕ) :
    T (seed M i) (seed M (i + 1)) (seed M (i + 2)) := by
  classical
  have hnonempty : Nonempty Ω := ⟨(M.U.nonempty_of_mem Filter.univ_mem).choose⟩
  let dflt : Ω := Classical.arbitrary Ω
  refine (unfold_T _ _ _).mpr ⟨seed_strictMono M (Nat.lt_succ_self i),
    seed_strictMono M (Nat.lt_succ_self (i + 1)), ?_⟩
  intro F hF
  -- Every `u ∈ F` has `u < seed M (i + 2)`, hence has arity `i + 2`.
  choose g hg using fun u : {u // u ∈ F} => lt_seed_support (hF u.1 u.2)
  -- Every `u ∈ F` with `u < seed M i` has arity `i`.
  let c (u : {u // u ∈ F}) : (Fin i → Ω) → Ω :=
    if h : u.1 < seed M i then Classical.choose (lt_seed_support h) else fun _ => dflt
  have hc_eq : ∀ (u : {u // u ∈ F}) (hu : u.1 < seed M i),
      u.1 = mk ⟨i, c u⟩ := fun u hu => by
    dsimp only [c]; rw [dif_pos hu]; exact Classical.choose_spec (lt_seed_support hu)
  -- The existential formula `Φ` on `Fin (i + 2) → Ω`:
  -- `ps ⟨i, _⟩` is the target pin (`κ_i` in the pullback, `κ_{i+1}` in the original),
  -- `ps ⟨i + 1, _⟩` is the strict upper bound (`κ_{i+1}` in the pullback, `κ_{i+2}` in the original).
  let Φ (ps : Fin (i + 2) → Ω) : Prop :=
    ∃ w : {u // u ∈ F} → Ω,
      (∀ u v : {u // u ∈ F}, u.1 < v.1 → w u < w v) ∧
      (∀ u : {u // u ∈ F}, u.1 < seed M i → w u = c u (ps ∘ Fin.castLE (by omega))) ∧
      (∀ u : {u // u ∈ F}, u.1 = seed M (i + 1) → w u = ps ⟨i, by omega⟩) ∧
      (∀ u : {u // u ∈ F}, w u < ps ⟨i + 1, by omega⟩) ∧
      (∀ u v z : {u // u ∈ F}, T u.1 v.1 z.1 → T (w u) (w v) (w z))
  -- Shift `σ : Fin (i + 2) → Fin (i + 3)` fixing `< i` and sending `i ↦ i + 1`, `i + 1 ↦ i + 2`.
  let σ : Fin (i + 2) → Fin (i + 3) := fun k =>
    if hk : k.val < i then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  have hσ : StrictMono σ := by
    intro a b hab
    dsimp only [σ]
    split_ifs with ha hb hb
    · exact Fin.mk_lt_mk.mpr hab
    · exact Fin.mk_lt_mk.mpr (by omega)
    · omega
    · exact Fin.mk_lt_mk.mpr (by omega)
  have hσ_low : ∀ (xs : Fin (i + 3) → Ω),
      (xs ∘ σ) ∘ Fin.castLE (by omega : i ≤ i + 2) = xs ∘ Fin.castLE (by omega : i ≤ i + 3) := by
    intro xs
    funext k
    simp only [Function.comp_apply, Fin.castLE, σ, dif_pos k.isLt]
  have hσ_i : ∀ (xs : Fin (i + 3) → Ω), (xs ∘ σ) ⟨i, by omega⟩ = xs ⟨i + 1, by omega⟩ := by
    intro xs
    simp [σ]
  have hσ_i1 : ∀ (xs : Fin (i + 3) → Ω), (xs ∘ σ) ⟨i + 1, by omega⟩ = xs ⟨i + 2, by omega⟩ := by
    intro xs
    simp [σ]
  -- Check `ForAllAE M (i + 3) (fun xs => Φ (xs ∘ σ))`, witnessed by `g u (xs ∘ castLE)`.
  have hord : ForAllAE M (i + 3) (fun xs => ∀ u v : {u // u ∈ F}, u.1 < v.1 →
      g u (xs ∘ Fin.castLE (by omega)) < g v (xs ∘ Fin.castLE (by omega))) := by
    have h1 : ForAllAE M (i + 3) (fun xs => ∀ p ∈ (Finset.univ : Finset {u // u ∈ F}) ×ˢ Finset.univ,
        p.1.1 < p.2.1 → g p.1 (xs ∘ Fin.castLE (by omega)) < g p.2 (xs ∘ Fin.castLE (by omega))) := by
      refine ForAllAE.finset_forall (Finset.univ ×ˢ Finset.univ) fun ⟨u, v⟩ _ => ?_
      by_cases huv : u.1 < v.1
      · have huv' : (mk ⟨i + 2, g u⟩ : IterUlt M) < mk ⟨i + 2, g v⟩ := by rwa [← hg u, ← hg v]
        exact ForAllAE.mono (fun xs hxs _ => hxs)
          ((Raw.lt_iff_at (N := i + 3) (by dsimp; omega) (by dsimp; omega)).mp huv')
      · exact ForAllAE.of_forall fun _ h => absurd h huv
    exact ForAllAE.mono (fun xs hxs u v => hxs (u, v) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)) h1
  have hlow : ForAllAE M (i + 3) (fun xs => ∀ u : {u // u ∈ F}, u.1 < seed M i →
      g u (xs ∘ Fin.castLE (by omega)) = c u (xs ∘ Fin.castLE (by omega))) := by
    have h1 : ForAllAE M (i + 3) (fun xs => ∀ u ∈ (Finset.univ : Finset {u // u ∈ F}),
        u.1 < seed M i → g u (xs ∘ Fin.castLE (by omega)) = c u (xs ∘ Fin.castLE (by omega))) := by
      refine ForAllAE.finset_forall Finset.univ fun u _ => ?_
      by_cases hui : u.1 < seed M i
      · have heq : (mk ⟨i + 2, g u⟩ : IterUlt M) = mk ⟨i, c u⟩ := by rw [← hg u, ← hc_eq u hui]
        exact ForAllAE.mono (fun xs hxs _ => hxs)
          ((Raw.equiv_iff_at (N := i + 3) (by dsimp; omega) (by dsimp; omega)).mp (mk_eq_iff.mp heq))
      · exact ForAllAE.of_forall fun _ h => absurd h hui
    exact ForAllAE.mono (fun xs hxs u => hxs u (Finset.mem_univ u)) h1
  have hpin : ForAllAE M (i + 3) (fun xs => ∀ u : {u // u ∈ F}, u.1 = seed M (i + 1) →
      g u (xs ∘ Fin.castLE (by omega)) = xs ⟨i + 1, by omega⟩) := by
    have h1 : ForAllAE M (i + 3) (fun xs => ∀ u ∈ (Finset.univ : Finset {u // u ∈ F}),
        u.1 = seed M (i + 1) → g u (xs ∘ Fin.castLE (by omega)) = xs ⟨i + 1, by omega⟩) := by
      refine ForAllAE.finset_forall Finset.univ fun u _ => ?_
      by_cases hui : u.1 = seed M (i + 1)
      · have heq : (mk ⟨i + 2, g u⟩ : IterUlt M) = seed M (i + 1) := by rw [← hg u, hui]
        exact ForAllAE.mono (fun xs hxs _ => hxs)
          ((Raw.equiv_iff_at (N := i + 3) (by dsimp; omega) (by dsimp; omega)).mp (mk_eq_iff.mp heq))
      · exact ForAllAE.of_forall fun _ h => absurd h hui
    exact ForAllAE.mono (fun xs hxs u => hxs u (Finset.mem_univ u)) h1
  have hbnd : ForAllAE M (i + 3) (fun xs => ∀ u : {u // u ∈ F},
      g u (xs ∘ Fin.castLE (by omega)) < xs ⟨i + 2, by omega⟩) := by
    have h1 : ForAllAE M (i + 3) (fun xs => ∀ u ∈ (Finset.univ : Finset {u // u ∈ F}),
        g u (xs ∘ Fin.castLE (by omega)) < xs ⟨i + 2, by omega⟩) := by
      refine ForAllAE.finset_forall Finset.univ fun u _ => ?_
      have hlt : mk ⟨i + 2, g u⟩ < seed M (i + 2) := by rw [← hg u]; exact hF u.1 u.2
      exact (Raw.lt_iff_at (N := i + 3) (by dsimp; omega) le_rfl).mp hlt
    exact ForAllAE.mono (fun xs hxs u => hxs u (Finset.mem_univ u)) h1
  have hTkeep : ForAllAE M (i + 3) (fun xs => ∀ u v z : {u // u ∈ F}, T u.1 v.1 z.1 →
      T (g u (xs ∘ Fin.castLE (by omega)))
        (g v (xs ∘ Fin.castLE (by omega)))
        (g z (xs ∘ Fin.castLE (by omega)))) := by
    have h1 : ForAllAE M (i + 3) (fun xs =>
        ∀ p ∈ ((Finset.univ : Finset {u // u ∈ F}) ×ˢ Finset.univ) ×ˢ Finset.univ,
        T p.1.1.1 p.1.2.1 p.2.1 →
        T (g p.1.1 (xs ∘ Fin.castLE (by omega)))
          (g p.1.2 (xs ∘ Fin.castLE (by omega)))
          (g p.2 (xs ∘ Fin.castLE (by omega)))) := by
      refine ForAllAE.finset_forall ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ)
        fun ⟨⟨u, v⟩, z⟩ _ => ?_
      by_cases hTuvz : T u.1 v.1 z.1
      · have hTstar : TStar M (mk ⟨i + 2, g u⟩) (mk ⟨i + 2, g v⟩) (mk ⟨i + 2, g z⟩) := by
          rw [← hg u, ← hg v, ← hg z]
          exact (TStar_iff_T _ _ _).mpr hTuvz
        exact ForAllAE.mono (fun xs hxs _ => hxs)
          ((TStarRaw_iff_at (N := i + 3) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).mp hTstar)
      · exact ForAllAE.of_forall fun _ h => absurd h hTuvz
    exact ForAllAE.mono (fun xs hxs u v z =>
      hxs ((u, v), z) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩)) h1
  have hΦ_shift : ForAllAE M (i + 3) (fun xs => Φ (xs ∘ σ)) := by
    refine ForAllAE.mono (fun xs ⟨hO, hL, hP, hB, hT⟩ => ?_)
      (ForAllAE.and hord (ForAllAE.and hlow (ForAllAE.and hpin (ForAllAE.and hbnd hTkeep))))
    refine ⟨fun u => g u (xs ∘ Fin.castLE (by omega)), hO, ?_, ?_, ?_, hT⟩
    · intro u hu; rw [hσ_low xs]; exact hL u hu
    · intro u hu; rw [hσ_i xs]; exact hP u hu
    · intro u; rw [hσ_i1 xs]; exact hB u
  -- Pull back along `σ` via `ForAllAE.comp_strictMono`!
  have hΦ : ForAllAE M (i + 2) Φ := (ForAllAE.comp_strictMono σ hσ Φ).mp hΦ_shift
  let w (ps : Fin (i + 2) → Ω) : {u // u ∈ F} → Ω :=
    if h : Φ ps then Classical.choose h else fun _ => dflt
  let resp (u : IterUlt M) : IterUlt M :=
    if hu : u ∈ F then mk ⟨i + 2, fun ps => w ps ⟨u, hu⟩⟩ else u
  have hw_eq : ∀ (ps : Fin (i + 2) → Ω) (hps : Φ ps) (v : {x // x ∈ F}),
      w ps v = Classical.choose hps v := fun ps hps v => by
    simp only [w, dif_pos hps]
  refine ⟨resp, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [resp, dif_pos hu, dif_pos hv]
    change Raw.Lt M _ _
    rw [Raw.lt_iff_at (N := i + 2) le_rfl le_rfl]
    exact ForAllAE.mono (fun ps hps => by
      change w ps ⟨u, hu⟩ < w ps ⟨v, hv⟩
      rw [hw_eq ps hps, hw_eq ps hps]
      exact (Classical.choose_spec hps).1 ⟨u, hu⟩ ⟨v, hv⟩ huv) hΦ
  · intro u hu hui
    simp only [resp, dif_pos hu]
    trans (mk ⟨i, c ⟨u, hu⟩⟩ : IterUlt M)
    · rw [mk_eq_iff, Raw.equiv_iff_at (N := i + 2) le_rfl (by dsimp; omega)]
      exact ForAllAE.mono (fun ps hps => by
        change w ps ⟨u, hu⟩ = _
        rw [hw_eq ps hps]
        exact (Classical.choose_spec hps).2.1 ⟨u, hu⟩ hui) hΦ
    · exact (hc_eq ⟨u, hu⟩ hui).symm
  · intro hbF
    simp only [resp, dif_pos hbF]
    unfold seed
    rw [mk_eq_iff, Raw.equiv_iff_at (N := i + 2) le_rfl (by dsimp; omega)]
    exact ForAllAE.mono (fun ps hps => by
      change w ps ⟨seed M (i + 1), hbF⟩ = _
      rw [hw_eq ps hps]
      exact (Classical.choose_spec hps).2.2.1 ⟨seed M (i + 1), hbF⟩ rfl) hΦ
  · intro u hu
    simp only [resp, dif_pos hu]
    change Raw.Lt M _ _
    rw [Raw.lt_iff_at (N := i + 2) le_rfl le_rfl]
    exact ForAllAE.mono (fun ps hps => by
      change w ps ⟨u, hu⟩ < _
      rw [hw_eq ps hps]
      exact (Classical.choose_spec hps).2.2.2.1 ⟨u, hu⟩) hΦ
  · intro u hu v hv z hz ⟨_, hTuvz⟩
    have hzb : resp z < seed M (i + 1) := by
      simp only [resp, dif_pos hz]
      change Raw.Lt M _ _
      rw [Raw.lt_iff_at (N := i + 2) le_rfl le_rfl]
      exact ForAllAE.mono (fun ps hps => by
        change w ps ⟨z, hz⟩ < _
        rw [hw_eq ps hps]
        exact (Classical.choose_spec hps).2.2.2.1 ⟨z, hz⟩) hΦ
    refine ⟨hzb.trans (seed_strictMono M (Nat.lt_succ_self (i + 1))), ?_⟩
    rw [← TStar_iff_T]
    simp only [resp, dif_pos hu, dif_pos hv, dif_pos hz]
    change TStarRaw M _ _ _
    rw [TStarRaw_iff_at (N := i + 2) le_rfl le_rfl le_rfl]
    exact ForAllAE.mono (fun ps hps => by
      change T (w ps ⟨u, hu⟩) (w ps ⟨v, hv⟩) (w ps ⟨z, hz⟩)
      rw [hw_eq ps hps, hw_eq ps hps, hw_eq ps hps]
      exact (Classical.choose_spec hps).2.2.2.2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨z, hz⟩ hTuvz) hΦ

/-- **Seed Clique Theorem**: the canonical seeds `κ_0 < κ_1 < κ_2 < ⋯` of an iterated normal
measure form a full `RecursiveTriples.T`-clique. -/
theorem seed_clique (M : NormalMeasure Ω) {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    T (seed M i) (seed M j) (seed M k) :=
  LogicUnity.CrossRepo.RoadmapTriples.windows (seed M) (seed_strictMono M) (seed_window M)
    i j k hij hjk

/-- On any finite initial block of seeds `Fin n`, the induced `T`-table is the full
strictly increasing table, independently of the normal measure `M`. -/
theorem seed_table_full (M : NormalMeasure Ω) (n : ℕ) (i j k : Fin n) :
    T (seed M i) (seed M j) (seed M k) ↔ i < j ∧ j < k := by
  constructor
  · intro h
    obtain ⟨hij, hjk, _⟩ := (unfold_T _ _ _).mp h
    exact ⟨(seed_strictMono M).lt_iff_lt.mp hij, (seed_strictMono M).lt_iff_lt.mp hjk⟩
  · rintro ⟨hij, hjk⟩
    exact seed_clique M hij hjk

/-- **Pure `T`-Indistinguishability of Normal Measures**: any two normal measures `M₁, M₂` on `Ω`
induce the exact same `T`-table on their finite seed sequences. -/
theorem pure_T_indistinguishable (M₁ M₂ : NormalMeasure Ω) (n : ℕ) (i j k : Fin n) :
    T (seed M₁ i) (seed M₁ j) (seed M₁ k) ↔ T (seed M₂ i) (seed M₂ j) (seed M₂ k) := by
  rw [seed_table_full M₁, seed_table_full M₂]

end LosT

/-! ### Part 8: Named-Subset Separation & Factor Maps -/

/-- Lift of a subset `A ⊆ Ω` to the finite-support iterated ultrapower `IterUlt M`. -/
def liftSet (M : NormalMeasure Ω) (A : Set Ω) : Set (IterUlt M) :=
  {x | Quotient.liftOn x (fun a : Raw Ω => ForAllAE M a.arity (fun xs => a.fn xs ∈ A)) (by
    intro a b hab
    change Raw.Equiv M a b at hab
    let N := max a.arity b.arity
    have ha : a.arity ≤ N := le_max_left _ _
    have hb : b.arity ≤ N := le_max_right _ _
    rw [Raw.equiv_iff_at ha hb] at hab
    rw [← ForAllAE.castLE_iff ha, ← ForAllAE.castLE_iff hb]
    exact propext ⟨
      fun h => ForAllAE.mono (fun _ ⟨e, hA⟩ => by
        change a.fn _ = b.fn _ at e
        rwa [← e]) (ForAllAE.and hab h),
      fun h => ForAllAE.mono (fun _ ⟨e, hA⟩ => by
        change a.fn _ = b.fn _ at e
        rwa [e]) (ForAllAE.and hab h)⟩)}

theorem mk_mem_liftSet_iff {A : Set Ω} {a : Raw Ω} :
    (mk a : IterUlt M) ∈ liftSet M A ↔ ForAllAE M a.arity (fun xs => a.fn xs ∈ A) := Iff.rfl

/-- Evaluating a named subset `A` at any canonical seed `κ_i` recovers `A ∈ M.U`. -/
theorem seed_mem_liftSet_iff (M : NormalMeasure Ω) (A : Set Ω) (i : ℕ) :
    seed M i ∈ liftSet M A ↔ A ∈ M.U := by
  change ForAllAE M (i + 1) (fun xs => xs (Fin.last i) ∈ A) ↔ A ∈ M.U
  let σ : Fin 1 → Fin (i + 1) := fun _ => Fin.last i
  have hσ : StrictMono σ := fun a b hab => by
    have : a = 0 := Fin.eq_zero a
    have : b = 0 := Fin.eq_zero b
    omega
  have h := ForAllAE.comp_strictMono (M := M) σ hσ (fun ys => ys 0 ∈ A)
  simpa [σ, ForAllAE] using h

/-- **Exact Named-Subset Separation**: two normal measures on `Ω` agree if and only if they
agree on all single-seed named-subset tests `seed M 0 ∈ liftSet M A`. -/
theorem measure_eq_iff_seed_tests (M₁ M₂ : NormalMeasure Ω) :
    M₁.U = M₂.U ↔ ∀ A : Set Ω, (seed M₁ 0 ∈ liftSet M₁ A ↔ seed M₂ 0 ∈ liftSet M₂ A) := by
  constructor
  · intro heq A
    rw [seed_mem_liftSet_iff, seed_mem_liftSet_iff, heq]
  · intro h
    ext A
    rw [← seed_mem_liftSet_iff M₁ A 0, ← seed_mem_liftSet_iff M₂ A 0]
    exact h A

/-- Any two distinct normal measures on `Ω` are separated by a single named subset `A ⊆ Ω`
evaluated at every seed `κ_i`. -/
theorem exists_named_subset_separator (M₁ M₂ : NormalMeasure Ω) (hne : M₁.U ≠ M₂.U) :
    ∃ A : Set Ω, (∀ i, seed M₁ i ∈ liftSet M₁ A) ∧ (∀ i, seed M₂ i ∉ liftSet M₂ A) := by
  have hne' : ¬ ∀ A : Set Ω, (A ∈ M₁.U ↔ A ∈ M₂.U) := fun hall => hne (by ext A; exact hall A)
  push Not at hne'
  obtain ⟨A, hA⟩ := hne'
  rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨A, fun i => (seed_mem_liftSet_iff M₁ A i).mpr h1,
      fun i => mt (seed_mem_liftSet_iff M₂ A i).mp h2⟩
  · refine ⟨Aᶜ, ?_, ?_⟩
    · intro i
      exact (seed_mem_liftSet_iff M₁ Aᶜ i).mpr (Ultrafilter.compl_mem_iff_notMem.mpr h1)
    · intro i
      exact mt (seed_mem_liftSet_iff M₂ Aᶜ i).mp (Ultrafilter.compl_mem_iff_notMem.not.mpr (not_not.mpr h2))

/-- Raw coordinate-reindexing map induced by a strictly increasing `σ : ℕ → ℕ`. -/
def shiftRaw (σ : ℕ → ℕ) (hσ : StrictMono σ) (a : Raw Ω) : Raw Ω :=
  ⟨σ a.arity, fun xs => a.fn (fun k => xs ⟨σ k.val, hσ k.isLt⟩)⟩

/-- Canonical factor embedding `j_σ : IterUlt M → IterUlt M` induced by a strictly
increasing slot selection `σ : ℕ → ℕ`. -/
def shiftMap (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ) : IterUlt M → IterUlt M :=
  Quotient.lift (fun a => mk (shiftRaw σ hσ a)) (by
    intro a b hab
    change Raw.Equiv M a b at hab
    apply mk_eq_iff.mpr
    let N := max a.arity b.arity
    have ha : a.arity ≤ N := le_max_left _ _
    have hb : b.arity ≤ N := le_max_right _ _
    rw [Raw.equiv_iff_at ha hb] at hab
    rw [Raw.equiv_iff_at (N := σ N) (hσ.monotone ha) (hσ.monotone hb)]
    let σ' : Fin N → Fin (σ N) := fun k => ⟨σ k.val, hσ k.isLt⟩
    have hσ' : StrictMono σ' := fun i j hij => Fin.mk_lt_mk.mpr (hσ hij)
    exact (ForAllAE.comp_strictMono σ' hσ' _).mpr hab)

theorem shiftMap_strictMono (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StrictMono (shiftMap M σ hσ) := by
  intro x y hxy
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change Raw.Lt M a b at hxy
  change Raw.Lt M (shiftRaw σ hσ a) (shiftRaw σ hσ b)
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  rw [Raw.lt_iff_at ha hb] at hxy
  rw [Raw.lt_iff_at (N := σ N) (hσ.monotone ha) (hσ.monotone hb)]
  let σ' : Fin N → Fin (σ N) := fun k => ⟨σ k.val, hσ k.isLt⟩
  have hσ' : StrictMono σ' := fun i j hij => Fin.mk_lt_mk.mpr (hσ hij)
  exact (ForAllAE.comp_strictMono σ' hσ' _).mpr hxy

theorem shiftMap_seed (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ) (i : ℕ) :
    shiftMap M σ hσ (seed M i) = seed M (σ i) := by
  apply mk_eq_iff.mpr
  rw [Raw.equiv_iff_at (N := σ (i + 1)) le_rfl (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self i)))]
  exact ForAllAE.of_forall fun _ => rfl

theorem shiftMap_fix_lt (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {i : ℕ} (hfix : ∀ k < i, σ k = k) {x : IterUlt M} (hx : x < seed M i) :
    shiftMap M σ hσ x = x := by
  obtain ⟨g, rfl⟩ := lt_seed_support hx
  apply mk_eq_iff.mpr
  have hi : i ≤ σ i := hσ.id_le i
  rw [Raw.equiv_iff_at (N := σ i) le_rfl hi]
  refine ForAllAE.of_forall fun xs => ?_
  change g (fun k => xs ⟨σ k.val, hσ k.isLt⟩) = g (fun k => xs ⟨k.val, lt_of_lt_of_le k.isLt hi⟩)
  congr 1
  funext k
  congr 1
  exact Fin.ext (hfix k.val k.isLt)

theorem shiftMap_T_iff [WellFoundedLT Ω] (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (x y z : IterUlt M) :
    T (shiftMap M σ hσ x) (shiftMap M σ hσ y) (shiftMap M σ hσ z) ↔ T x y z := by
  rw [← TStar_iff_T, ← TStar_iff_T]
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change TStarRaw M (shiftRaw σ hσ a) (shiftRaw σ hσ b) (shiftRaw σ hσ c) ↔ TStarRaw M a b c
  let N := max (max a.arity b.arity) c.arity
  have ha : a.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c.arity ≤ N := le_max_right _ _
  rw [TStarRaw_iff_at (N := σ N) (hσ.monotone ha) (hσ.monotone hb) (hσ.monotone hc)]
  rw [TStarRaw_iff_at ha hb hc]
  let σ' : Fin N → Fin (σ N) := fun k => ⟨σ k.val, hσ k.isLt⟩
  have hσ' : StrictMono σ' := fun i j hij => Fin.mk_lt_mk.mpr (hσ hij)
  exact ForAllAE.comp_strictMono (M := M) σ' hσ' (fun ys =>
    T (a.evalAt ha ys) (b.evalAt hb ys) (c.evalAt hc ys))

theorem shiftMap_liftSet_iff (M : NormalMeasure Ω) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A : Set Ω) (x : IterUlt M) :
    shiftMap M σ hσ x ∈ liftSet M A ↔ x ∈ liftSet M A := by
  induction x using Quotient.ind with | _ a =>
  change ForAllAE M (σ a.arity) (fun xs => a.fn (fun k => xs ⟨σ k.val, hσ k.isLt⟩) ∈ A) ↔
    ForAllAE M a.arity (fun xs => a.fn xs ∈ A)
  let σ' : Fin a.arity → Fin (σ a.arity) := fun k => ⟨σ k.val, hσ k.isLt⟩
  have hσ' : StrictMono σ' := fun i j hij => Fin.mk_lt_mk.mpr (hσ hij)
  exact ForAllAE.comp_strictMono (M := M) σ' hσ' (fun ys => a.fn ys ∈ A)

end IterUlt

end LogicUnity.CrossRepo.NormalMeasureSeedClique

#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.no_descending_seq
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.lt_seed_support
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.TStar_iff_T
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.seed_window
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.seed_clique
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.seed_table_full
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.pure_T_indistinguishable
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.seed_mem_liftSet_iff
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.measure_eq_iff_seed_tests
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.exists_named_subset_separator
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.shiftMap_strictMono
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.shiftMap_seed
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.shiftMap_fix_lt
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.shiftMap_T_iff
#print axioms LogicUnity.CrossRepo.NormalMeasureSeedClique.IterUlt.shiftMap_liftSet_iff

