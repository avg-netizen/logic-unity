import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovOrd
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdMin
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Nth

/-!
# Stage 3, one measure: Lean formalization of decidable smaller classes along ω

Formalizes the core reduction theorems of `N:measure-small-class` (Row 21 of
`BLOCKED-OPUS56.md`, Queue target `ONE MEASURE (b)` in `ROADMAP.md`) directly on
`MainMeasBoth.JPat` and `MainMeasBoth.JCop` over `ℕ`:

1. **Letter-multiplicity representation (`Let →₀ ℕ`)**: exact semantics of `=`, `<`,
   pointwise `≤`, `iadd`, `Closed`, `one`, `Ind`, `imul`, and `(plus r h).ext hσ`.
2. **Step 1 (Negative-fact elimination & special-letter projection)**: eliminates
   negative `sum`, `mul`, and mover facts without increasing `movs.length`, defines
   `specialLetters` with computable bound `≤ n * n + 2 * n`, and proves that
   restricting a copy to any superset of `specialLetters` preserves all facts and
   shrinks every coordinate (`x' ≤ x`).
3. **Movers on single (`Ind`) terms (`SingleTermMovers`)**: proves that every copy
   shrinks to one supported on at most `(n + negCount P)^2 + 2 * (n + negCount P)`
   letters, and gives the exact linear-inequality characterization of mover existence.
4. **One-mover patterns along `ℕ` (`P.movs.length ≤ 1`, Steps 2–3)**: proves idle-orbit
   elimination, seed renumbering, partition-relation periodicity, and uniform quiet-run
   shortening, showing that every copy `x` shrinks to a copy `x' ≤ x` with all seeds
   below a computable bound `oneMoverSeedBound n` and at most `n * n + 2 * n` exponents.
-/

namespace LogicUnity.CrossRepo.GeminiMeasSmallClassLean

open Ordinal Cardinal
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainMeasCalc
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.MainMeasPrd

/-! ## Part 1: Letters and multiplicity functions `Let →₀ ℕ` -/

/-- A normalized letter: a `Nm ℕ` in normal form (`nf c = c`). -/
abbrev Let := { c : Nm ℕ // nf c = c }

/-- The constant-zero letter `(none, [])`, representing `1 = ω^0`. -/
def letZero : Let := ⟨(none, []), rfl⟩

/-- The seed letter `(some i, [])`, representing the `i`-th seed. -/
def letSeed (i : ℕ) : Let := ⟨(some i, []), rfl⟩

lemma nf_ren_nat (σ : ℕ → ℕ) (c : Nm ℕ) (hc : nf c = c) : nf (ren σ c) = ren σ c := by
  rcases c with ⟨o, l⟩
  simp only [nf, ren, Prod.mk.injEq] at hc ⊢
  exact ⟨trivial, hc.2⟩

/-- Action of a seed map `σ : ℕ → ℕ` on letters. -/
def renLet (σ : ℕ → ℕ) (c : Let) : Let :=
  ⟨ren σ c.1, nf_ren_nat σ c.1 c.2⟩

/-- Action of `mj j` on letters. -/
def mjLet (j : ℕ) (c : Let) : Let :=
  ⟨mj j c.1, by simp [mj, nf_idem]⟩

instance : LT Let where
  lt a b := nlt a.1 b.1 = true

instance : LE Let where
  le a b := a = b ∨ nlt a.1 b.1 = true

instance : DecidableRel (α := Let) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (nlt a.1 b.1 = true))

instance : DecidableRel (α := Let) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ nlt a.1 b.1 = true))

instance : LinearOrder Let where
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (nlt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · change nlt b.1 b.1 = true at h
        rw [nlt_irrefl] at h; exact Bool.false_ne_true h
      · rw [nlt_asymm h] at hba; exact Bool.false_ne_true hba
    · rintro ⟨rfl | hab, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · rw [nlt_asymm hab] at hba; exact absurd hba Bool.false_ne_true
  le_total a b := by
    rcases nlt_tri a.2 b.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

lemma let_lt_iff (a b : Let) : a < b ↔ nlt a.1 b.1 = true := Iff.rfl

lemma let_le_iff (a b : Let) : a ≤ b ↔ nlt b.1 a.1 = false := by
  constructor
  · rintro (rfl | hab)
    · exact nlt_irrefl a.1
    · exact nlt_asymm hab
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inr hab
    · exact Or.inl rfl
    · rw [hba] at h; exact absurd h (by decide)

lemma renLet_strictMono {σ : ℕ → ℕ} (hσ : StrictMono σ) : StrictMono (renLet σ) := by
  intro a b hab
  show nlt (ren σ a.1) (ren σ b.1) = true
  rw [MainMeasCalc.nlt_ren hσ]
  exact hab

lemma renLet_inj {σ : ℕ → ℕ} (hσ : StrictMono σ) : Function.Injective (renLet σ) :=
  (renLet_strictMono hσ).injective

lemma renLet_comp (σ τ : ℕ → ℕ) (c : Let) : renLet σ (renLet τ c) = renLet (σ ∘ τ) c := by
  apply Subtype.ext
  rcases c with ⟨⟨o, l⟩, _⟩
  cases o <;> rfl

lemma renLet_id (c : Let) : renLet id c = c := by
  apply Subtype.ext
  rcases c with ⟨⟨o, l⟩, _⟩
  cases o <;> rfl

/-- Multiplicity function on normalized letters. -/
abbrev LFun := Let →₀ ℕ

/-- Convert a multiplicity function to its canonical decreasing normal-form term list. -/
noncomputable def ofFun (f : LFun) : Tm ℕ :=
  (f.support.sort (· ≥ ·)).flatMap fun c => List.replicate (f c) c.1

lemma ofFun_zero : ofFun 0 = [] := by
  simp [ofFun]

lemma ofFun_single (c : Let) (k : ℕ) (hk : 0 < k) :
    ofFun (Finsupp.single c k) = List.replicate k c.1 := by
  have hsupp : (Finsupp.single c k).support = {c} := by
    ext x
    simp [Nat.ne_of_gt hk]
  simp [ofFun, hsupp, Finsupp.single_eq_same]

/-- A list of `Nm ℕ` is in canonical normal form if every entry has `nf t = t`
    and adjacent entries are non-increasing under `nlt`. -/
def IsCan : Tm ℕ → Prop
  | [] => True
  | [a] => nf a = a
  | a :: b :: L => nf a = a ∧ nlt a b = false ∧ IsCan (b :: L)

lemma isCan_nf : ∀ {L : Tm ℕ}, IsCan L → ∀ x ∈ L, nf x = x
  | [], _, _, hx => by cases hx
  | [a], hL, x, hx => by simp at hx; subst hx; exact hL
  | a :: b :: L, ⟨ha, _, htail⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact isCan_nf htail x hx'

lemma isCan_tail : ∀ {a : Nm ℕ} {L : Tm ℕ}, IsCan (a :: L) → IsCan L
  | _, [], _ => trivial
  | _, _ :: _, h => h.2.2

lemma isCan_head_nf : ∀ {a : Nm ℕ} {L : Tm ℕ}, IsCan (a :: L) → nf a = a
  | _, [], h => h
  | _, _ :: _, h => h.1

lemma nrm_of_can : ∀ {L : Tm ℕ}, IsCan L → nrm L = L
  | [], _ => rfl
  | [a], ha => by
    change MainMeasSum.put nlt (nf a) [] = [a]
    rw [ha]; rfl
  | a :: b :: L, ⟨ha, hab, htail⟩ => by
    have ih := nrm_of_can htail
    change MainMeasSum.put nlt (nf a) (nrm (b :: L)) = a :: b :: L
    rw [ha, ih]
    simp [MainMeasSum.put, hab]

lemma isCan_of_pairwise {L : Tm ℕ} (hnf : ∀ t ∈ L, nf t = t)
    (hpw : L.Pairwise fun a b => nlt a b = false) : IsCan L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    cases L with
    | nil => exact hnf a (List.mem_cons_self ..)
    | cons b L' =>
      rw [List.pairwise_cons] at hpw
      refine ⟨hnf a (List.mem_cons_self ..), hpw.1 b (List.mem_cons_self ..), ?_⟩
      exact ih (fun t ht => hnf t (List.mem_cons_of_mem _ ht)) hpw.2

lemma isCan_pairwise : ∀ {L : Tm ℕ}, IsCan L → L.Pairwise (fun a b => nlt a b = false)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: L, hM => by
    have htail := isCan_pairwise hM.2.2
    rw [List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hM.2.1
    · have hbx : nlt b x = false := (List.pairwise_cons.mp htail).1 x hx'
      by_contra hax
      have hax' : nlt a x = true := Bool.eq_true_of_not_eq_false hax
      have hnf_b : nf b = b := isCan_head_nf hM.2.2
      rcases nlt_tri hM.1 hnf_b with hab | hab | hba
      · exact absurd (hab.symm.trans hM.2.1) (by decide)
      · rw [hab, hbx] at hax'; exact absurd hax' (by decide)
      · have hbx_t : nlt b x = true := nlt_trans hba hax'
        rw [hbx] at hbx_t; exact absurd hbx_t (by decide)

lemma isCan_ofFun (f : LFun) : IsCan (ofFun f) := by
  apply isCan_of_pairwise
  · intro t ht
    simp only [ofFun, List.mem_flatMap, List.mem_replicate] at ht
    rcases ht with ⟨c, _, _, rfl⟩
    exact c.2
  · have hsort : (f.support.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Finset.pairwise_sort f.support (· ≥ ·)
    have hpw : ∀ (xs : List Let), xs.Pairwise (· ≥ ·) →
        (xs.flatMap fun c => List.replicate (f c) c.1).Pairwise (fun a b => nlt a b = false) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons c xs ih =>
        rw [List.pairwise_cons] at hxs
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hxs.2, ?_⟩
        · rw [List.pairwise_replicate]
          exact Or.inr (nlt_irrefl c.1)
        · intro a ha b hb
          rw [List.mem_replicate] at ha
          rcases ha with ⟨_, rfl⟩
          simp only [List.mem_flatMap, List.mem_replicate] at hb
          rcases hb with ⟨d, hd, _, rfl⟩
          have hge : d ≤ c := hxs.1 d hd
          exact (let_le_iff d c).mp hge
    exact hpw _ hsort

lemma nrm_ofFun (f : LFun) : nrm (ofFun f) = ofFun f :=
  nrm_of_can (isCan_ofFun f)

lemma count_ofFun (f : LFun) (c : Let) : (ofFun f).count c.1 = f c := by
  have hnd : (f.support.sort (· ≥ ·)).Nodup := Finset.sort_nodup f.support (· ≥ ·)
  have hcount : ∀ (xs : List Let), xs.Nodup →
      (xs.flatMap fun d => List.replicate (f d) d.1).count c.1 =
      if c ∈ xs then f c else 0 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons d xs ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.count_append, ih hxs.2]
      by_cases hcd : c = d
      · subst hcd
        simp [hxs.1]
      · have hne : d.1 ≠ c.1 := fun h => hcd (Subtype.ext h.symm)
        simp [hcd, List.count_replicate, hne]
  unfold ofFun
  rw [hcount _ hnd]
  simp only [Finset.mem_sort, Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; exact h.symm

lemma ofFun_inj : Function.Injective ofFun := by
  intro f g hfg
  ext c
  rw [← count_ofFun f c, ← count_ofFun g c, hfg]

lemma isCan_put {a : Nm ℕ} {L : Tm ℕ} (ha : nf a = a) (hL : IsCan L) :
    IsCan (MainMeasSum.put nlt a L) := by
  cases L with
  | nil => exact ha
  | cons b L' =>
    simp only [MainMeasSum.put]
    split_ifs with h
    · exact hL
    · exact ⟨ha, Bool.eq_false_iff.mpr h, hL⟩

lemma isCan_nrm (L : Tm ℕ) : IsCan (nrm L) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    change IsCan (MainMeasSum.put nlt (nf a) (nrm L))
    exact isCan_put (nf_idem a) ih

lemma isCan_perm_eq : ∀ {A B : Tm ℕ}, A.Perm B → IsCan A → IsCan B → A = B
  | [], B, hAB, _, _ => List.Perm.nil_eq hAB
  | a :: A', [], hAB, _, _ => absurd (List.Perm.nil_eq hAB.symm) (by simp)
  | a :: A', b :: B', hAB, hA, hB => by
    have hpa := isCan_pairwise hA
    have hpb := isCan_pairwise hB
    have haB : a ∈ b :: B' := hAB.subset (List.mem_cons_self ..)
    have hbA : b ∈ a :: A' := hAB.symm.subset (List.mem_cons_self ..)
    have hab : nlt a b = false := by
      rcases List.mem_cons.mp hbA with rfl | hbA'
      · exact nlt_irrefl b
      · exact (List.pairwise_cons.mp hpa).1 b hbA'
    have hba : nlt b a = false := by
      rcases List.mem_cons.mp haB with rfl | haB'
      · exact nlt_irrefl a
      · exact (List.pairwise_cons.mp hpb).1 a haB'
    have heq : a = b := by
      rcases nlt_tri (isCan_head_nf hA) (isCan_head_nf hB) with h | h | h
      · rw [h] at hab; exact absurd hab (by decide)
      · exact h
      · rw [h] at hba; exact absurd hba (by decide)
    subst heq
    congr 1
    exact isCan_perm_eq (List.Perm.cons_inv hAB) (isCan_tail hA) (isCan_tail hB)

lemma ofFun_eq_of_isCan {L : Tm ℕ} (hL : IsCan L) :
    ∃ f : LFun, ofFun f = L := by
  classical
  let supp : Finset Let := (L.attach.map fun ⟨t, ht⟩ =>
    ⟨t, isCan_nf hL t ht⟩).toFinset
  let f : LFun := Finsupp.onFinset supp (fun c => L.count c.1) (by
    intro c hc
    have hmem : c.1 ∈ L := List.count_pos_iff.mp (Nat.pos_of_ne_zero hc)
    simp only [supp, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨c.1, hmem, Subtype.ext rfl⟩)
  refine ⟨f, ?_⟩
  have hcount : ∀ t : Nm ℕ, (ofFun f).count t = L.count t := by
    intro t
    by_cases ht : nf t = t
    · let c : Let := ⟨t, ht⟩
      change (ofFun f).count c.1 = L.count c.1
      rw [count_ofFun]
      rfl
    · have h1 : t ∉ ofFun f := fun hmem => ht (isCan_nf (isCan_ofFun f) t hmem)
      have h2 : t ∉ L := fun hmem => ht (isCan_nf hL t hmem)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  exact isCan_perm_eq (List.perm_iff_count.mpr hcount) (isCan_ofFun f) hL

/-- Extract the multiplicity function of any term list `L : Tm ℕ`. -/
noncomputable def toFun (L : Tm ℕ) : LFun :=
  (ofFun_eq_of_isCan (isCan_nrm L)).choose

lemma ofFun_toFun (L : Tm ℕ) : ofFun (toFun L) = nrm L :=
  (ofFun_eq_of_isCan (isCan_nrm L)).choose_spec

lemma toFun_ofFun (f : LFun) : toFun (ofFun f) = f :=
  ofFun_inj (by rw [ofFun_toFun, nrm_ofFun])

lemma mem_ofFun_iff (f : LFun) (t : Nm ℕ) :
    t ∈ ofFun f ↔ ∃ c : Let, c.1 = t ∧ c ∈ f.support := by
  simp only [ofFun, List.mem_flatMap, Finset.mem_sort, List.mem_replicate,
    Finsupp.mem_support_iff]
  constructor
  · rintro ⟨c, hc, _, rfl⟩
    exact ⟨c, rfl, hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨c, hc, hc, rfl⟩

lemma ofFun_eq_nil_iff (f : LFun) : ofFun f = [] ↔ f = 0 := by
  constructor
  · intro h
    ext c
    rw [← count_ofFun f c, h]; rfl
  · rintro rfl; exact ofFun_zero

lemma ofFun_head_eq_max' {f : LFun} (hf : f ≠ 0) :
    ∃ rest, ofFun f = (f.support.max' (Finsupp.support_nonempty_iff.mpr hf)).1 :: rest := by
  have hne : ofFun f ≠ [] := mt (ofFun_eq_nil_iff f).mp hf
  cases h : ofFun f with
  | nil => exact absurd h hne
  | cons a rest =>
    have hm : f.support.max' (Finsupp.support_nonempty_iff.mpr hf) ∈ f.support :=
      Finset.max'_mem _ _
    have ha_mem : a ∈ ofFun f := by rw [h]; exact List.mem_cons_self ..
    rcases (mem_ofFun_iff f a).mp ha_mem with ⟨ca, rfl, hca⟩
    have hm_mem : (f.support.max' (Finsupp.support_nonempty_iff.mpr hf)).1 ∈ ca.1 :: rest := by
      rw [← h, mem_ofFun_iff]
      exact ⟨_, rfl, hm⟩
    have hca_le : ca ≤ f.support.max' (Finsupp.support_nonempty_iff.mpr hf) :=
      Finset.le_max' _ _ hca
    have hm_le : f.support.max' (Finsupp.support_nonempty_iff.mpr hf) ≤ ca := by
      rcases List.mem_cons.mp hm_mem with heq | htail
      · exact le_of_eq (Subtype.ext heq)
      · have hcan : IsCan (ca.1 :: rest) := by rw [← h]; exact isCan_ofFun f
        have hpw := isCan_pairwise hcan
        have hfalse := (List.pairwise_cons.mp hpw).1 _ htail
        exact (let_le_iff _ _).mpr hfalse
    have heq : ca = f.support.max' (Finsupp.support_nonempty_iff.mpr hf) :=
      le_antisymm hca_le hm_le
    subst heq
    exact ⟨rest, rfl⟩

/-! ### Exact semantics of `JPat` / `JCop` on `LFun` -/

/-- Reverse-lexicographic order on `LFun`: at the largest letter where `f` and `g` differ,
    `f` has the smaller value. -/
def ltFun (f g : LFun) : Prop :=
  ∃ c : Let, f c < g c ∧ ∀ d : Let, c < d → f d = g d

lemma ltG_isCan_iff : ∀ {A B : Tm ℕ}, IsCan A → IsCan B →
    (ltG nlt A B = true ↔
      ∃ c : Let, A.count c.1 < B.count c.1 ∧ ∀ d : Let, c < d → A.count d.1 = B.count d.1)
  | [], [], _, _ => by simp [ltG_nil]
  | [], b :: B', _, hB => by
    simp only [ltG_nil_cons, true_iff]
    let cb : Let := ⟨b, isCan_head_nf hB⟩
    refine ⟨cb, ?_, ?_⟩
    · simp [cb]
    · intro d hd
      have hnot : d.1 ∉ b :: B' := by
        intro hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · have hdc : d = cb := Subtype.ext heq
          rw [hdc] at hd; exact lt_irrefl cb hd
        · have hpw := isCan_pairwise hB
          have hfalse := (List.pairwise_cons.mp hpw).1 d.1 htail
          have hlt : nlt b d.1 = true := hd
          rw [hlt] at hfalse; exact absurd hfalse (by decide)
      simp [List.count_eq_zero.mpr hnot]
  | a :: A', [], hA, _ => by
    simp only [ltG_nil, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c hlt _
    simp at hlt
  | a :: A', b :: B', hA, hB => by
    rw [ltG_cons]
    let ca : Let := ⟨a, isCan_head_nf hA⟩
    let cb : Let := ⟨b, isCan_head_nf hB⟩
    have hA_above : ∀ d : Let, ca < d → (a :: A').count d.1 = 0 := by
      intro d hd
      apply List.count_eq_zero.mpr
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · have hdc : d = ca := Subtype.ext heq
        rw [hdc] at hd; exact lt_irrefl ca hd
      · have hfalse := (List.pairwise_cons.mp (isCan_pairwise hA)).1 d.1 htail
        have hlt : nlt a d.1 = true := hd
        rw [hlt] at hfalse; exact absurd hfalse (by decide)
    have hB_above : ∀ d : Let, cb < d → (b :: B').count d.1 = 0 := by
      intro d hd
      apply List.count_eq_zero.mpr
      intro hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · have hdc : d = cb := Subtype.ext heq
        rw [hdc] at hd; exact lt_irrefl cb hd
      · have hfalse := (List.pairwise_cons.mp (isCan_pairwise hB)).1 d.1 htail
        have hlt : nlt b d.1 = true := hd
        rw [hlt] at hfalse; exact absurd hfalse (by decide)
    rcases lt_trichotomy ca cb with hab | heq | hba
    · have hab' : nlt a b = true := hab
      simp only [hab', true_or, true_iff]
      refine ⟨cb, ?_, ?_⟩
      · rw [hA_above cb hab]
        simp [cb]
      · intro d hd
        rw [hA_above d (lt_trans hab hd), hB_above d hd]
    · have hab_eq : a = b := congrArg Subtype.val heq
      subst hab_eq
      simp only [nlt_irrefl, Bool.false_eq_true, false_or, true_and]
      rw [ltG_isCan_iff (isCan_tail hA) (isCan_tail hB)]
      constructor
      · rintro ⟨c, hlt, hagree⟩
        refine ⟨c, ?_, ?_⟩
        · simp only [List.count_cons]; omega
        · intro d hd
          have h := hagree d hd
          simp only [List.count_cons]; omega
      · rintro ⟨c, hlt, hagree⟩
        refine ⟨c, ?_, ?_⟩
        · simp only [List.count_cons] at hlt
          omega
        · intro d hd
          have h := hagree d hd
          simp only [List.count_cons] at h
          omega
    · have hba' : nlt b a = true := hba
      have hab' : nlt a b = false := nlt_asymm hba'
      simp only [hab', hba', Bool.false_eq_true, Bool.true_eq_false, false_or, true_and, false_and,
        false_iff, not_exists, not_and]
      intro c hlt hagree
      rcases lt_trichotomy c ca with hlt_ca | rfl | hgt_ca
      · have h := hagree ca hlt_ca
        rw [hB_above ca hba] at h
        simp [ca] at h
      · rw [hB_above ca hba] at hlt
        simp at hlt
      · rw [hA_above c hgt_ca, hB_above c (lt_trans hba hgt_ca)] at hlt
        exact lt_irrefl 0 hlt

/-- Addition on `LFun` corresponding to `iadd`. -/
noncomputable def addF (f g : LFun) : LFun :=
  if hg : g = 0 then f else
    let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    Finsupp.onFinset (f.support ∪ g.support)
      (fun c => if m ≤ c then f c + g c else g c)
      (by
        intro c hc
        simp only [Finset.mem_union, Finsupp.mem_support_iff]
        split_ifs at hc with h
        · by_contra hnot
          push Not at hnot
          rw [hnot.1, hnot.2] at hc
          exact hc rfl
        · exact Or.inr hc)

lemma addF_zero_right (f : LFun) : addF f 0 = f := by
  simp [addF]

lemma addF_apply_of_ne_zero {f g : LFun} (hg : g ≠ 0) (c : Let) :
    addF f g c =
      if g.support.max' (Finsupp.support_nonempty_iff.mpr hg) ≤ c
      then f c + g c else g c := by
  simp [addF, hg]

lemma nrm_append (L L' : Tm ℕ) :
    nrm (L ++ L') = (L.map nf).foldr (MainMeasSum.put nlt) (nrm L') := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change MainMeasSum.put nlt (nf a) (nrm (L ++ L')) =
      MainMeasSum.put nlt (nf a) ((L.map nf).foldr (MainMeasSum.put nlt) (nrm L'))
    rw [ih]

lemma foldr_put_of_isCan {L : Tm ℕ} (hL : IsCan L) {m : Nm ℕ} {rest : Tm ℕ} :
    (L.map nf).foldr (MainMeasSum.put nlt) (m :: rest) =
      L.filter (fun t => !nlt t m) ++ (m :: rest) := by
  induction L with
  | nil => rfl
  | cons a L' ih =>
    have ha : nf a = a := isCan_head_nf hL
    have hL' : IsCan L' := isCan_tail hL
    rw [List.map_cons, List.foldr_cons, ha, ih hL']
    by_cases ham : nlt a m = true
    · have hfilt : L'.filter (fun t => !nlt t m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        have hat : nlt a t = false := (List.pairwise_cons.mp (isCan_pairwise hL)).1 t ht
        have htm : nlt t m = true := by
          rcases nlt_tri (isCan_nf hL' t ht) ha with hta | rfl | hat'
          · exact nlt_trans hta ham
          · exact ham
          · rw [hat'] at hat; exact absurd hat (by decide)
        simp [htm]
      rw [hfilt, List.nil_append]
      simp [MainMeasSum.put, ham, hfilt]
    · have ham' : nlt a m = false := Bool.eq_false_iff.mpr ham
      simp only [List.filter_cons, ham', Bool.not_false, ↓reduceIte, List.cons_append]
      cases hfl : L'.filter (fun t => !nlt t m) with
      | nil => simp [MainMeasSum.put, ham']
      | cons b bs =>
        have hb_mem : b ∈ L' := by
          have hb_f : b ∈ L'.filter (fun t => !nlt t m) := by rw [hfl]; exact List.mem_cons_self ..
          exact (List.mem_filter.mp hb_f).1
        have hab : nlt a b = false := (List.pairwise_cons.mp (isCan_pairwise hL)).1 b hb_mem
        simp [MainMeasSum.put, hab]

lemma nrm_ofFun_append (f g : LFun) :
    nrm (ofFun f ++ ofFun g) = ofFun (addF f g) := by
  by_cases hg : g = 0
  · subst hg; simp [ofFun_zero, addF_zero_right, nrm_ofFun]
  · rcases ofFun_head_eq_max' hg with ⟨rest, hrest⟩
    let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    have hstep : nrm (ofFun f ++ ofFun g) =
        (ofFun f).filter (fun t => !nlt t m.1) ++ ofFun g := by
      rw [nrm_append, nrm_ofFun, hrest, foldr_put_of_isCan (isCan_ofFun f)]
    rw [hstep]
    have hcan_lhs : IsCan ((ofFun f).filter (fun t => !nlt t m.1) ++ ofFun g) := by
      rw [← hstep]; exact isCan_nrm _
    have hcount : ∀ t : Nm ℕ,
        ((ofFun f).filter (fun s => !nlt s m.1) ++ ofFun g).count t =
        (ofFun (addF f g)).count t := by
      intro t
      by_cases ht : nf t = t
      · let c : Let := ⟨t, ht⟩
        change ((ofFun f).filter (fun s => !nlt s m.1) ++ ofFun g).count c.1 =
          (ofFun (addF f g)).count c.1
        rw [List.count_append, count_ofFun, count_ofFun, addF_apply_of_ne_zero hg]
        by_cases hmc : m ≤ c
        · have hnt : nlt c.1 m.1 = false := (let_le_iff m c).mp hmc
          have hfilt_cnt : ((ofFun f).filter (fun s => !nlt s m.1)).count c.1 = (ofFun f).count c.1 := by
            rw [List.count_filter]
            simp [hnt]
          rw [hfilt_cnt, count_ofFun, if_pos hmc]
        · have hlt : c < m := lt_of_not_ge hmc
          have hnt : nlt c.1 m.1 = true := hlt
          have hfilt_cnt : ((ofFun f).filter (fun s => !nlt s m.1)).count c.1 = 0 := by
            apply List.count_eq_zero.mpr
            intro hmem
            have hp := (List.mem_filter.mp hmem).2
            simp [hnt] at hp
          rw [hfilt_cnt, zero_add, if_neg hmc]
      · have h1 : t ∉ (ofFun f).filter (fun s => !nlt s m.1) ++ ofFun g :=
          fun hmem => ht (isCan_nf hcan_lhs t hmem)
        have h2 : t ∉ ofFun (addF f g) :=
          fun hmem => ht (isCan_nf (isCan_ofFun _) t hmem)
        rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
    exact isCan_perm_eq (List.perm_iff_count.mpr hcount) hcan_lhs (isCan_ofFun _)

/-- Multiplication by `ω^(ω^j)` on `LFun`, corresponding to `imul r h j`. -/
noncomputable def mulF (j : ℕ) (f : LFun) : LFun :=
  if hf : f = 0 then 0 else
    Finsupp.single (mjLet j (f.support.max' (Finsupp.support_nonempty_iff.mpr hf))) 1

lemma mulN_ofFun (j : ℕ) (f : LFun) :
    mulN j (ofFun f) = ofFun (mulF j f) := by
  by_cases hf : f = 0
  · subst hf; simp [mulN, mulF, ofFun_zero, nrm]
  · rcases ofFun_head_eq_max' hf with ⟨rest, hrest⟩
    rw [mulN, nrm_ofFun, hrest]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, mulF, hf,
      ↓reduceDIte]
    rw [ofFun_single _ 1 Nat.one_pos]
    rfl

lemma ofFun_mapDomain {σ : ℕ → ℕ} (hσ : StrictMono σ) (f : LFun) :
    (ofFun f).map (ren σ) = ofFun (f.mapDomain (renLet σ)) := by
  have hcan_lhs : IsCan ((ofFun f).map (ren σ)) := by
    apply isCan_of_pairwise
    · intro t ht
      rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
      exact nf_ren_nat σ s (isCan_nf (isCan_ofFun f) s hs)
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ (isCan_pairwise (isCan_ofFun f))
      intro a b hab
      rw [MainMeasCalc.nlt_ren hσ]
      exact hab
  have hcount : ∀ t : Nm ℕ,
      ((ofFun f).map (ren σ)).count t = (ofFun (f.mapDomain (renLet σ))).count t := by
    intro t
    by_cases ht : nf t = t
    · let c : Let := ⟨t, ht⟩
      change ((ofFun f).map (ren σ)).count c.1 = (ofFun (f.mapDomain (renLet σ))).count c.1
      rw [count_ofFun]
      by_cases hpre : ∃ d : Let, renLet σ d = c
      · rcases hpre with ⟨d, hd⟩
        rw [← hd, Finsupp.mapDomain_apply (renLet_inj hσ)]
        have hinj : ∀ s ∈ ofFun f, ren σ s = (renLet σ d).1 ↔ s = d.1 := by
          intro s hs
          constructor
          · intro h
            let cs : Let := ⟨s, isCan_nf (isCan_ofFun f) s hs⟩
            have : renLet σ cs = renLet σ d := Subtype.ext h
            exact congrArg Subtype.val (renLet_inj hσ this)
          · intro h; rw [h]; rfl
        have hcnt : ((ofFun f).map (ren σ)).count (renLet σ d).1 = (ofFun f).count d.1 := by
          have hgen : ∀ L : Tm ℕ, (∀ s ∈ L, ren σ s = (renLet σ d).1 ↔ s = d.1) →
              (L.map (ren σ)).count (renLet σ d).1 = L.count d.1 := by
            intro L hL
            induction L with
            | nil => simp
            | cons s L' ih =>
              rw [List.map_cons, List.count_cons, List.count_cons,
                ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
              by_cases hs : s = d.1
              · have hs' : ren σ s = (renLet σ d).1 := (hL s (List.mem_cons_self ..)).mpr hs
                rw [hs', hs]; simp
              · have hs' : ren σ s ≠ (renLet σ d).1 := fun h => hs ((hL s (List.mem_cons_self ..)).mp h)
                simp [hs, hs']
          exact hgen (ofFun f) hinj
        rw [hcnt, count_ofFun]
      · have hzero1 : ((ofFun f).map (ren σ)).count c.1 = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          rcases List.mem_map.mp hmem with ⟨s, hs, hsc⟩
          exact hpre ⟨⟨s, isCan_nf (isCan_ofFun f) s hs⟩, Subtype.ext hsc⟩
        have hzero2 : (f.mapDomain (renLet σ)) c = 0 := by
          by_contra hne
          have hmem : c ∈ (f.mapDomain (renLet σ)).support := Finsupp.mem_support_iff.mpr hne
          have hsub := Finsupp.mapDomain_support hmem
          rcases Finset.mem_image.mp hsub with ⟨d, _, hd⟩
          exact hpre ⟨d, hd⟩
        rw [hzero1, hzero2]
    · have h1 : t ∉ (ofFun f).map (ren σ) := fun hmem => ht (isCan_nf hcan_lhs t hmem)
      have h2 : t ∉ ofFun (f.mapDomain (renLet σ)) :=
        fun hmem => ht (isCan_nf (isCan_ofFun _) t hmem)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  exact isCan_perm_eq (List.perm_iff_count.mpr hcount) hcan_lhs (isCan_ofFun _)

section Semantics
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

lemma pt_ofFun_eq_iff (f g : LFun) :
    pt r h (ofFun f) = pt r h (ofFun g) ↔ f = g := by
  rw [MainMeasSum.pt_eq_iff, nrm_ofFun, nrm_ofFun]
  exact ofFun_inj.eq_iff

lemma pt_ofFun_lt_iff (f g : LFun) :
    pt r h (ofFun f) < pt r h (ofFun g) ↔ ltFun f g := by
  rw [← cmp_iff, MainMeasSum.cmp, nrm_ofFun, nrm_ofFun, ltG_isCan_iff (isCan_ofFun f) (isCan_ofFun g)]
  simp only [count_ofFun, ltFun]

lemma pt_ofFun_le_of_pointwise_le {f g : LFun} (hle : ∀ c : Let, f c ≤ g c) :
    pt r h (ofFun f) ≤ pt r h (ofFun g) := by
  by_cases heq : f = g
  · subst heq; exact le_refl _
  · apply le_of_lt
    rw [pt_ofFun_lt_iff]
    let diff : Finset Let := (f.support ∪ g.support).filter (fun c => f c ≠ g c)
    have hne : diff.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq
      ext c
      by_contra hne_c
      have hmem : c ∈ diff := by
        simp only [diff, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
        refine ⟨?_, hne_c⟩
        by_contra h0
        push Not at h0
        exact hne_c (by rw [h0.1, h0.2])
      rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty _)
    let m := diff.max' hne
    have hm_mem : m ∈ diff := Finset.max'_mem diff hne
    have hm_ne : f m ≠ g m := (Finset.mem_filter.mp hm_mem).2
    refine ⟨m, lt_of_le_of_ne (hle m) hm_ne, ?_⟩
    intro d hd
    by_contra hne_d
    have hd_mem : d ∈ diff := by
      simp only [diff, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
      refine ⟨?_, hne_d⟩
      by_contra h0
      push Not at h0
      exact hne_d (by rw [h0.1, h0.2])
    exact not_le_of_gt hd (Finset.le_max' diff d hd_mem)

lemma iadd_pt_ofFun (f g : LFun) :
    iadd r h (pt r h (ofFun f)) (pt r h (ofFun g)) = pt r h (ofFun (addF f g)) := by
  rw [iadd_pt, MainMeasSum.pt_eq_iff, nrm_ofFun_append, nrm_ofFun]

lemma imul_pt_ofFun (j : ℕ) (f : LFun) :
    imul r h j (pt r h (ofFun f)) = pt r h (ofFun (mulF j f)) := by
  rw [imul_name, mulN_ofFun]

lemma ext_pt_ofFun {σ : ℕ → ℕ} (hσ : StrictMono σ) (f : LFun) :
    (plus r h).ext hσ (pt r h (ofFun f)) = pt r h (ofFun (f.mapDomain (renLet σ))) := by
  rw [ext_name, ofFun_mapDomain hσ]

lemma one_pt_ofFun_iff (f : LFun) :
    pt r h (ofFun f) = pt r h [(none, [])] ↔ f = Finsupp.single letZero 1 := by
  have h1 : [(none, [])] = ofFun (Finsupp.single letZero 1) := by
    rw [ofFun_single letZero 1 Nat.one_pos]; rfl
  rw [h1, pt_ofFun_eq_iff]

lemma closed_pt_ofFun_iff (f : LFun) :
    Closed r h (pt r h (ofFun f)) ↔
      f = 0 ∨ f = Finsupp.single letZero 1 ∨ ∃ i : ℕ, f = Finsupp.single (letSeed i) 1 := by
  rw [closed_iff]
  have h0 : pt r h ([] : Tm ℕ) = pt r h (ofFun 0) := by rw [ofFun_zero]
  have h1 : pt r h [(none, [])] = pt r h (ofFun (Finsupp.single letZero 1)) := by
    rw [ofFun_single letZero 1 Nat.one_pos]; rfl
  have hs : ∀ i : ℕ, (plus r h).seed i = pt r h (ofFun (Finsupp.single (letSeed i) 1)) := by
    intro i
    rw [← MainMeasSum.pt_seed r h i, ofFun_single (letSeed i) 1 Nat.one_pos]
    rfl
  simp only [h0, h1, hs, pt_ofFun_eq_iff]

lemma ind_pt_ofFun_iff (f : LFun) :
    Ind r h (pt r h (ofFun f)) ↔ ∃ c : Let, f = Finsupp.single c 1 := by
  rw [ind_name, nrm_ofFun]
  constructor
  · intro hlen
    cases h : ofFun f with
    | nil => simp [h] at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : nf a = a := isCan_nf (isCan_ofFun f) a (by rw [h]; exact List.mem_cons_self ..)
        let c : Let := ⟨a, ha⟩
        refine ⟨c, ofFun_inj ?_⟩
        rw [h, ofFun_single c 1 Nat.one_pos]; rfl
      | cons _ _ => simp [h] at hlen
  · rintro ⟨c, rfl⟩
    rw [ofFun_single c 1 Nat.one_pos]
    rfl

lemma exists_fun_of_iter (p : (plus r h).Iter ℕ) :
    ∃ f : LFun, pt r h (ofFun f) = p := by
  rcases all_named r h p with ⟨L, rfl⟩
  refine ⟨toFun L, ?_⟩
  rw [MainMeasSum.pt_eq_iff, nrm_ofFun, ofFun_toFun]

end Semantics

/-! ## Part 2: Step 1 — Positive-op patterns, special letters, and restriction -/

open scoped Classical

/-- A single fact is positive-op if it is not a negative `sum` or negative `mul`. -/
def PosFact {n : ℕ} : Fx n × Bool → Prop
  | (.base (.sum _ _ _), false) => False
  | (.mul _ _ _, false) => False
  | _ => True

/-- A pattern has positive operations if all `sum`, `mul`, and mover facts are positive (`true`). -/
def PosOps {n : ℕ} (P : JPat n) : Prop :=
  (∀ f ∈ P.facts, PosFact f) ∧
  (∀ l ∈ P.movs, ∀ q ∈ l, q.2.2 = true)

/-- The highest letter in the support of `g` (empty if `g = 0`). -/
noncomputable def maxLet (g : LFun) : Finset Let :=
  if hg : g = 0 then ∅ else {g.support.max' (Finsupp.support_nonempty_iff.mpr hg)}

/-- The second-highest letter in the support of `g` (empty if `|support| ≤ 1`). -/
noncomputable def secondLet (g : LFun) : Finset Let :=
  if hg : g = 0 then ∅ else
    let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    if h2 : (g.support.erase m).Nonempty then {(g.support.erase m).max' h2} else ∅

/-- The highest letter where `g₁` and `g₂` differ (empty if `g₁ = g₂`). -/
noncomputable def diffLet (g₁ g₂ : LFun) : Finset Let :=
  let D := (g₁.support ∪ g₂.support).filter (fun c => g₁ c ≠ g₂ c)
  if hD : D.Nonempty then {D.max' hD} else ∅

/-- The finite set of special letters of a tuple `f : Fin n → LFun`. -/
noncomputable def specialLetters {n : ℕ} (f : Fin n → LFun) : Finset Let :=
  (Finset.univ.biUnion fun a => maxLet (f a)) ∪
  (Finset.univ.biUnion fun a => secondLet (f a)) ∪
  (Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => diffLet (f a) (f b))

lemma maxLet_card_le (g : LFun) : (maxLet g).card ≤ 1 := by
  dsimp only [maxLet]; split_ifs <;> simp

lemma secondLet_card_le (g : LFun) : (secondLet g).card ≤ 1 := by
  dsimp only [secondLet]; repeat split_ifs <;> simp

lemma diffLet_card_le (g₁ g₂ : LFun) : (diffLet g₁ g₂).card ≤ 1 := by
  dsimp only [diffLet]; split_ifs <;> simp

/-- Computable upper bound on the number of special letters: `≤ n^2 + 2n`. -/
theorem specialLetters_card_le {n : ℕ} (f : Fin n → LFun) :
    (specialLetters f).card ≤ n * n + 2 * n := by
  have h1 : (Finset.univ.biUnion fun a : Fin n => maxLet (f a)).card ≤ n := by
    calc (Finset.univ.biUnion fun a : Fin n => maxLet (f a)).card
        ≤ ∑ a : Fin n, (maxLet (f a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ => maxLet_card_le (f a)
      _ = n := by simp
  have h2 : (Finset.univ.biUnion fun a : Fin n => secondLet (f a)).card ≤ n := by
    calc (Finset.univ.biUnion fun a : Fin n => secondLet (f a)).card
        ≤ ∑ a : Fin n, (secondLet (f a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin n, 1 := Finset.sum_le_sum fun a _ => secondLet_card_le (f a)
      _ = n := by simp
  have h3 : (Finset.univ.biUnion fun a : Fin n =>
      Finset.univ.biUnion fun b : Fin n => diffLet (f a) (f b)).card ≤ n * n := by
    calc (Finset.univ.biUnion fun a : Fin n =>
          Finset.univ.biUnion fun b : Fin n => diffLet (f a) (f b)).card
        ≤ ∑ a : Fin n, (Finset.univ.biUnion fun b : Fin n => diffLet (f a) (f b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, (diffLet (f a) (f b)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, 1 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => diffLet_card_le (f a) (f b)
      _ = n * n := by simp [Finset.sum_const]
  calc (specialLetters f).card
      ≤ ((Finset.univ.biUnion fun a : Fin n => maxLet (f a)) ∪
          (Finset.univ.biUnion fun a : Fin n => secondLet (f a))).card +
        (Finset.univ.biUnion fun a : Fin n =>
          Finset.univ.biUnion fun b : Fin n => diffLet (f a) (f b)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ.biUnion fun a : Fin n => maxLet (f a)).card +
        (Finset.univ.biUnion fun a : Fin n => secondLet (f a)).card +
        (Finset.univ.biUnion fun a : Fin n =>
          Finset.univ.biUnion fun b : Fin n => diffLet (f a) (f b)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ n + n + n * n := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = n * n + 2 * n := by omega

lemma max'_mem_specialLetters {n : ℕ} (f : Fin n → LFun) (a : Fin n) (ha : f a ≠ 0) :
    (f a).support.max' (Finsupp.support_nonempty_iff.mpr ha) ∈ specialLetters f := by
  simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  left; left
  exact ⟨a, by simp [maxLet, ha]⟩

lemma second_mem_specialLetters {n : ℕ} (f : Fin n → LFun) (a : Fin n) (ha : f a ≠ 0)
    (h2 : ((f a).support.erase ((f a).support.max' (Finsupp.support_nonempty_iff.mpr ha))).Nonempty) :
    ((f a).support.erase ((f a).support.max' (Finsupp.support_nonempty_iff.mpr ha))).max' h2 ∈
      specialLetters f := by
  simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  left; right
  exact ⟨a, by simp [secondLet, ha, h2]⟩

lemma diff_mem_specialLetters {n : ℕ} (f : Fin n → LFun) (a b : Fin n)
    (hD : (((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)).Nonempty) :
    (((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)).max' hD ∈
      specialLetters f := by
  simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  right
  exact ⟨a, b, by simp [diffLet, hD]⟩

/-- Restrict a multiplicity function `g` to a set of letters `K`, setting all letters outside `K` to `0`. -/
noncomputable def restrictF (K : Set Let) (g : LFun) : LFun :=
  g.filter (fun c => c ∈ K)

lemma restrictF_apply (K : Set Let) (g : LFun) (c : Let) :
    restrictF K g c = if c ∈ K then g c else 0 := by
  simp [restrictF, Finsupp.filter_apply]

lemma restrictF_le (K : Set Let) (g : LFun) (c : Let) :
    restrictF K g c ≤ g c := by
  rw [restrictF_apply]; split_ifs <;> omega

lemma restrictF_zero (K : Set Let) : restrictF K 0 = 0 := by
  ext c; simp [restrictF_apply]

lemma restrictF_single_of_mem {K : Set Let} {c : Let} (hc : c ∈ K) (k : ℕ) :
    restrictF K (Finsupp.single c k) = Finsupp.single c k := by
  ext d
  rw [restrictF_apply, Finsupp.single_apply]
  by_cases hcd : c = d
  · subst hcd; simp [hc]
  · simp [hcd]

lemma restrictF_eq_zero_iff_of_max_mem {K : Set Let} {g : LFun}
    (hmax : ∀ hg : g ≠ 0, g.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K) :
    restrictF K g = 0 ↔ g = 0 := by
  constructor
  · intro h0
    by_contra hg
    let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    have hmK : m ∈ K := hmax hg
    have hm_pos : g m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    have : restrictF K g m = 0 := by rw [h0]; rfl
    rw [restrictF_apply, if_pos hmK] at this
    exact hm_pos this
  · rintro rfl; exact restrictF_zero K

lemma restrictF_max'_eq {K : Set Let} {g : LFun} (hg : g ≠ 0)
    (hmax : g.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K) :
    have hrg : restrictF K g ≠ 0 := by
      intro h0
      have hm_pos : g (g.support.max' (Finsupp.support_nonempty_iff.mpr hg)) ≠ 0 :=
        Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have : restrictF K g (g.support.max' (Finsupp.support_nonempty_iff.mpr hg)) = 0 := by
        rw [h0]; rfl
      rw [restrictF_apply, if_pos hmax] at this
      exact hm_pos this
    (restrictF K g).support.max' (Finsupp.support_nonempty_iff.mpr hrg) =
      g.support.max' (Finsupp.support_nonempty_iff.mpr hg) := by
  intro hrg
  let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
  apply le_antisymm
  · apply Finset.max'_le
    intro c hc
    have hc_supp : c ∈ g.support := by
      rw [Finsupp.mem_support_iff] at hc ⊢
      rw [restrictF_apply] at hc
      split_ifs at hc with h
      · exact hc
      · exact absurd rfl hc
    exact Finset.le_max' g.support c hc_supp
  · apply Finset.le_max'
    rw [Finsupp.mem_support_iff, restrictF_apply, if_pos hmax]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)

lemma restrictF_single_iff {K : Set Let} {g : LFun}
    (hmax : ∀ hg : g ≠ 0, g.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K)
    (hsec : ∀ (hg : g ≠ 0) (h2 : (g.support.erase (g.support.max' (Finsupp.support_nonempty_iff.mpr hg))).Nonempty),
      (g.support.erase (g.support.max' (Finsupp.support_nonempty_iff.mpr hg))).max' h2 ∈ K)
    (c : Let) :
    restrictF K g = Finsupp.single c 1 ↔ g = Finsupp.single c 1 := by
  constructor
  · intro hrg
    have hg : g ≠ 0 := by
      rintro rfl
      rw [restrictF_zero] at hrg
      have : (0 : LFun) c = Finsupp.single c 1 c := congrArg (fun f => f c) hrg
      simp at this
    have hrg_ne : restrictF K g ≠ 0 := by
      rw [hrg]; intro h0
      have : Finsupp.single c 1 c = 0 := congrArg (fun f => f c) h0
      simp at this
    let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    have hmK : m ∈ K := hmax hg
    have hm_eq : (restrictF K g).support.max' (Finsupp.support_nonempty_iff.mpr hrg_ne) = m :=
      restrictF_max'_eq hg hmK
    have hcm : c = m := by
      have hsupp : (restrictF K g).support = {c} := by
        rw [hrg]; ext x; simp
      have hmem : (restrictF K g).support.max' (Finsupp.support_nonempty_iff.mpr hrg_ne) ∈ ({c} : Finset Let) := by
        rw [← hsupp]; exact Finset.max'_mem _ _
      rw [Finset.mem_singleton] at hmem
      exact hmem.symm.trans hm_eq
    have hcK : c ∈ K := by rw [hcm]; exact hmK
    have hgm : g c = 1 := by
      have : restrictF K g c = 1 := by rw [hrg]; simp
      rw [restrictF_apply, if_pos hcK] at this
      exact this
    have hno_other : g.support.erase c = ∅ := by
      by_contra hne
      have h2 : (g.support.erase c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      let s := (g.support.erase c).max' h2
      have h2m : (g.support.erase m).Nonempty := by rwa [← hcm]
      have hsK : s ∈ K := by
        have := hsec hg h2m
        simpa [s, hcm] using this
      have hs_mem : s ∈ g.support.erase c := Finset.max'_mem _ h2
      have hs_ne : s ≠ c := (Finset.mem_erase.mp hs_mem).1
      have hs_pos : g s ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hs_mem).2
      have : restrictF K g s = 0 := by rw [hrg, Finsupp.single_apply, if_neg hs_ne.symm]
      rw [restrictF_apply, if_pos hsK] at this
      exact hs_pos this
    ext d
    by_cases hdc : d = c
    · subst hdc; simp [hgm]
    · simp only [Finsupp.single_apply, if_neg (Ne.symm hdc)]
      by_contra hne0
      have hd_mem : d ∈ g.support.erase c := Finset.mem_erase.mpr ⟨hdc, Finsupp.mem_support_iff.mpr hne0⟩
      rw [hno_other] at hd_mem; exact Finset.notMem_empty _ hd_mem
  · rintro rfl
    have hg : Finsupp.single c 1 ≠ 0 := by
      intro h0; have : Finsupp.single c 1 c = 0 := congrArg (fun f => f c) h0; simp at this
    have hm : (Finsupp.single c 1).support.max' (Finsupp.support_nonempty_iff.mpr hg) = c := by
      have hsupp : (Finsupp.single c 1).support = {c} := by ext x; simp
      have hmem : (Finsupp.single c 1).support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ ({c} : Finset Let) := by
        rw [← hsupp]; exact Finset.max'_mem _ _
      exact Finset.mem_singleton.mp hmem
    have hcK : c ∈ K := by rw [← hm]; exact hmax hg
    exact restrictF_single_of_mem hcK 1

lemma restrictF_ltFun_iff {K : Set Let} {g₁ g₂ : LFun}
    (hdiff : ∀ hD : ((g₁.support ∪ g₂.support).filter (fun c => g₁ c ≠ g₂ c)).Nonempty,
      ((g₁.support ∪ g₂.support).filter (fun c => g₁ c ≠ g₂ c)).max' hD ∈ K) :
    ltFun (restrictF K g₁) (restrictF K g₂) ↔ ltFun g₁ g₂ := by
  let D := (g₁.support ∪ g₂.support).filter (fun c => g₁ c ≠ g₂ c)
  by_cases hD : D.Nonempty
  · let m := D.max' hD
    have hmK : m ∈ K := hdiff hD
    have hm_ne : g₁ m ≠ g₂ m := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
    have hagree : ∀ d : Let, m < d → g₁ d = g₂ d := by
      intro d hd
      by_contra hne
      have hd_mem : d ∈ D := by
        simp only [D, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
        refine ⟨?_, hne⟩
        by_contra h0; push Not at h0; exact hne (by rw [h0.1, h0.2])
      exact not_le_of_gt hd (Finset.le_max' D d hd_mem)
    have hagree_r : ∀ d : Let, m < d → restrictF K g₁ d = restrictF K g₂ d := by
      intro d hd
      rw [restrictF_apply, restrictF_apply, hagree d hd]
    have hiff1 : ltFun g₁ g₂ ↔ g₁ m < g₂ m := by
      constructor
      · rintro ⟨c, hlt, hag⟩
        rcases lt_trichotomy c m with hcm | rfl | hmc
        · exact absurd (hag m hcm) hm_ne
        · exact hlt
        · rw [hagree c hmc] at hlt; exact absurd hlt (lt_irrefl _)
      · intro hlt; exact ⟨m, hlt, hagree⟩
    have hiff2 : ltFun (restrictF K g₁) (restrictF K g₂) ↔ g₁ m < g₂ m := by
      constructor
      · rintro ⟨c, hlt, hag⟩
        rcases lt_trichotomy c m with hcm | rfl | hmc
        · have h := hag m hcm
          rw [restrictF_apply, restrictF_apply, if_pos hmK, if_pos hmK] at h
          exact absurd h hm_ne
        · rw [restrictF_apply, restrictF_apply, if_pos hmK, if_pos hmK] at hlt
          exact hlt
        · rw [hagree_r c hmc] at hlt; exact absurd hlt (lt_irrefl _)
      · intro hlt
        refine ⟨m, ?_, hagree_r⟩
        rw [restrictF_apply, restrictF_apply, if_pos hmK, if_pos hmK]
        exact hlt
    exact hiff2.trans hiff1.symm
  · have heq : g₁ = g₂ := by
      ext c
      by_contra hne
      apply hD
      refine ⟨c, ?_⟩
      simp only [D, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
      refine ⟨?_, hne⟩
      by_contra h0; push Not at h0; exact hne (by rw [h0.1, h0.2])
    subst heq
    simp [ltFun]

lemma restrictF_addF {K : Set Let} {g₁ g₂ g₃ : LFun}
    (hmax : ∀ hg : g₂ ≠ 0, g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K)
    (hsum : addF g₁ g₂ = g₃) :
    addF (restrictF K g₁) (restrictF K g₂) = restrictF K g₃ := by
  by_cases hg₂ : g₂ = 0
  · subst hg₂
    rw [addF_zero_right] at hsum
    subst hsum
    rw [restrictF_zero, addF_zero_right]
  · have hmK : g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg₂) ∈ K := hmax hg₂
    have hrg₂ : restrictF K g₂ ≠ 0 := by
      intro h0
      exact hg₂ ((restrictF_eq_zero_iff_of_max_mem hmax).mp h0)
    have hmax_eq : (restrictF K g₂).support.max' (Finsupp.support_nonempty_iff.mpr hrg₂) =
        g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg₂) :=
      restrictF_max'_eq hg₂ hmK
    ext c
    rw [addF_apply_of_ne_zero hrg₂, hmax_eq, restrictF_apply, restrictF_apply, restrictF_apply,
      ← hsum, addF_apply_of_ne_zero hg₂]
    split_ifs <;> simp

lemma restrictF_mulF {K : Set Let} {j : ℕ} {g₁ g₂ : LFun}
    (hmax₁ : ∀ hg : g₁ ≠ 0, g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K)
    (hmax₂ : ∀ hg : g₂ ≠ 0, g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg) ∈ K)
    (hmul : mulF j g₁ = g₂) :
    mulF j (restrictF K g₁) = restrictF K g₂ := by
  by_cases hg₁ : g₁ = 0
  · subst hg₁
    simp only [mulF, ↓reduceDIte] at hmul
    subst hmul
    rw [restrictF_zero]; simp [mulF]
  · have hrg₁ : restrictF K g₁ ≠ 0 :=
      mt (restrictF_eq_zero_iff_of_max_mem hmax₁).mp hg₁
    have hmax_eq : (restrictF K g₁).support.max' (Finsupp.support_nonempty_iff.mpr hrg₁) =
        g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁) :=
      restrictF_max'_eq hg₁ (hmax₁ hg₁)
    rw [← hmul]
    simp only [mulF, hg₁, hrg₁, ↓reduceDIte, hmax_eq]
    have hg₂ : g₂ ≠ 0 := by
      rw [← hmul]; simp only [mulF, hg₁, ↓reduceDIte]
      intro h0
      have : Finsupp.single (mjLet j (g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁))) 1
          (mjLet j (g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁))) = 0 :=
        congrArg (fun f : LFun => f _) h0
      simp at this
    have hmjK : mjLet j (g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁)) ∈ K := by
      have hm₂ := hmax₂ hg₂
      have hsupp : g₂.support = {mjLet j (g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁))} := by
        rw [← hmul]; simp only [mulF, hg₁, ↓reduceDIte]; ext x; simp
      have hmem : g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg₂) ∈
          ({mjLet j (g₁.support.max' (Finsupp.support_nonempty_iff.mpr hg₁))} : Finset Let) := by
        rw [← hsupp]; exact Finset.max'_mem _ _
      rw [Finset.mem_singleton.mp hmem] at hm₂
      exact hm₂
    exact (restrictF_single_of_mem hmjK 1).symm

/-- **Step 1 main preservation theorem**: For any `PosOps` pattern `P` and any set `K`
    containing `specialLetters f`, restricting `f` to `K` preserves all `P.facts`
    and shrinks every coordinate (`x' a ≤ x a`). -/
theorem restrictF_preserves_cop {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} {P : JPat n} (hpos : PosOps P) (f : Fin n → LFun) (K : Set Let)
    (hK : (specialLetters f : Set Let) ⊆ K)
    (hcop : Cop r h P.facts (fun a => pt r h (ofFun (f a)))) :
    Cop r h P.facts (fun a => pt r h (ofFun (restrictF K (f a)))) ∧
    ∀ a : Fin n, pt r h (ofFun (restrictF K (f a))) ≤ pt r h (ofFun (f a)) := by
  have hmax : ∀ a (ha : f a ≠ 0),
      (f a).support.max' (Finsupp.support_nonempty_iff.mpr ha) ∈ K :=
    fun a ha => hK (max'_mem_specialLetters f a ha)
  have hsec : ∀ a (ha : f a ≠ 0)
      (h2 : ((f a).support.erase ((f a).support.max' (Finsupp.support_nonempty_iff.mpr ha))).Nonempty),
      ((f a).support.erase ((f a).support.max' (Finsupp.support_nonempty_iff.mpr ha))).max' h2 ∈ K :=
    fun a ha h2 => hK (second_mem_specialLetters f a ha h2)
  have hdiff : ∀ a b
      (hD : (((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)).Nonempty),
      (((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)).max' hD ∈ K :=
    fun a b hD => hK (diff_mem_specialLetters f a b hD)
  refine ⟨?_, fun a => pt_ofFun_le_of_pointwise_le r h (restrictF_le K (f a))⟩
  intro fac hfac
  have horig := hcop fac hfac
  have hpos_f := hpos.1 fac hfac
  rcases fac with ⟨fx, b⟩
  cases fx with
  | base ft =>
    cases ft with
    | lt a c =>
      simp only [fholds, holds, pt_ofFun_lt_iff] at horig ⊢
      rw [restrictF_ltFun_iff (hdiff a c)]
      exact horig
    | sum a c d =>
      cases b with
      | false => exact False.elim hpos_f
      | true =>
        simp only [fholds, holds, iadd_pt_ofFun, pt_ofFun_eq_iff, iff_true] at horig ⊢
        exact restrictF_addF (hmax c) horig
    | closed a =>
      simp only [fholds, holds, closed_pt_ofFun_iff] at horig ⊢
      rw [restrictF_eq_zero_iff_of_max_mem (hmax a),
        restrictF_single_iff (hmax a) (hsec a) letZero]
      simp only [restrictF_single_iff (hmax a) (hsec a)]
      exact horig
    | one a =>
      simp only [fholds, holds, one_pt_ofFun_iff] at horig ⊢
      rw [restrictF_single_iff (hmax a) (hsec a) letZero]
      exact horig
  | ind a =>
    simp only [fholds, ind_pt_ofFun_iff] at horig ⊢
    simp only [restrictF_single_iff (hmax a) (hsec a)]
    exact horig
  | mul j a c =>
    cases b with
    | false => exact False.elim hpos_f
    | true =>
      simp only [fholds, imul_pt_ofFun, pt_ofFun_eq_iff, iff_true] at horig ⊢
      exact restrictF_mulF (hmax a) (hmax c) horig

/-- If `K` is `renLet σ`-invariant, then restricting to `K` commutes with `mapDomain (renLet σ)`. -/
lemma restrictF_mapDomain_of_invariant {σ : ℕ → ℕ} (hσ : StrictMono σ) {K : Set Let}
    (hinv : ∀ c : Let, renLet σ c ∈ K ↔ c ∈ K) (g : LFun) :
    (restrictF K g).mapDomain (renLet σ) = restrictF K (g.mapDomain (renLet σ)) := by
  ext c
  by_cases hpre : ∃ d : Let, renLet σ d = c
  · rcases hpre with ⟨d, rfl⟩
    rw [Finsupp.mapDomain_apply (renLet_inj hσ), restrictF_apply, restrictF_apply,
      Finsupp.mapDomain_apply (renLet_inj hσ), hinv d]
  · have h1 : (restrictF K g).mapDomain (renLet σ) c = 0 := by
      by_contra hne
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
        ⟨d, _, hd⟩
      exact hpre ⟨d, hd⟩
    have h2 : (g.mapDomain (renLet σ)) c = 0 := by
      by_contra hne
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
        ⟨d, _, hd⟩
      exact hpre ⟨d, hd⟩
    rw [h1, restrictF_apply, h2]; simp

/-! ### Step 1b: Negative-fact elimination preserving `movs.length` and `SingleTermMovers` -/

/-- Lift a `Ft` fact along an index map `e : Fin n → Fin m`. -/
def liftFt {n m : ℕ} (e : Fin n → Fin m) : Ft n → Ft m
  | .lt a b => .lt (e a) (e b)
  | .sum a b c => .sum (e a) (e b) (e c)
  | .closed a => .closed (e a)
  | .one a => .one (e a)

/-- Lift an `Fx` fact along an index map `e : Fin n → Fin m`. -/
def liftFx {n m : ℕ} (e : Fin n → Fin m) : Fx n → Fx m
  | .base f => .base (liftFt e f)
  | .ind a => .ind (e a)
  | .mul j a b => .mul j (e a) (e b)

/-- Lift a `JPat` along an index map `e : Fin n → Fin m`. -/
def liftJPat {n m : ℕ} (e : Fin n → Fin m) (P : JPat n) : JPat m where
  facts := P.facts.map fun ⟨f, b⟩ => (liftFx e f, b)
  movs := P.movs.map fun l => l.map fun ⟨a, b, s⟩ => (e a, e b, s)

lemma fholds_liftFx {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n m : ℕ}
    (e : Fin n → Fin m) (y : Fin m → (plus r h).Iter ℕ) (f : Fx n) :
    fholds r h y (liftFx e f) ↔ fholds r h (y ∘ e) f := by
  cases f with
  | base ft => cases ft <;> rfl
  | ind a => rfl
  | mul j a b => rfl

/-- Count of negative `sum`, `mul`, and mover entries in a pattern `P`. -/
def negFactCount {n : ℕ} (fs : List (Fx n × Bool)) : ℕ :=
  fs.countP fun f => match f with
    | (.base (.sum _ _ _), false) => true
    | (.mul _ _ _, false) => true
    | _ => false

def negMovCount {n : ℕ} (ms : List (List (Fin n × Fin n × Bool))) : ℕ :=
  List.sum (ms.map fun l => l.countP fun q => !q.2.2)

def negCount {n : ℕ} (P : JPat n) : ℕ :=
  negFactCount P.facts + negMovCount P.movs

/-- A pattern has movers on single (`Ind`) terms if every mover source is forced `Ind`. -/
def SingleTermMovers {n : ℕ} (P : JPat n) : Prop :=
  ∀ l ∈ P.movs, ∀ q ∈ l, (.ind q.1, true) ∈ P.facts

lemma posFact_liftFx {n m : ℕ} (e : Fin n → Fin m) (f : Fx n × Bool) :
    PosFact (liftFx e f.1, f.2) ↔ PosFact f := by
  rcases f with ⟨fx, b⟩
  cases fx with
  | base ft => cases ft <;> cases b <;> simp [liftFx, liftFt, PosFact]
  | ind _ => simp [liftFx, PosFact]
  | mul _ _ _ => cases b <;> simp [liftFx, PosFact]

lemma exists_posOps_extension_facts {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    ∀ {n : ℕ} (fs : List (Fx n × Bool)) (ms : List (List (Fin n × Fin n × Bool)))
      (x : Fin n → (plus r h).Iter ℕ),
      JCop r h ⟨fs, ms⟩ x →
      ∃ (m : ℕ) (hm : m ≤ n + negFactCount fs) (e : Fin n → Fin m)
        (Q : JPat m) (y : Fin m → (plus r h).Iter ℕ),
        (∀ f ∈ Q.facts, PosFact f) ∧
        Q.movs = ms.map (fun l => l.map fun q => (e q.1, e q.2.1, q.2.2)) ∧
        (∀ a : Fin n, (.ind a, true) ∈ fs → (.ind (e a), true) ∈ Q.facts) ∧
        (∀ a : Fin n, y (e a) = x a) ∧
        JCop r h Q y ∧
        (∀ y' : Fin m → (plus r h).Iter ℕ, JCop r h Q y' → JCop r h ⟨fs, ms⟩ (y' ∘ e)) := by
  intro n fs
  induction fs with
  | nil =>
    intro ms x hcop
    refine ⟨n, le_refl _, id, ⟨[], ms⟩, x, by simp, ?_, by simp, fun _ => rfl, hcop, fun y' hy' => hy'⟩
    simp
  | cons fac rest ih =>
    intro ms x hcop
    have hrest_cop : JCop r h ⟨rest, ms⟩ x :=
      ⟨fun f hf => hcop.1 f (List.mem_cons_of_mem _ hf), hcop.2⟩
    rcases ih ms x hrest_cop with ⟨m0, hm0, e0, Q0, y0, hQ0_pos, hQ0_movs, hQ0_ind, hy0_ext, hy0_cop, hback0⟩
    have hfac := hcop.1 fac (List.mem_cons_self ..)
    by_cases hpf : PosFact fac
    · have hcnt : negFactCount rest ≤ negFactCount (fac :: rest) := by
        simp only [negFactCount, List.countP_cons]; omega
      let Q1 : JPat m0 := { facts := (liftFx e0 fac.1, fac.2) :: Q0.facts, movs := Q0.movs }
      refine ⟨m0, le_trans hm0 (Nat.add_le_add_left hcnt n), e0, Q1, y0, ?_, hQ0_movs, ?_, hy0_ext, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact (posFact_liftFx e0 fac).mpr hpf
        · exact hQ0_pos f hf'
      · intro u hu
        rcases List.mem_cons.mp hu with h0 | hu'
        · dsimp only [Q1]; rw [← h0]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hQ0_ind u hu')
      · refine ⟨?_, hy0_cop.2⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · rw [fholds_liftFx]
          have heq : y0 ∘ e0 = x := funext hy0_ext
          rw [heq]; exact hfac
        · exact hy0_cop.1 f hf'
      · intro y' hy'
        have hrest' := hback0 y' ⟨fun f hf => hy'.1 f (List.mem_cons_of_mem _ hf), hy'.2⟩
        refine ⟨?_, hrest'.2⟩
        intro f hf
        rcases List.mem_cons.mp hf with hf0 | hf'
        · rw [hf0]
          have h1 := hy'.1 (liftFx e0 fac.1, fac.2) (List.mem_cons_self ..)
          rwa [fholds_liftFx] at h1
        · exact hrest'.1 f hf'
    · rcases fac with ⟨fx, b⟩
      cases fx with
      | base ft =>
        cases ft with
        | sum a c d =>
          cases b with
          | true => exact absurd trivial hpf
          | false =>
            have hcnt : negFactCount ((.base (.sum a c d), false) :: rest) = negFactCount rest + 1 := by
              simp [negFactCount]
            have hne : iadd r h (x a) (x c) ≠ x d := by
              simpa [fholds, holds] using hfac
            let wval := iadd r h (x a) (x c)
            let y1 : Fin (m0 + 1) → (plus r h).Iter ℕ := Fin.snoc y0 wval
            let ltFac : Fx (m0 + 1) × Bool :=
              if wval < x d then (.base (.lt (Fin.last m0) (e0 d).castSucc), true)
              else (.base (.lt (e0 d).castSucc (Fin.last m0)), true)
            let Q1 : JPat (m0 + 1) :=
              { facts := (.base (.sum (e0 a).castSucc (e0 c).castSucc (Fin.last m0)), true) ::
                  ltFac :: (liftJPat Fin.castSucc Q0).facts
                movs := (liftJPat Fin.castSucc Q0).movs }
            refine ⟨m0 + 1, by rw [hcnt]; omega, Fin.castSucc ∘ e0, Q1, y1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hf1
              · trivial
              · rcases List.mem_cons.mp hf1 with rfl | hf2
                · dsimp only [ltFac]; split_ifs <;> trivial
                · rcases List.mem_map.mp hf2 with ⟨f0, hmem, rfl⟩
                  exact (posFact_liftFx Fin.castSucc f0).mpr (hQ0_pos f0 hmem)
            · simp only [Q1, liftJPat, hQ0_movs, List.map_map]
              congr 1; ext l; simp only [Function.comp_apply, List.map_map]; rfl
            · intro u hu
              rcases List.mem_cons.mp hu with h0 | hu'
              · cases h0
              · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
                exact List.mem_map.mpr ⟨(.ind (e0 u), true), hQ0_ind u hu', rfl⟩
            · intro u
              simp only [Function.comp_apply, y1, Fin.snoc_castSucc]
              exact hy0_ext u
            · refine ⟨?_, ?_⟩
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf1
                · simp only [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last,
                    hy0_ext, wval]
                · rcases List.mem_cons.mp hf1 with rfl | hf2
                  · dsimp only [ltFac]
                    split_ifs with hlt
                    · simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hlt]
                    · have hgt : x d < wval := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
                      simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hgt]
                  · rcases List.mem_map.mp hf2 with ⟨f0, hmem, rfl⟩
                    rw [fholds_liftFx]
                    have heq : y1 ∘ Fin.castSucc = y0 := by ext i; simp [y1]
                    rw [heq]; exact hy0_cop.1 f0 hmem
              · intro l hl
                rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
                rcases hy0_cop.2 l0 hl0 with ⟨σ, hσ, hmov⟩
                refine ⟨σ, hσ, ?_⟩
                intro q hq
                rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
                simp only [y1, Fin.snoc_castSucc]
                exact hmov q0 hq0
            · intro y' hy'
              have hy'0 : JCop r h Q0 (y' ∘ Fin.castSucc) := by
                refine ⟨?_, ?_⟩
                · intro f hf
                  have h1 := hy'.1 (liftFx Fin.castSucc f.1, f.2)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_map.mpr ⟨f, hf, rfl⟩)))
                  rwa [fholds_liftFx] at h1
                · intro l hl
                  rcases hy'.2 (l.map fun q => (q.1.castSucc, q.2.1.castSucc, q.2.2))
                    (List.mem_map.mpr ⟨l, hl, rfl⟩) with ⟨σ, hσ, hmov⟩
                  refine ⟨σ, hσ, fun q hq => hmov _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
              have hrest' := hback0 (y' ∘ Fin.castSucc) hy'0
              refine ⟨?_, hrest'.2⟩
              intro f hf
              rcases List.mem_cons.mp hf with rfl | hf'
              · simp only [fholds, holds, Bool.false_eq_true, iff_false, Function.comp_apply]
                have hsum' := (hy'.1 _ (List.mem_cons_self ..)).mpr rfl
                have hlt_b : ltFac.2 = true := by dsimp only [ltFac]; split_ifs <;> rfl
                have hlt' := (hy'.1 ltFac (List.mem_cons_of_mem _ (List.mem_cons_self ..))).mpr hlt_b
                simp only [fholds, holds] at hsum'
                intro heq
                dsimp only [ltFac] at hlt'
                split_ifs at hlt'
                · simp only [fholds, holds] at hlt'
                  rw [← hsum', heq] at hlt'; exact lt_irrefl _ hlt'
                · simp only [fholds, holds] at hlt'
                  rw [← hsum', heq] at hlt'; exact lt_irrefl _ hlt'
              · exact hrest'.1 f hf'
        | lt _ _ => exact absurd trivial hpf
        | closed _ => exact absurd trivial hpf
        | one _ => exact absurd trivial hpf
      | ind _ => exact absurd trivial hpf
      | mul j a c =>
        cases b with
        | true => exact absurd trivial hpf
        | false =>
          have hcnt : negFactCount ((.mul j a c, false) :: rest) = negFactCount rest + 1 := by
            simp [negFactCount]
          have hne : imul r h j (x a) ≠ x c := by
            simpa [fholds] using hfac
          let wval := imul r h j (x a)
          let y1 : Fin (m0 + 1) → (plus r h).Iter ℕ := Fin.snoc y0 wval
          let ltFac : Fx (m0 + 1) × Bool :=
            if wval < x c then (.base (.lt (Fin.last m0) (e0 c).castSucc), true)
            else (.base (.lt (e0 c).castSucc (Fin.last m0)), true)
          let Q1 : JPat (m0 + 1) :=
            { facts := (.mul j (e0 a).castSucc (Fin.last m0), true) ::
                ltFac :: (liftJPat Fin.castSucc Q0).facts
              movs := (liftJPat Fin.castSucc Q0).movs }
          refine ⟨m0 + 1, by rw [hcnt]; omega, Fin.castSucc ∘ e0, Q1, y1, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf1
            · trivial
            · rcases List.mem_cons.mp hf1 with rfl | hf2
              · dsimp only [ltFac]; split_ifs <;> trivial
              · rcases List.mem_map.mp hf2 with ⟨f0, hmem, rfl⟩
                exact (posFact_liftFx Fin.castSucc f0).mpr (hQ0_pos f0 hmem)
          · simp only [Q1, liftJPat, hQ0_movs, List.map_map]
            congr 1; ext l; simp only [Function.comp_apply, List.map_map]; rfl
          · intro u hu
            rcases List.mem_cons.mp hu with h0 | hu'
            · cases h0
            · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
              exact List.mem_map.mpr ⟨(.ind (e0 u), true), hQ0_ind u hu', rfl⟩
          · intro u
            simp only [Function.comp_apply, y1, Fin.snoc_castSucc]
            exact hy0_ext u
          · refine ⟨?_, ?_⟩
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hf1
              · simp only [fholds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, wval]
              · rcases List.mem_cons.mp hf1 with rfl | hf2
                · dsimp only [ltFac]
                  split_ifs with hlt
                  · simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hlt]
                  · have hgt : x c < wval := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
                    simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hgt]
                · rcases List.mem_map.mp hf2 with ⟨f0, hmem, rfl⟩
                  rw [fholds_liftFx]
                  have heq : y1 ∘ Fin.castSucc = y0 := by ext i; simp [y1]
                  rw [heq]; exact hy0_cop.1 f0 hmem
            · intro l hl
              rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
              rcases hy0_cop.2 l0 hl0 with ⟨σ, hσ, hmov⟩
              refine ⟨σ, hσ, ?_⟩
              intro q hq
              rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
              simp only [y1, Fin.snoc_castSucc]
              exact hmov q0 hq0
          · intro y' hy'
            have hy'0 : JCop r h Q0 (y' ∘ Fin.castSucc) := by
              refine ⟨?_, ?_⟩
              · intro f hf
                have h1 := hy'.1 (liftFx Fin.castSucc f.1, f.2)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_map.mpr ⟨f, hf, rfl⟩)))
                rwa [fholds_liftFx] at h1
              · intro l hl
                rcases hy'.2 (l.map fun q => (q.1.castSucc, q.2.1.castSucc, q.2.2))
                  (List.mem_map.mpr ⟨l, hl, rfl⟩) with ⟨σ, hσ, hmov⟩
                refine ⟨σ, hσ, fun q hq => hmov _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
            have hrest' := hback0 (y' ∘ Fin.castSucc) hy'0
            refine ⟨?_, hrest'.2⟩
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf'
            · simp only [fholds, Bool.false_eq_true, iff_false, Function.comp_apply]
              have hmul' := (hy'.1 _ (List.mem_cons_self ..)).mpr rfl
              have hlt_b : ltFac.2 = true := by dsimp only [ltFac]; split_ifs <;> rfl
              have hlt' := (hy'.1 ltFac (List.mem_cons_of_mem _ (List.mem_cons_self ..))).mpr hlt_b
              simp only [fholds] at hmul'
              intro heq
              dsimp only [ltFac] at hlt'
              split_ifs at hlt'
              · simp only [fholds, holds] at hlt'
                rw [← hmul', heq] at hlt'; exact lt_irrefl _ hlt'
              · simp only [fholds, holds] at hlt'
                rw [← hmul', heq] at hlt'; exact lt_irrefl _ hlt'
            · exact hrest'.1 f hf'

lemma exists_posOps_extension_movList {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    ∀ {n : ℕ} (l : List (Fin n × Fin n × Bool))
      (fs : List (Fx n × Bool)) (ms : List (List (Fin n × Fin n × Bool)))
      (hfs_pos : ∀ f ∈ fs, PosFact f)
      (x : Fin n → (plus r h).Iter ℕ) (hcop : JCop r h ⟨fs, ms⟩ x)
      (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (hl : ∀ q ∈ l, (plus r h).ext hσ (x q.1) = x q.2.1 ↔ q.2.2 = true),
      ∃ (m : ℕ) (hm : m ≤ n + l.countP (fun q => !q.2.2)) (e : Fin n → Fin m)
        (Q : JPat m) (l' : List (Fin m × Fin m × Bool)) (y : Fin m → (plus r h).Iter ℕ),
        (∀ f ∈ Q.facts, PosFact f) ∧
        Q.movs = ms.map (fun r' => r'.map fun q => (e q.1, e q.2.1, q.2.2)) ∧
        (∀ q ∈ l', q.2.2 = true) ∧
        (∀ q ∈ l', ∃ a : Fin n, q.1 = e a ∧ ∃ b s, (a, b, s) ∈ l) ∧
        (∀ a : Fin n, (.ind a, true) ∈ fs → (.ind (e a), true) ∈ Q.facts) ∧
        (∀ a : Fin n, y (e a) = x a) ∧
        JCop r h Q y ∧
        (∀ q ∈ l', (plus r h).ext hσ (y q.1) = y q.2.1 ↔ q.2.2 = true) ∧
        (∀ y' : Fin m → (plus r h).Iter ℕ, JCop r h Q y' →
          JCop r h ⟨fs, ms⟩ (y' ∘ e) ∧
          ∀ (τ : ℕ → ℕ) (hτ : StrictMono τ),
            (∀ q ∈ l', (plus r h).ext hτ (y' q.1) = y' q.2.1 ↔ q.2.2 = true) →
            (∀ q ∈ l, (plus r h).ext hτ (y' (e q.1)) = y' (e q.2.1) ↔ q.2.2 = true)) := by
  intro n l
  induction l with
  | nil =>
    intro fs ms hfs_pos x hcop σ hσ _
    refine ⟨n, le_refl _, id, ⟨fs, ms⟩, [], x, hfs_pos, by simp, by simp, by simp,
      fun _ ha => ha, fun _ => rfl, hcop, by simp, fun y' hy' => ⟨hy', fun _ _ _ _ hq => by cases hq⟩⟩
  | cons q rest ih =>
    intro fs ms hfs_pos x hcop σ hσ hl
    have hrest : ∀ r' ∈ rest, (plus r h).ext hσ (x r'.1) = x r'.2.1 ↔ r'.2.2 = true :=
      fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
    rcases ih fs ms hfs_pos x hcop σ hσ hrest with
      ⟨m0, hm0, e0, Q0, l0, y0, hQ0_pos, hQ0_movs, hl0_pos, hl0_src, hQ0_ind, hy0_ext, hy0_cop, hl0_sat, hback0⟩
    have hq := hl q (List.mem_cons_self ..)
    rcases q with ⟨a, b, s⟩
    cases s with
    | true =>
      have hcnt : rest.countP (fun r' => !r'.2.2) ≤ ((a, b, true) :: rest).countP (fun r' => !r'.2.2) := by
        simp
      refine ⟨m0, le_trans hm0 (Nat.add_le_add_left hcnt n), e0, Q0, (e0 a, e0 b, true) :: l0, y0,
        hQ0_pos, hQ0_movs, ?_, ?_, hQ0_ind, hy0_ext, hy0_cop, ?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · rfl
        · exact hl0_pos r' hr''
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · exact ⟨a, rfl, b, true, List.mem_cons_self ..⟩
        · rcases hl0_src r' hr'' with ⟨u, hu, v, t, huv⟩
          exact ⟨u, hu, v, t, List.mem_cons_of_mem _ huv⟩
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · simpa [hy0_ext] using hq
        · exact hl0_sat r' hr''
      · intro y' hy'
        rcases hback0 y' hy' with ⟨hcop', hmov'⟩
        refine ⟨hcop', ?_⟩
        intro τ hτ hl' r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · exact hl' (e0 a, e0 b, true) (List.mem_cons_self ..)
        · exact hmov' τ hτ (fun u hu => hl' u (List.mem_cons_of_mem _ hu)) r' hr''
    | false =>
      have hcnt : ((a, b, false) :: rest).countP (fun r' => !r'.2.2) =
          rest.countP (fun r' => !r'.2.2) + 1 := by simp
      have hne : (plus r h).ext hσ (x a) ≠ x b := by simpa using hq
      let wval := (plus r h).ext hσ (x a)
      let y1 : Fin (m0 + 1) → (plus r h).Iter ℕ := Fin.snoc y0 wval
      let ltFac : Fx (m0 + 1) × Bool :=
        if wval < x b then (.base (.lt (Fin.last m0) (e0 b).castSucc), true)
        else (.base (.lt (e0 b).castSucc (Fin.last m0)), true)
      let Q1 : JPat (m0 + 1) :=
        { facts := ltFac :: (liftJPat Fin.castSucc Q0).facts
          movs := (liftJPat Fin.castSucc Q0).movs }
      let l1 : List (Fin (m0 + 1) × Fin (m0 + 1) × Bool) :=
        ((e0 a).castSucc, Fin.last m0, true) ::
        l0.map fun r' => (r'.1.castSucc, r'.2.1.castSucc, r'.2.2)
      refine ⟨m0 + 1, by rw [hcnt]; omega, Fin.castSucc ∘ e0, Q1, l1, y1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf1
        · dsimp only [ltFac]; split_ifs <;> trivial
        · rcases List.mem_map.mp hf1 with ⟨f0, hmem, rfl⟩
          exact (posFact_liftFx Fin.castSucc f0).mpr (hQ0_pos f0 hmem)
      · simp only [Q1, liftJPat, hQ0_movs, List.map_map]
        congr 1; ext m; simp only [Function.comp_apply, List.map_map]; rfl
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr1
        · rfl
        · rcases List.mem_map.mp hr1 with ⟨r0, hr0, rfl⟩
          exact hl0_pos r0 hr0
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr1
        · exact ⟨a, rfl, b, false, List.mem_cons_self ..⟩
        · rcases List.mem_map.mp hr1 with ⟨r0, hr0, rfl⟩
          rcases hl0_src r0 hr0 with ⟨u, hu, v, t, huv⟩
          exact ⟨u, by simp [hu], v, t, List.mem_cons_of_mem _ huv⟩
      · intro u hu
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨(.ind (e0 u), true), hQ0_ind u hu, rfl⟩
      · intro u
        simp only [Function.comp_apply, y1, Fin.snoc_castSucc]
        exact hy0_ext u
      · refine ⟨?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf1
          · dsimp only [ltFac]
            split_ifs with hlt
            · simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hlt]
            · have hgt : x b < wval := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
              simp [fholds, holds, y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, hgt]
          · rcases List.mem_map.mp hf1 with ⟨f0, hmem, rfl⟩
            rw [fholds_liftFx]
            have heq : y1 ∘ Fin.castSucc = y0 := by ext i; simp [y1]
            rw [heq]; exact hy0_cop.1 f0 hmem
        · intro m hm
          rcases List.mem_map.mp hm with ⟨m0', hm0', rfl⟩
          rcases hy0_cop.2 m0' hm0' with ⟨τ, hτ, hmov⟩
          refine ⟨τ, hτ, ?_⟩
          intro r' hr'
          rcases List.mem_map.mp hr' with ⟨r0, hr0, rfl⟩
          simp only [y1, Fin.snoc_castSucc]
          exact hmov r0 hr0
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr1
        · simp [y1, Fin.snoc_castSucc, Fin.snoc_last, hy0_ext, wval]
        · rcases List.mem_map.mp hr1 with ⟨r0, hr0, rfl⟩
          simp only [y1, Fin.snoc_castSucc]
          exact hl0_sat r0 hr0
      · intro y' hy'
        have hy'0 : JCop r h Q0 (y' ∘ Fin.castSucc) := by
          refine ⟨?_, ?_⟩
          · intro f hf
            have h1 := hy'.1 (liftFx Fin.castSucc f.1, f.2)
              (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
            rwa [fholds_liftFx] at h1
          · intro m hm
            rcases hy'.2 (m.map fun r' => (r'.1.castSucc, r'.2.1.castSucc, r'.2.2))
              (List.mem_map.mpr ⟨m, hm, rfl⟩) with ⟨τ, hτ, hmov⟩
            refine ⟨τ, hτ, fun r' hr' => hmov _ (List.mem_map.mpr ⟨r', hr', rfl⟩)⟩
        rcases hback0 (y' ∘ Fin.castSucc) hy'0 with ⟨hcop', hmov'⟩
        refine ⟨hcop', ?_⟩
        intro τ hτ hl1 r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · simp only [Function.comp_apply, Bool.false_eq_true, iff_false]
          have heq_w : (plus r h).ext hτ (y' (e0 a).castSucc) = y' (Fin.last m0) :=
            (hl1 _ (List.mem_cons_self ..)).mpr rfl
          have hlt_b : ltFac.2 = true := by dsimp only [ltFac]; split_ifs <;> rfl
          have hlt' := (hy'.1 ltFac (List.mem_cons_self ..)).mpr hlt_b
          intro heq
          dsimp only [ltFac] at hlt'
          split_ifs at hlt'
          · simp only [fholds, holds] at hlt'
            rw [← heq_w, heq] at hlt'; exact lt_irrefl _ hlt'
          · simp only [fholds, holds] at hlt'
            rw [← heq_w, heq] at hlt'; exact lt_irrefl _ hlt'
        · exact hmov' τ hτ (fun u hu => hl1 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu, rfl⟩))) r' hr''

lemma exists_posOps_extension_movs {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    ∀ (k : ℕ) {n : ℕ} (ms : List (List (Fin n × Fin n × Bool))), ms.length = k →
      ∀ (fs : List (Fx n × Bool)) (hfs_pos : ∀ f ∈ fs, PosFact f)
      (x : Fin n → (plus r h).Iter ℕ),
      JCop r h ⟨fs, ms⟩ x →
      ∃ (m : ℕ) (hm : m ≤ n + negMovCount ms) (e : Fin n → Fin m)
        (Q : JPat m) (y : Fin m → (plus r h).Iter ℕ),
        PosOps Q ∧
        Q.movs.length = ms.length ∧
        (∀ a : Fin n, (.ind a, true) ∈ fs → (.ind (e a), true) ∈ Q.facts) ∧
        (SingleTermMovers ⟨fs, ms⟩ → SingleTermMovers Q) ∧
        (∀ a : Fin n, y (e a) = x a) ∧
        JCop r h Q y ∧
        (∀ y' : Fin m → (plus r h).Iter ℕ, JCop r h Q y' → JCop r h ⟨fs, ms⟩ (y' ∘ e)) := by
  intro k
  induction k with
  | zero =>
    intro n ms hlen fs hfs_pos x hcop
    cases ms with
    | nil =>
      refine ⟨n, le_refl _, id, ⟨fs, []⟩, x, ⟨hfs_pos, by simp⟩, rfl,
        fun _ ha => ha, (fun _ _ hm => by cases hm), fun _ => rfl, hcop, fun y' hy' => hy'⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro n ms hlen fs hfs_pos x hcop
    cases ms with
    | nil => simp at hlen
    | cons l rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases hcop.2 l (List.mem_cons_self ..) with ⟨σ, hσ, hl⟩
      have hrest_cop : JCop r h ⟨fs, rest⟩ x :=
        ⟨hcop.1, fun m hm => hcop.2 m (List.mem_cons_of_mem _ hm)⟩
      rcases exists_posOps_extension_movList r h l fs rest hfs_pos x hrest_cop σ hσ hl with
        ⟨m0, hm0, e0, Q0, l', y0, hQ0_pos, hQ0_movs, hl'_pos, hl'_src, hQ0_ind, hy0_ext, hy0_cop, hl'_sat, hback0⟩
      have hQ0_len : Q0.movs.length = k := by rw [hQ0_movs, List.length_map, hlen]
      rcases ih Q0.movs hQ0_len Q0.facts hQ0_pos y0 hy0_cop with
        ⟨m1, hm1, e1, Q1, y1, hQ1_pos, hQ1_len, hQ1_ind, hQ1_stm, hy1_ext, hy1_cop, hback1⟩
      have hmov_cnt : negMovCount Q0.movs = negMovCount rest := by
        simp only [hQ0_movs, negMovCount, List.map_map]
        congr 1; apply List.map_congr_left; intro m _; simp [Function.comp_apply, List.countP_map]; rfl
      have hcnt : negMovCount (l :: rest) = l.countP (fun q => !q.2.2) + negMovCount rest := by
        simp [negMovCount]
      let l'' := l'.map fun q => (e1 q.1, e1 q.2.1, q.2.2)
      let Q2 : JPat m1 := { facts := Q1.facts, movs := l'' :: Q1.movs }
      refine ⟨m1, by rw [hcnt]; omega, e1 ∘ e0, Q2, y1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨hQ1_pos.1, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · intro q hq
          rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
          exact hl'_pos q0 hq0
        · exact hQ1_pos.2 m hm'
      · simp only [Q2, List.length_cons, hQ1_len, hQ0_movs, List.length_map]
      · intro a ha
        exact hQ1_ind (e0 a) (hQ0_ind a ha)
      · intro hstm m hm q hq
        rcases List.mem_cons.mp hm with rfl | hm'
        · rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
          rcases hl'_src q0 hq0 with ⟨a, ha, b, s, habs⟩
          have ha_ind : (.ind a, true) ∈ fs := hstm l (List.mem_cons_self ..) (a, b, s) habs
          rw [ha]
          exact hQ1_ind (e0 a) (hQ0_ind a ha_ind)
        · have hstm0 : SingleTermMovers ⟨Q0.facts, Q0.movs⟩ := by
            intro m0' hm0' q0 hq0
            rw [hQ0_movs] at hm0'
            rcases List.mem_map.mp hm0' with ⟨mr, hmr, rfl⟩
            rcases List.mem_map.mp hq0 with ⟨qr, hqr, rfl⟩
            exact hQ0_ind qr.1 (hstm mr (List.mem_cons_of_mem _ hmr) qr hqr)
          exact hQ1_stm hstm0 m hm' q hq
      · intro a
        simp only [Function.comp_apply, hy1_ext, hy0_ext]
      · refine ⟨hy1_cop.1, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · refine ⟨σ, hσ, ?_⟩
          intro q hq
          rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
          simp only [hy1_ext]
          exact hl'_sat q0 hq0
        · exact hy1_cop.2 m hm'
      · intro y' hy'
        have hy'1 : JCop r h Q1 y' :=
          ⟨hy'.1, fun m hm => hy'.2 m (List.mem_cons_of_mem _ hm)⟩
        have hQ0' : JCop r h Q0 (y' ∘ e1) := hback1 y' hy'1
        have hback := hback0 (y' ∘ e1) hQ0'
        refine ⟨hback.1.1, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · rcases hy'.2 l'' (List.mem_cons_self ..) with ⟨τ, hτ, hl''⟩
          refine ⟨τ, hτ, ?_⟩
          exact hback.2 τ hτ (fun q0 hq0 => hl'' _ (List.mem_map.mpr ⟨q0, hq0, rfl⟩))
        · exact hback.1.2 m hm'

/-- **Step 1 negative-fact elimination**: Any copy `x` of an arbitrary `JPat n` extends to a
    copy `y` of a `PosOps` pattern `Q : JPat m` (`m ≤ n + negCount P`) with the same number
    of movers, preserving `SingleTermMovers`, and such that any copy `y'` of `Q` projects back
    to a copy of `P`. -/
theorem exists_posOps_extension {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} (P : JPat n) (x : Fin n → (plus r h).Iter ℕ) (hcop : JCop r h P x) :
    ∃ (m : ℕ) (hm : m ≤ n + negCount P) (e : Fin n → Fin m)
      (Q : JPat m) (y : Fin m → (plus r h).Iter ℕ),
      PosOps Q ∧
      Q.movs.length = P.movs.length ∧
      (SingleTermMovers P → SingleTermMovers Q) ∧
      (∀ a : Fin n, y (e a) = x a) ∧
      JCop r h Q y ∧
      (∀ y' : Fin m → (plus r h).Iter ℕ, JCop r h Q y' → JCop r h P (y' ∘ e)) := by
  rcases exists_posOps_extension_facts r h P.facts P.movs x hcop with
    ⟨m0, hm0, e0, Q0, y0, hQ0_pos, hQ0_movs, hQ0_ind, hy0_ext, hy0_cop, hback0⟩
  rcases exists_posOps_extension_movs r h Q0.movs.length Q0.movs rfl Q0.facts hQ0_pos y0 hy0_cop with
    ⟨m1, hm1, e1, Q1, y1, hQ1_pos, hQ1_len, _, hQ1_stm, hy1_ext, hy1_cop, hback1⟩
  have hmov_cnt : negMovCount Q0.movs = negMovCount P.movs := by
    simp only [hQ0_movs, negMovCount, List.map_map]
    congr 1; apply List.map_congr_left; intro m _; simp [Function.comp_apply, List.countP_map]; rfl
  refine ⟨m1, by simp only [negCount]; omega, e1 ∘ e0, Q1, y1, hQ1_pos, ?_, ?_, ?_, hy1_cop, ?_⟩
  · rw [hQ1_len, hQ0_movs, List.length_map]
  · intro hstm
    apply hQ1_stm
    intro m hm q hq
    rw [hQ0_movs] at hm
    rcases List.mem_map.mp hm with ⟨mp, hmp, rfl⟩
    rcases List.mem_map.mp hq with ⟨qp, hqp, rfl⟩
    exact hQ0_ind qp.1 (hstm mp hmp qp hqp)
  · intro a; simp only [Function.comp_apply, hy1_ext, hy0_ext]
  · intro y' hy'
    exact hback0 (y' ∘ e1) (hback1 y' hy')

/-! ## Part 3: Movers on single (`Ind`) terms (`SingleTermMovers`) -/

/-- **Single-term movers shrink theorem**: Every copy `x` of a `SingleTermMovers` pattern `P`
    shrinks to a copy `x' ≤ x` whose letter representation is supported on at most
    `(n + negCount P)^2 + 2 * (n + negCount P)` letters (preserving all movers). -/
theorem singleTerm_shrink_to_special {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} (P : JPat n) (hstm : SingleTermMovers P)
    (x : Fin n → (plus r h).Iter ℕ) (hcop : JCop r h P x) :
    ∃ (S : Finset Let) (f' : Fin n → LFun),
      S.card ≤ (n + negCount P) * (n + negCount P) + 2 * (n + negCount P) ∧
      (∀ a : Fin n, (f' a).support ⊆ S) ∧
      JCop r h P (fun a => pt r h (ofFun (f' a))) ∧
      (∀ a : Fin n, pt r h (ofFun (f' a)) ≤ x a) := by
  rcases exists_posOps_extension r h P x hcop with
    ⟨m, hm, e, Q, y, hQ_pos, _, hQ_stm, hy_ext, hy_cop, hback⟩
  have hQ_stm' : SingleTermMovers Q := hQ_stm hstm
  have hex : ∀ i : Fin m, ∃ g : LFun, pt r h (ofFun g) = y i :=
    fun i => exists_fun_of_iter r h (y i)
  choose g hg using hex
  have hgy : (fun i => pt r h (ofFun (g i))) = y := funext hg
  let S := specialLetters g
  let g' : Fin m → LFun := fun i => restrictF (S : Set Let) (g i)
  have hcop_g : Cop r h Q.facts (fun i => pt r h (ofFun (g i))) := by
    rw [hgy]; exact hy_cop.1
  rcases restrictF_preserves_cop r h hQ_pos g (S : Set Let) (subset_refl _) hcop_g with
    ⟨hcop_g', hle_g'⟩
  have hmov_g' : ∀ l ∈ Q.movs, ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∀ q ∈ l, (plus r h).ext hσ (pt r h (ofFun (g' q.1))) =
        pt r h (ofFun (g' q.2.1)) ↔ q.2.2 = true := by
    intro l hl
    rcases hy_cop.2 l hl with ⟨σ, hσ, hmov⟩
    refine ⟨σ, hσ, ?_⟩
    intro q hq
    have hq_pos : q.2.2 = true := hQ_pos.2 l hl q hq
    simp only [hq_pos, iff_true]
    have hq_orig : (plus r h).ext hσ (pt r h (ofFun (g q.1))) = pt r h (ofFun (g q.2.1)) := by
      rw [hg q.1, hg q.2.1]; exact (hmov q hq).mpr hq_pos
    rw [ext_pt_ofFun r h hσ, pt_ofFun_eq_iff] at hq_orig ⊢
    have hind_q1 : (.ind q.1, true) ∈ Q.facts := hQ_stm' l hl q hq
    have hind_val : Ind r h (pt r h (ofFun (g q.1))) :=
      (hcop_g (.ind q.1, true) hind_q1).mpr rfl
    rcases (ind_pt_ofFun_iff r h (g q.1)).mp hind_val with ⟨c, hc⟩
    have hc_mem : c ∈ S := by
      have hne : g q.1 ≠ 0 := by
        rw [hc]; intro h0; have := congrArg (fun f : LFun => f c) h0; simp at this
      have hm_let := max'_mem_specialLetters g q.1 hne
      have hsupp : (g q.1).support = {c} := by rw [hc]; ext u; simp
      have hmeq : (g q.1).support.max' (Finsupp.support_nonempty_iff.mpr hne) = c := by
        have hmem : (g q.1).support.max' (Finsupp.support_nonempty_iff.mpr hne) ∈ ({c} : Finset Let) := by
          rw [← hsupp]; exact Finset.max'_mem _ _
        exact Finset.mem_singleton.mp hmem
      rwa [hmeq] at hm_let
    have hgq2 : g q.2.1 = Finsupp.single (renLet σ c) 1 := by
      rw [← hq_orig, hc, Finsupp.mapDomain_single]
    have hrc_mem : renLet σ c ∈ S := by
      have hne : g q.2.1 ≠ 0 := by
        rw [hgq2]; intro h0; have := congrArg (fun f : LFun => f (renLet σ c)) h0; simp at this
      have hm_let := max'_mem_specialLetters g q.2.1 hne
      have hsupp : (g q.2.1).support = {renLet σ c} := by rw [hgq2]; ext u; simp
      have hmeq : (g q.2.1).support.max' (Finsupp.support_nonempty_iff.mpr hne) = renLet σ c := by
        have hmem : (g q.2.1).support.max' (Finsupp.support_nonempty_iff.mpr hne) ∈
            ({renLet σ c} : Finset Let) := by
          rw [← hsupp]; exact Finset.max'_mem _ _
        exact Finset.mem_singleton.mp hmem
      rwa [hmeq] at hm_let
    change (restrictF (S : Set Let) (g q.1)).mapDomain (renLet σ) =
      restrictF (S : Set Let) (g q.2.1)
    rw [hc, hgq2, restrictF_single_of_mem hc_mem 1, restrictF_single_of_mem hrc_mem 1,
      Finsupp.mapDomain_single]
  have hy'_cop : JCop r h Q (fun i => pt r h (ofFun (g' i))) := ⟨hcop_g', hmov_g'⟩
  have hS_le : S.card ≤ (n + negCount P) * (n + negCount P) + 2 * (n + negCount P) :=
    le_trans (specialLetters_card_le g)
      (Nat.add_le_add (Nat.mul_le_mul hm hm) (Nat.mul_le_mul_left 2 hm))
  refine ⟨S, fun a => g' (e a), hS_le, ?_, hback _ hy'_cop, ?_⟩
  · intro a c hc
    rw [Finsupp.mem_support_iff] at hc
    change restrictF (S : Set Let) (g _) c ≠ 0 at hc
    rw [restrictF_apply] at hc
    by_contra hnot
    have hnot' : c ∉ (S : Set Let) := hnot
    rw [if_neg hnot'] at hc; exact hc rfl
  · intro a
    calc pt r h (ofFun (g' (e a)))
        ≤ pt r h (ofFun (g (e a))) := hle_g' (e a)
      _ = y (e a) := hg (e a)
      _ = x a := hy_ext a

theorem exists_strictMono_extending_iff (pairs : List (ℕ × ℕ)) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ p ∈ pairs, σ p.1 = p.2) ↔
      (∀ p ∈ pairs, p.1 ≤ p.2) ∧
      (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 < q.1 → q.1 - p.1 ≤ q.2 - p.2) := by
  constructor
  · rintro ⟨σ, hσ, hmap⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [← hmap p hp]
      exact hσ.id_le p.1
    · intro p hp q hq heq
      rw [← hmap p hp, ← hmap q hq, heq]
    · intro p hp q hq hlt
      rw [← hmap p hp, ← hmap q hq]
      have hgap : ∀ k a : ℕ, σ a + k ≤ σ (a + k) := by
        intro k
        induction k with
        | zero => intro a; simp
        | succ k ih =>
          intro a
          have h1 : σ (a + k) < σ (a + (k + 1)) := hσ (by omega)
          have h2 := ih a
          omega
      have h := hgap (q.1 - p.1) p.1
      rw [Nat.add_sub_of_le (le_of_lt hlt)] at h
      omega
  · rintro ⟨hle, hfun, hgap⟩
    classical
    let dom : Finset ℕ := (pairs.map Prod.fst).toFinset
    let val : ℕ → ℕ := fun s =>
      if hs : ∃ p ∈ pairs, p.1 = s then hs.choose.2 else s
    have hval_spec : ∀ p ∈ pairs, val p.1 = p.2 := by
      intro p hp
      have hex : ∃ q ∈ pairs, q.1 = p.1 := ⟨p, hp, rfl⟩
      simp only [val, hex, ↓reduceDIte]
      exact hfun hex.choose hex.choose_spec.1 p hp hex.choose_spec.2
    have hval_le : ∀ s ∈ dom, s ≤ val s := by
      intro s hs
      simp only [dom, List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨p, hp, rfl⟩
      rw [hval_spec p hp]
      exact hle p hp
    have hval_gap : ∀ s ∈ dom, ∀ t ∈ dom, s < t → t - s ≤ val t - val s := by
      intro s hs t ht hlt
      simp only [dom, List.mem_toFinset, List.mem_map] at hs ht
      rcases hs with ⟨p, hp, rfl⟩
      rcases ht with ⟨q, hq, rfl⟩
      rw [hval_spec p hp, hval_spec q hq]
      exact hgap p hp q hq hlt
    let σ : ℕ → ℕ := fun x =>
      let below := dom.filter (· ≤ x)
      if hb : below.Nonempty then
        let s := below.max' hb
        val s + (x - s)
      else x
    refine ⟨σ, ?_, ?_⟩
    · intro x y hxy
      dsimp only [σ]
      split_ifs with hbx hby hby
      · let sx := (dom.filter (· ≤ x)).max' hbx
        let sy := (dom.filter (· ≤ y)).max' hby
        have hsx_mem : sx ∈ dom.filter (· ≤ x) := Finset.max'_mem _ hbx
        have hsy_mem : sy ∈ dom.filter (· ≤ y) := Finset.max'_mem _ hby
        have hsx_dom : sx ∈ dom := (Finset.mem_filter.mp hsx_mem).1
        have hsx_le : sx ≤ x := (Finset.mem_filter.mp hsx_mem).2
        have hsy_dom : sy ∈ dom := (Finset.mem_filter.mp hsy_mem).1
        have hsy_le : sy ≤ y := (Finset.mem_filter.mp hsy_mem).2
        have hsx_le_sy : sx ≤ sy :=
          Finset.le_max' (dom.filter (· ≤ y)) sx
            (Finset.mem_filter.mpr ⟨hsx_dom, le_trans hsx_le (le_of_lt hxy)⟩)
        rcases eq_or_lt_of_le hsx_le_sy with heq | hlt
        · change val sx + (x - sx) < val sy + (y - sy)
          rw [heq]; omega
        · have hx_lt_sy : x < sy := by
            by_contra hnot
            have hle_x : sy ≤ x := le_of_not_gt hnot
            have hsy_le_sx : sy ≤ sx :=
              Finset.le_max' (dom.filter (· ≤ x)) sy (Finset.mem_filter.mpr ⟨hsy_dom, hle_x⟩)
            omega
          have hg := hval_gap sx hsx_dom sy hsy_dom hlt
          change val sx + (x - sx) < val sy + (y - sy)
          omega
      · exfalso
        apply hby
        rcases hbx with ⟨s, hs⟩
        have hs' := Finset.mem_filter.mp hs
        exact ⟨s, Finset.mem_filter.mpr ⟨hs'.1, le_trans hs'.2 (le_of_lt hxy)⟩⟩
      · let sy := (dom.filter (· ≤ y)).max' hby
        have hsy_mem : sy ∈ dom.filter (· ≤ y) := Finset.max'_mem _ hby
        have hsy_dom : sy ∈ dom := (Finset.mem_filter.mp hsy_mem).1
        have hx_lt_sy : x < sy := by
          by_contra hnot
          exact hbx ⟨sy, Finset.mem_filter.mpr ⟨hsy_dom, le_of_not_gt hnot⟩⟩
        have hle_sy := hval_le sy hsy_dom
        change x < val sy + (y - sy)
        omega
      · exact hxy
    · intro p hp
      dsimp only [σ]
      have hp_dom : p.1 ∈ dom := by
        simp only [dom, List.mem_toFinset, List.mem_map]
        exact ⟨p, hp, rfl⟩
      have hb : (dom.filter (· ≤ p.1)).Nonempty :=
        ⟨p.1, Finset.mem_filter.mpr ⟨hp_dom, le_refl _⟩⟩
      rw [dif_pos hb]
      have hmax : (dom.filter (· ≤ p.1)).max' hb = p.1 := by
        apply le_antisymm
        · exact (Finset.mem_filter.mp (Finset.max'_mem _ hb)).2
        · exact Finset.le_max' (dom.filter (· ≤ p.1)) p.1 (Finset.mem_filter.mpr ⟨hp_dom, le_refl _⟩)
      rw [hmax, Nat.sub_self, add_zero, hval_spec p hp]

/-! ## Part 4: One-mover patterns (`P.movs.length ≤ 1`) — Steps 2 and 3 -/

/-! ### Part 4A: Partition relations (`PartRel n`), composition, and uniform periodicity -/

/-- Index set for a partition relation on two `n`-tuples plus the constant `0` (`none`). -/
abbrev PartIdx (n : ℕ) := Option (Fin n ⊕ Fin n)

/-- A finite relation on `PartIdx n`, encoding equalities between coordinates and with `0`. -/
abbrev PartRel (n : ℕ) := PartIdx n → PartIdx n → Bool

/-- Evaluate a `PartIdx n` on a pair of `n`-tuples `(u, w)` (with `none ↦ 0`). -/
def partEval {n : ℕ} (u w : Fin n → ℕ) : PartIdx n → ℕ
  | none => 0
  | some (Sum.inl a) => u a
  | some (Sum.inr a) => w a

/-- A pair `(u, w)` satisfies `R : PartRel n` iff every `true` entry of `R` is an equality. -/
def satisfies {n : ℕ} (R : PartRel n) (u w : Fin n → ℕ) : Prop :=
  ∀ x y : PartIdx n, R x y = true → partEval u w x = partEval u w y

lemma satisfies_zero {n : ℕ} (R : PartRel n) :
    satisfies R (fun _ => 0) (fun _ => 0) := by
  intro x y _
  cases x with
  | none => cases y with | none => rfl | some y' => cases y' <;> rfl
  | some x' => cases x' <;> cases y with | none => rfl | some y' => cases y' <;> rfl

/-- Three-block index set (`0`, `left`, `mid`, `right`) used to compose partition relations. -/
abbrev TriIdx (n : ℕ) := Option (Fin n ⊕ Fin n ⊕ Fin n)

def toLeftMid {n : ℕ} : PartIdx n → TriIdx n
  | none => none
  | some (Sum.inl a) => some (Sum.inl a)
  | some (Sum.inr a) => some (Sum.inr (Sum.inl a))

def toMidRight {n : ℕ} : PartIdx n → TriIdx n
  | none => none
  | some (Sum.inl a) => some (Sum.inr (Sum.inl a))
  | some (Sum.inr a) => some (Sum.inr (Sum.inr a))

def toLeftRight {n : ℕ} : PartIdx n → TriIdx n
  | none => none
  | some (Sum.inl a) => some (Sum.inl a)
  | some (Sum.inr a) => some (Sum.inr (Sum.inr a))

def triEval {n : ℕ} (u v w : Fin n → ℕ) : TriIdx n → ℕ
  | none => 0
  | some (Sum.inl a) => u a
  | some (Sum.inr (Sum.inl a)) => v a
  | some (Sum.inr (Sum.inr a)) => w a

lemma triEval_toLeftMid {n : ℕ} (u v w : Fin n → ℕ) (x : PartIdx n) :
    triEval u v w (toLeftMid x) = partEval u v x := by
  rcases x with _ | (a | a) <;> rfl

lemma triEval_toMidRight {n : ℕ} (u v w : Fin n → ℕ) (x : PartIdx n) :
    triEval u v w (toMidRight x) = partEval v w x := by
  rcases x with _ | (a | a) <;> rfl

lemma triEval_toLeftRight {n : ℕ} (u v w : Fin n → ℕ) (x : PartIdx n) :
    triEval u v w (toLeftRight x) = partEval u w x := by
  rcases x with _ | (a | a) <;> rfl

/-- Symmetric one-step equality relation on `TriIdx n` induced by `R` (left-mid) and `S` (mid-right). -/
def compStep {n : ℕ} (R S : PartRel n) (p q : TriIdx n) : Prop :=
  (∃ x y, R x y = true ∧ ((toLeftMid x = p ∧ toLeftMid y = q) ∨ (toLeftMid x = q ∧ toLeftMid y = p))) ∨
  (∃ x y, S x y = true ∧ ((toMidRight x = p ∧ toMidRight y = q) ∨ (toMidRight x = q ∧ toMidRight y = p)))

lemma compStep_symm {n : ℕ} (R S : PartRel n) {p q : TriIdx n} (h : compStep R S p q) :
    compStep R S q p := by
  rcases h with ⟨x, y, hR, h1 | h2⟩ | ⟨x, y, hS, h1 | h2⟩
  · exact Or.inl ⟨x, y, hR, Or.inr h1⟩
  · exact Or.inl ⟨x, y, hR, Or.inl h2⟩
  · exact Or.inr ⟨x, y, hS, Or.inr h1⟩
  · exact Or.inr ⟨x, y, hS, Or.inl h2⟩

def compEqv {n : ℕ} (R S : PartRel n) : TriIdx n → TriIdx n → Prop :=
  Relation.ReflTransGen (compStep R S)

lemma compEqv_symm {n : ℕ} (R S : PartRel n) {p q : TriIdx n} (h : compEqv R S p q) :
    compEqv R S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (compStep_symm R S hstep) ih

/-- Composition of two partition relations, eliminating the middle tuple. -/
noncomputable def compRel {n : ℕ} (R S : PartRel n) : PartRel n :=
  fun x y => decide (compEqv R S (toLeftRight x) (toLeftRight y))

/-- Exact existential characterization of `compRel`. -/
theorem satisfies_compRel_iff {n : ℕ} (R S : PartRel n) (u w : Fin n → ℕ) :
    satisfies (compRel R S) u w ↔ ∃ v : Fin n → ℕ, satisfies R u v ∧ satisfies S v w := by
  constructor
  · intro hcomp
    let v : Fin n → ℕ := fun a =>
      if h : ∃ x : PartIdx n, compEqv R S (some (Sum.inr (Sum.inl a))) (toLeftRight x) then
        partEval u w h.choose
      else 0
    have htri : ∀ p : TriIdx n, ∀ x : PartIdx n,
        compEqv R S p (toLeftRight x) → triEval u v w p = partEval u w x := by
      intro p x hpx
      rcases p with _ | (a | (a | a))
      · have h0 : compRel R S none x = true := by simp only [compRel, decide_eq_true_eq]; exact hpx
        exact hcomp none x h0
      · have h0 : compRel R S (some (Sum.inl a)) x = true := by
          simp only [compRel, decide_eq_true_eq]; exact hpx
        exact hcomp (some (Sum.inl a)) x h0
      · have hex : ∃ y : PartIdx n, compEqv R S (some (Sum.inr (Sum.inl a))) (toLeftRight y) :=
          ⟨x, hpx⟩
        change v a = partEval u w x
        simp only [v, hex, ↓reduceDIte]
        have hxy : compEqv R S (toLeftRight hex.choose) (toLeftRight x) :=
          Relation.ReflTransGen.trans (compEqv_symm R S hex.choose_spec) hpx
        have h0 : compRel R S hex.choose x = true := by simp [compRel, hxy]
        exact hcomp hex.choose x h0
      · have h0 : compRel R S (some (Sum.inr a)) x = true := by
          simp only [compRel, decide_eq_true_eq]; exact hpx
        exact hcomp (some (Sum.inr a)) x h0
    have heqv_eval : ∀ p q : TriIdx n, compEqv R S p q → triEval u v w p = triEval u v w q := by
      intro p q hpq
      by_cases hex : ∃ x : PartIdx n, compEqv R S p (toLeftRight x)
      · rcases hex with ⟨x, hpx⟩
        have hqx : compEqv R S q (toLeftRight x) :=
          Relation.ReflTransGen.trans (compEqv_symm R S hpq) hpx
        rw [htri p x hpx, htri q x hqx]
      · have hnotq : ¬ ∃ x : PartIdx n, compEqv R S q (toLeftRight x) := by
          rintro ⟨x, hqx⟩; exact hex ⟨x, Relation.ReflTransGen.trans hpq hqx⟩
        have hp0 : triEval u v w p = 0 := by
          rcases p with _ | (a | (a | a))
          · exact absurd ⟨none, Relation.ReflTransGen.refl⟩ hex
          · exact absurd ⟨some (Sum.inl a), Relation.ReflTransGen.refl⟩ hex
          · change v a = 0; simp [v, hex]
          · exact absurd ⟨some (Sum.inr a), Relation.ReflTransGen.refl⟩ hex
        have hq0 : triEval u v w q = 0 := by
          rcases q with _ | (a | (a | a))
          · exact absurd ⟨none, Relation.ReflTransGen.refl⟩ hnotq
          · exact absurd ⟨some (Sum.inl a), Relation.ReflTransGen.refl⟩ hnotq
          · change v a = 0; simp [v, hnotq]
          · exact absurd ⟨some (Sum.inr a), Relation.ReflTransGen.refl⟩ hnotq
        rw [hp0, hq0]
    refine ⟨v, ?_, ?_⟩
    · intro x y hR
      rw [← triEval_toLeftMid u v w x, ← triEval_toLeftMid u v w y]
      exact heqv_eval _ _ (Relation.ReflTransGen.single (Or.inl ⟨x, y, hR, Or.inl ⟨rfl, rfl⟩⟩))
    · intro x y hS
      rw [← triEval_toMidRight u v w x, ← triEval_toMidRight u v w y]
      exact heqv_eval _ _ (Relation.ReflTransGen.single (Or.inr ⟨x, y, hS, Or.inl ⟨rfl, rfl⟩⟩))
  · rintro ⟨v, hR, hS⟩ x y hcomp
    simp only [compRel, decide_eq_true_eq] at hcomp
    have hstep : ∀ p q : TriIdx n, compStep R S p q → triEval u v w p = triEval u v w q := by
      intro p q hpq
      rcases hpq with ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [triEval_toLeftMid, triEval_toLeftMid]; exact hR a b hab
      · rw [triEval_toLeftMid, triEval_toLeftMid]; exact (hR a b hab).symm
      · rw [triEval_toMidRight, triEval_toMidRight]; exact hS a b hab
      · rw [triEval_toMidRight, triEval_toMidRight]; exact (hS a b hab).symm
    have heqv : ∀ p q : TriIdx n, compEqv R S p q → triEval u v w p = triEval u v w q := by
      intro p q hpq
      induction hpq with
      | refl => rfl
      | tail _ hs ih => exact ih.trans (hstep _ _ hs)
    rw [← triEval_toLeftRight u v w x, ← triEval_toLeftRight u v w y]
    exact heqv _ _ hcomp

/-- Identity partition relation (`u = w`). -/
def idRel (n : ℕ) : PartRel n :=
  fun x y => decide (x = y)

/-- `k`-fold composition of a transition relation `T : PartRel n` (for `k ≥ 1`). -/
noncomputable def iterComp {n : ℕ} (T : PartRel n) : ℕ → PartRel n
  | 0 => idRel n
  | 1 => T
  | k + 1 => compRel (iterComp T k) T

lemma satisfies_iterComp_iff {n : ℕ} (T : PartRel n) :
    ∀ (k : ℕ) (u w : Fin n → ℕ), 1 ≤ k →
      (satisfies (iterComp T k) u w ↔
        ∃ seq : Fin (k + 1) → Fin n → ℕ,
          seq 0 = u ∧ seq (Fin.last k) = w ∧
          ∀ i : Fin k, satisfies T (seq i.castSucc) (seq i.succ)) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro u w _
      change satisfies T u w ↔ _
      constructor
      · intro hT
        refine ⟨fun i => if i.1 = 0 then u else w, rfl, rfl, ?_⟩
        intro i
        have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
        simpa [hi] using hT
      · rintro ⟨seq, h0, h1, hstep⟩
        have hs := hstep ⟨0, Nat.zero_lt_one⟩
        have hz : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = 0 := rfl
        have ho : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = Fin.last 1 := rfl
        rw [hz, ho, h0, h1] at hs
        exact hs
    | succ k' =>
      intro u w _
      change satisfies (compRel (iterComp T (k' + 1)) T) u w ↔ _
      rw [satisfies_compRel_iff]
      constructor
      · rintro ⟨v, hprev, hlast⟩
        rcases (ih u v (Nat.succ_pos k')).mp hprev with ⟨seq0, h0, hv, hstep0⟩
        let seq : Fin (k' + 2 + 1) → Fin n → ℕ :=
          fun j => if hj : j.1 < k' + 2 then seq0 ⟨j.1, hj⟩ else w
        refine ⟨seq, ?_, ?_, ?_⟩
        · simp [seq, h0]
        · simp [seq]
        · intro i
          by_cases hi : i.1 < k' + 1
          · let i0 : Fin (k' + 1) := ⟨i.1, hi⟩
            have h1 : seq i.castSucc = seq0 i0.castSucc := by
              simp [seq, i0, show i.1 < k' + 2 by omega]
            have h2 : seq i.succ = seq0 i0.succ := by
              simp [seq, i0, show i.1 + 1 < k' + 2 by omega]
            rw [h1, h2]; exact hstep0 i0
          · have heq : i.1 = k' + 1 := by omega
            have h1 : seq i.castSucc = v := by
              have hlt : i.1 < k' + 2 := by omega
              simp only [seq, Fin.val_castSucc, hlt, ↓reduceDIte]
              have : (⟨i.1, hlt⟩ : Fin (k' + 2)) = Fin.last (k' + 1) := by ext; exact heq
              rw [this, hv]
            have h2 : seq i.succ = w := by
              have hnot : ¬ (i.1 + 1 < k' + 2) := by omega
              simp [seq, hnot]
            rw [h1, h2]; exact hlast
      · rintro ⟨seq, h0, hw, hstep⟩
        refine ⟨seq (Fin.last (k' + 1)).castSucc, ?_, ?_⟩
        · rw [ih u _ (Nat.succ_pos k')]
          refine ⟨seq ∘ Fin.castSucc, h0, rfl, ?_⟩
          intro i
          have h1 : (seq ∘ Fin.castSucc) i.castSucc = seq i.castSucc.castSucc := rfl
          have h2 : (seq ∘ Fin.castSucc) i.succ = seq i.castSucc.succ := rfl
          rw [h1, h2]; exact hstep i.castSucc
        · have h1 := hstep (Fin.last (k' + 1))
          have heq : (Fin.last (k' + 1)).succ = Fin.last (k' + 2) := by ext; simp
          rw [heq, hw] at h1
          exact h1

lemma iterComp_succ_of_pos {n : ℕ} (T : PartRel n) {k : ℕ} (hk : 1 ≤ k) :
    iterComp T (k + 1) = compRel (iterComp T k) T := by
  cases k with
  | zero => omega
  | succ k' => rfl

lemma iterComp_add_congr {n : ℕ} (T : PartRel n) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : iterComp T a = iterComp T b) (m : ℕ) :
    iterComp T (a + m) = iterComp T (b + m) := by
  induction m with
  | zero => simpa using hab
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc,
      iterComp_succ_of_pos T (by omega), iterComp_succ_of_pos T (by omega), ih]

/-- Computable upper bound on the number of partition relations `PartRel n`. -/
def partRelBound (n : ℕ) : ℕ := 2 ^ ((2 * n + 1) ^ 2)

lemma card_partRel_eq (n : ℕ) : Fintype.card (PartRel n) = partRelBound n := by
  simp only [PartRel, PartIdx, partRelBound, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  ring_nf

/-- **Uniform periodicity / shortening lemma for partition relations**:
    Any chain of length `L > partRelBound n` shortens to `1 ≤ L' < L` with the
    exact same composed relation `iterComp T L' = iterComp T L`. -/
theorem partRel_shorten {n : ℕ} (T : PartRel n) {L : ℕ} (hL : partRelBound n < L) :
    ∃ L' : ℕ, 1 ≤ L' ∧ L' < L ∧ iterComp T L' = iterComp T L := by
  let M := partRelBound n
  have hcard : Fintype.card (PartRel n) < Fintype.card (Fin (M + 1)) := by
    rw [card_partRel_eq, Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (M + 1) => iterComp T (i.1 + 1)) hcard with
    ⟨i, j, hne, heq⟩
  wlog hij : i.1 < j.1 generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  let d := j.1 - i.1
  have hd : 1 ≤ d := by omega
  have hjL : j.1 + 1 ≤ L := by have := j.2; omega
  refine ⟨L - d, by omega, by omega, ?_⟩
  have h1 : i.1 + 1 + (L - (j.1 + 1)) = L - d := by omega
  have h2 : j.1 + 1 + (L - (j.1 + 1)) = L := by omega
  have h := iterComp_add_congr T (Nat.succ_pos i.1) (Nat.succ_pos j.1) heq (L - (j.1 + 1))
  rwa [h1, h2] at h

/-- **Pigeonhole block lemma**: If a set `B` of busy indices has `B.card ≤ b` and `0 ∈ B`,
    and `K ≥ (b + 1) * q` (`q ≥ 1`), then there exists `p ≥ 1` with `p + q ≤ K` such that
    none of `p, p + 1, ..., p + q - 1` lies in `B`. -/
lemma exists_disjoint_block {B : Finset ℕ} {b q K : ℕ} (h0 : 0 ∈ B) (hB : B.card ≤ b)
    (hq : 1 ≤ q) (hK : (b + 1) * q ≤ K) :
    ∃ p : ℕ, 1 ≤ p ∧ p + q ≤ K ∧ ∀ j < q, p + j ∉ B := by
  by_contra hall
  push Not at hall
  have hblk : ∀ i : Fin (b + 1), ∃ j < q, i.1 * q + j ∈ B := by
    intro i
    by_cases hi0 : i.1 = 0
    · exact ⟨0, hq, by simpa [hi0] using h0⟩
    · have hp1 : 1 ≤ i.1 * q := Nat.mul_pos (Nat.pos_of_ne_zero hi0) hq
      have hpK : i.1 * q + q ≤ K := by
        calc i.1 * q + q = (i.1 + 1) * q := by ring
          _ ≤ (b + 1) * q := Nat.mul_le_mul_right q i.2
          _ ≤ K := hK
      exact hall (i.1 * q) hp1 hpK
  choose f hf_lt hf_mem using hblk
  let g : Fin (b + 1) → ℕ := fun i => i.1 * q + f i
  have hginj : Function.Injective g := by
    intro i₁ i₂ heq
    dsimp only [g] at heq
    have h1 := hf_lt i₁
    have h2 := hf_lt i₂
    have hdiv : i₁.1 = i₂.1 := by
      have d1 : (i₁.1 * q + f i₁) / q = i₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt h1, zero_add]
      have d2 : (i₂.1 * q + f i₂) / q = i₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt h2, zero_add]
      rw [← d1, ← d2, heq]
    exact Fin.ext hdiv
  have hsub : Finset.univ.image g ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hf_mem i
  have hcard : b + 1 ≤ B.card := by
    calc b + 1 = (Finset.univ : Finset (Fin (b + 1))).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  omega

/-! ### Part 4B: Step 2 — Pullback along a `StrictMono` embedding, idle orbits, and seed compression -/

lemma le_renLet {e : ℕ → ℕ} (he : StrictMono e) (c : Let) : c ≤ renLet e c := by
  rcases c with ⟨⟨_ | s, l⟩, hc⟩
  · left; rfl
  · have hle : s ≤ e s := he.id_le s
    rcases eq_or_lt_of_le hle with h | h
    · left; apply Subtype.ext; exact Prod.ext (congrArg some h) rfl
    · right; simp [renLet, ren, nlt, h]

lemma pt_ofFun_le_mapDomain {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {e : ℕ → ℕ} (he : StrictMono e) (g : LFun) :
    pt r h (ofFun g) ≤ pt r h (ofFun (g.mapDomain (renLet e))) := by
  by_cases hEq : g = g.mapDomain (renLet e)
  · rw [← hEq]
  · apply le_of_lt
    rw [pt_ofFun_lt_iff]
    by_cases hg : g = 0
    · subst hg
      rw [Finsupp.mapDomain_zero] at hEq
      exact absurd rfl hEq
    · let D := (g.support ∪ (g.mapDomain (renLet e)).support).filter
        (fun c => g c ≠ (g.mapDomain (renLet e)) c)
      have hD : D.Nonempty := by
        by_contra h0
        apply hEq; ext c; by_contra hne
        apply h0; refine ⟨c, Finset.mem_filter.mpr ⟨?_, hne⟩⟩
        rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        by_contra h1; push Not at h1; exact hne (by rw [h1.1, h1.2])
      let m := D.max' hD
      have hm_ne : g m ≠ (g.mapDomain (renLet e)) m :=
        (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
      have hagree : ∀ d : Let, m < d → g d = (g.mapDomain (renLet e)) d := by
        intro d hd
        by_contra hne
        have hd_mem : d ∈ D := by
          refine Finset.mem_filter.mpr ⟨?_, hne⟩
          rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
          by_contra h1; push Not at h1; exact hne (by rw [h1.1, h1.2])
        exact not_le_of_gt hd (Finset.le_max' D d hd_mem)
      -- We show `g m < (g.mapDomain (renLet e)) m` by showing `g m = 0` or impossible
      -- Actually: consider the max `c` of `{ c ∈ g.support | c < renLet e c }`?
      -- Even simpler: if `renLet e m = m`, then `(g.mapDomain (renLet e)) m = g m`, contradiction!
      -- Wait: if `m < renLet e m`, then `renLet e m > m`, so `g (renLet e m) = mapDomain (renLet e m) = g m`,
      -- and iterating `renLet e` would give infinitely many letters in `g.support` if `g m > 0`!
      have hgm_zero : g m = 0 := by
        by_contra hgm_pos
        have hlt_em : m < renLet e m := by
          rcases eq_or_lt_of_le (le_renLet he m) with heq | hlt
          · exfalso
            have h1 : (g.mapDomain (renLet e)) m = g m := by
              conv_lhs => rw [heq]
              exact Finsupp.mapDomain_apply (renLet_inj he) g m
            exact hm_ne h1.symm
          · exact hlt
        have hiter : ∀ k : ℕ, (renLet e)^[k] m ∈ g.support ∧ m < (renLet e)^[k + 1] m := by
          intro k
          induction k with
          | zero => exact ⟨Finsupp.mem_support_iff.mpr hgm_pos, hlt_em⟩
          | succ k ih =>
            have hstep : g ((renLet e)^[k + 1] m) = (g.mapDomain (renLet e)) ((renLet e)^[k + 1] m) :=
              hagree _ ih.2
            rw [Function.iterate_succ_apply', Finsupp.mapDomain_apply (renLet_inj he)] at hstep
            have hmem : (renLet e)^[k + 1] m ∈ g.support := by
              rw [Finsupp.mem_support_iff, Function.iterate_succ_apply', hstep]
              exact Finsupp.mem_support_iff.mp ih.1
            have hgt : m < (renLet e)^[k + 2] m := by
              calc m < (renLet e)^[k + 1] m := ih.2
                _ ≤ renLet e ((renLet e)^[k + 1] m) := le_renLet he _
                _ = (renLet e)^[k + 2] m := (Function.iterate_succ_apply' (renLet e) (k + 1) m).symm
            exact ⟨hmem, hgt⟩
        -- `(renLet e)^[k] m` is strictly increasing in `k`, contradicting finiteness of `g.support`!
        have hstrict : StrictMono (fun k => (renLet e)^[k] m) := by
          apply strictMono_nat_of_lt_succ
          intro k
          induction k with
          | zero => exact hlt_em
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact renLet_strictMono he ih
        have hinf : Set.Infinite (Set.range (fun k => (renLet e)^[k] m)) :=
          Set.infinite_range_of_injective hstrict.injective
        have hsub : Set.range (fun k => (renLet e)^[k] m) ⊆ (g.support : Set Let) := by
          rintro _ ⟨k, rfl⟩; exact (hiter k).1
        exact hinf (g.support.finite_toSet.subset hsub)
      refine ⟨m, ?_, hagree⟩
      rw [hgm_zero]
      exact Nat.pos_of_ne_zero (by rw [← hgm_zero]; exact Ne.symm hm_ne)

lemma mapDomain_addF {e : ℕ → ℕ} (he : StrictMono e) (g₁ g₂ : LFun) :
    addF (g₁.mapDomain (renLet e)) (g₂.mapDomain (renLet e)) =
      (addF g₁ g₂).mapDomain (renLet e) := by
  by_cases hg₂ : g₂ = 0
  · subst hg₂; simp [addF_zero_right]
  · have hmg₂ : g₂.mapDomain (renLet e) ≠ 0 := by
      intro h0
      have hne := Finsupp.support_nonempty_iff.mpr hg₂
      rcases hne with ⟨c, hc⟩
      have : (g₂.mapDomain (renLet e)) (renLet e c) = 0 := by rw [h0]; rfl
      rw [Finsupp.mapDomain_apply (renLet_inj he)] at this
      exact Finsupp.mem_support_iff.mp hc this
    have hmax : (g₂.mapDomain (renLet e)).support.max' (Finsupp.support_nonempty_iff.mpr hmg₂) =
        renLet e (g₂.support.max' (Finsupp.support_nonempty_iff.mpr hg₂)) := by
      apply le_antisymm
      · apply Finset.max'_le
        intro c hc
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hc) with ⟨d, hd, rfl⟩
        exact (renLet_strictMono he).monotone (Finset.le_max' g₂.support d hd)
      · apply Finset.le_max'
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (renLet_inj he)]
        exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    ext c
    by_cases hpre : ∃ d : Let, renLet e d = c
    · rcases hpre with ⟨d, rfl⟩
      rw [addF_apply_of_ne_zero hmg₂, hmax, Finsupp.mapDomain_apply (renLet_inj he),
        Finsupp.mapDomain_apply (renLet_inj he), Finsupp.mapDomain_apply (renLet_inj he),
        addF_apply_of_ne_zero hg₂]
      simp only [(renLet_strictMono he).le_iff_le]
    · have h0 : ∀ h : LFun, h.mapDomain (renLet e) c = 0 := fun h => by
        by_contra hne
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
          ⟨d, _, hd⟩
        exact hpre ⟨d, hd⟩
      rw [addF_apply_of_ne_zero hmg₂, h0 g₁, h0 g₂, h0 (addF g₁ g₂)]
      split_ifs <;> rfl

lemma mapDomain_mulF {e : ℕ → ℕ} (he : StrictMono e) (j : ℕ) (g : LFun) :
    mulF j (g.mapDomain (renLet e)) = (mulF j g).mapDomain (renLet e) := by
  by_cases hg : g = 0
  · subst hg; simp [mulF]
  · have hmg : g.mapDomain (renLet e) ≠ 0 := by
      intro h0
      rcases Finsupp.support_nonempty_iff.mpr hg with ⟨c, hc⟩
      have : (g.mapDomain (renLet e)) (renLet e c) = 0 := by rw [h0]; rfl
      rw [Finsupp.mapDomain_apply (renLet_inj he)] at this
      exact Finsupp.mem_support_iff.mp hc this
    have hmax : (g.mapDomain (renLet e)).support.max' (Finsupp.support_nonempty_iff.mpr hmg) =
        renLet e (g.support.max' (Finsupp.support_nonempty_iff.mpr hg)) := by
      apply le_antisymm
      · apply Finset.max'_le
        intro c hc
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hc) with ⟨d, hd, rfl⟩
        exact (renLet_strictMono he).monotone (Finset.le_max' g.support d hd)
      · apply Finset.le_max'
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (renLet_inj he)]
        exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    simp only [mulF, hg, hmg, ↓reduceDIte, hmax, Finsupp.mapDomain_single]
    congr 1

lemma ltFun_mapDomain_iff {e : ℕ → ℕ} (he : StrictMono e) (g₁ g₂ : LFun) :
    ltFun (g₁.mapDomain (renLet e)) (g₂.mapDomain (renLet e)) ↔ ltFun g₁ g₂ := by
  constructor
  · rintro ⟨c, hlt, hag⟩
    have hpre : ∃ d : Let, renLet e d = c := by
      by_contra hno
      have h0 : (g₂.mapDomain (renLet e)) c = 0 := by
        by_contra hne
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
          ⟨d, _, hd⟩
        exact hno ⟨d, hd⟩
      omega
    rcases hpre with ⟨d, rfl⟩
    rw [Finsupp.mapDomain_apply (renLet_inj he), Finsupp.mapDomain_apply (renLet_inj he)] at hlt
    refine ⟨d, hlt, ?_⟩
    intro d' hd'
    have h1 := hag (renLet e d') (renLet_strictMono he hd')
    rwa [Finsupp.mapDomain_apply (renLet_inj he), Finsupp.mapDomain_apply (renLet_inj he)] at h1
  · rintro ⟨d, hlt, hag⟩
    refine ⟨renLet e d, ?_, ?_⟩
    · rwa [Finsupp.mapDomain_apply (renLet_inj he), Finsupp.mapDomain_apply (renLet_inj he)]
    · intro c hc
      by_cases hpre : ∃ d' : Let, renLet e d' = c
      · rcases hpre with ⟨d', rfl⟩
        rw [Finsupp.mapDomain_apply (renLet_inj he), Finsupp.mapDomain_apply (renLet_inj he)]
        exact hag d' ((renLet_strictMono he).lt_iff_lt.mp hc)
      · have h0 : ∀ h : LFun, h.mapDomain (renLet e) c = 0 := fun h => by
          by_contra hne
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
            ⟨d', _, hd'⟩
          exact hpre ⟨d', hd'⟩
        rw [h0 g₁, h0 g₂]

/-- Pulling back a `LFun` whose support seeds lie in `Set.range e` along `renLet e`. -/
lemma exists_pullback_mapDomain {e : ℕ → ℕ} (he : StrictMono e) (g : LFun)
    (hsupp : ∀ c ∈ g.support, ∀ s : ℕ, c.1.1 = some s → s ∈ Set.range e) :
    ∃ g' : LFun, g'.mapDomain (renLet e) = g ∧
      (∀ c ∈ g'.support, renLet e c ∈ g.support) := by
  have hpre : ∀ c ∈ g.support, ∃ d : Let, renLet e d = c := by
    intro c hc
    rcases c with ⟨⟨_ | s, l⟩, hnf⟩
    · exact ⟨⟨(none, l), hnf⟩, rfl⟩
    · rcases hsupp ⟨(some s, l), hnf⟩ hc s rfl with ⟨k, hk⟩
      refine ⟨⟨(some k, l), ?_⟩, ?_⟩
      · simpa [nf] using hnf
      · apply Subtype.ext; simp [renLet, ren, hk]
  let inv : Let → Let := fun c =>
    if h : ∃ d : Let, renLet e d = c then h.choose else c
  let g' : LFun := g.mapDomain inv
  have hinv_left : ∀ d : Let, inv (renLet e d) = d := fun d => by
    have hex : ∃ d' : Let, renLet e d' = renLet e d := ⟨d, rfl⟩
    simp only [inv, hex, ↓reduceDIte]
    exact renLet_inj he hex.choose_spec
  have hinv_right : ∀ c ∈ g.support, renLet e (inv c) = c := fun c hc => by
    have hex := hpre c hc
    simp only [inv, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine ⟨g', ?_, ?_⟩
  · dsimp only [g']
    rw [← Finsupp.mapDomain_comp]
    have hcongr : g.mapDomain (renLet e ∘ inv) = g.mapDomain id := by
      simp only [Finsupp.mapDomain, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Function.comp_apply, id_eq, hinv_right a ha]
    rw [hcongr, Finsupp.mapDomain_id]
  · intro d hd
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hd) with ⟨c, hc, rfl⟩
    rwa [hinv_right c hc]

/-- Pulling back a `Cop` along a `StrictMono` seed embedding `e` preserves all `facts`
    and shrinks every coordinate. -/
theorem pullback_preserves_cop {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} (fs : List (Fx n × Bool)) {e : ℕ → ℕ} (he : StrictMono e)
    (f₀ f₁ : Fin n → LFun) (hmap : ∀ a, (f₁ a).mapDomain (renLet e) = f₀ a)
    (hcop : Cop r h fs (fun a => pt r h (ofFun (f₀ a)))) :
    Cop r h fs (fun a => pt r h (ofFun (f₁ a))) ∧
    ∀ a : Fin n, pt r h (ofFun (f₁ a)) ≤ pt r h (ofFun (f₀ a)) := by
  have hle : ∀ a, pt r h (ofFun (f₁ a)) ≤ pt r h (ofFun (f₀ a)) := fun a => by
    rw [← hmap a]; exact pt_ofFun_le_mapDomain r h he (f₁ a)
  refine ⟨?_, hle⟩
  intro fac hfac
  have horig := hcop fac hfac
  rcases fac with ⟨fx, b⟩
  cases fx with
  | base ft =>
    cases ft with
    | lt a c =>
      simp only [fholds, holds, pt_ofFun_lt_iff] at horig ⊢
      rw [← hmap a, ← hmap c, ltFun_mapDomain_iff he] at horig
      exact horig
    | sum a c d =>
      simp only [fholds, holds, iadd_pt_ofFun, pt_ofFun_eq_iff] at horig ⊢
      rw [← hmap a, ← hmap c, ← hmap d, mapDomain_addF he] at horig
      have hinj : Function.Injective (Finsupp.mapDomain (renLet e) : LFun → LFun) :=
        Finsupp.mapDomain_injective (renLet_inj he)
      rwa [hinj.eq_iff] at horig
    | closed a =>
      simp only [fholds, holds, closed_pt_ofFun_iff] at horig ⊢
      rw [← hmap a] at horig
      have hinj : Function.Injective (Finsupp.mapDomain (renLet e) : LFun → LFun) :=
        Finsupp.mapDomain_injective (renLet_inj he)
      have h0_iff : (f₁ a).mapDomain (renLet e) = 0 ↔ f₁ a = 0 := by
        rw [← Finsupp.mapDomain_zero (f := renLet e)]; exact hinj.eq_iff
      have h1_iff : (f₁ a).mapDomain (renLet e) = Finsupp.single letZero 1 ↔
          f₁ a = Finsupp.single letZero 1 := by
        have hz : renLet e letZero = letZero := rfl
        conv_lhs => rw [← hz, ← Finsupp.mapDomain_single]
        exact hinj.eq_iff
      have hs_iff : (∃ i, (f₁ a).mapDomain (renLet e) = Finsupp.single (letSeed i) 1) ↔
          (∃ i, f₁ a = Finsupp.single (letSeed i) 1) := by
        constructor
        · rintro ⟨i, hsing⟩
          have hmem : letSeed i ∈ ((f₁ a).mapDomain (renLet e)).support := by rw [hsing]; simp
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨d, _, hd⟩
          rcases d with ⟨⟨_ | j, l⟩, hnf⟩
          · exfalso; have := congrArg (fun x : Let => x.1.1) hd; simp [renLet, ren, letSeed] at this
          · have hl : l = [] := by
              have := congrArg (fun x : Let => x.1.2) hd; simpa [renLet, ren, letSeed] using this
            have hd_eq : (⟨(some j, l), hnf⟩ : Let) = letSeed j := by apply Subtype.ext; simp [letSeed, hl]
            rw [hd_eq] at hd
            refine ⟨j, hinj ?_⟩
            rw [Finsupp.mapDomain_single, hd]; exact hsing
        · rintro ⟨j, hsing⟩
          refine ⟨e j, ?_⟩
          rw [hsing, Finsupp.mapDomain_single]; rfl
      rwa [h0_iff, h1_iff, hs_iff] at horig
    | one a =>
      simp only [fholds, holds, one_pt_ofFun_iff] at horig ⊢
      rw [← hmap a] at horig
      have h0 : renLet e letZero = letZero := rfl
      have hiff : (f₁ a).mapDomain (renLet e) = Finsupp.single letZero 1 ↔
          f₁ a = Finsupp.single letZero 1 := by
        conv_lhs => rw [← h0, ← Finsupp.mapDomain_single]
        exact (Finsupp.mapDomain_injective (renLet_inj he)).eq_iff
      rwa [hiff] at horig
  | ind a =>
    simp only [fholds, ind_pt_ofFun_iff] at horig ⊢
    rw [← hmap a] at horig
    have hiff : (∃ c : Let, (f₁ a).mapDomain (renLet e) = Finsupp.single c 1) ↔
        (∃ c : Let, f₁ a = Finsupp.single c 1) := by
      constructor
      · rintro ⟨c, hsing⟩
        have hc_mem : c ∈ ((f₁ a).mapDomain (renLet e)).support := by rw [hsing]; simp
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hc_mem) with ⟨d, _, rfl⟩
        refine ⟨d, Finsupp.mapDomain_injective (renLet_inj he) ?_⟩
        rw [Finsupp.mapDomain_single]; exact hsing
      · rintro ⟨d, hsing⟩
        exact ⟨renLet e d, by rw [hsing, Finsupp.mapDomain_single]⟩
    rwa [hiff] at horig
  | mul j a c =>
    simp only [fholds, imul_pt_ofFun, pt_ofFun_eq_iff] at horig ⊢
    rw [← hmap a, ← hmap c, mapDomain_mulF he] at horig
    rwa [(Finsupp.mapDomain_injective (renLet_inj he)).eq_iff] at horig

/-- **Step 2 (Idle-orbit elimination and seed compression for 1-mover `PosOps` patterns)**:
    Given a `PosOps` pattern `P` with `P.movs = [l]` and a copy `f` with mover `σ`,
    returns a shrunken copy `f₁ ≤ f` with mover `σ₁` and exponent set `E` (`E.card ≤ N := n^2 + 2n`)
    where EITHER:
    - (Fixed case) every seed in `f₁` is `< N` (and `σ₁ = id`), OR
    - (Moving case) there is a first non-fixed seed `f_start ≤ N` such that `∀ s < f_start, σ₁ s = s`,
      `∀ s ≥ f_start, s < σ₁ s`, and the domain widths `w k = σ₁^[k+1] f_start - σ₁^[k] f_start`
      satisfy `1 ≤ w k ≤ N` and `w k ≤ w (k + 1)` for all `k : ℕ`. -/
theorem oneMover_step2 {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} {P : JPat n} (hpos : PosOps P) (l : List (Fin n × Fin n × Bool)) (hmovs : P.movs = [l])
    (f : Fin n → LFun) (hcop : Cop r h P.facts (fun a => pt r h (ofFun (f a))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hmov : ∀ q ∈ l, (f q.1).mapDomain (renLet σ) = f q.2.1) :
    ∃ (f₁ : Fin n → LFun) (σ₁ : ℕ → ℕ) (hσ₁ : StrictMono σ₁) (E : Finset (List ℕ)),
      E.card ≤ n * n + 2 * n ∧
      (∀ a : Fin n, ∀ c ∈ (f₁ a).support, c.1.2 ∈ E) ∧
      Cop r h P.facts (fun a => pt r h (ofFun (f₁ a))) ∧
      (∀ q ∈ l, (f₁ q.1).mapDomain (renLet σ₁) = f₁ q.2.1) ∧
      (∀ a : Fin n, pt r h (ofFun (f₁ a)) ≤ pt r h (ofFun (f a))) ∧
      ((∀ a : Fin n, ∀ c ∈ (f₁ a).support, ∀ s : ℕ, c.1.1 = some s → s < n * n + 2 * n) ∨
       ∃ f_start : ℕ,
         f_start ≤ n * n + 2 * n ∧
         (∀ s < f_start, σ₁ s = s) ∧
         (∀ s ≥ f_start, s < σ₁ s) ∧
         (∀ k : ℕ, 1 ≤ σ₁^[k + 1] f_start - σ₁^[k] f_start ∧
           σ₁^[k + 1] f_start - σ₁^[k] f_start ≤ n * n + 2 * n) ∧
         (∀ k : ℕ, σ₁^[k + 1] f_start - σ₁^[k] f_start ≤ σ₁^[k + 2] f_start - σ₁^[k + 1] f_start)) := by
  let S := specialLetters f
  have hS_card : S.card ≤ n * n + 2 * n := specialLetters_card_le f
  let S_seeds : Finset ℕ := S.biUnion (fun c => c.1.1.toFinset)
  let E : Finset (List ℕ) := S.image (fun c => c.1.2)
  have hE_card : E.card ≤ n * n + 2 * n := le_trans Finset.card_image_le hS_card
  have hSs_card : S_seeds.card ≤ n * n + 2 * n := by
    calc S_seeds.card
        ≤ ∑ c ∈ S, c.1.1.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 1 := Finset.sum_le_sum fun c _ => by cases c.1.1 <;> simp
      _ = S.card := by simp
      _ ≤ n * n + 2 * n := hS_card
  -- Step 2a: restrict to σ-orbits of S
  let K : Set Let := { c : Let | ∃ s ∈ S, ∃ k : ℕ, (renLet σ)^[k] c = s ∨ (renLet σ)^[k] s = c }
  have hSK : (S : Set Let) ⊆ K := fun c hc => ⟨c, hc, 0, Or.inl rfl⟩
  have hK_inv : ∀ c : Let, renLet σ c ∈ K ↔ c ∈ K := by
    intro c
    constructor
    · rintro ⟨s, hs, k, h1 | h2⟩
      · exact ⟨s, hs, k + 1, Or.inl (by rw [Function.iterate_succ_apply]; exact h1)⟩
      · cases k with
        | zero => exact ⟨s, hs, 1, Or.inl (by simpa using h2.symm)⟩
        | succ k' =>
          rw [Function.iterate_succ_apply'] at h2
          exact ⟨s, hs, k', Or.inr (renLet_inj hσ h2)⟩
    · rintro ⟨s, hs, k, h1 | h2⟩
      · cases k with
        | zero =>
          simp only [Function.iterate_zero_apply] at h1
          subst h1; exact ⟨c, hs, 1, Or.inr rfl⟩
        | succ k' =>
          rw [Function.iterate_succ_apply] at h1
          exact ⟨s, hs, k', Or.inl h1⟩
      · exact ⟨s, hs, k + 1, Or.inr (by rw [Function.iterate_succ_apply', h2])⟩
  let f₀ : Fin n → LFun := fun a => restrictF K (f a)
  rcases restrictF_preserves_cop r h hpos f K hSK hcop with ⟨hcop₀, hle₀⟩
  have hmov₀ : ∀ q ∈ l, (f₀ q.1).mapDomain (renLet σ) = f₀ q.2.1 := fun q hq => by
    dsimp only [f₀]
    rw [restrictF_mapDomain_of_invariant hσ hK_inv, hmov q hq]
  have hren_iter_exp : ∀ k (c : Let), ((renLet σ)^[k] c).1.2 = c.1.2 := by
    intro k; induction k with
    | zero => intro c; rfl
    | succ k ih => intro c; rw [Function.iterate_succ_apply']; exact ih c
  have hren_iter_seed : ∀ k (c : Let), ((renLet σ)^[k] c).1.1 = c.1.1.map (σ^[k]) := by
    intro k; induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [Function.iterate_succ_apply']
      change (((renLet σ)^[k] c).1.1).map σ = c.1.1.map (σ^[k + 1])
      rw [ih, Option.map_map]
      congr 1; funext x; exact (Function.iterate_succ_apply' σ k x).symm
  let U : Set ℕ := { i : ℕ | ∃ s ∈ S_seeds, ∃ k : ℕ, σ^[k] i = s ∨ σ^[k] s = i }
  have hf₀_exp : ∀ a, ∀ c ∈ (f₀ a).support, c.1.2 ∈ E := by
    intro a c hc
    have hcK : c ∈ K := by
      by_contra hnot
      have h0 : f₀ a c = 0 := by simp [f₀, restrictF_apply, hnot]
      exact Finsupp.mem_support_iff.mp hc h0
    rcases hcK with ⟨s, hs, k, h1 | h2⟩
    · refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      rw [← h1, hren_iter_exp]
    · refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      rw [← h2, hren_iter_exp]
  have hf₀_seed : ∀ a, ∀ c ∈ (f₀ a).support, ∀ i : ℕ, c.1.1 = some i → i ∈ U := by
    intro a c hc i hi
    have hcK : c ∈ K := by
      by_contra hnot
      have h0 : f₀ a c = 0 := by simp [f₀, restrictF_apply, hnot]
      exact Finsupp.mem_support_iff.mp hc h0
    rcases hcK with ⟨s, hs, k, h1 | h2⟩
    · have hs1 : s.1.1 = some (σ^[k] i) := by
        rw [← h1, hren_iter_seed, hi]; rfl
      have hsmem : σ^[k] i ∈ S_seeds := by
        simp only [S_seeds, Finset.mem_biUnion]
        exact ⟨s, hs, by simp [hs1]⟩
      exact ⟨σ^[k] i, hsmem, k, Or.inl rfl⟩
    · cases hs1 : s.1.1 with
      | none =>
        have : c.1.1 = none := by rw [← h2, hren_iter_seed, hs1]; rfl
        rw [hi] at this; cases this
      | some j =>
        have hsmem : j ∈ S_seeds := by
          simp only [S_seeds, Finset.mem_biUnion]
          exact ⟨s, hs, by simp [hs1]⟩
        have heq : σ^[k] j = i := by
          have : c.1.1 = some (σ^[k] j) := by rw [← h2, hren_iter_seed, hs1]; rfl
          rw [hi] at this; exact Option.some.inj this.symm
        exact ⟨j, hsmem, k, Or.inr heq⟩
  -- Step 2b: Case split on whether all seeds in `S_seeds` are fixed by `σ`
  by_cases hfix : ∀ s ∈ S_seeds, σ s = s
  · -- Case A: all `s ∈ S_seeds` are fixed by `σ`, so `U ⊆ S_seeds`
    have hU_sub : ∀ i ∈ U, i ∈ S_seeds := by
      intro i hi
      rcases hi with ⟨s, hs, k, h1 | h2⟩
      · have hfix_k : ∀ m, σ^[m] s = s := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, hfix s hs]
        have hinj : Function.Injective (σ^[k]) := hσ.injective.iterate k
        have : i = s := hinj (h1.trans (hfix_k k).symm)
        rwa [this]
      · have hfix_k : ∀ m, σ^[m] s = s := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, hfix s hs]
        rw [hfix_k k] at h2; rwa [← h2]
    let m_s := S_seeds.card
    let emb0 := S_seeds.orderEmbOfFin rfl
    let base := if hne : S_seeds.Nonempty then S_seeds.max' hne + 1 else 0
    let e : ℕ → ℕ := fun k => if hk : k < m_s then emb0 ⟨k, hk⟩ else base + (k - m_s)
    have he : StrictMono e := by
      intro a b hab
      dsimp only [e]
      split_ifs with ha hb hb
      · exact emb0.strictMono (show (⟨a, ha⟩ : Fin m_s) < ⟨b, hb⟩ from hab)
      · have hmem : (emb0 ⟨a, ha⟩ : ℕ) ∈ S_seeds := Finset.orderEmbOfFin_mem S_seeds rfl ⟨a, ha⟩
        have hne : S_seeds.Nonempty := ⟨_, hmem⟩
        have hle : (emb0 ⟨a, ha⟩ : ℕ) ≤ S_seeds.max' hne := Finset.le_max' _ _ hmem
        simp only [base, hne, ↓reduceDIte]; omega
      · omega
      · omega
    have hrange : ∀ i ∈ S_seeds, ∃ k < m_s, e k = i := by
      intro i hi
      have hmem : i ∈ Set.range emb0 := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      rcases hmem with ⟨k, hk⟩
      have hk2 : k.1 < m_s := k.2
      exact ⟨k.1, hk2, by simp [e, hk2, hk]⟩
    have hex_pb : ∀ a : Fin n, ∃ g' : LFun, g'.mapDomain (renLet e) = f₀ a ∧
        (∀ c ∈ g'.support, renLet e c ∈ (f₀ a).support) := fun a =>
      exists_pullback_mapDomain he (f₀ a) fun c hc i hi => by
        rcases hrange i (hU_sub i (hf₀_seed a c hc i hi)) with ⟨k, _, hk⟩
        exact ⟨k, hk⟩
    choose f₁ hf₁_map hf₁_supp using hex_pb
    rcases pullback_preserves_cop r h P.facts he f₀ f₁ hf₁_map hcop₀ with ⟨hcop₁, hle₁⟩
    refine ⟨f₁, id, strictMono_id, E, hE_card, ?_, hcop₁, ?_, ?_, Or.inl ?_⟩
    · intro a c hc
      have := hf₀_exp a (renLet e c) (hf₁_supp a c hc)
      simpa [renLet, ren] using this
    · intro q hq
      apply Finsupp.mapDomain_injective (renLet_inj he)
      have hren_id : renLet id = id := by funext c; apply Subtype.ext; rcases c with ⟨⟨_ | s, l⟩, _⟩ <;> rfl
      rw [hren_id, Finsupp.mapDomain_id, hf₁_map q.1, hf₁_map q.2.1, ← hmov₀ q hq]
      -- On `f₀ q.1`, every seed is in `S_seeds`, hence fixed by `σ`!
      symm
      ext c
      by_cases hc : c ∈ (f₀ q.1).support
      · have hfix_c : renLet σ c = c := by
          apply Subtype.ext
          rcases c with ⟨⟨_ | s, l⟩, hnf⟩
          · rfl
          · have hs := hU_sub s (hf₀_seed q.1 ⟨(some s, l), hnf⟩ hc s rfl)
            simp [renLet, ren, hfix s hs]
        conv_lhs => rw [← hfix_c]
        exact Finsupp.mapDomain_apply (renLet_inj hσ) (f₀ q.1) c
      · have h0 : f₀ q.1 c = 0 := Finsupp.notMem_support_iff.mp hc
        rw [h0]
        by_contra hne
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
          ⟨d, hd, hdc⟩
        have hfix_d : renLet σ d = d := by
          apply Subtype.ext
          rcases d with ⟨⟨_ | s, l⟩, hnf⟩
          · rfl
          · have hs := hU_sub s (hf₀_seed q.1 ⟨(some s, l), hnf⟩ hd s rfl)
            simp [renLet, ren, hfix s hs]
        rw [hfix_d] at hdc; subst hdc; exact hc hd
    · intro a; exact le_trans (hle₁ a) (hle₀ a)
    · intro a c hc s hs
      have hmem := hf₁_supp a c hc
      have hs_mem : e s ∈ S_seeds := hU_sub (e s) (hf₀_seed a (renLet e c) hmem (e s) (by simp [renLet, ren, hs]))
      rcases hrange (e s) hs_mem with ⟨k, hk, hke⟩
      have hsk : s = k := he.injective hke.symm
      rw [hsk]; exact lt_of_lt_of_le hk hSs_card
  · -- Case B: `∃ s ∈ S_seeds, s < σ s`, so `U` is infinite!
    push Not at hfix
    rcases hfix with ⟨s₀, hs₀, hne_s₀⟩
    have hlt_s₀ : s₀ < σ s₀ := lt_of_le_of_ne (hσ.id_le s₀) hne_s₀.symm
    have hσ_iter_strict : StrictMono (fun k => σ^[k] s₀) := by
      apply strictMono_nat_of_lt_succ
      intro k
      induction k with
      | zero => exact hlt_s₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hσ ih
    have hU_inf : Set.Infinite U := by
      apply (Set.infinite_range_of_injective hσ_iter_strict.injective).mono
      rintro _ ⟨k, rfl⟩
      exact ⟨s₀, hs₀, k, Or.inr rfl⟩
    let e : ℕ → ℕ := Nat.nth (· ∈ U)
    have he : StrictMono e := Nat.nth_strictMono hU_inf
    have he_mem : ∀ k, e k ∈ U := fun k => Nat.nth_mem_of_infinite hU_inf k
    have he_range : Set.range e = U := Nat.range_nth_of_infinite hU_inf
    have hU_inv : ∀ i, σ i ∈ U ↔ i ∈ U := by
      intro i
      constructor
      · rintro ⟨s, hs, k, h1 | h2⟩
        · exact ⟨s, hs, k + 1, Or.inl (by rw [Function.iterate_succ_apply]; exact h1)⟩
        · cases k with
          | zero => exact ⟨s, hs, 1, Or.inl (by simpa using h2.symm)⟩
          | succ k' =>
            rw [Function.iterate_succ_apply'] at h2
            exact ⟨s, hs, k', Or.inr (hσ.injective h2)⟩
      · rintro ⟨s, hs, k, h1 | h2⟩
        · cases k with
          | zero => simp only [Function.iterate_zero_apply] at h1; subst h1; exact ⟨i, hs, 1, Or.inr rfl⟩
          | succ k' => rw [Function.iterate_succ_apply] at h1; exact ⟨s, hs, k', Or.inl h1⟩
        · exact ⟨s, hs, k + 1, Or.inr (by rw [Function.iterate_succ_apply', h2])⟩
    let inv_e : ℕ → ℕ := Nat.count (· ∈ U)
    have hinv_e_left : ∀ k, inv_e (e k) = k := fun k => Nat.count_nth_of_infinite hU_inf k
    have he_inv_right : ∀ i ∈ U, e (inv_e i) = i := fun i hi => Nat.nth_count hi
    let σ₁ : ℕ → ℕ := fun k => inv_e (σ (e k))
    have hconj : ∀ k, e (σ₁ k) = σ (e k) := fun k =>
      he_inv_right (σ (e k)) ((hU_inv (e k)).mpr (he_mem k))
    have hσ₁ : StrictMono σ₁ := by
      intro a b hab
      apply he.lt_iff_lt.mp
      rw [hconj a, hconj b]
      exact hσ (he hab)
    have hconj_iter : ∀ m k, e (σ₁^[m] k) = σ^[m] (e k) := by
      intro m; induction m with
      | zero => intro k; rfl
      | succ m ih =>
        intro k
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
    have hex_pb : ∀ a : Fin n, ∃ g' : LFun, g'.mapDomain (renLet e) = f₀ a ∧
        (∀ c ∈ g'.support, renLet e c ∈ (f₀ a).support) := fun a =>
      exists_pullback_mapDomain he (f₀ a) fun c hc i hi => by
        rw [he_range]; exact hf₀_seed a c hc i hi
    choose f₁ hf₁_map hf₁_supp using hex_pb
    rcases pullback_preserves_cop r h P.facts he f₀ f₁ hf₁_map hcop₀ with ⟨hcop₁, hle₁⟩
    -- Pull back `S_seeds` to `S₁`
    let S₁ : Finset ℕ := S_seeds.image inv_e
    have hS₁_card : S₁.card ≤ n * n + 2 * n := le_trans Finset.card_image_le hSs_card
    have h_all_orbit : ∀ x : ℕ, ∃ s ∈ S₁, ∃ k : ℕ, σ₁^[k] x = s ∨ σ₁^[k] s = x := by
      intro x
      rcases he_mem x with ⟨s, hs, k, h1 | h2⟩
      · refine ⟨inv_e s, Finset.mem_image_of_mem inv_e hs, k, Or.inl ?_⟩
        apply he.injective
        rw [hconj_iter, he_inv_right s ⟨s, hs, 0, Or.inl rfl⟩, h1]
      · refine ⟨inv_e s, Finset.mem_image_of_mem inv_e hs, k, Or.inr ?_⟩
        apply he.injective
        rw [hconj_iter, he_inv_right s ⟨s, hs, 0, Or.inl rfl⟩, h2]
    have hex_move : ∃ x : ℕ, x < σ₁ x := by
      refine ⟨inv_e s₀, ?_⟩
      apply he.lt_iff_lt.mp
      rw [hconj, he_inv_right s₀ ⟨s₀, hs₀, 0, Or.inl rfl⟩]
      exact hlt_s₀
    let f_start := Nat.find hex_move
    have hf_move : f_start < σ₁ f_start := Nat.find_spec hex_move
    have hf_below : ∀ s < f_start, σ₁ s = s := fun s hs =>
      le_antisymm (not_lt.mp (Nat.find_min hex_move hs)) (hσ₁.id_le s)
    have hf_above : ∀ s ≥ f_start, s < σ₁ s := by
      intro s hs
      by_contra hnot
      have hfix_s : σ₁ s = s := le_antisymm (not_lt.mp hnot) (hσ₁.id_le s)
      -- If `σ₁ s = s`, then `σ₁` maps `[0, s]` strictly monotonically into `[0, s]`, so `σ₁ x = x` for all `x ≤ s`!
      have hle_all : ∀ k, k ≤ s → σ₁ (s - k) = s - k := by
        intro k
        induction k with
        | zero => intro _; simpa using hfix_s
        | succ k ih =>
          intro hk
          have h1 : σ₁ (s - (k + 1)) < σ₁ (s - k) := hσ₁ (by omega)
          have h2 : s - (k + 1) ≤ σ₁ (s - (k + 1)) := hσ₁.id_le _
          rw [ih (by omega)] at h1
          omega
      have := hle_all (s - f_start) (Nat.sub_le s f_start)
      rw [Nat.sub_sub_self hs] at this
      omega
    have hf_start_le : f_start ≤ n * n + 2 * n := by
      have hsub : Finset.range f_start ⊆ S₁ := by
        intro x hx
        have hlt : x < f_start := Finset.mem_range.mp hx
        have hfix_k : ∀ m, σ₁^[m] x = x := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, hf_below x hlt]
        rcases h_all_orbit x with ⟨s, hs, k, h1 | h2⟩
        · rw [hfix_k k] at h1; rwa [h1]
        · have : s = x := (hσ₁.injective.iterate k) (h2.trans (hfix_k k).symm)
          rwa [← this]
      calc f_start = (Finset.range f_start).card := (Finset.card_range f_start).symm
        _ ≤ S₁.card := Finset.card_le_card hsub
        _ ≤ n * n + 2 * n := hS₁_card
    have hdom_mono : ∀ k : ℕ, f_start ≤ σ₁^[k] f_start := by
      intro k; induction k with
      | zero => exact le_refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact le_trans ih (hσ₁.id_le _)
    have hdom_strict : StrictMono (fun k => σ₁^[k] f_start) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [Function.iterate_succ_apply']
      exact hf_above _ (hdom_mono k)
    have hwidth_le : ∀ k : ℕ, σ₁^[k + 1] f_start - σ₁^[k] f_start ≤ n * n + 2 * n := by
      intro k
      let Dk := Finset.Ico (σ₁^[k] f_start) (σ₁^[k + 1] f_start)
      -- Each `x ∈ Dk` lies in the `σ₁`-orbit of some `s ∈ S₁`; two distinct `x, y ∈ Dk` cannot share an orbit!
      have hpick : ∀ x ∈ Dk, ∃ s ∈ S₁, ∃ m : ℕ, σ₁^[m] x = s ∨ σ₁^[m] s = x :=
        fun x _ => h_all_orbit x
      let rep : ℕ → ℕ := fun x => (h_all_orbit x).choose
      have hrep_mem : ∀ x ∈ Dk, rep x ∈ S₁ := fun x _ => (h_all_orbit x).choose_spec.1
      have hrep_inj : Set.InjOn rep (Dk : Set ℕ) := by
        intro x hx y hy hxy
        have hx' := Finset.mem_Ico.mp hx
        have hy' := Finset.mem_Ico.mp hy
        dsimp only [rep] at hxy
        have hle_iter : ∀ d u : ℕ, u ≤ σ₁^[d] u := by
          intro d; induction d with
          | zero => intro u; exact le_refl _
          | succ d ih => intro u; rw [Function.iterate_succ_apply']; exact le_trans (ih u) (hσ₁.id_le _)
        have hsame : ∃ a b : ℕ, σ₁^[a] x = σ₁^[b] y := by
          rcases (h_all_orbit x).choose_spec.2 with ⟨mx, hx1 | hx2⟩ <;>
          rcases (h_all_orbit y).choose_spec.2 with ⟨my, hy1 | hy2⟩
          · exact ⟨mx, my, hx1.trans (hxy.trans hy1.symm)⟩
          · exact ⟨my + mx, 0, by rw [Function.iterate_add_apply, hx1, hxy, hy2]; rfl⟩
          · exact ⟨0, mx + my, by rw [Function.iterate_add_apply, hy1, ← hxy, hx2]; rfl⟩
          · by_cases hle : mx ≤ my
            · exact ⟨my - mx, 0, by rw [← hx2, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hxy, hy2]; rfl⟩
            · exact ⟨0, mx - my, by rw [← hy2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_not_ge hle), ← hxy, hx2]; rfl⟩
        rcases hsame with ⟨a, b, hab⟩
        have hno_step : ∀ u v : ℕ, σ₁^[k] f_start ≤ u → u < σ₁^[k + 1] f_start →
            σ₁^[k] f_start ≤ v → v < σ₁^[k + 1] f_start →
            ∀ d : ℕ, σ₁^[d] u = v → u = v := by
          intro u v hu1 hu2 hv1 hv2 d hd
          cases d with
          | zero => simpa using hd
          | succ d' =>
            have hge : σ₁^[k + 1] f_start ≤ σ₁^[d' + 1] u := by
              have h1 : σ₁^[k + 1] f_start ≤ σ₁ u := by
                rw [Function.iterate_succ_apply']; exact hσ₁.monotone hu1
              have h2 : σ₁ u ≤ σ₁^[d' + 1] u := by
                rw [Function.iterate_succ_apply]
                exact hle_iter d' (σ₁ u)
              exact le_trans h1 h2
            rw [hd] at hge; omega
        by_cases hle : a ≤ b
        · have h1 : σ₁^[a] (σ₁^[b - a] y) = σ₁^[a] x := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]; exact hab.symm
          have h2 : σ₁^[b - a] y = x := (hσ₁.injective.iterate a) h1
          exact (hno_step y x hy'.1 hy'.2 hx'.1 hx'.2 (b - a) h2).symm
        · have h1 : σ₁^[b] (σ₁^[a - b] x) = σ₁^[b] y := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_not_ge hle)]; exact hab
          have h2 : σ₁^[a - b] x = y := (hσ₁.injective.iterate b) h1
          exact hno_step x y hx'.1 hx'.2 hy'.1 hy'.2 (a - b) h2
      calc σ₁^[k + 1] f_start - σ₁^[k] f_start = Dk.card := (Nat.card_Ico _ _).symm
        _ = (Dk.image rep).card := (Finset.card_image_of_injOn hrep_inj).symm
        _ ≤ S₁.card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_mem)
        _ ≤ n * n + 2 * n := hS₁_card
    have hwidth_mono : ∀ k : ℕ, σ₁^[k + 1] f_start - σ₁^[k] f_start ≤
        σ₁^[k + 2] f_start - σ₁^[k + 1] f_start := by
      intro k
      have hgap : ∀ d a : ℕ, σ₁ a + d ≤ σ₁ (a + d) := by
        intro d; induction d with
        | zero => intro a; simp
        | succ d ih =>
          intro a
          have h1 : σ₁ (a + d) < σ₁ (a + (d + 1)) := hσ₁ (by omega)
          have h2 := ih a; omega
      have h1 := hgap (σ₁^[k + 1] f_start - σ₁^[k] f_start) (σ₁^[k] f_start)
      have hle : σ₁^[k] f_start ≤ σ₁^[k + 1] f_start := le_of_lt (hdom_strict (Nat.lt_succ_self k))
      rw [Nat.add_sub_of_le hle] at h1
      have ha1 : σ₁ (σ₁^[k] f_start) = σ₁^[k + 1] f_start := (Function.iterate_succ_apply' _ _ _).symm
      have ha2 : σ₁ (σ₁^[k + 1] f_start) = σ₁^[k + 2] f_start := (Function.iterate_succ_apply' _ _ _).symm
      rw [ha1, ha2] at h1
      omega
    refine ⟨f₁, σ₁, hσ₁, E, hE_card, ?_, hcop₁, ?_, ?_, Or.inr ⟨f_start, hf_start_le, hf_below, hf_above, ?_, hwidth_mono⟩⟩
    · intro a c hc
      have := hf₀_exp a (renLet e c) (hf₁_supp a c hc)
      simpa [renLet, ren] using this
    · intro q hq
      apply Finsupp.mapDomain_injective (renLet_inj he)
      rw [← Finsupp.mapDomain_comp, hf₁_map q.2.1, ← hmov₀ q hq, ← hf₁_map q.1, ← Finsupp.mapDomain_comp]
      congr 1; funext c
      apply Subtype.ext
      rcases c with ⟨⟨_ | s, l'⟩, _⟩
      · rfl
      · simp [Function.comp_apply, renLet, ren, hconj s]
    · intro a; exact le_trans (hle₁ a) (hle₀ a)
    · intro k
      have hlt : σ₁^[k] f_start < σ₁^[k + 1] f_start := hdom_strict (Nat.lt_succ_self k)
      exact ⟨by omega, hwidth_le k⟩

/-! ### Part 4C: Step 3 — Quiet-run shortening, bounded-seed theorem, and minimal-copy corollary -/

/-- Within-column partition relation on a seed window `[L_lo, L_end)`:
    records all coordinates that vanish throughout the window and all pairs of coordinates
    that are identically equal throughout the window. -/
noncomputable def withinRel {n : ℕ} (f : Fin n → LFun) (L_lo L_end : ℕ) : PartRel n :=
  fun x y =>
    match x, y with
    | none, some (Sum.inl a) =>
      decide (∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_end → f a c = 0)
    | some (Sum.inl a), some (Sum.inl b) =>
      decide (∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_end → f a c = f b c)
    | _, _ => false

/-- Cross-column mover relation for a positive mover list `l`. -/
def movRel {n : ℕ} (l : List (Fin n × Fin n × Bool)) : PartRel n :=
  fun x y =>
    match x, y with
    | some (Sum.inl a), some (Sum.inr b) => decide ((a, b, true) ∈ l)
    | _, _ => false

/-- Combined one-step partition relation across adjacent domains in a quiet run. -/
noncomputable def stepRel {n : ℕ} (f : Fin n → LFun) (l : List (Fin n × Fin n × Bool))
    (L_lo L_end : ℕ) : PartRel n :=
  fun x y => withinRel f L_lo L_end x y || movRel l x y

lemma strictMono_shift_on_equal_width {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {a b d : ℕ} (ha : σ a = b) (had : σ (a + d) = b + d) :
    ∀ t < d, σ (a + t) = b + t := by
  have hgap : ∀ k x : ℕ, σ x + k ≤ σ (x + k) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : σ (x + k) < σ (x + (k + 1)) := hσ (by omega)
      have h2 := ih x; omega
  intro t ht
  have hlo : b + t ≤ σ (a + t) := by rw [← ha]; exact hgap t a
  have hhi : σ (a + t) + (d - t) ≤ b + d := by
    rw [← had]
    have := hgap (d - t) (a + t)
    rwa [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt ht)] at this
  omega

/-- A letter with seed `none` or `some s` (`s < L_lo`) is strictly less than every letter with seed `≥ L_lo`. -/
lemma lt_of_seed_lt {c₁ c₂ : Let} {L_lo s₂ : ℕ}
    (h1 : match c₁.1.1 with | none => True | some s₁ => s₁ < L_lo)
    (h2 : c₂.1.1 = some s₂) (hs₂ : L_lo ≤ s₂) : c₁ < c₂ := by
  change nlt c₁.1 c₂.1 = true
  rcases c₁ with ⟨⟨_ | s₁, l₁⟩, _⟩
  · rcases c₂ with ⟨⟨_ | s₂', l₂⟩, _⟩
    · simp at h2
    · simp [nlt]
  · rcases c₂ with ⟨⟨_ | s₂', l₂⟩, _⟩
    · simp at h2
    · simp only [Option.some.injEq] at h2
      subst h2
      simp [nlt, lt_of_lt_of_le h1 hs₂]

lemma nf_withSeed (s : Option ℕ) {c : Nm ℕ} (hc : nf c = c) : nf (s, c.2) = (s, c.2) := by
  rcases c with ⟨_, l⟩
  simp only [nf, Prod.mk.injEq] at hc ⊢
  exact ⟨trivial, hc.2⟩

/-- Replace the seed component of a normalized letter while preserving its exponent list. -/
def withSeed (s : Option ℕ) (c : Let) : Let :=
  ⟨(s, c.1.2), nf_withSeed s c.2⟩

/-- Shifting a letter's seed by `+ Δ`. -/
def shiftUpLet (Δ : ℕ) (c : Let) : Let :=
  withSeed (c.1.1.map (· + Δ)) c

/-- Shifting a letter's seed by `- Δ`. -/
def shiftDownLet (Δ : ℕ) (c : Let) : Let :=
  withSeed (c.1.1.map (· - Δ)) c

lemma shiftUpLet_lt_iff {Δ : ℕ} {c₁ c₂ : Let} {s₁ s₂ : ℕ}
    (h1 : c₁.1.1 = some s₁) (h2 : c₂.1.1 = some s₂) :
    shiftUpLet Δ c₁ < shiftUpLet Δ c₂ ↔ c₁ < c₂ := by
  rcases c₁ with ⟨⟨_ | u₁, l₁⟩, _⟩
  · simp at h1
  · rcases c₂ with ⟨⟨_ | u₂, l₂⟩, _⟩
    · simp at h2
    · change nlt (some (u₁ + Δ), l₁) (some (u₂ + Δ), l₂) = true ↔
             nlt (some u₁, l₁) (some u₂, l₂) = true
      simp [nlt]

lemma shiftDownLet_shiftUpLet {Δ : ℕ} (c : Let) : shiftDownLet Δ (shiftUpLet Δ c) = c := by
  apply Subtype.ext
  rcases c with ⟨⟨_ | s, l⟩, _⟩ <;> simp [shiftDownLet, shiftUpLet, withSeed]

lemma shiftUpLet_shiftDownLet {Δ : ℕ} {c : Let} {s : ℕ} (hs : c.1.1 = some s) (hle : Δ ≤ s) :
    shiftUpLet Δ (shiftDownLet Δ c) = c := by
  apply Subtype.ext
  rcases c with ⟨⟨_ | u, l⟩, _⟩
  · simp at hs
  · simp only [Option.some.injEq] at hs; subst hs
    simp [shiftUpLet, shiftDownLet, withSeed, Nat.sub_add_cancel hle]

lemma mjLet_seed (j : ℕ) (c : Let) : (mjLet j c).1.1 = c.1.1 := by
  rcases c with ⟨⟨_ | s, l⟩, _⟩ <;> simp [mjLet, mj, nf]

lemma mjLet_shiftDownLet (Δ j : ℕ) (c : Let) :
    mjLet j (shiftDownLet Δ c) = shiftDownLet Δ (mjLet j c) := by
  apply Subtype.ext
  rcases c with ⟨⟨_ | s, l⟩, _⟩ <;> simp [mjLet, mj, nf, shiftDownLet, withSeed]




/-- **Step 3 (single shortening step on a quiet run)**:
    Given a quiet run `p, ..., p + M + 1` (`M = partRelBound n`) of equal width `d ≥ 1`
    containing no seeds of `specialLetters f`, shorten the run using `partRel_shorten`
    to obtain `f' ≤ f`, `σ'`, and `K_max' < K_max` preserving all Step 2 invariants,
    `Cop`, and the positive mover `l`. -/
lemma oneMover_quiet_run_shorten {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n N : ℕ} {P : JPat n} (hpos : PosOps P) (l : List (Fin n × Fin n × Bool))
    (hl_pos : ∀ q ∈ l, q.2.2 = true)
    (f : Fin n → LFun) (σ : ℕ → ℕ) (hσ : StrictMono σ) (E : Finset (List ℕ))
    (hf_exp : ∀ a : Fin n, ∀ c ∈ (f a).support, c.1.2 ∈ E)
    (hcop : Cop r h P.facts (fun a => pt r h (ofFun (f a))))
    (hmov : ∀ q ∈ l, (f q.1).mapDomain (renLet σ) = f q.2.1)
    (f_start : ℕ)
    (hf_below : ∀ s < f_start, σ s = s)
    (hf_above : ∀ s ≥ f_start, s < σ s)
    (hw_bounds : ∀ k : ℕ, 1 ≤ σ^[k + 1] f_start - σ^[k] f_start ∧
      σ^[k + 1] f_start - σ^[k] f_start ≤ N)
    (hw_mono : ∀ k : ℕ, σ^[k + 1] f_start - σ^[k] f_start ≤
      σ^[k + 2] f_start - σ^[k + 1] f_start)
    (K_max : ℕ)
    (hK_bound : ∀ a : Fin n, ∀ c ∈ (f a).support, ∀ s : ℕ, c.1.1 = some s → s < σ^[K_max] f_start)
    (p d : ℕ) (hp1 : 1 ≤ p) (hpK : p + (partRelBound n + 2) ≤ K_max) (hd_pos : 1 ≤ d)
    (hdom_eq : ∀ j ≤ partRelBound n + 2, σ^[p + j] f_start = σ^[p] f_start + j * d)
    (hno_spec : ∀ c ∈ specialLetters f, ∀ s : ℕ, c.1.1 = some s →
      ¬ (σ^[p] f_start ≤ s ∧ s < σ^[p] f_start + (partRelBound n + 2) * d)) :
    ∃ (f' : Fin n → LFun) (σ' : ℕ → ℕ) (hσ' : StrictMono σ') (K_max' : ℕ),
      K_max' < K_max ∧
      (∀ a : Fin n, ∀ c ∈ (f' a).support, c.1.2 ∈ E) ∧
      Cop r h P.facts (fun a => pt r h (ofFun (f' a))) ∧
      (∀ q ∈ l, (f' q.1).mapDomain (renLet σ') = f' q.2.1) ∧
      (∀ a : Fin n, pt r h (ofFun (f' a)) ≤ pt r h (ofFun (f a))) ∧
      (∀ s < f_start, σ' s = s) ∧
      (∀ s ≥ f_start, s < σ' s) ∧
      (∀ k : ℕ, 1 ≤ σ'^[k + 1] f_start - σ'^[k] f_start ∧
        σ'^[k + 1] f_start - σ'^[k] f_start ≤ N) ∧
      (∀ k : ℕ, σ'^[k + 1] f_start - σ'^[k] f_start ≤
        σ'^[k + 2] f_start - σ'^[k + 1] f_start) ∧
      (∀ a : Fin n, ∀ c ∈ (f' a).support, ∀ s : ℕ, c.1.1 = some s → s < σ'^[K_max'] f_start) := by
  let M := partRelBound n
  let L_lo := σ^[p] f_start
  let L_hi := L_lo + (M + 1) * d
  let L_end := L_lo + (M + 2) * d
  -- Basic domain monotonicity for `σ`
  have hdom_strict : StrictMono (fun k => σ^[k] f_start) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h1 := (hw_bounds k).1
    omega
  have hf_le_Llo : f_start ≤ L_lo := by
    have : σ^[0] f_start ≤ σ^[p] f_start := hdom_strict.monotone (Nat.zero_le p)
    simpa using this
  -- `σ` is an exact `+ d` shift on `[L_lo, L_hi)` (covering steps `j = 0, ..., M`)
  have hσ_shift : ∀ j ≤ M, ∀ t < d,
      σ (L_lo + j * d + t) = L_lo + (j + 1) * d + t := by
    intro j hj t ht
    have ha : σ (L_lo + j * d) = L_lo + (j + 1) * d := by
      have h1 := hdom_eq j (by omega)
      have h2 := hdom_eq (j + 1) (by omega)
      rw [← h1, ← h2]
      exact (Function.iterate_succ_apply' σ (p + j) f_start).symm
    have had : σ (L_lo + j * d + d) = L_lo + (j + 1) * d + d := by
      have h1 : L_lo + j * d + d = L_lo + (j + 1) * d := by ring
      have h2 : L_lo + (j + 1) * d + d = L_lo + (j + 2) * d := by ring
      rw [h1, h2]
      have eq1 := hdom_eq (j + 1) (by omega)
      have eq2 := hdom_eq (j + 2) (by omega)
      rw [← eq1, ← eq2]
      exact (Function.iterate_succ_apply' σ (p + (j + 1)) f_start).symm
    exact strictMono_shift_on_equal_width hσ ha had t ht
  have hσ_Lhi : σ L_hi = L_end := by
    have eq1 := hdom_eq (M + 1) (by omega)
    have eq2 := hdom_eq (M + 2) (by omega)
    dsimp only [L_hi, L_end, L_lo]
    rw [← eq1, ← eq2]
    exact (Function.iterate_succ_apply' σ (p + (M + 1)) f_start).symm
  -- Apply `partRel_shorten` to `T := stepRel f l L_lo L_end` with `L = M + 1 > M`
  let T : PartRel n := stepRel f l L_lo L_end
  rcases partRel_shorten T (Nat.lt_succ_self M) with ⟨L', hL'_pos, hL'_lt, hiter_eq⟩
  let L_mid := L_lo + L' * d
  let r_shift := M + 1 - L'
  let Δ := r_shift * d
  have hΔ_pos : 0 < Δ := Nat.mul_pos (by omega) hd_pos
  have hLmid_le_Lhi : L_mid + Δ = L_hi := by
    dsimp only [L_mid, Δ, r_shift, L_hi]
    have : L' + (M + 1 - L') = M + 1 := by omega
    calc L_lo + L' * d + (M + 1 - L') * d = L_lo + (L' + (M + 1 - L')) * d := by ring
      _ = L_lo + (M + 1) * d := by rw [this]
  have hLend_eq : L_end = L_mid + Δ + d := by
    have h1 : L_end = L_hi + d := by dsimp only [L_end, L_hi]; ring
    rw [h1, ← hLmid_le_Lhi]
  have hΔ_le_Lend : Δ ≤ L_end := by omega
  have hLmid_le_sub : ∀ s : ℕ, L_end ≤ s → L_mid ≤ s - Δ := fun s hs => by omega
  have hσ_Lmid : σ L_mid = L_mid + d := by
    have eq1 : σ^[p + L'] f_start = L_mid := hdom_eq L' (by omega)
    have eq2 : σ^[p + (L' + 1)] f_start = L_mid + d := by
      have := hdom_eq (L' + 1) (by omega)
      dsimp only [L_mid, L_lo]
      calc σ^[p + (L' + 1)] f_start = σ^[p] f_start + (L' + 1) * d := this
        _ = σ^[p] f_start + L' * d + d := by ring
    conv_lhs => rw [← eq1]
    conv_rhs => rw [← eq2]
    exact (Function.iterate_succ_apply' σ (p + L') f_start).symm
  -- Define shortened mover `σ'`
  let σ' : ℕ → ℕ := fun s => if s < L_mid then σ s else σ (s + Δ) - Δ
  have hσ'_strict : StrictMono σ' := by
    intro s₁ s₂ hlt
    dsimp only [σ']
    split_ifs with h1 h2 h2
    · exact hσ hlt
    · have hlt1 : σ s₁ < σ L_mid := hσ h1
      have hge2 : σ L_hi ≤ σ (s₂ + Δ) := hσ.monotone (by omega)
      have hge2' : L_mid + Δ + d ≤ σ (s₂ + Δ) := by
        rw [← hLend_eq, ← hσ_Lhi]; exact hge2
      omega
    · omega
    · have hge1 : L_end ≤ σ (s₁ + Δ) := by
        rw [← hσ_Lhi]; exact hσ.monotone (by omega)
      have hlt' : σ (s₁ + Δ) < σ (s₂ + Δ) := hσ (by omega)
      omega
  have hσ'_below : ∀ s < f_start, σ' s = s := by
    intro s hs
    have hlt : s < L_mid := by
      have : L_lo ≤ L_mid := Nat.le_add_right _ _
      omega
    simp only [σ', hlt, ↓reduceIte]
    exact hf_below s hs
  have hσ'_above : ∀ s ≥ f_start, s < σ' s := by
    intro s hs
    dsimp only [σ']
    split_ifs with h1
    · exact hf_above s hs
    · have := hf_above (s + Δ) (by omega)
      omega
  -- Compute `σ'^[k] f_start` for all `k`
  have hσ'_iter_le : ∀ k ≤ p + L', σ'^[k] f_start = σ^[k] f_start := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hlt : σ^[k] f_start < L_mid := by
        have eqL : σ^[p + L'] f_start = L_mid := hdom_eq L' (by omega)
        rw [← eqL]
        exact hdom_strict (by omega)
      simp only [σ', hlt, ↓reduceIte]
  have hσ'_iter_ge : ∀ k ≥ p + L', σ'^[k] f_start = σ^[k + r_shift] f_start - Δ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      rw [hσ'_iter_le (p + L') (le_refl _)]
      have eq1 : σ^[p + L'] f_start = L_mid := hdom_eq L' (by omega)
      have eq2 : σ^[p + L' + r_shift] f_start = L_hi := by
        have : p + L' + r_shift = p + (M + 1) := by omega
        rw [this]; exact hdom_eq (M + 1) (by omega)
      rw [eq1, eq2]; omega
    | succ m ih =>
      have hstep : p + L' + (m + 1) = (p + L' + m) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply', ih (by omega)]
      have hge_Lhi : L_hi ≤ σ^[p + L' + m + r_shift] f_start := by
        have eq2 : σ^[p + (M + 1)] f_start = L_hi := hdom_eq (M + 1) (by omega)
        rw [← eq2]
        exact hdom_strict.monotone (by omega)
      have hge_Lmid : L_mid ≤ σ^[p + L' + m + r_shift] f_start - Δ := by omega
      have hnotlt : ¬ (σ^[p + L' + m + r_shift] f_start - Δ < L_mid) := by omega
      simp only [σ', hnotlt, ↓reduceIte]
      rw [Nat.sub_add_cancel (by omega : Δ ≤ σ^[p + L' + m + r_shift] f_start)]
      have hidx : p + L' + m + 1 + r_shift = (p + L' + m + r_shift) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
  -- Domain width bounds and monotonicity for `σ'`
  have hσ'_width_eq : ∀ k : ℕ,
      σ'^[k + 1] f_start - σ'^[k] f_start =
        if k < p + L' then σ^[k + 1] f_start - σ^[k] f_start
        else σ^[k + r_shift + 1] f_start - σ^[k + r_shift] f_start := by
    intro k
    split_ifs with hk
    · rw [hσ'_iter_le (k + 1) (by omega), hσ'_iter_le k (by omega)]
    · rw [hσ'_iter_ge (k + 1) (by omega), hσ'_iter_ge k (by omega)]
      have hge : Δ ≤ σ^[k + r_shift] f_start := by
        have eq2 : σ^[p + (M + 1)] f_start = L_hi := hdom_eq (M + 1) (by omega)
        have := hdom_strict.monotone (show p + (M + 1) ≤ k + r_shift by omega)
        rw [eq2] at this; omega
      have hmono_k : σ^[k + r_shift] f_start ≤ σ^[k + 1 + r_shift] f_start :=
        hdom_strict.monotone (by omega)
      have hidx : k + 1 + r_shift = k + r_shift + 1 := by omega
      rw [hidx]
      omega
  have hσ'_wbounds : ∀ k : ℕ, 1 ≤ σ'^[k + 1] f_start - σ'^[k] f_start ∧
      σ'^[k + 1] f_start - σ'^[k] f_start ≤ N := by
    intro k; rw [hσ'_width_eq k]; split_ifs
    · exact hw_bounds k
    · exact hw_bounds (k + r_shift)
  have hσ'_wmono : ∀ k : ℕ, σ'^[k + 1] f_start - σ'^[k] f_start ≤
      σ'^[k + 2] f_start - σ'^[k + 1] f_start := by
    intro k
    rw [hσ'_width_eq k, hσ'_width_eq (k + 1)]
    have hstep_mono : ∀ a b : ℕ, a ≤ b →
        σ^[a + 1] f_start - σ^[a] f_start ≤ σ^[b + 1] f_start - σ^[b] f_start := by
      intro a b hab
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction t with
      | zero => simp
      | succ t iht =>
        exact le_trans iht (hw_mono (a + t))
    split_ifs with h1 h2 h2
    · exact hw_mono k
    · exact hstep_mono k (k + 1 + r_shift) (by omega)
    · omega
    · exact hstep_mono (k + r_shift) (k + 1 + r_shift) (by omega)
  -- Helper: for any `t < d` and normalized exponent `e : List ℕ`, pick a shortened sequence
  -- `seq' : Fin (L' + 1) → Fin n → ℕ` connecting `L_lo + t` to `L_hi + t` via `T`.
  have hseq_exists : ∀ (t : ℕ) (ht : t < d) (e : List ℕ) (he : nf (none, e) = (none, e)),
      ∃ seq' : Fin (L' + 1) → Fin n → ℕ,
        seq' 0 = (fun a => f a ⟨(some (L_lo + t), e), nf_withSeed _ he⟩) ∧
        seq' (Fin.last L') = (fun a => f a ⟨(some (L_hi + t), e), nf_withSeed _ he⟩) ∧
        (∀ j : Fin L', satisfies T (seq' j.castSucc) (seq' j.succ)) ∧
        ((∀ a : Fin n, f a ⟨(some (L_lo + t), e), nf_withSeed _ he⟩ = 0 ∧
            f a ⟨(some (L_hi + t), e), nf_withSeed _ he⟩ = 0) →
          ∀ j : Fin (L' + 1), ∀ a : Fin n, seq' j a = 0) := by
    intro t ht e he
    by_cases hall0 : ∀ a : Fin n, f a ⟨(some (L_lo + t), e), nf_withSeed _ he⟩ = 0 ∧
        f a ⟨(some (L_hi + t), e), nf_withSeed _ he⟩ = 0
    · refine ⟨fun _ _ => 0, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      · funext a; exact (hall0 a).1.symm
      · funext a; exact (hall0 a).2.symm
      · intro _; exact satisfies_zero T
    · -- Build the original `(M + 2)`-step sequence `orig` along the quiet run
      let orig : Fin (M + 1 + 1) → Fin n → ℕ :=
        fun j a => f a ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩
      have horig_step : ∀ j : Fin (M + 1), satisfies T (orig j.castSucc) (orig j.succ) := by
        intro j x y hxy
        dsimp only [T, stepRel] at hxy
        rw [Bool.or_eq_true] at hxy
        rcases hxy with hw | hm
        · -- `withinRel`
          rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;>
            simp only [withinRel, decide_eq_true_eq, Bool.false_eq_true] at hw <;>
            try contradiction
          · -- `none`, `inl b`
            change 0 = f b ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩
            have hlt_end : L_lo + j.1 * d + t < L_end := by
              have hj : j.1 ≤ M := by omega
              dsimp only [L_end]
              calc L_lo + j.1 * d + t < L_lo + j.1 * d + d := by omega
                _ = L_lo + (j.1 + 1) * d := by ring
                _ ≤ L_lo + (M + 2) * d := by
                  have : (j.1 + 1) * d ≤ (M + 2) * d := Nat.mul_le_mul_right d (by omega)
                  omega
            exact (hw ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩ (L_lo + j.1 * d + t) rfl
              (by omega) hlt_end).symm
          · -- `inl a`, `inl b`
            change f a ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩ =
                   f b ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩
            have hlt_end : L_lo + j.1 * d + t < L_end := by
              dsimp only [L_end]
              calc L_lo + j.1 * d + t < L_lo + j.1 * d + d := by omega
                _ = L_lo + (j.1 + 1) * d := by ring
                _ ≤ L_lo + (M + 2) * d := by
                  have : (j.1 + 1) * d ≤ (M + 2) * d := Nat.mul_le_mul_right d (by omega)
                  omega
            exact hw ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩ (L_lo + j.1 * d + t) rfl
              (by omega) hlt_end
        · -- `movRel`
          rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;>
            simp only [movRel, decide_eq_true_eq, Bool.false_eq_true] at hm <;>
            try contradiction
          change f a ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩ =
                 f b ⟨(some (L_lo + (j.1 + 1) * d + t), e), nf_withSeed _ he⟩
          have hmab := hmov (a, b, true) hm
          dsimp only at hmab
          have hren : renLet σ ⟨(some (L_lo + j.1 * d + t), e), nf_withSeed _ he⟩ =
              ⟨(some (L_lo + (j.1 + 1) * d + t), e), nf_withSeed _ he⟩ := by
            apply Subtype.ext
            simp [renLet, ren, hσ_shift j.1 (by omega) t ht]
          rw [← hmab, ← hren, Finsupp.mapDomain_apply (renLet_inj hσ)]
      have hsat_M : satisfies (iterComp T (M + 1)) (orig 0) (orig (Fin.last (M + 1))) := by
        rw [satisfies_iterComp_iff T (M + 1) _ _ (Nat.succ_pos M)]
        exact ⟨orig, rfl, rfl, horig_step⟩
      rw [← hiter_eq, satisfies_iterComp_iff T L' _ _ hL'_pos] at hsat_M
      rcases hsat_M with ⟨seq', h0, hlast, hstep⟩
      refine ⟨seq', ?_, ?_, hstep, fun hcontra => absurd hcontra hall0⟩
      · simpa [orig] using h0
      · simpa [orig, L_hi] using hlast
  -- Raw coordinate function for `f'`
  let fRaw : Fin n → Let → ℕ := fun a c =>
    match c.1.1 with
    | none => f a c
    | some s =>
      if hs1 : s < L_lo then f a c
      else if hs2 : s < L_mid then
        let t := (s - L_lo) % d
        let j := (s - L_lo) / d
        have ht : t < d := Nat.mod_lt _ hd_pos
        have hj : j < L' + 1 := by
          have : (s - L_lo) / d < L' := by
            rw [Nat.div_lt_iff_lt_mul hd_pos]
            dsimp only [L_mid] at hs2; omega
          omega
        (hseq_exists t ht c.1.2 (nf_withSeed none c.2)).choose ⟨j, hj⟩ a
      else f a (shiftUpLet Δ c)
  -- `fRaw a` has finite support (contained in `E` on `[L_lo, L_mid)`)
  have hfRaw_exp : ∀ a : Fin n, ∀ c : Let, fRaw a c ≠ 0 → c.1.2 ∈ E := by
    intro a c hne
    dsimp only [fRaw] at hne
    split at hne
    · exact hf_exp a c (Finsupp.mem_support_iff.mpr hne)
    · rename_i s hs
      split_ifs at hne with hs1 hs2
      · exact hf_exp a c (Finsupp.mem_support_iff.mpr hne)
      · by_contra hnotE
        have hall0 : ∀ a' : Fin n,
            f a' ⟨(some (L_lo + (s - L_lo) % d), c.1.2), nf_withSeed _ c.2⟩ = 0 ∧
            f a' ⟨(some (L_hi + (s - L_lo) % d), c.1.2), nf_withSeed _ c.2⟩ = 0 := by
          intro a'
          constructor
          · by_contra h0
            exact hnotE (hf_exp a' ⟨(some (L_lo + (s - L_lo) % d), c.1.2), nf_withSeed _ c.2⟩
              (Finsupp.mem_support_iff.mpr h0))
          · by_contra h0
            exact hnotE (hf_exp a' ⟨(some (L_hi + (s - L_lo) % d), c.1.2), nf_withSeed _ c.2⟩
              (Finsupp.mem_support_iff.mpr h0))
        have hzero := (hseq_exists _ (Nat.mod_lt _ hd_pos) c.1.2 (nf_withSeed none c.2)).choose_spec.2.2.2 hall0
          ⟨(s - L_lo) / d, by
            have : (s - L_lo) / d < L' := by
              rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hs2; omega
            omega⟩ a
        exact hne hzero
      · exact hf_exp a (shiftUpLet Δ c) (Finsupp.mem_support_iff.mpr hne)
  have hfRaw_fin : ∀ a : Fin n, (Function.support (fRaw a)).Finite := by
    intro a
    let S1 : Set Let := ((f a).support : Set Let)
    let S2 : Set Let := (shiftDownLet Δ) '' ((f a).support : Set Let)
    let S3 : Set Let := { c : Let | ∃ s ∈ Finset.Ico L_lo L_mid, c.1.1 = some s ∧ c.1.2 ∈ E }
    have hfin1 : S1.Finite := Finset.finite_toSet _
    have hfin2 : S2.Finite := (Finset.finite_toSet _).image _
    have hfin3 : S3.Finite := by
      let prodSet : Set (ℕ × List ℕ) := ((Finset.Ico L_lo L_mid ×ˢ E) : Finset (ℕ × List ℕ))
      have hsub : (fun c : Let => (c.1.1.getD 0, c.1.2)) '' S3 ⊆ prodSet := by
        rintro _ ⟨c, ⟨s, hs, hcs, hcE⟩, rfl⟩
        simp only [prodSet, Finset.mem_coe, Finset.mem_product, hcs, Option.getD_some]
        exact ⟨hs, hcE⟩
      have hinj : Set.InjOn (fun c : Let => (c.1.1.getD 0, c.1.2)) S3 := by
        rintro c₁ ⟨s₁, _, hcs₁, _⟩ c₂ ⟨s₂, _, hcs₂, _⟩ heq
        simp only [Prod.mk.injEq, hcs₁, hcs₂, Option.getD_some] at heq
        apply Subtype.ext
        exact Prod.ext (by rw [hcs₁, hcs₂, heq.1]) heq.2
      exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj
    apply ((hfin1.union hfin2).union hfin3).subset
    intro c hc
    have hne : fRaw a c ≠ 0 := hc
    have hcE : c.1.2 ∈ E := hfRaw_exp a c hne
    rcases hcs : c.1.1 with _ | s
    · left; left
      dsimp only [fRaw] at hne; rw [hcs] at hne
      exact Finsupp.mem_support_iff.mpr hne
    · by_cases hs1 : s < L_lo
      · left; left
        dsimp only [fRaw] at hne; rw [hcs] at hne; simp only [hs1, ↓reduceDIte] at hne
        exact Finsupp.mem_support_iff.mpr hne
      · by_cases hs2 : s < L_mid
        · right
          exact ⟨s, Finset.mem_Ico.mpr ⟨by omega, hs2⟩, hcs, hcE⟩
        · left; right
          dsimp only [fRaw] at hne; rw [hcs] at hne; simp only [hs1, hs2, ↓reduceDIte] at hne
          refine ⟨shiftUpLet Δ c, Finsupp.mem_support_iff.mpr hne, shiftDownLet_shiftUpLet c⟩
  -- Build `f' : Fin n → LFun`
  let f' : Fin n → LFun := fun a => Finsupp.ofSupportFinite (fRaw a) (hfRaw_fin a)
  have hf'_apply : ∀ a c, f' a c = fRaw a c := fun _ _ => rfl
  -- Simplification lemmas for `f'` in the three seed regions
  have hf'_none : ∀ a c, c.1.1 = none → f' a c = f a c := by
    intro a c hc; simp [hf'_apply, fRaw, hc]
  have hf'_lt : ∀ a c s, c.1.1 = some s → s < L_lo → f' a c = f a c := by
    intro a c s hc hs; simp [hf'_apply, fRaw, hc, hs]
  have hf'_ge : ∀ a c s, c.1.1 = some s → L_mid ≤ s → f' a c = f a (shiftUpLet Δ c) := by
    intro a c s hc hs
    have h1 : ¬ (s < L_lo) := by omega
    have h2 : ¬ (s < L_mid) := by omega
    simp [hf'_apply, fRaw, hc, h1, h2]
  have hf'_mid : ∀ a (c : Let) (s : ℕ) (hc : c.1.1 = some s) (hlo : L_lo ≤ s) (hhi : s < L_mid),
      f' a c = (hseq_exists ((s - L_lo) % d) (Nat.mod_lt _ hd_pos) c.1.2 (nf_withSeed none c.2)).choose
        ⟨(s - L_lo) / d, by
          have : (s - L_lo) / d < L' := by
            rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hhi; omega
          omega⟩ a := by
    intro a c s hc hlo hhi
    have h1 : ¬ (s < L_lo) := by omega
    simp only [hf'_apply, fRaw, hc, h1, hhi, ↓reduceDIte]
  -- Within-column relation holds for `f'` on `[L_lo, L_mid)`
  have hf'_within_zero : ∀ a : Fin n,
      (∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_end → f a c = 0) →
      ∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_mid → f' a c = 0 := by
    intro a hzero c s hc hlo hhi
    rw [hf'_mid a c s hc hlo hhi]
    have hj_lt : (s - L_lo) / d < L' := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hhi; omega
    have hsat := (hseq_exists ((s - L_lo) % d) (Nat.mod_lt _ hd_pos) c.1.2 (nf_withSeed none c.2)).choose_spec.2.2.1
      ⟨(s - L_lo) / d, hj_lt⟩
    have hT : T none (some (Sum.inl a)) = true := by
      simp only [T, stepRel, Bool.or_eq_true]; left
      simp only [withinRel, decide_eq_true_eq]
      exact hzero
    exact (hsat none (some (Sum.inl a)) hT).symm
  have hf'_within_eq : ∀ a b : Fin n,
      (∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_end → f a c = f b c) →
      ∀ c : Let, ∀ s : ℕ, c.1.1 = some s → L_lo ≤ s → s < L_mid → f' a c = f' b c := by
    intro a b heq c s hc hlo hhi
    rw [hf'_mid a c s hc hlo hhi, hf'_mid b c s hc hlo hhi]
    have hj_lt : (s - L_lo) / d < L' := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hhi; omega
    have hsat := (hseq_exists ((s - L_lo) % d) (Nat.mod_lt _ hd_pos) c.1.2 (nf_withSeed none c.2)).choose_spec.2.2.1
      ⟨(s - L_lo) / d, hj_lt⟩
    have hT : T (some (Sum.inl a)) (some (Sum.inl b)) = true := by
      simp only [T, stepRel, Bool.or_eq_true]; left
      simp only [withinRel, decide_eq_true_eq]
      exact heq
    exact hsat (some (Sum.inl a)) (some (Sum.inl b)) hT
  -- Boundary agreement at `L_lo + t` (`j = 0`)
  have hf'_at_Llo : ∀ a (c : Let) (s : ℕ), c.1.1 = some s → L_lo ≤ s → s < L_lo + d →
      f' a c = f a c := by
    intro a c s hc hlo hhi
    have hmid : s < L_mid := by
      dsimp only [L_mid]
      have : 1 * d ≤ L' * d := Nat.mul_le_mul_right d hL'_pos
      omega
    rw [hf'_mid a c s hc hlo hmid]
    have hdiv : (s - L_lo) / d = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : (s - L_lo) % d = s - L_lo := Nat.mod_eq_of_lt (by omega)
    have hzero_fin : (⟨(s - L_lo) / d, by
        have : (s - L_lo) / d < L' := by
          rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hmid; omega
        omega⟩ : Fin (L' + 1)) = 0 := by ext; exact hdiv
    rw [hzero_fin]
    have h0 := (hseq_exists ((s - L_lo) % d) (Nat.mod_lt _ hd_pos) c.1.2 (nf_withSeed none c.2)).choose_spec.1
    rw [congrFun h0 a]
    congr 1; apply Subtype.ext
    rcases c with ⟨⟨_ | u, l'⟩, _⟩
    · simp at hc
    · simp only [Option.some.injEq] at hc; subst hc
      simp only [Prod.mk.injEq, Option.some.injEq, and_true]
      omega
  -- Check mover equation: `∀ q ∈ l, (f' q.1).mapDomain (renLet σ') = f' q.2.1`
  have hf'_mov : ∀ q ∈ l, (f' q.1).mapDomain (renLet σ') = f' q.2.1 := by
    intro q hq
    have hq_pos : q.2.2 = true := hl_pos q hq
    have hq_mem : (q.1, q.2.1, true) ∈ l := by
      rcases q with ⟨a, b, pol⟩; dsimp only at hq_pos; subst hq_pos; exact hq
    have hmov_q := hmov q hq
    ext c'
    rcases hc' : c'.1.1 with _ | s'
    · -- `none`: fixed by `renLet σ'` and `renLet σ`
      have hfix' : renLet σ' c' = c' := by
        apply Subtype.ext; rcases c' with ⟨⟨_ | _, _⟩, _⟩ <;> simp [renLet, ren] at hc' ⊢
      have hfix : renLet σ c' = c' := by
        apply Subtype.ext; rcases c' with ⟨⟨_ | _, _⟩, _⟩ <;> simp [renLet, ren] at hc' ⊢
      rw [← hfix', Finsupp.mapDomain_apply (renLet_inj hσ'_strict), hfix',
        hf'_none _ _ hc', hf'_none _ _ hc', ← hmov_q, ← hfix,
        Finsupp.mapDomain_apply (renLet_inj hσ), hfix]
    · -- `some s'`: split into 5 regions
      by_cases h1 : s' < L_lo + d
      · -- Regions 2 & 3: `s' < L_lo + d` (`f' q.2.1 c' = f q.2.1 c'`, and any `σ'`- or `σ`-preimage has seed `< L_lo`)
        have hrhs : f' q.2.1 c' = f q.2.1 c' := by
          by_cases hlt : s' < L_lo
          · exact hf'_lt _ _ _ hc' hlt
          · exact hf'_at_Llo _ _ _ hc' (by omega) h1
        rw [hrhs, ← hmov_q]
        by_cases hpre : ∃ s : ℕ, σ s = s'
        · rcases hpre with ⟨s, hs⟩
          have hs_lt : s < L_lo := by
            have hσLlo : σ L_lo = L_lo + d := by
              have := hσ_shift 0 (Nat.zero_le M) 0 hd_pos
              simpa using this
            by_contra hge
            have := hσ.monotone (show L_lo ≤ s by omega)
            omega
          have hs_mid : s < L_mid := by
            have : L_lo ≤ L_mid := Nat.le_add_right _ _; omega
          have hσ'_s : σ' s = s' := by simp [σ', hs_mid, hs]
          let c0 : Let := withSeed (some s) c'
          have hren' : renLet σ' c0 = c' := by
            apply Subtype.ext; rcases c' with ⟨⟨_ | u, l'⟩, _⟩
            · simp at hc'
            · simp only [Option.some.injEq] at hc'; subst hc'
              simp [c0, withSeed, renLet, ren, hσ'_s]
          have hren : renLet σ c0 = c' := by
            apply Subtype.ext; rcases c' with ⟨⟨_ | u, l'⟩, _⟩
            · simp at hc'
            · simp only [Option.some.injEq] at hc'; subst hc'
              simp [c0, withSeed, renLet, ren, hs]
          conv_lhs => rw [← hren']
          conv_rhs => rw [← hren]
          rw [Finsupp.mapDomain_apply (renLet_inj hσ'_strict),
            hf'_lt _ c0 s rfl hs_lt, Finsupp.mapDomain_apply (renLet_inj hσ)]
        · -- Neither `σ` nor `σ'` hits `s'`
          have hzero_σ : ((f q.1).mapDomain (renLet σ)) c' = 0 := by
            by_contra hne
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
              with ⟨c0, _, hc0⟩
            rcases c0 with ⟨⟨_ | s, _⟩, _⟩
            · have := congrArg (fun x : Let => x.1.1) hc0; simp [renLet, ren, hc'] at this
            · have := congrArg (fun x : Let => x.1.1) hc0; simp [renLet, ren, hc'] at this
              exact hpre ⟨s, this⟩
          have hzero_σ' : ((f' q.1).mapDomain (renLet σ')) c' = 0 := by
            by_contra hne
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
              with ⟨c0, _, hc0⟩
            rcases c0 with ⟨⟨_ | s, _⟩, _⟩
            · have := congrArg (fun x : Let => x.1.1) hc0; simp [renLet, ren, hc'] at this
            · have := congrArg (fun x : Let => x.1.1) hc0; simp [renLet, ren, hc'] at this
              by_cases hs_mid : s < L_mid
              · simp only [σ', hs_mid, ↓reduceIte] at this
                exact hpre ⟨s, this⟩
              · have hge : L_end ≤ σ (s + Δ) := by
                  rw [← hσ_Lhi]; exact hσ.monotone (by omega)
                have : L_mid + d ≤ σ' s := by
                  simp only [σ', hs_mid, ↓reduceIte]; omega
                have : L_lo + d ≤ L_mid := by
                  dsimp only [L_mid]
                  have := Nat.mul_le_mul_right d hL'_pos; omega
                omega
          rw [hzero_σ, hzero_σ']
      · by_cases h2 : s' < L_mid
        · -- Region 4: `L_lo + d ≤ s' < L_mid`
          let s := s' - d
          have hs_lo : L_lo ≤ s := by omega
          have hs_mid : s < L_mid := by omega
          have hσ'_s : σ' s = s' := by
            simp only [σ', hs_mid, ↓reduceIte]
            have hdiv_lt : (s - L_lo) / d ≤ M := by
              have : (s - L_lo) / d < L' := by
                rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hs_mid; omega
              omega
            have hdecomp : s = L_lo + ((s - L_lo) / d) * d + (s - L_lo) % d := by
              have hdm := Nat.div_add_mod (s - L_lo) d
              rw [Nat.mul_comm] at hdm; omega
            conv_lhs => rw [hdecomp]
            rw [hσ_shift ((s - L_lo) / d) hdiv_lt ((s - L_lo) % d) (Nat.mod_lt _ hd_pos)]
            have hring : ((s - L_lo) / d + 1) * d = (s - L_lo) / d * d + d := by ring
            omega
          let c0 : Let := withSeed (some s) c'
          have hren' : renLet σ' c0 = c' := by
            apply Subtype.ext; rcases c' with ⟨⟨_ | u, l'⟩, _⟩
            · simp at hc'
            · simp only [Option.some.injEq] at hc'; subst hc'
              simp [c0, withSeed, renLet, ren, hσ'_s]
          conv_lhs => rw [← hren']
          rw [Finsupp.mapDomain_apply (renLet_inj hσ'_strict),
            hf'_mid _ c0 s rfl hs_lo hs_mid, hf'_mid _ c' s' hc' (by omega) h2]
          have hmod_eq : (s' - L_lo) % d = (s - L_lo) % d := by
            have : s' - L_lo = (s - L_lo) + d := by omega
            rw [this, Nat.add_mod_right]
          have hdiv_eq : (s' - L_lo) / d = (s - L_lo) / d + 1 := by
            have : s' - L_lo = (s - L_lo) + d := by omega
            rw [this, Nat.add_div_right _ hd_pos]
          have hj_lt : (s - L_lo) / d < L' := by
            rw [Nat.div_lt_iff_lt_mul hd_pos]; dsimp only [L_mid] at hs_mid; omega
          have hsat := (hseq_exists ((s - L_lo) % d) (Nat.mod_lt _ hd_pos) c'.1.2 (nf_withSeed none c'.2)).choose_spec.2.2.1
            ⟨(s - L_lo) / d, hj_lt⟩
          have hT : T (some (Sum.inl q.1)) (some (Sum.inr q.2.1)) = true := by
            simp [T, stepRel, movRel, hq_mem]
          have heq_step := hsat (some (Sum.inl q.1)) (some (Sum.inr q.2.1)) hT
          -- Align the `Fin (L' + 1)` index and `% d`
          have hcast : ∀ (t1 t2 : ℕ) (ht1 : t1 < d) (ht2 : t2 < d)
              (j1 j2 : Fin (L' + 1)), t1 = t2 → j1.1 = j2.1 →
              (hseq_exists t1 ht1 c'.1.2 (nf_withSeed none c'.2)).choose j1 q.2.1 =
              (hseq_exists t2 ht2 c'.1.2 (nf_withSeed none c'.2)).choose j2 q.2.1 := by
            intro t1 t2 ht1 ht2 j1 j2 hteq hjeq
            subst hteq
            have : j1 = j2 := Fin.ext hjeq
            subst this; rfl
          rw [hcast _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) _
            (⟨(s - L_lo) / d, hj_lt⟩ : Fin L').succ hmod_eq hdiv_eq]
          dsimp only [partEval] at heq_step
          exact heq_step
        · by_cases h3 : s' < L_mid + d
          · -- Region 5: `L_mid ≤ s' < L_mid + d` (`s' = L_mid + t`, preimage `s = L_lo + (L' - 1) * d + t`)
            let t := s' - L_mid
            have ht : t < d := by omega
            let s := L_lo + (L' - 1) * d + t
            have hs_lo : L_lo ≤ s := by omega
            have hs_mid : s < L_mid := by
              dsimp only [s, L_mid]
              have : (L' - 1) * d + d = L' * d := by
                have := Nat.sub_add_cancel hL'_pos
                calc (L' - 1) * d + d = (L' - 1 + 1) * d := by ring
                  _ = L' * d := by rw [this]
              omega
            have hσ'_s : σ' s = s' := by
              simp only [σ', hs_mid, ↓reduceIte]
              dsimp only [s]
              rw [hσ_shift (L' - 1) (by omega) t ht]
              have : (L' - 1 + 1) * d = L' * d := by rw [Nat.sub_add_cancel hL'_pos]
              rw [this]; dsimp only [L_mid, t]; omega
            let c0 : Let := withSeed (some s) c'
            have hren' : renLet σ' c0 = c' := by
              apply Subtype.ext; rcases c' with ⟨⟨_ | u, l'⟩, _⟩
              · simp at hc'
              · simp only [Option.some.injEq] at hc'; subst hc'
                simp [c0, withSeed, renLet, ren, hσ'_s]
            conv_lhs => rw [← hren']
            rw [Finsupp.mapDomain_apply (renLet_inj hσ'_strict),
              hf'_mid _ c0 s rfl hs_lo hs_mid, hf'_ge _ c' s' hc' (by omega)]
            have hmod : (s - L_lo) % d = t := by
              have : s - L_lo = t + (L' - 1) * d := by dsimp only [s]; omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
            have hdiv : (s - L_lo) / d = L' - 1 := by
              have : s - L_lo = t + (L' - 1) * d := by dsimp only [s]; omega
              rw [this, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt ht, zero_add]
            have hsat := (hseq_exists t ht c'.1.2 (nf_withSeed none c'.2)).choose_spec.2.2.1 ⟨L' - 1, by omega⟩
            have hT : T (some (Sum.inl q.1)) (some (Sum.inr q.2.1)) = true := by
              simp [T, stepRel, movRel, hq_mem]
            have heq_step := hsat (some (Sum.inl q.1)) (some (Sum.inr q.2.1)) hT
            have hlast := (hseq_exists t ht c'.1.2 (nf_withSeed none c'.2)).choose_spec.2.1
            have hsucc_last : (⟨L' - 1, by omega⟩ : Fin L').succ = Fin.last L' := by
              ext; simp; omega
            dsimp only [partEval] at heq_step
            rw [hsucc_last, congrFun hlast q.2.1] at heq_step
            have hcast : ∀ (t1 t2 : ℕ) (ht1 : t1 < d) (ht2 : t2 < d)
                (j1 j2 : Fin (L' + 1)), t1 = t2 → j1.1 = j2.1 →
                (hseq_exists t1 ht1 c'.1.2 (nf_withSeed none c'.2)).choose j1 q.1 =
                (hseq_exists t2 ht2 c'.1.2 (nf_withSeed none c'.2)).choose j2 q.1 := by
              intro t1 t2 ht1 ht2 j1 j2 hteq hjeq
              subst hteq
              have : j1 = j2 := Fin.ext hjeq
              subst this; rfl
            have hcast_eq := hcast ((s - L_lo) % d) t (Nat.mod_lt _ (by omega)) ht
              ⟨(s - L_lo) / d, by
                have : (s - L_lo) / d < L' := by
                  rw [Nat.div_lt_iff_lt_mul (by omega)]; dsimp only [L_mid] at hs_mid; omega
                omega⟩
              (⟨L' - 1, by omega⟩ : Fin L').castSucc hmod (by simp [hdiv])
            refine hcast_eq.trans ?_
            convert heq_step using 2
            apply Subtype.ext
            rcases c' with ⟨⟨_ | u, l'⟩, _⟩
            · simp at hc'
            · simp only [Option.some.injEq] at hc'; subst hc'
              simp only [shiftUpLet, withSeed, Option.map_some, Prod.mk.injEq, Option.some.injEq, and_true]
              omega
          · -- Region 6: `s' ≥ L_mid + d`
            rw [hf'_ge _ c' s' hc' (by omega), ← hmov_q]
            by_cases hpre : ∃ u : ℕ, σ u = s' + Δ
            · rcases hpre with ⟨u, hu⟩
              have hu_ge : L_hi ≤ u := by
                by_contra hlt
                have := hσ (show u < L_hi by omega)
                rw [hu, hσ_Lhi] at this
                omega
              let s := u - Δ
              have hs_ge : L_mid ≤ s := by omega
              have hnotlt : ¬ (s < L_mid) := by omega
              have hσ'_s : σ' s = s' := by
                simp only [σ', hnotlt, ↓reduceIte]
                have : s + Δ = u := by omega
                rw [this, hu]; omega
              let c0 : Let := withSeed (some s) c'
              have hren' : renLet σ' c0 = c' := by
                apply Subtype.ext; rcases c' with ⟨⟨_ | v, l'⟩, _⟩
                · simp at hc'
                · simp only [Option.some.injEq] at hc'; subst hc'
                  simp [c0, withSeed, renLet, ren, hσ'_s]
              have hren : renLet σ (shiftUpLet Δ c0) = shiftUpLet Δ c' := by
                apply Subtype.ext; rcases c' with ⟨⟨_ | v, l'⟩, _⟩
                · simp at hc'
                · simp only [Option.some.injEq] at hc'; subst hc'
                  simp [c0, shiftUpLet, withSeed, renLet, ren, show s + Δ = u by omega, hu]
              conv_lhs => rw [← hren']
              conv_rhs => rw [← hren]
              rw [Finsupp.mapDomain_apply (renLet_inj hσ'_strict),
                hf'_ge _ c0 s rfl hs_ge, Finsupp.mapDomain_apply (renLet_inj hσ)]
            · have hzero_σ : ((f q.1).mapDomain (renLet σ)) (shiftUpLet Δ c') = 0 := by
                by_contra hne
                rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
                  with ⟨c0, _, hc0⟩
                rcases c0 with ⟨⟨_ | u, _⟩, _⟩
                · have := congrArg (fun x : Let => x.1.1) hc0
                  simp [renLet, ren, shiftUpLet, withSeed, hc'] at this
                · have := congrArg (fun x : Let => x.1.1) hc0
                  simp [renLet, ren, shiftUpLet, withSeed, hc'] at this
                  exact hpre ⟨u, this⟩
              have hzero_σ' : ((f' q.1).mapDomain (renLet σ')) c' = 0 := by
                by_contra hne
                rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
                  with ⟨c0, _, hc0⟩
                rcases c0 with ⟨⟨_ | s, _⟩, _⟩
                · have := congrArg (fun x : Let => x.1.1) hc0
                  simp [renLet, ren, hc'] at this
                · have := congrArg (fun x : Let => x.1.1) hc0
                  simp [renLet, ren, hc'] at this
                  by_cases hs_mid : s < L_mid
                  · simp only [σ', hs_mid, ↓reduceIte] at this
                    have := hσ hs_mid; omega
                  · simp only [σ', hs_mid, ↓reduceIte] at this
                    have hge : L_end ≤ σ (s + Δ) := by
                      rw [← hσ_Lhi]; exact hσ.monotone (by omega)
                    exact hpre ⟨s + Δ, by omega⟩
              rw [hzero_σ, hzero_σ']
  -- Now prove `Cop r h P.facts (fun a => pt r h (ofFun (f' a)))` and `pt (f' a) ≤ pt (f a)`!
  -- Key helper: any special letter `c ∈ specialLetters f` has seed either `none`/`< L_lo` or `≥ L_end`.
  have hspec_dich : ∀ c ∈ specialLetters f,
      (match c.1.1 with | none => True | some s => s < L_lo) ∨
      (∃ s : ℕ, c.1.1 = some s ∧ L_end ≤ s) := by
    intro c hc
    rcases hcs : c.1.1 with _ | s
    · left; trivial
    · by_cases hlt : s < L_lo
      · left; exact hlt
      · right; refine ⟨s, rfl, ?_⟩
        have hnot := hno_spec c hc s hcs
        dsimp only [L_end, L_lo, M] at hlt ⊢
        omega
  -- Helper: equality preservation `f' a = f' b ↔ f a = f b`
  have hf'_eq_iff : ∀ a b : Fin n, f' a = f' b ↔ f a = f b := by
    intro a b
    constructor
    · intro hab
      by_contra hne
      let D := ((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)
      have hDne : D.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne; ext c; by_contra hnec
        have hmem : c ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
          refine ⟨?_, hnec⟩
          by_contra h0; push Not at h0; exact hnec (by rw [h0.1, h0.2])
        rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty _)
      let d0 := D.max' hDne
      have hd0_spec : d0 ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        right; refine ⟨a, b, ?_⟩
        simp only [diffLet, D, hDne, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hd0_ne : f a d0 ≠ f b d0 := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
      rcases hspec_dich d0 hd0_spec with hlo | ⟨s, hs, hge⟩
      · rcases hds : d0.1.1 with _ | s0
        · have := congrFun (congrArg DFunLike.coe hab) d0
          rw [hf'_none _ _ hds, hf'_none _ _ hds] at this; exact hd0_ne this
        · rw [hds] at hlo
          have := congrFun (congrArg DFunLike.coe hab) d0
          rw [hf'_lt _ _ _ hds hlo, hf'_lt _ _ _ hds hlo] at this; exact hd0_ne this
      · let d0' := shiftDownLet Δ d0
        have hd0'_s : d0'.1.1 = some (s - Δ) := by simp [d0', shiftDownLet, withSeed, hs]
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        have := congrFun (congrArg DFunLike.coe hab) d0'
        rw [hf'_ge _ _ _ hd0'_s hge_mid, hf'_ge _ _ _ hd0'_s hge_mid,
          shiftUpLet_shiftDownLet hs (by omega)] at this
        exact hd0_ne this
    · intro hab
      ext c
      rcases hcs : c.1.1 with _ | s
      · rw [hf'_none _ _ hcs, hf'_none _ _ hcs, hab]
      · by_cases hs1 : s < L_lo
        · rw [hf'_lt _ _ _ hcs hs1, hf'_lt _ _ _ hcs hs1, hab]
        · by_cases hs2 : s < L_mid
          · exact hf'_within_eq a b (fun c' _ _ _ _ => by rw [hab]) c s hcs (by omega) hs2
          · rw [hf'_ge _ _ _ hcs (by omega), hf'_ge _ _ _ hcs (by omega), hab]
  -- Helper: order preservation `ltFun (f' a) (f' b) ↔ ltFun (f a) (f b)`
  have hf'_lt_iff : ∀ a b : Fin n, ltFun (f' a) (f' b) ↔ ltFun (f a) (f b) := by
    intro a b
    by_cases hab : f a = f b
    · have hab' : f' a = f' b := (hf'_eq_iff a b).mpr hab
      rw [hab, hab']; simp [ltFun]
    · let D := ((f a).support ∪ (f b).support).filter (fun c => f a c ≠ f b c)
      have hDne : D.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hab; ext c; by_contra hnec
        have hmem : c ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
          refine ⟨?_, hnec⟩
          by_contra h0; push Not at h0; exact hnec (by rw [h0.1, h0.2])
        rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty _)
      let d0 := D.max' hDne
      have hd0_spec : d0 ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        right; refine ⟨a, b, ?_⟩
        simp only [diffLet, D, hDne, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hd0_ne : f a d0 ≠ f b d0 := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
      have hd0_above : ∀ c : Let, d0 < c → f a c = f b c := by
        intro c hc
        by_contra hnec
        have hmem : c ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
          refine ⟨?_, hnec⟩
          by_contra h0; push Not at h0; exact hnec (by rw [h0.1, h0.2])
        exact not_le_of_gt hc (Finset.le_max' D c hmem)
      have hlt_orig : ltFun (f a) (f b) ↔ f a d0 < f b d0 := by
        constructor
        · rintro ⟨m, hltm, hmaxm⟩
          by_cases hmd : m = d0
          · rwa [← hmd]
          · rcases lt_or_gt_of_ne hmd with h1 | h2
            · exact absurd (hmaxm d0 h1) hd0_ne
            · exact absurd (hd0_above m h2) (ne_of_lt hltm)
        · intro hlt; exact ⟨d0, hlt, hd0_above⟩
      rw [hlt_orig]
      rcases hspec_dich d0 hd0_spec with hlo | ⟨s, hs, hge⟩
      · -- `d0` has seed `none` or `< L_lo`: `d0` is also the top diff of `f' a, f' b`
        have hd0_f'a : f' a d0 = f a d0 := by
          rcases hds : d0.1.1 with _ | s0
          · exact hf'_none _ _ hds
          · rw [hds] at hlo; exact hf'_lt _ _ _ hds hlo
        have hd0_f'b : f' b d0 = f b d0 := by
          rcases hds : d0.1.1 with _ | s0
          · exact hf'_none _ _ hds
          · rw [hds] at hlo; exact hf'_lt _ _ _ hds hlo
        have hd0_above' : ∀ c' : Let, d0 < c' → f' a c' = f' b c' := by
          intro c' hc'
          rcases hcs : c'.1.1 with _ | sc
          · rw [hf'_none _ _ hcs, hf'_none _ _ hcs]; exact hd0_above c' hc'
          · by_cases hs1 : sc < L_lo
            · rw [hf'_lt _ _ _ hcs hs1, hf'_lt _ _ _ hcs hs1]; exact hd0_above c' hc'
            · by_cases hs2 : sc < L_mid
              · exact hf'_within_eq a b (fun c1 s1 hc1 h1 _ =>
                  hd0_above c1 (lt_of_seed_lt hlo hc1 h1)) c' sc hcs (by omega) hs2
              · rw [hf'_ge _ _ _ hcs (by omega), hf'_ge _ _ _ hcs (by omega)]
                have hup : (shiftUpLet Δ c').1.1 = some (sc + Δ) := by simp [shiftUpLet, withSeed, hcs]
                exact hd0_above (shiftUpLet Δ c') (lt_of_seed_lt hlo hup (by omega))
        constructor
        · rintro ⟨m, hltm, hmaxm⟩
          by_cases hmd : m = d0
          · rw [← hd0_f'a, ← hd0_f'b, ← hmd]; exact hltm
          · rcases lt_or_gt_of_ne hmd with h1 | h2
            · have := hmaxm d0 h1; rw [hd0_f'a, hd0_f'b] at this; exact absurd this hd0_ne
            · exact absurd (hd0_above' m h2) (ne_of_lt hltm)
        · intro hlt; exact ⟨d0, by rw [hd0_f'a, hd0_f'b]; exact hlt, hd0_above'⟩
      · -- `d0` has seed `s ≥ L_end`: `d0' = shiftDownLet Δ d0` is the top diff of `f' a, f' b`
        let d0' := shiftDownLet Δ d0
        have hd0'_s : d0'.1.1 = some (s - Δ) := by simp [d0', shiftDownLet, withSeed, hs]
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        have hd0'_f'a : f' a d0' = f a d0 := by
          rw [hf'_ge _ _ _ hd0'_s hge_mid, shiftUpLet_shiftDownLet hs (by omega)]
        have hd0'_f'b : f' b d0' = f b d0 := by
          rw [hf'_ge _ _ _ hd0'_s hge_mid, shiftUpLet_shiftDownLet hs (by omega)]
        have hd0'_above' : ∀ c' : Let, d0' < c' → f' a c' = f' b c' := by
          intro c' hc'
          rcases hcs : c'.1.1 with _ | sc
          · exfalso
            have hlt_rev : c' < d0' := lt_of_seed_lt (by simp [hcs]) hd0'_s (Nat.zero_le _)
            exact lt_asymm hc' hlt_rev
          · have hsc_ge : s - Δ ≤ sc := by
              by_contra hlt
              have hlt_rev : c' < d0' := lt_of_seed_lt (by simp [hcs]; omega) hd0'_s (le_refl _)
              exact lt_asymm hc' hlt_rev
            rw [hf'_ge _ _ _ hcs (by omega), hf'_ge _ _ _ hcs (by omega)]
            have hup_lt : d0 < shiftUpLet Δ c' := by
              rw [← shiftUpLet_shiftDownLet (Δ := Δ) hs (by omega)]
              exact (shiftUpLet_lt_iff hd0'_s hcs).mpr hc'
            exact hd0_above _ hup_lt
        constructor
        · rintro ⟨m, hltm, hmaxm⟩
          by_cases hmd : m = d0'
          · rw [← hd0'_f'a, ← hd0'_f'b, ← hmd]; exact hltm
          · rcases lt_or_gt_of_ne hmd with h1 | h2
            · have := hmaxm d0' h1; rw [hd0'_f'a, hd0'_f'b] at this; exact absurd this hd0_ne
            · exact absurd (hd0'_above' m h2) (ne_of_lt hltm)
        · intro hlt; exact ⟨d0', by rw [hd0'_f'a, hd0'_f'b]; exact hlt, hd0'_above'⟩
  -- Helper: zero preservation `f' a = 0 ↔ f a = 0`
  have hf'_zero_iff : ∀ a : Fin n, f' a = 0 ↔ f a = 0 := by
    intro a
    constructor
    · intro h0
      by_contra hne
      let m := (f a).support.max' (Finsupp.support_nonempty_iff.mpr hne)
      have hm_spec : m ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        left; left; refine ⟨a, ?_⟩
        simp only [maxLet, hne, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hm_ne : f a m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      rcases hspec_dich m hm_spec with hlo | ⟨s, hs, hge⟩
      · rcases hms : m.1.1 with _ | sm
        · have := congrFun (congrArg DFunLike.coe h0) m
          rw [hf'_none _ _ hms] at this; exact hm_ne this
        · rw [hms] at hlo
          have := congrFun (congrArg DFunLike.coe h0) m
          rw [hf'_lt _ _ _ hms hlo] at this; exact hm_ne this
      · let m' := shiftDownLet Δ m
        have hm'_s : m'.1.1 = some (s - Δ) := by simp [m', shiftDownLet, withSeed, hs]
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        have := congrFun (congrArg DFunLike.coe h0) m'
        rw [hf'_ge _ _ _ hm'_s hge_mid, shiftUpLet_shiftDownLet hs (by omega)] at this
        exact hm_ne this
    · intro h0
      ext c
      rcases hcs : c.1.1 with _ | s
      · rw [hf'_none _ _ hcs, h0]
      · by_cases hs1 : s < L_lo
        · rw [hf'_lt _ _ _ hcs hs1, h0]
        · by_cases hs2 : s < L_mid
          · exact hf'_within_zero a (fun c' _ _ _ _ => by rw [h0]; rfl) c s hcs (by omega) hs2
          · rw [hf'_ge _ _ _ hcs (by omega), h0]; rfl
  -- Helper: max-letter correspondence for `f' a` when `f a ≠ 0`, and `pt (f' a) ≤ pt (f a)`
  have hf'_max_le : ∀ a : Fin n, pt r h (ofFun (f' a)) ≤ pt r h (ofFun (f a)) := by
    intro a
    by_cases h0 : f a = 0
    · rw [h0, (hf'_zero_iff a).mpr h0]
    · let m := (f a).support.max' (Finsupp.support_nonempty_iff.mpr h0)
      have hm_spec : m ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        left; left; refine ⟨a, ?_⟩
        simp only [maxLet, h0, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hm_ne : f a m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have hm_top : ∀ c : Let, m < c → f a c = 0 := by
        intro c hc
        by_contra hne
        exact not_le_of_gt hc (Finset.le_max' _ c (Finsupp.mem_support_iff.mpr hne))
      rcases hspec_dich m hm_spec with hlo | ⟨s, hs, hge⟩
      · -- `f' a = f a`!
        have heq : f' a = f a := by
          ext c
          rcases hcs : c.1.1 with _ | sc
          · exact hf'_none _ _ hcs
          · by_cases hs1 : sc < L_lo
            · exact hf'_lt _ _ _ hcs hs1
            · by_cases hs2 : sc < L_mid
              · rw [hf'_within_zero a (fun c1 s1 hc1 h1 _ =>
                  hm_top c1 (lt_of_seed_lt hlo hc1 h1)) c sc hcs (by omega) hs2]
                exact (hm_top c (lt_of_seed_lt hlo hcs (by omega))).symm
              · have hup : (shiftUpLet Δ c).1.1 = some (sc + Δ) := by simp [shiftUpLet, withSeed, hcs]
                rw [hf'_ge _ _ _ hcs (by omega),
                  hm_top (shiftUpLet Δ c) (lt_of_seed_lt hlo hup (by omega)),
                  hm_top c (lt_of_seed_lt hlo hcs (by omega))]
        rw [heq]
      · -- `f' a` vanishes on `≥ m`, so `ltFun (f' a) (f a)`
        apply le_of_lt
        rw [pt_ofFun_lt_iff]
        have hf'_zero_ge_m : ∀ c : Let, m ≤ c → f' a c = 0 := by
          intro c hc
          rcases hcs : c.1.1 with _ | sc
          · exfalso
            have hlt_rev : c < m := lt_of_seed_lt (by simp [hcs]) hs (Nat.zero_le _)
            exact not_lt_of_ge hc hlt_rev
          · have hsc_ge : s ≤ sc := by
              by_contra hlt
              have hlt_rev : c < m := lt_of_seed_lt (by simp [hcs]; omega) hs (le_refl _)
              exact not_lt_of_ge hc hlt_rev
            have hsc_mid : L_mid ≤ sc := by omega
            rw [hf'_ge _ _ _ hcs hsc_mid]
            apply hm_top
            have hlt_up : m < shiftUpLet Δ c := by
              apply lt_of_le_of_lt hc
              change nlt c.1 (shiftUpLet Δ c).1 = true
              rcases c with ⟨⟨_ | u, l'⟩, _⟩
              · simp at hcs
              · simp only [Option.some.injEq] at hcs; subst hcs
                have hlt_u : u < u + Δ := by omega
                simp [shiftUpLet, withSeed, nlt, hlt_u]
            exact hlt_up
        refine ⟨m, by rw [hf'_zero_ge_m m (le_refl _)]; exact Nat.pos_of_ne_zero hm_ne, ?_⟩
        intro c hc
        rw [hf'_zero_ge_m c (le_of_lt hc), hm_top c hc]
  -- Helper: single-element support preservation (`f' a = Finsupp.single c' k ↔ ...`)
  have hf'_single_iff : ∀ (a : Fin n) (c : Let) (k : ℕ), 0 < k →
      (f a = Finsupp.single c k →
        (match c.1.1 with | none => True | some s => s < L_lo) ∧ f' a = Finsupp.single c k ∨
        ∃ s : ℕ, c.1.1 = some s ∧ L_end ≤ s ∧ f' a = Finsupp.single (shiftDownLet Δ c) k) := by
    intro a c k hk hfa
    have hne : f a ≠ 0 := by
      intro h0; have := congrFun (congrArg DFunLike.coe hfa) c
      simp [h0] at this; omega
    have hsupp : (f a).support = {c} := by
      rw [hfa]; exact Finsupp.support_single_ne_zero c (Nat.ne_of_gt hk)
    have hc_spec : c ∈ specialLetters f := by
      simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      left; left; refine ⟨a, ?_⟩
      simp only [maxLet, hne, ↓reduceDIte, hsupp, Finset.max'_singleton, Finset.mem_singleton]
    have hzero_win : ∀ c1 : Let, ∀ s1 : ℕ, c1.1.1 = some s1 → L_lo ≤ s1 → s1 < L_end → f a c1 = 0 := by
      intro c1 s1 hc1 h1 h2
      rw [hfa, Finsupp.single_apply]
      split_ifs with hEq
      · exfalso; subst hEq; exact hno_spec c hc_spec s1 hc1 ⟨h1, h2⟩
      · rfl
    rcases hspec_dich c hc_spec with hlo | ⟨s, hs, hge⟩
    · left; refine ⟨hlo, ?_⟩
      ext x
      rcases hxs : x.1.1 with _ | sx
      · rw [hf'_none _ _ hxs, hfa]
      · by_cases hs1 : sx < L_lo
        · rw [hf'_lt _ _ _ hxs hs1, hfa]
        · by_cases hs2 : sx < L_mid
          · rw [hf'_within_zero a hzero_win x sx hxs (by omega) hs2, Finsupp.single_apply]
            split_ifs with hEq
            · exfalso; subst hEq; rw [hxs] at hlo; omega
            · rfl
          · rw [hf'_ge _ _ _ hxs (by omega), hfa, Finsupp.single_apply, Finsupp.single_apply]
            have hne1 : c ≠ shiftUpLet Δ x := by
              intro hEq; rw [hEq] at hlo; simp [shiftUpLet, withSeed, hxs] at hlo; omega
            have hne2 : c ≠ x := by
              intro hEq; rw [hEq, hxs] at hlo; omega
            simp [hne1, hne2]
    · right; refine ⟨s, hs, hge, ?_⟩
      have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
      ext x
      rcases hxs : x.1.1 with _ | sx
      · rw [hf'_none _ _ hxs, hfa, Finsupp.single_apply, Finsupp.single_apply]
        have hne1 : c ≠ x := by intro hEq; rw [hEq, hxs] at hs; simp at hs
        have hne2 : shiftDownLet Δ c ≠ x := by
          intro hEq; have := congrArg (fun z : Let => z.1.1) hEq
          simp [shiftDownLet, withSeed, hs, hxs] at this
        simp [hne1, hne2]
      · by_cases hs1 : sx < L_lo
        · rw [hf'_lt _ _ _ hxs hs1, hfa, Finsupp.single_apply, Finsupp.single_apply]
          have hne1 : c ≠ x := by intro hEq; rw [hEq, hxs] at hs; simp at hs; omega
          have hne2 : shiftDownLet Δ c ≠ x := by
            intro hEq; have := congrArg (fun z : Let => z.1.1) hEq
            simp [shiftDownLet, withSeed, hs, hxs] at this; omega
          simp [hne1, hne2]
        · by_cases hs2 : sx < L_mid
          · rw [hf'_within_zero a hzero_win x sx hxs (by omega) hs2, Finsupp.single_apply]
            have hne2 : shiftDownLet Δ c ≠ x := by
              intro hEq; have := congrArg (fun z : Let => z.1.1) hEq
              simp [shiftDownLet, withSeed, hs, hxs] at this; omega
            simp [hne2]
          · rw [hf'_ge _ _ _ hxs (by omega), hfa, Finsupp.single_apply, Finsupp.single_apply]
            have hiff : c = shiftUpLet Δ x ↔ shiftDownLet Δ c = x := by
              constructor
              · intro hEq; rw [hEq, shiftDownLet_shiftUpLet]
              · intro hEq; rw [← hEq, shiftUpLet_shiftDownLet hs (by omega)]
            by_cases hEq : c = shiftUpLet Δ x
            · rw [if_pos hEq, if_pos (hiff.mp hEq)]
            · rw [if_neg hEq, if_neg (mt hiff.mpr hEq)]
  -- Helper: if `f a` is NOT a single letter with coeff 1 (or not Closed), neither is `f' a`
  have hf'_card_ge_two : ∀ a : Fin n, 2 ≤ (f a).support.card → 2 ≤ (f' a).support.card := by
    intro a hcard
    have hne : f a ≠ 0 := by
      intro h0; rw [h0, Finsupp.support_zero] at hcard; simp at hcard
    let m1 := (f a).support.max' (Finsupp.support_nonempty_iff.mpr hne)
    have hm1_mem : m1 ∈ (f a).support := Finset.max'_mem _ _
    have herase_ne : ((f a).support.erase m1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hm1_mem]; omega
    let m2 := ((f a).support.erase m1).max' herase_ne
    have hm2_erase : m2 ∈ (f a).support.erase m1 := Finset.max'_mem _ _
    have hm2_ne_m1 : m2 ≠ m1 := (Finset.mem_erase.mp hm2_erase).1
    have hm2_mem : m2 ∈ (f a).support := (Finset.mem_erase.mp hm2_erase).2
    have hm1_spec : m1 ∈ specialLetters f := by
      simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      left; left; refine ⟨a, ?_⟩
      simp only [maxLet, hne, ↓reduceDIte, Finset.mem_singleton]; rfl
    have hm2_spec : m2 ∈ specialLetters f := by
      simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      left; right; refine ⟨a, ?_⟩
      simp only [secondLet, hne, ↓reduceDIte]
      rw [dif_pos herase_ne]
      exact Finset.mem_singleton_self _
    let img : Let → Let := fun c =>
      match c.1.1 with
      | none => c
      | some s => if s < L_lo then c else shiftDownLet Δ c
    have himg_mem : ∀ c ∈ specialLetters f, c ∈ (f a).support → img c ∈ (f' a).support := by
      intro c hcs hcmem
      rw [Finsupp.mem_support_iff] at hcmem ⊢
      rcases hspec_dich c hcs with hlo | ⟨s, hs, hge⟩
      · rcases hcs1 : c.1.1 with _ | sc
        · simp only [img, hcs1]; rwa [hf'_none _ _ hcs1]
        · rw [hcs1] at hlo
          simp only [img, hcs1, hlo, ↓reduceIte]; rwa [hf'_lt _ _ _ hcs1 hlo]
      · have hnotlt : ¬ (s < L_lo) := by omega
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        simp only [img, hs, hnotlt, ↓reduceIte]
        rw [hf'_ge _ _ _ (by simp [shiftDownLet, withSeed, hs]) hge_mid,
          shiftUpLet_shiftDownLet hs (by omega)]
        exact hcmem
    have himg_ne : img m2 ≠ img m1 := by
      intro heq
      apply hm2_ne_m1
      rcases hspec_dich m2 hm2_spec with hlo2 | ⟨s2, hs2, hge2⟩ <;>
      rcases hspec_dich m1 hm1_spec with hlo1 | ⟨s1, hs1, hge1⟩
      · rcases hm2s : m2.1.1 with _ | u2 <;> rcases hm1s : m1.1.1 with _ | u1
        · simpa [img, hm2s, hm1s] using heq
        · rw [hm1s] at hlo1; simpa [img, hm2s, hm1s, hlo1] using heq
        · rw [hm2s] at hlo2; simpa [img, hm2s, hm1s, hlo2] using heq
        · rw [hm2s] at hlo2; rw [hm1s] at hlo1; simpa [img, hm2s, hm1s, hlo2, hlo1] using heq
      · have hge_mid : L_mid ≤ s1 - Δ := hLmid_le_sub s1 hge1
        have h1 : (img m1).1.1 = some (s1 - Δ) := by
          have hnotlt : ¬ (s1 < L_lo) := by omega
          simp [img, hs1, hnotlt, shiftDownLet, withSeed]
        have h2 := congrArg (fun z : Let => z.1.1) heq
        rw [h1] at h2
        rcases hm2s : m2.1.1 with _ | u2
        · simp [img, hm2s] at h2
        · rw [hm2s] at hlo2; simp [img, hm2s, hlo2] at h2; omega
      · have hge_mid : L_mid ≤ s2 - Δ := hLmid_le_sub s2 hge2
        have h2 : (img m2).1.1 = some (s2 - Δ) := by
          have hnotlt : ¬ (s2 < L_lo) := by omega
          simp [img, hs2, hnotlt, shiftDownLet, withSeed]
        have h1 := congrArg (fun z : Let => z.1.1) heq
        rw [h2] at h1
        rcases hm1s : m1.1.1 with _ | u1
        · simp [img, hm1s] at h1
        · rw [hm1s] at hlo1; simp [img, hm1s, hlo1] at h1; omega
      · have hnot1 : ¬ (s1 < L_lo) := by omega
        have hnot2 : ¬ (s2 < L_lo) := by omega
        simp only [img, hs1, hs2, hnot1, hnot2, ↓reduceIte] at heq
        have := congrArg (shiftUpLet Δ) heq
        rwa [shiftUpLet_shiftDownLet hs2 (by omega), shiftUpLet_shiftDownLet hs1 (by omega)] at this
    have hsub : ({img m2, img m1} : Finset Let) ⊆ (f' a).support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact himg_mem m2 hm2_spec hm2_mem
      · exact himg_mem m1 hm1_spec hm1_mem
    calc 2 = ({img m2, img m1} : Finset Let).card := (Finset.card_pair himg_ne).symm
      _ ≤ (f' a).support.card := Finset.card_le_card hsub
  -- `Ind` preservation
  have hf'_ind_iff : ∀ a : Fin n, (∃ c : Let, f' a = Finsupp.single c 1) ↔
      (∃ c : Let, f a = Finsupp.single c 1) := by
    intro a
    constructor
    · rintro ⟨c', hc'⟩
      by_cases h0 : f a = 0
      · have h0' := (hf'_zero_iff a).mpr h0
        have := congrFun (congrArg DFunLike.coe (h0'.symm.trans hc')) c'
        simp at this
      · by_cases hcard : 2 ≤ (f a).support.card
        · have h2 := hf'_card_ge_two a hcard
          rw [hc', Finsupp.support_single_ne_zero c' one_ne_zero] at h2; simp at h2
        · have hcard1 : (f a).support.card = 1 := by
            have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr h0); omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨c, hsupp⟩
          have hfa : f a = Finsupp.single c (f a c) := by
            ext x
            rw [Finsupp.single_apply]
            by_cases hx : c = x
            · subst hx; simp
            · rw [if_neg hx]
              by_contra hne
              have : x ∈ (f a).support := Finsupp.mem_support_iff.mpr hne
              rw [hsupp, Finset.mem_singleton] at this; exact hx this.symm
          have hkpos : 0 < f a c := by
            have : c ∈ (f a).support := by rw [hsupp]; exact Finset.mem_singleton_self c
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
          rcases hf'_single_iff a c (f a c) hkpos hfa with ⟨_, hf'a⟩ | ⟨_, _, _, hf'a⟩
          · have hval : f a c = 1 := by
              have h1 := congrFun (congrArg DFunLike.coe (hf'a.symm.trans hc')) c
              simp only [Finsupp.single_apply, ↓reduceIte] at h1
              split_ifs at h1 <;> omega
            exact ⟨c, by rw [hfa, hval]⟩
          · have hval : f a c = 1 := by
              have h1 := congrFun (congrArg DFunLike.coe (hf'a.symm.trans hc')) (shiftDownLet Δ c)
              simp only [Finsupp.single_apply, ↓reduceIte] at h1
              split_ifs at h1 <;> omega
            exact ⟨c, by rw [hfa, hval]⟩
    · rintro ⟨c, hfa⟩
      rcases hf'_single_iff a c 1 Nat.one_pos hfa with ⟨_, hf'a⟩ | ⟨_, _, _, hf'a⟩
      · exact ⟨c, hf'a⟩
      · exact ⟨shiftDownLet Δ c, hf'a⟩
  -- `Closed` preservation
  have hf'_closed_iff : ∀ a : Fin n,
      (f' a = 0 ∨ f' a = Finsupp.single letZero 1 ∨ ∃ i : ℕ, f' a = Finsupp.single (letSeed i) 1) ↔
      (f a = 0 ∨ f a = Finsupp.single letZero 1 ∨ ∃ i : ℕ, f a = Finsupp.single (letSeed i) 1) := by
    intro a
    constructor
    · rintro (h0 | h1 | ⟨i, hi⟩)
      · exact Or.inl ((hf'_zero_iff a).mp h0)
      · rcases (hf'_ind_iff a).mp ⟨letZero, h1⟩ with ⟨c, hfa⟩
        rcases hf'_single_iff a c 1 Nat.one_pos hfa with ⟨_, hf'a⟩ | ⟨s, hs, hge, hf'a⟩
        · have hceq : c = letZero := by
            have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans h1)) c
            simp only [Finsupp.single_apply, ↓reduceIte] at h
            by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
          subst hceq; exact Or.inr (Or.inl hfa)
        · exfalso
          have hceq : shiftDownLet Δ c = letZero := by
            have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans h1)) (shiftDownLet Δ c)
            simp only [Finsupp.single_apply, ↓reduceIte] at h
            by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
          have := congrArg (fun z : Let => z.1.1) hceq
          simp [shiftDownLet, withSeed, hs, letZero] at this
      · rcases (hf'_ind_iff a).mp ⟨letSeed i, hi⟩ with ⟨c, hfa⟩
        rcases hf'_single_iff a c 1 Nat.one_pos hfa with ⟨_, hf'a⟩ | ⟨s, hs, hge, hf'a⟩
        · have hceq : c = letSeed i := by
            have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans hi)) c
            simp only [Finsupp.single_apply, ↓reduceIte] at h
            by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
          subst hceq; exact Or.inr (Or.inr ⟨i, hfa⟩)
        · have hceq : shiftDownLet Δ c = letSeed i := by
            have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans hi)) (shiftDownLet Δ c)
            simp only [Finsupp.single_apply, ↓reduceIte] at h
            by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
          have hcl : c.1.2 = [] := by
            have := congrArg (fun z : Let => z.1.2) hceq
            simpa [shiftDownLet, withSeed, letSeed] using this
          have hc_eq : c = letSeed s := by
            apply Subtype.ext; exact Prod.ext hs hcl
          exact Or.inr (Or.inr ⟨s, by rwa [← hc_eq]⟩)
    · rintro (h0 | h1 | ⟨i, hi⟩)
      · exact Or.inl ((hf'_zero_iff a).mpr h0)
      · rcases hf'_single_iff a letZero 1 Nat.one_pos h1 with ⟨_, hf'a⟩ | ⟨s, hs, _, _⟩
        · exact Or.inr (Or.inl hf'a)
        · simp [letZero] at hs
      · rcases hf'_single_iff a (letSeed i) 1 Nat.one_pos hi with ⟨_, hf'a⟩ | ⟨s, hs, _, hf'a⟩
        · exact Or.inr (Or.inr ⟨i, hf'a⟩)
        · have hsd : shiftDownLet Δ (letSeed i) = letSeed (i - Δ) := by
            apply Subtype.ext; simp [shiftDownLet, withSeed, letSeed]
          rw [hsd] at hf'a
          exact Or.inr (Or.inr ⟨i - Δ, hf'a⟩)
  -- `one` preservation
  have hf'_one_iff : ∀ a : Fin n, f' a = Finsupp.single letZero 1 ↔ f a = Finsupp.single letZero 1 := by
    intro a
    constructor
    · intro h1
      rcases (hf'_ind_iff a).mp ⟨letZero, h1⟩ with ⟨c, hfa⟩
      rcases hf'_single_iff a c 1 Nat.one_pos hfa with ⟨_, hf'a⟩ | ⟨s, hs, _, hf'a⟩
      · have hceq : c = letZero := by
          have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans h1)) c
          simp only [Finsupp.single_apply, ↓reduceIte] at h
          by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
        rwa [hceq] at hfa
      · exfalso
        have hceq : shiftDownLet Δ c = letZero := by
          have h := congrFun (congrArg DFunLike.coe (hf'a.symm.trans h1)) (shiftDownLet Δ c)
          simp only [Finsupp.single_apply, ↓reduceIte] at h
          by_contra hne; rw [if_neg (Ne.symm hne)] at h; omega
        have := congrArg (fun z : Let => z.1.1) hceq
        simp [shiftDownLet, withSeed, hs, letZero] at this
    · intro h1
      rcases hf'_single_iff a letZero 1 Nat.one_pos h1 with ⟨_, hf'a⟩ | ⟨s, hs, _, _⟩
      · exact hf'a
      · simp [letZero] at hs
  -- Helper: `addF` preservation for positive `sum`
  have hf'_add : ∀ a b c : Fin n, addF (f a) (f b) = f c → addF (f' a) (f' b) = f' c := by
    intro a b c hsum
    by_cases hb0 : f b = 0
    · have hb0' : f' b = 0 := (hf'_zero_iff b).mpr hb0
      rw [hb0, addF_zero_right] at hsum
      rw [hb0', addF_zero_right, (hf'_eq_iff a c).mpr hsum]
    · have hb0' : f' b ≠ 0 := mt (hf'_zero_iff b).mp hb0
      let m := (f b).support.max' (Finsupp.support_nonempty_iff.mpr hb0)
      have hm_spec : m ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        left; left; refine ⟨b, ?_⟩
        simp only [maxLet, hb0, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hm_ne : f b m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have hm_top : ∀ x : Let, m < x → f b x = 0 := by
        intro x hx; by_contra hne
        exact not_le_of_gt hx (Finset.le_max' _ x (Finsupp.mem_support_iff.mpr hne))
      rcases hspec_dich m hm_spec with hlo | ⟨s, hs, hge⟩
      · -- `m` has seed `none` or `< L_lo`, so `f' b = f b` and `m` is also max of `f' b`
        have hfb_eq : f' b = f b := by
          ext x
          rcases hxs : x.1.1 with _ | sx
          · exact hf'_none _ _ hxs
          · by_cases hs1 : sx < L_lo
            · exact hf'_lt _ _ _ hxs hs1
            · by_cases hs2 : sx < L_mid
              · rw [hf'_within_zero b (fun c1 s1 hc1 h1 _ =>
                  hm_top c1 (lt_of_seed_lt hlo hc1 h1)) x sx hxs (by omega) hs2]
                exact (hm_top x (lt_of_seed_lt hlo hxs (by omega))).symm
              · have hup : (shiftUpLet Δ x).1.1 = some (sx + Δ) := by simp [shiftUpLet, withSeed, hxs]
                rw [hf'_ge _ _ _ hxs (by omega),
                  hm_top (shiftUpLet Δ x) (lt_of_seed_lt hlo hup (by omega)),
                  hm_top x (lt_of_seed_lt hlo hxs (by omega))]
        have hmax_b' : (f' b).support.max' (Finsupp.support_nonempty_iff.mpr hb0') = m := by
          simp only [hfb_eq, m]
        ext x
        rw [addF_apply_of_ne_zero hb0' x, hmax_b']
        rcases hxs : x.1.1 with _ | sx
        · have hx_sum := congrFun (congrArg DFunLike.coe hsum) x
          rw [addF_apply_of_ne_zero hb0 x] at hx_sum
          rw [hf'_none _ _ hxs, hf'_none _ _ hxs, hf'_none _ _ hxs]; exact hx_sum
        · by_cases hs1 : sx < L_lo
          · have hx_sum := congrFun (congrArg DFunLike.coe hsum) x
            rw [addF_apply_of_ne_zero hb0 x] at hx_sum
            rw [hf'_lt _ _ _ hxs hs1, hf'_lt _ _ _ hxs hs1, hf'_lt _ _ _ hxs hs1]; exact hx_sum
          · by_cases hs2 : sx < L_mid
            · have hmx : m < x := lt_of_seed_lt hlo hxs (by omega)
              rw [if_pos (le_of_lt hmx), hfb_eq, hm_top x hmx, add_zero]
              exact hf'_within_eq a c (fun c1 s1 hc1 h1 _ => by
                have h1sum := congrFun (congrArg DFunLike.coe hsum) c1
                rw [addF_apply_of_ne_zero hb0 c1] at h1sum
                have hmc1 : m < c1 := lt_of_seed_lt hlo hc1 h1
                rw [if_pos (le_of_lt hmc1), hm_top c1 hmc1, add_zero] at h1sum
                exact h1sum) x sx hxs (by omega) hs2
            · have hmx : m < x := lt_of_seed_lt hlo hxs (by omega)
              have hup : (shiftUpLet Δ x).1.1 = some (sx + Δ) := by simp [shiftUpLet, withSeed, hxs]
              have hup_mx : m < shiftUpLet Δ x := lt_of_seed_lt hlo hup (by omega)
              rw [if_pos (le_of_lt hmx), hfb_eq, hm_top x hmx, add_zero]
              rw [hf'_ge _ _ _ hxs (by omega), hf'_ge _ _ _ hxs (by omega)]
              have hup_sum := congrFun (congrArg DFunLike.coe hsum) (shiftUpLet Δ x)
              rw [addF_apply_of_ne_zero hb0 (shiftUpLet Δ x)] at hup_sum
              rw [if_pos (le_of_lt hup_mx), hm_top _ hup_mx, add_zero] at hup_sum
              exact hup_sum
      · -- `m` has seed `s ≥ L_end`: `m' = shiftDownLet Δ m` is max of `f' b`
        let m' := shiftDownLet Δ m
        have hm'_s : m'.1.1 = some (s - Δ) := by simp [m', shiftDownLet, withSeed, hs]
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        have hm'_mem : m' ∈ (f' b).support := by
          rw [Finsupp.mem_support_iff, hf'_ge _ _ _ hm'_s hge_mid, shiftUpLet_shiftDownLet hs (by omega)]
          exact hm_ne
        have hmax_b' : (f' b).support.max' (Finsupp.support_nonempty_iff.mpr hb0') = m' := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro x hx
            by_contra hgt
            push Not at hgt
            rcases hxs : x.1.1 with _ | sx
            · exact lt_asymm hgt (lt_of_seed_lt (by simp [hxs]) hm'_s (Nat.zero_le _))
            · have hsx_ge : s - Δ ≤ sx := by
                by_contra hlt
                exact lt_asymm hgt (lt_of_seed_lt (by simp [hxs]; omega) hm'_s (le_refl _))
              rw [Finsupp.mem_support_iff, hf'_ge _ _ _ hxs (by omega)] at hx
              have hup_gt : m < shiftUpLet Δ x := by
                rw [← shiftUpLet_shiftDownLet (Δ := Δ) hs (by omega)]
                exact (shiftUpLet_lt_iff hm'_s hxs).mpr hgt
              exact hx (hm_top _ hup_gt)
          · exact Finset.le_max' _ m' hm'_mem
        ext x
        rw [addF_apply_of_ne_zero hb0' x, hmax_b']
        rcases hxs : x.1.1 with _ | sx
        · have hxm' : x < m' := lt_of_seed_lt (by simp [hxs]) hm'_s (Nat.zero_le _)
          have hxm : x < m := lt_of_seed_lt (by simp [hxs]) hs (Nat.zero_le _)
          rw [if_neg (not_le_of_gt hxm'), hf'_none _ _ hxs, hf'_none _ _ hxs]
          have hx_sum := congrFun (congrArg DFunLike.coe hsum) x
          rw [addF_apply_of_ne_zero hb0 x, if_neg (not_le_of_gt hxm)] at hx_sum
          exact hx_sum
        · by_cases hs1 : sx < L_lo
          · have hxm' : x < m' := lt_of_seed_lt (by simp [hxs]; exact hs1) hm'_s (by omega)
            have hxm : x < m := lt_of_seed_lt (by simp [hxs]; exact hs1) hs (by omega)
            rw [if_neg (not_le_of_gt hxm'), hf'_lt _ _ _ hxs hs1, hf'_lt _ _ _ hxs hs1]
            have hx_sum := congrFun (congrArg DFunLike.coe hsum) x
            rw [addF_apply_of_ne_zero hb0 x, if_neg (not_le_of_gt hxm)] at hx_sum
            exact hx_sum
          · by_cases hs2 : sx < L_mid
            · have hxm' : x < m' := lt_of_seed_lt (by simp [hxs]; exact hs2) hm'_s hge_mid
              rw [if_neg (not_le_of_gt hxm')]
              exact hf'_within_eq b c (fun c1 s1 hc1 _ h2 => by
                have h1sum := congrFun (congrArg DFunLike.coe hsum) c1
                rw [addF_apply_of_ne_zero hb0 c1] at h1sum
                have hc1m : c1 < m := lt_of_seed_lt (by simp [hc1]; exact h2) hs hge
                rw [if_neg (not_le_of_gt hc1m)] at h1sum
                exact h1sum) x sx hxs (by omega) hs2
            · have hlt_iff : x < m' ↔ shiftUpLet Δ x < m := by
                conv_rhs => rw [← shiftUpLet_shiftDownLet (Δ := Δ) hs (by omega)]
                exact (shiftUpLet_lt_iff hxs hm'_s).symm
              have hle_iff : m' ≤ x ↔ m ≤ shiftUpLet Δ x := by
                rw [← not_lt, ← not_lt, hlt_iff]
              rw [hf'_ge _ _ _ hxs (by omega), hf'_ge _ _ _ hxs (by omega),
                hf'_ge _ _ _ hxs (by omega)]
              have hup_sum := congrFun (congrArg DFunLike.coe hsum) (shiftUpLet Δ x)
              rw [addF_apply_of_ne_zero hb0 (shiftUpLet Δ x)] at hup_sum
              by_cases hm'x : m' ≤ x
              · rw [if_pos hm'x]
                rw [if_pos (hle_iff.mp hm'x)] at hup_sum
                exact hup_sum
              · rw [if_neg hm'x]
                rw [if_neg (mt hle_iff.mpr hm'x)] at hup_sum
                exact hup_sum
  -- Helper: `mulF` preservation for positive `mul`
  have hf'_mul : ∀ (j : ℕ) (a b : Fin n), mulF j (f a) = f b → mulF j (f' a) = f' b := by
    intro j a b hmul
    by_cases ha0 : f a = 0
    · have ha0' : f' a = 0 := (hf'_zero_iff a).mpr ha0
      simp only [mulF, ha0, ↓reduceDIte] at hmul
      simp only [mulF, ha0', ↓reduceDIte]
      exact ((hf'_zero_iff b).mpr hmul.symm).symm
    · have ha0' : f' a ≠ 0 := mt (hf'_zero_iff a).mp ha0
      let m := (f a).support.max' (Finsupp.support_nonempty_iff.mpr ha0)
      have hfb_single : f b = Finsupp.single (mjLet j m) 1 := by
        simpa [mulF, ha0, m] using hmul.symm
      have hm_spec : m ∈ specialLetters f := by
        simp only [specialLetters, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        left; left; refine ⟨a, ?_⟩
        simp only [maxLet, ha0, ↓reduceDIte, Finset.mem_singleton]; rfl
      have hm_ne : f a m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have hm_top : ∀ x : Let, m < x → f a x = 0 := by
        intro x hx; by_contra hne
        exact not_le_of_gt hx (Finset.le_max' _ x (Finsupp.mem_support_iff.mpr hne))
      rcases hspec_dich m hm_spec with hlo | ⟨s, hs, hge⟩
      · -- `m` has seed `none` or `< L_lo`: `f' a = f a`, and `mjLet j m` has the same seed
        have hfa_eq : f' a = f a := by
          ext x
          rcases hxs : x.1.1 with _ | sx
          · exact hf'_none _ _ hxs
          · by_cases hs1 : sx < L_lo
            · exact hf'_lt _ _ _ hxs hs1
            · by_cases hs2 : sx < L_mid
              · rw [hf'_within_zero a (fun c1 s1 hc1 h1 _ =>
                  hm_top c1 (lt_of_seed_lt hlo hc1 h1)) x sx hxs (by omega) hs2]
                exact (hm_top x (lt_of_seed_lt hlo hxs (by omega))).symm
              · have hup : (shiftUpLet Δ x).1.1 = some (sx + Δ) := by simp [shiftUpLet, withSeed, hxs]
                rw [hf'_ge _ _ _ hxs (by omega),
                  hm_top (shiftUpLet Δ x) (lt_of_seed_lt hlo hup (by omega)),
                  hm_top x (lt_of_seed_lt hlo hxs (by omega))]
        rcases hf'_single_iff b (mjLet j m) 1 Nat.one_pos hfb_single with
          ⟨_, hf'b⟩ | ⟨sb, hsb, hsb_ge, _⟩
        · rw [hfa_eq, hf'b, ← hfb_single, hmul]
        · rw [mjLet_seed] at hsb; rw [hsb] at hlo; omega
      · -- `m` has seed `s ≥ L_end`: `m' = shiftDownLet Δ m` is max of `f' a`
        let m' := shiftDownLet Δ m
        have hm'_s : m'.1.1 = some (s - Δ) := by simp [m', shiftDownLet, withSeed, hs]
        have hge_mid : L_mid ≤ s - Δ := hLmid_le_sub s hge
        have hm'_mem : m' ∈ (f' a).support := by
          rw [Finsupp.mem_support_iff, hf'_ge _ _ _ hm'_s hge_mid, shiftUpLet_shiftDownLet hs (by omega)]
          exact hm_ne
        have hmax_a' : (f' a).support.max' (Finsupp.support_nonempty_iff.mpr ha0') = m' := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro x hx
            by_contra hgt; push Not at hgt
            rcases hxs : x.1.1 with _ | sx
            · exact lt_asymm hgt (lt_of_seed_lt (by simp [hxs]) hm'_s (Nat.zero_le _))
            · have hsx_ge : s - Δ ≤ sx := by
                by_contra hlt
                exact lt_asymm hgt (lt_of_seed_lt (by simp [hxs]; omega) hm'_s (le_refl _))
              rw [Finsupp.mem_support_iff, hf'_ge _ _ _ hxs (by omega)] at hx
              have hup_gt : m < shiftUpLet Δ x := by
                rw [← shiftUpLet_shiftDownLet (Δ := Δ) hs (by omega)]
                exact (shiftUpLet_lt_iff hm'_s hxs).mpr hgt
              exact hx (hm_top _ hup_gt)
          · exact Finset.le_max' _ m' hm'_mem
        rcases hf'_single_iff b (mjLet j m) 1 Nat.one_pos hfb_single with
          ⟨hlo_b, _⟩ | ⟨_, _, _, hf'b⟩
        · rw [mjLet_seed, hs] at hlo_b; omega
        · simp only [mulF, ha0', ↓reduceDIte, hmax_a', hf'b, m', mjLet_shiftDownLet]
  -- Assemble `Cop r h P.facts (fun a => pt r h (ofFun (f' a)))`
  have hf'_cop : Cop r h P.facts (fun a => pt r h (ofFun (f' a))) := by
    intro q hq
    have hq_orig := hcop q hq
    have hq_pos := hpos.1 q hq
    rcases q with ⟨fx, pol⟩
    cases fx with
    | base bf =>
      cases bf with
      | lt a b =>
        simp only [fholds, holds, pt_ofFun_lt_iff, hf'_lt_iff] at hq_orig ⊢
        exact hq_orig
      | sum a b c =>
        cases pol
        · exact absurd hq_pos (by simp [PosFact])
        · simp only [fholds, holds, iadd_pt_ofFun, pt_ofFun_eq_iff, iff_true] at hq_orig ⊢
          exact hf'_add a b c hq_orig
      | closed a =>
        simp only [fholds, holds, closed_pt_ofFun_iff, hf'_closed_iff] at hq_orig ⊢
        exact hq_orig
      | one a =>
        simp only [fholds, holds, one_pt_ofFun_iff, hf'_one_iff] at hq_orig ⊢
        exact hq_orig
    | ind a =>
      simp only [fholds, ind_pt_ofFun_iff, hf'_ind_iff] at hq_orig ⊢
      exact hq_orig
    | mul j a b =>
      cases pol
      · exact absurd hq_pos (by simp [PosFact])
      · simp only [fholds, imul_pt_ofFun, pt_ofFun_eq_iff, iff_true] at hq_orig ⊢
        exact hf'_mul j a b hq_orig
  -- Finally, `K_max' := K_max - r_shift < K_max` bounds all seeds in `f'`
  let K_max' := K_max - r_shift
  have hK'_lt : K_max' < K_max := by omega
  have hK'_ge : p + L' ≤ K_max' := by omega
  have hK'_bound : ∀ a : Fin n, ∀ c ∈ (f' a).support, ∀ s : ℕ, c.1.1 = some s →
      s < σ'^[K_max'] f_start := by
    intro a c hc s hcs
    have hK'_eq : σ'^[K_max'] f_start = σ^[K_max] f_start - Δ := by
      rw [hσ'_iter_ge K_max' hK'_ge]
      have : K_max' + r_shift = K_max := by omega
      rw [this]
    rw [hK'_eq]
    by_cases hs_mid : s < L_mid
    · have hLhi_le : L_hi < σ^[K_max] f_start := by
        have eq1 : σ^[p + (M + 1)] f_start = L_hi := hdom_eq (M + 1) (by omega)
        rw [← eq1]; exact hdom_strict (by omega)
      omega
    · rw [Finsupp.mem_support_iff, hf'_ge _ _ _ hcs (by omega)] at hc
      have hsup : shiftUpLet Δ c ∈ (f a).support := Finsupp.mem_support_iff.mpr hc
      have hlt := hK_bound a (shiftUpLet Δ c) hsup (s + Δ) (by simp [shiftUpLet, withSeed, hcs])
      omega
  refine ⟨f', σ', hσ'_strict, K_max', hK'_lt, ?_, hf'_cop, hf'_mov, hf'_max_le,
    hσ'_below, hσ'_above, hσ'_wbounds, hσ'_wmono, hK'_bound⟩
  intro a c hc
  exact hfRaw_exp a c (Finsupp.mem_support_iff.mp hc)


/-- **Step 3 (iterated quiet-run shortening)**:
    By strong induction on `K_max`, repeatedly shorten quiet runs until
    `K_max < (2 * N + 2) * (partRelBound n + 2)` where `N := n * n + 2 * n`. -/
lemma oneMover_step3_loop {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} {P : JPat n} (hpos : PosOps P) (l : List (Fin n × Fin n × Bool))
    (hl_pos : ∀ q ∈ l, q.2.2 = true) (E : Finset (List ℕ)) (f_start : ℕ) :
    ∀ (K_max : ℕ) (f : Fin n → LFun) (σ : ℕ → ℕ),
      StrictMono σ →
      (∀ a : Fin n, ∀ c ∈ (f a).support, c.1.2 ∈ E) →
      Cop r h P.facts (fun a => pt r h (ofFun (f a))) →
      (∀ q ∈ l, (f q.1).mapDomain (renLet σ) = f q.2.1) →
      (∀ s < f_start, σ s = s) →
      (∀ s ≥ f_start, s < σ s) →
      (∀ k : ℕ, 1 ≤ σ^[k + 1] f_start - σ^[k] f_start ∧
        σ^[k + 1] f_start - σ^[k] f_start ≤ n * n + 2 * n) →
      (∀ k : ℕ, σ^[k + 1] f_start - σ^[k] f_start ≤
        σ^[k + 2] f_start - σ^[k + 1] f_start) →
      (∀ a : Fin n, ∀ c ∈ (f a).support, ∀ s : ℕ, c.1.1 = some s → s < σ^[K_max] f_start) →
      ∃ (f' : Fin n → LFun) (σ' : ℕ → ℕ) (hσ' : StrictMono σ') (K_max' : ℕ),
        K_max' < (2 * (n * n + 2 * n) + 2) * (partRelBound n + 2) ∧
        (∀ a : Fin n, ∀ c ∈ (f' a).support, c.1.2 ∈ E) ∧
        Cop r h P.facts (fun a => pt r h (ofFun (f' a))) ∧
        (∀ q ∈ l, (f' q.1).mapDomain (renLet σ') = f' q.2.1) ∧
        (∀ a : Fin n, pt r h (ofFun (f' a)) ≤ pt r h (ofFun (f a))) ∧
        (∀ k : ℕ, σ'^[k + 1] f_start - σ'^[k] f_start ≤ n * n + 2 * n) ∧
        (∀ a : Fin n, ∀ c ∈ (f' a).support, ∀ s : ℕ, c.1.1 = some s → s < σ'^[K_max'] f_start) := by
  intro K_max
  induction K_max using Nat.strong_induction_on with
  | h K_max ih =>
    intro f σ hσ hf_exp hcop hmov hf_below hf_above hw_bounds hw_mono hK_bound
    let N := n * n + 2 * n
    let M := partRelBound n
    by_cases hsmall : K_max < (2 * N + 2) * (M + 2)
    · exact ⟨f, σ, hσ, K_max, hsmall, hf_exp, hcop, hmov, fun _ => le_refl _,
        fun k => (hw_bounds k).2, hK_bound⟩
    · have hK_ge : (2 * N + 2) * (M + 2) ≤ K_max := le_of_not_gt hsmall
      -- Build the busy domain set `B ⊆ Finset.range K_max`
      let w : ℕ → ℕ := fun k => σ^[k + 1] f_start - σ^[k] f_start
      let B_jump : Finset ℕ := (Finset.range K_max).filter (fun k => w k < w (k + 1))
      let B_spec : Finset ℕ := (Finset.range K_max).filter (fun k =>
        ∃ c ∈ specialLetters f, ∃ s : ℕ, c.1.1 = some s ∧
          σ^[k] f_start ≤ s ∧ s < σ^[k + 1] f_start)
      let B : Finset ℕ := insert 0 (B_jump ∪ B_spec)
      have h0_mem : 0 ∈ B := Finset.mem_insert_self 0 _
      have hB_jump_card : B_jump.card ≤ N := by
        have htele : ∀ K : ℕ, ∑ k ∈ Finset.range K, (w (k + 1) - w k) = w K - w 0 := by
          intro K; induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ, ihK]
            have h1 : w 0 ≤ w K := by
              clear ihK
              induction K with
              | zero => exact le_refl _
              | succ K ih0 => exact le_trans ih0 (hw_mono K)
            have h2 : w K ≤ w (K + 1) := hw_mono K
            omega
        calc B_jump.card
            = ∑ _k ∈ B_jump, 1 := by simp
          _ ≤ ∑ k ∈ B_jump, (w (k + 1) - w k) := Finset.sum_le_sum fun k hk => by
              have := (Finset.mem_filter.mp hk).2; omega
          _ ≤ ∑ k ∈ Finset.range K_max, (w (k + 1) - w k) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = w K_max - w 0 := htele K_max
          _ ≤ N := by have := (hw_bounds K_max).2; dsimp only [w, N]; omega
      have hdom_strict : StrictMono (fun k => σ^[k] f_start) := by
        apply strictMono_nat_of_lt_succ
        intro k; have := (hw_bounds k).1; omega
      have hB_spec_card : B_spec.card ≤ N := by
        have hex : ∀ k ∈ B_spec, ∃ c ∈ specialLetters f, ∃ s : ℕ, c.1.1 = some s ∧
            σ^[k] f_start ≤ s ∧ s < σ^[k + 1] f_start :=
          fun k hk => (Finset.mem_filter.mp hk).2
        let pick : ℕ → Let := fun k =>
          if hk : k ∈ B_spec then (hex k hk).choose else letZero
        have hpick_mem : ∀ k ∈ B_spec, pick k ∈ specialLetters f := by
          intro k hk; simp only [pick, hk, ↓reduceDIte]; exact (hex k hk).choose_spec.1
        have hpick_inj : Set.InjOn pick (B_spec : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ ∈ B_spec := Finset.mem_coe.mp hk₁
          have hk₂' : k₂ ∈ B_spec := Finset.mem_coe.mp hk₂
          simp only [pick, hk₁', hk₂', ↓reduceDIte] at heq
          rcases (hex k₁ hk₁').choose_spec.2 with ⟨s₁, hs₁, hlo₁, hhi₁⟩
          rcases (hex k₂ hk₂').choose_spec.2 with ⟨s₂, hs₂, hlo₂, hhi₂⟩
          rw [heq] at hs₁
          have hseq : s₁ = s₂ := Option.some.inj (hs₁.symm.trans hs₂)
          subst hseq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : σ^[k₁ + 1] f_start ≤ σ^[k₂] f_start := hdom_strict.monotone (by omega)
            omega
          · have : σ^[k₂ + 1] f_start ≤ σ^[k₁] f_start := hdom_strict.monotone (by omega)
            omega
        calc B_spec.card
            = (B_spec.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
          _ ≤ (specialLetters f).card := Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
          _ ≤ N := specialLetters_card_le f
      have hB_card : B.card ≤ 2 * N + 1 := by
        calc B.card
            ≤ (B_jump ∪ B_spec).card + 1 := Finset.card_insert_le _ _
          _ ≤ B_jump.card + B_spec.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ N + N + 1 := by omega
          _ = 2 * N + 1 := by omega
      rcases exists_disjoint_block h0_mem hB_card (by omega : 1 ≤ M + 2)
          (by simpa [show 2 * N + 1 + 1 = 2 * N + 2 by omega] using hK_ge) with
        ⟨p, hp1, hpK, hnotB⟩
      let d := w p
      have hd_pos : 1 ≤ d := (hw_bounds p).1
      -- All `j < M + 2` have `w (p + j) = w (p + j + 1)`
      have hw_const : ∀ j ≤ M + 1, w (p + j) = d := by
        intro j hj
        induction j with
        | zero => simp [d]
        | succ j ihj =>
          have hnot_jump : p + j ∉ B_jump := by
            intro hmem
            exact hnotB j (by omega) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
          have hlt_K : p + j < K_max := by omega
          have hnotlt : ¬ (w (p + j) < w (p + j + 1)) := by
            intro hlt
            exact hnot_jump (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_K, hlt⟩)
          have hle : w (p + j) ≤ w (p + j + 1) := hw_mono (p + j)
          have heq : w (p + j + 1) = w (p + j) := by omega
          rw [show p + (j + 1) = p + j + 1 by omega, heq, ihj (by omega)]
      have hdom_eq : ∀ j ≤ M + 2, σ^[p + j] f_start = σ^[p] f_start + j * d := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          have hstep : w (p + j) = d := hw_const j (by omega)
          have hlt : σ^[p + j] f_start ≤ σ^[p + j + 1] f_start :=
            le_of_lt (hdom_strict (Nat.lt_succ_self _))
          have heq : σ^[p + (j + 1)] f_start = σ^[p + j] f_start + w (p + j) := by
            dsimp only [w]; rw [show p + (j + 1) = p + j + 1 by omega]; omega
          rw [heq, ihj (by omega), hstep]; ring
      have hno_spec : ∀ c ∈ specialLetters f, ∀ s : ℕ, c.1.1 = some s →
          ¬ (σ^[p] f_start ≤ s ∧ s < σ^[p] f_start + (M + 2) * d) := by
        intro c hc s hcs ⟨hlo, hhi⟩
        let j := (s - σ^[p] f_start) / d
        have hj_lt : j < M + 2 := by
          rw [Nat.div_lt_iff_lt_mul hd_pos]; omega
        have hdm := Nat.div_add_mod (s - σ^[p] f_start) d
        have hmod := Nat.mod_lt (s - σ^[p] f_start) hd_pos
        have hs_lo : σ^[p + j] f_start ≤ s := by
          rw [hdom_eq j (by omega)]; rw [Nat.mul_comm] at hdm; dsimp only [j]; omega
        have hs_hi : s < σ^[p + j + 1] f_start := by
          rw [show p + j + 1 = p + (j + 1) by omega, hdom_eq (j + 1) (by omega)]
          rw [Nat.mul_comm] at hdm
          have : (j + 1) * d = j * d + d := by ring
          dsimp only [j] at this ⊢; omega
        have hmem_spec : p + j ∈ B_spec :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨c, hc, s, hcs, hs_lo, hs_hi⟩⟩
        exact hnotB j hj_lt (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem_spec))
      rcases oneMover_quiet_run_shorten r h hpos l hl_pos f σ hσ E hf_exp hcop hmov
          f_start hf_below hf_above hw_bounds hw_mono K_max hK_bound p d hp1 hpK hd_pos
          hdom_eq hno_spec with
        ⟨f₁, σ₁, hσ₁, K₁, hK₁_lt, hf₁_exp, hcop₁, hmov₁, hle₁, hf₁_below, hf₁_above,
          hw₁_bounds, hw₁_mono, hK₁_bound⟩
      rcases ih K₁ hK₁_lt f₁ σ₁ hσ₁ hf₁_exp hcop₁ hmov₁ hf₁_below hf₁_above hw₁_bounds
          hw₁_mono hK₁_bound with
        ⟨f₂, σ₂, hσ₂, K₂, hK₂_lt, hf₂_exp, hcop₂, hmov₂, hle₂, hw₂_le, hK₂_bound⟩
      exact ⟨f₂, σ₂, hσ₂, K₂, hK₂_lt, hf₂_exp, hcop₂, hmov₂,
        fun a => le_trans (hle₂ a) (hle₁ a), hw₂_le, hK₂_bound⟩

/-- **Zero-mover seed compression**: If `P.movs = []` and `PosOps P`, restricting to
    `specialLetters f` and pulling back along the order-preserving enumeration of its seeds
    yields a copy `f₁ ≤ f` with all seeds `< n^2 + 2n` and all exponents in `E` (`E.card ≤ n^2 + 2n`). -/
lemma zeroMover_compress {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} {P : JPat n} (hpos : PosOps P)
    (f : Fin n → LFun) (hcop : Cop r h P.facts (fun a => pt r h (ofFun (f a)))) :
    ∃ (f₁ : Fin n → LFun) (E : Finset (List ℕ)),
      E.card ≤ n * n + 2 * n ∧
      (∀ a : Fin n, ∀ c ∈ (f₁ a).support, c.1.2 ∈ E) ∧
      Cop r h P.facts (fun a => pt r h (ofFun (f₁ a))) ∧
      (∀ a : Fin n, pt r h (ofFun (f₁ a)) ≤ pt r h (ofFun (f a))) ∧
      (∀ a : Fin n, ∀ c ∈ (f₁ a).support, ∀ s : ℕ, c.1.1 = some s → s < n * n + 2 * n) := by
  let S := specialLetters f
  have hS_card : S.card ≤ n * n + 2 * n := specialLetters_card_le f
  let S_seeds : Finset ℕ := S.biUnion (fun c => c.1.1.toFinset)
  let E : Finset (List ℕ) := S.image (fun c => c.1.2)
  have hE_card : E.card ≤ n * n + 2 * n := le_trans Finset.card_image_le hS_card
  have hSs_card : S_seeds.card ≤ n * n + 2 * n := by
    calc S_seeds.card
        ≤ ∑ c ∈ S, c.1.1.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 1 := Finset.sum_le_sum fun c _ => by cases c.1.1 <;> simp
      _ = S.card := by simp
      _ ≤ n * n + 2 * n := hS_card
  let f₀ : Fin n → LFun := fun a => restrictF (S : Set Let) (f a)
  have hcop₀ : Cop r h P.facts (fun a => pt r h (ofFun (f₀ a))) :=
    (restrictF_preserves_cop r h hpos f (S : Set Let) (fun _ hc => hc) hcop).1
  have hle₀ : ∀ a : Fin n, pt r h (ofFun (f₀ a)) ≤ pt r h (ofFun (f a)) := fun a =>
    pt_ofFun_le_of_pointwise_le r h (fun c => by
      dsimp only [f₀]; rw [restrictF_apply]; split_ifs <;> simp)
  have hf₀_sub : ∀ a : Fin n, ∀ c ∈ (f₀ a).support, c ∈ S := by
    intro a c hc
    rw [Finsupp.mem_support_iff] at hc
    dsimp only [f₀] at hc; rw [restrictF_apply] at hc
    split_ifs at hc with hmem
    · exact hmem
    · exact absurd rfl hc
  let B := S_seeds.sup id + 1
  let e : ℕ → ℕ := fun k =>
    if hk : k < S_seeds.card then S_seeds.orderEmbOfFin rfl ⟨k, hk⟩
    else B + (k - S_seeds.card)
  have he : StrictMono e := by
    intro i j hij
    dsimp only [e]
    split_ifs with hi hj hj
    · exact (S_seeds.orderEmbOfFin rfl).strictMono hij
    · have hmem : S_seeds.orderEmbOfFin rfl ⟨i, hi⟩ ∈ S_seeds :=
        Finset.orderEmbOfFin_mem S_seeds rfl ⟨i, hi⟩
      have hleB : S_seeds.orderEmbOfFin rfl ⟨i, hi⟩ ≤ S_seeds.sup id :=
        Finset.le_sup (f := id) hmem
      omega
    · omega
    · omega
  have hrange : ∀ a : Fin n, ∀ c ∈ (f₀ a).support, ∀ s : ℕ, c.1.1 = some s → s ∈ Set.range e := by
    intro a c hc s hcs
    have hcS : c ∈ S := hf₀_sub a c hc
    have hs : s ∈ S_seeds :=
      Finset.mem_biUnion.mpr ⟨c, hcS, by simp [hcs]⟩
    have hrange_emb : s ∈ Set.range (S_seeds.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    rcases hrange_emb with ⟨idx, hidx⟩
    exact ⟨idx.1, by simp [e, idx.2, hidx]⟩
  choose f₁ hf₁_map using fun a => exists_pullback_mapDomain he (f₀ a) (hrange a)
  have hpull := pullback_preserves_cop r h P.facts he f₀ f₁ (fun a => (hf₁_map a).1) hcop₀
  have hcop₁ : Cop r h P.facts (fun a => pt r h (ofFun (f₁ a))) := hpull.1
  have hle₁ : ∀ a : Fin n, pt r h (ofFun (f₁ a)) ≤ pt r h (ofFun (f₀ a)) := hpull.2
  have hf₁_supp : ∀ a : Fin n, ∀ c ∈ (f₁ a).support, renLet e c ∈ (f₀ a).support :=
    fun a => (hf₁_map a).2
  refine ⟨f₁, E, hE_card, ?_, hcop₁, fun a => le_trans (hle₁ a) (hle₀ a), ?_⟩
  · intro a c hc
    have hmem : renLet e c ∈ S := hf₀_sub a _ (hf₁_supp a c hc)
    exact Finset.mem_image.mpr ⟨renLet e c, hmem, rfl⟩
  · intro a c hc s hcs
    have hmem : renLet e c ∈ S := hf₀_sub a _ (hf₁_supp a c hc)
    have hes : e s ∈ S_seeds :=
      Finset.mem_biUnion.mpr ⟨renLet e c, hmem, by simp [renLet, ren, hcs]⟩
    have hleB : e s ≤ S_seeds.sup id := Finset.le_sup (f := id) hes
    by_contra hge
    have hnotlt : ¬ (s < S_seeds.card) := by omega
    have : e s = B + (s - S_seeds.card) := by simp [e, hnotlt]
    omega

/-- Explicit computable upper bound on the seed indices needed for a positive-op
    `≤ 1`-mover pattern on `m` variables. -/
def posOneMoverSeedBound (m : ℕ) : ℕ :=
  let N := m * m + 2 * m
  N + (2 * N + 2) * (partRelBound m + 2) * N

/-- Explicit computable upper bound on the seed indices needed for an arbitrary
    `≤ 1`-mover pattern `P : JPat n` (accounting for the Step 1 positive-op extension
    of size `m ≤ n + negCount P`). -/
def oneMoverSeedBound {n : ℕ} (P : JPat n) : ℕ :=
  posOneMoverSeedBound (n + negCount P)

lemma posOneMoverSeedBound_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    posOneMoverSeedBound m₁ ≤ posOneMoverSeedBound m₂ := by
  dsimp only [posOneMoverSeedBound, partRelBound]
  have hN : m₁ * m₁ + 2 * m₁ ≤ m₂ * m₂ + 2 * m₂ := by nlinarith
  have hP : 2 ^ ((2 * m₁ + 1) ^ 2) ≤ 2 ^ ((2 * m₂ + 1) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hmul : (2 * (m₁ * m₁ + 2 * m₁) + 2) * (2 ^ ((2 * m₁ + 1) ^ 2) + 2) * (m₁ * m₁ + 2 * m₁) ≤
      (2 * (m₂ * m₂ + 2 * m₂) + 2) * (2 ^ ((2 * m₂ + 1) ^ 2) + 2) * (m₂ * m₂ + 2 * m₂) := by
    apply Nat.mul_le_mul _ hN
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **Main Bounded-Seed Theorem for `≤ 1`-mover `JPat` patterns**:
    For ANY `P : JPat n` with `P.movs.length ≤ 1` and ANY copy `x` of `P` in `(plus r h).Iter ℕ`,
    there exists a shrunken copy `f' : Fin n → LFun` of `P` with:
    1. `∀ a, pt r h (ofFun (f' a)) ≤ x a` (pointwise `≤`),
    2. every seed `s` appearing in `f'` satisfies `s < oneMoverSeedBound P`, and
    3. every exponent appearing in `f'` belongs to a finite set `E` of cardinality
       `≤ (n + negCount P)^2 + 2 * (n + negCount P)`. -/
theorem oneMover_shrink_bounded_seeds {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} (P : JPat n) (hmovs : P.movs.length ≤ 1)
    (x : Fin n → (plus r h).Iter ℕ) (hcop : JCop r h P x) :
    ∃ (f' : Fin n → LFun) (E : Finset (List ℕ)),
      E.card ≤ (n + negCount P) * (n + negCount P) + 2 * (n + negCount P) ∧
      (∀ a : Fin n, ∀ c ∈ (f' a).support, c.1.2 ∈ E) ∧
      JCop r h P (fun a => pt r h (ofFun (f' a))) ∧
      (∀ a : Fin n, pt r h (ofFun (f' a)) ≤ x a) ∧
      (∀ a : Fin n, ∀ c ∈ (f' a).support, ∀ s : ℕ, c.1.1 = some s → s < oneMoverSeedBound P) := by
  -- Step 1: extend `P` to a positive-op pattern `Q : JPat m` (`m ≤ n + negCount P`)
  rcases exists_posOps_extension r h P x hcop with
    ⟨m, hm_le, e, Q, y, hQ_pos, hQ_movs_len, _, hy_ext, hy_cop, hback⟩
  -- Represent `y` as `LFun`s
  choose f hf using fun b : Fin m => exists_fun_of_iter r h (y b)
  have hf_cop : Cop r h Q.facts (fun b => pt r h (ofFun (f b))) := by
    have hfun : (fun b => pt r h (ofFun (f b))) = y := funext hf
    rw [hfun]; exact hy_cop.1
  have hN_mono : m * m + 2 * m ≤ (n + negCount P) * (n + negCount P) + 2 * (n + negCount P) := by
    nlinarith
  have hB_mono : posOneMoverSeedBound m ≤ oneMoverSeedBound P :=
    posOneMoverSeedBound_mono hm_le
  -- Split on `Q.movs` (`[]` vs `[l]`)
  cases hQm : Q.movs with
  | nil =>
    rcases zeroMover_compress r h hQ_pos f hf_cop with
      ⟨f₁, E, hE_card, hf₁_exp, hcop₁, hle₁, hseeds₁⟩
    have hJCop₁ : JCop r h Q (fun b => pt r h (ofFun (f₁ b))) :=
      ⟨hcop₁, by rw [hQm]; intro _ hm; cases hm⟩
    refine ⟨fun a => f₁ (e a), E, le_trans hE_card hN_mono, fun a => hf₁_exp (e a),
      hback _ hJCop₁, fun a => by rw [← hy_ext a, ← hf (e a)]; exact hle₁ (e a), ?_⟩
    intro a c hc s hcs
    have h1 := hseeds₁ (e a) c hc s hcs
    have h2 : m * m + 2 * m ≤ posOneMoverSeedBound m := by
      dsimp only [posOneMoverSeedBound]; omega
    omega
  | cons l rest =>
    have hrest : rest = [] := by
      have : (l :: rest).length ≤ 1 := by rw [← hQm, hQ_movs_len]; exact hmovs
      cases rest with
      | nil => rfl
      | cons _ _ => simp at this
    subst hrest
    have hl_pos : ∀ q ∈ l, q.2.2 = true := hQ_pos.2 l (by rw [hQm]; exact List.mem_cons_self ..)
    rcases hy_cop.2 l (by rw [hQm]; exact List.mem_cons_self ..) with ⟨σ, hσ, hσ_sat⟩
    have hmov_f : ∀ q ∈ l, (f q.1).mapDomain (renLet σ) = f q.2.1 := by
      intro q hq
      have hsat := hσ_sat q hq
      have hqp := hl_pos q hq
      rw [hqp] at hsat
      simp only [iff_true] at hsat
      rw [← hf q.1, ← hf q.2.1, ext_pt_ofFun r h hσ, pt_ofFun_eq_iff] at hsat
      exact hsat
    -- Step 2: compress to orbits of special letters
    rcases oneMover_step2 r h hQ_pos l hQm f hf_cop σ hσ hmov_f with
      ⟨f₁, σ₁, hσ₁, E, hE_card, hf₁_exp, hcop₁, hmov₁, hle₁, hfixed | hmoving⟩
    · -- Fixed case: seeds already `< m^2 + 2m ≤ oneMoverSeedBound P`
      have hJCop₁ : JCop r h Q (fun b => pt r h (ofFun (f₁ b))) := by
        refine ⟨hcop₁, ?_⟩
        rw [hQm]; intro l' hl'
        simp only [List.mem_singleton] at hl'; subst hl'
        refine ⟨σ₁, hσ₁, fun q hq => ?_⟩
        have hqp := hl_pos q hq
        rw [hqp]; simp only [iff_true]
        rw [ext_pt_ofFun r h hσ₁, pt_ofFun_eq_iff]
        exact hmov₁ q hq
      refine ⟨fun a => f₁ (e a), E, le_trans hE_card hN_mono, fun a => hf₁_exp (e a),
        hback _ hJCop₁, fun a => by rw [← hy_ext a, ← hf (e a)]; exact hle₁ (e a), ?_⟩
      intro a c hc s hcs
      have h1 := hfixed (e a) c hc s hcs
      have h2 : m * m + 2 * m ≤ posOneMoverSeedBound m := by
        dsimp only [posOneMoverSeedBound]; omega
      omega
    · -- Moving case: apply Step 3 loop
      rcases hmoving with ⟨f_start, hf_start_le, hf_below, hf_above, hw_bounds, hw_mono⟩
      -- Find an initial `K_max` such that all seeds in `f₁` are `< σ₁^[K_max] f_start`
      let allSeeds : Finset ℕ :=
        Finset.univ.biUnion fun b : Fin m => (f₁ b).support.biUnion fun c => c.1.1.toFinset
      let K_max := allSeeds.sup id + 1
      have hiter_ge : ∀ k : ℕ, f_start + k ≤ σ₁^[k] f_start := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          have := hf_above (σ₁^[k] f_start) (by omega)
          omega
      have hK_bound : ∀ b : Fin m, ∀ c ∈ (f₁ b).support, ∀ s : ℕ, c.1.1 = some s →
          s < σ₁^[K_max] f_start := by
        intro b c hc s hcs
        have hs_mem : s ∈ allSeeds :=
          Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
            Finset.mem_biUnion.mpr ⟨c, hc, by simp [hcs]⟩⟩
        have hs_le : s ≤ allSeeds.sup id := Finset.le_sup (f := id) hs_mem
        have := hiter_ge K_max
        omega
      rcases oneMover_step3_loop r h hQ_pos l hl_pos E f_start K_max f₁ σ₁ hσ₁ hf₁_exp
          hcop₁ hmov₁ hf_below hf_above hw_bounds hw_mono hK_bound with
        ⟨f₂, σ₂, hσ₂, K₂, hK₂_lt, hf₂_exp, hcop₂, hmov₂, hle₂, hw₂_le, hK₂_bound⟩
      have hJCop₂ : JCop r h Q (fun b => pt r h (ofFun (f₂ b))) := by
        refine ⟨hcop₂, ?_⟩
        rw [hQm]; intro l' hl'
        simp only [List.mem_singleton] at hl'; subst hl'
        refine ⟨σ₂, hσ₂, fun q hq => ?_⟩
        have hqp := hl_pos q hq
        rw [hqp]; simp only [iff_true]
        rw [ext_pt_ofFun r h hσ₂, pt_ofFun_eq_iff]
        exact hmov₂ q hq
      -- Bound `σ₂^[K₂] f_start ≤ posOneMoverSeedBound m`
      have hiter_ub : ∀ k : ℕ, σ₂^[k] f_start ≤ f_start + k * (m * m + 2 * m) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          have hw := hw₂_le k
          have hle_step : σ₂^[k] f_start ≤ σ₂^[k + 1] f_start := by
            rw [Function.iterate_succ_apply']; exact hσ₂.id_le _
          have : (k + 1) * (m * m + 2 * m) = k * (m * m + 2 * m) + (m * m + 2 * m) := by ring
          omega
      refine ⟨fun a => f₂ (e a), E, le_trans hE_card hN_mono, fun a => hf₂_exp (e a),
        hback _ hJCop₂, fun a => by
          rw [← hy_ext a, ← hf (e a)]; exact le_trans (hle₂ (e a)) (hle₁ (e a)), ?_⟩
      intro a c hc s hcs
      have h1 := hK₂_bound (e a) c hc s hcs
      have h2 := hiter_ub K₂
      have h3 : K₂ * (m * m + 2 * m) ≤
          (2 * (m * m + 2 * m) + 2) * (partRelBound m + 2) * (m * m + 2 * m) :=
        Nat.mul_le_mul_right _ (le_of_lt hK₂_lt)
      have h4 : f_start + K₂ * (m * m + 2 * m) ≤ posOneMoverSeedBound m := by
        dsimp only [posOneMoverSeedBound]; omega
      omega

/-- **Minimal-Copy Bounded-Seed Corollary for `≤ 1`-mover `JPat` patterns**:
    Every pointwise-minimal copy `x` of a `≤ 1`-mover pattern `P : JPat n` in `(plus r h).Iter ℕ`
    has a canonical `LFun` representation whose seeds are all strictly less than
    `oneMoverSeedBound P` and whose exponents lie in a finite set of cardinality
    `≤ (n + negCount P)^2 + 2 * (n + negCount P)`. -/
theorem oneMover_minimal_copy_bounded {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {n : ℕ} (P : JPat n) (hmovs : P.movs.length ≤ 1)
    (x : Fin n → (plus r h).Iter ℕ) (hcop : JCop r h P x)
    (hmin : ∀ y : Fin n → (plus r h).Iter ℕ, JCop r h P y → (∀ a : Fin n, y a ≤ x a) → y = x) :
    ∃ (f : Fin n → LFun) (E : Finset (List ℕ)),
      (∀ a : Fin n, pt r h (ofFun (f a)) = x a) ∧
      E.card ≤ (n + negCount P) * (n + negCount P) + 2 * (n + negCount P) ∧
      (∀ a : Fin n, ∀ c ∈ (f a).support, c.1.2 ∈ E) ∧
      (∀ a : Fin n, ∀ c ∈ (f a).support, ∀ s : ℕ, c.1.1 = some s → s < oneMoverSeedBound P) := by
  rcases oneMover_shrink_bounded_seeds r h P hmovs x hcop with
    ⟨f', E, hE_card, hf'_exp, hcop', hle', hseeds'⟩
  have heq : (fun a => pt r h (ofFun (f' a))) = x := hmin _ hcop' hle'
  exact ⟨f', E, fun a => congrFun heq a, hE_card, hf'_exp, hseeds'⟩

end LogicUnity.CrossRepo.GeminiMeasSmallClassLean

#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.exists_posOps_extension
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.restrictF_preserves_cop
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.singleTerm_shrink_to_special
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.exists_strictMono_extending_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.partRel_shorten
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_step2
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_shrink_bounded_seeds
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_minimal_copy_bounded
