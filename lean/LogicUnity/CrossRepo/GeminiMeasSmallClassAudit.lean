import LogicUnity.CrossRepo.GeminiMeasBothOmega
import Mathlib.Data.Nat.Nth

/-!
# Independent second-reader audit of `measure-small-class` (BLOCKED-OPUS56 Row 29)

This module formalizes in Lean 4 the load-bearing mathematical mechanisms of
`agents-2026-12-23/measure-small-class/NOTE.md` (Sections 1, 3, and 4):

1. **Part 1 (Step 3 — Finite monoid of partition-relations and uniform quiet-run shortening)**:
   `PartRel m`, `PartRel.comp_holds_iff`, `PartRel.pow1_periodic`, and `quietRun_shorten_uniform`:
   homogeneous coordinate/zero equality relations on `ℕ^m × ℕ^m` form a finite monoid closed
   under existential relational composition over `ℕ`, so any quiet run of length `q ≥ 1` between
   two busy domains can be shortened to length `q' ≤ min q (Fintype.card (PartRel m))` preserving
   the endpoint relation simultaneously for *all* active orbits and *all* exponents.
2. **Part 2 (Steps 2 & 3 — Structure of `StrictMono σ : ℕ → ℕ`)**:
   `strictMono_fixed_below`, `strictMono_domains_partition`, `strictMono_orbit_order_invariant`,
   `strictMono_full_orbit_finite_fixed`, and `strictMono_full_orbit_infinite_renumber`.
3. **Part 3 ("Movers on single terms" — Exact linear characterization of finite `StrictMono` extension)**:
   `exists_strictMono_extending_iff`.
4. **Part 4 (Step 4 — Exponent decomposition and `+ ω^j` law on `MainMeasCalc.norm`)**:
   `norm_append_singleton_hi` and `norm_append_singleton_lo`.
5. **Part 5 (Section 1 — Mover count of `GeminiMeasBothOmega.compilePat`)**:
   `compilePat_movs_length`.
-/

namespace LogicUnity.CrossRepo.GeminiMeasSmallClassAudit

open LogicUnity.CrossRepo.MainMeasCalc (norm put)
open LogicUnity.CrossRepo.GeminiMeasBothOmega (DiophSys DiophEq compilePat eqExtraMovs)

set_option autoImplicit false

/-! ### Part 1: Finite monoid of partition-relations and uniform quiet-run shortening (Step 3) -/

section PartRelSection

/-- Indices for a binary partition-relation on `ℕ^m × ℕ^m`: `none` is constant `0`,
    `some (.inl i)` is left coordinate `i`, `some (.inr i)` is right coordinate `i`. -/
abbrev Idx (m : ℕ) := Option (Fin m ⊕ Fin m)

/-- Evaluate an index on a pair of vectors `(u, w)` with `none ↦ 0`. -/
def evalPair {m : ℕ} (u w : Fin m → ℕ) : Idx m → ℕ
  | none => 0
  | some (.inl i) => u i
  | some (.inr i) => w i

/-- A partition-relation on `ℕ^m × ℕ^m`: an equivalence relation on `Idx m` stored as a Boolean
    matrix. -/
structure PartRel (m : ℕ) where
  rel : Idx m → Idx m → Bool
  refl : ∀ a, rel a a = true
  symm : ∀ a b, rel a b = true → rel b a = true
  trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true

@[ext]
theorem PartRel.ext {m : ℕ} {R S : PartRel m} (h : R.rel = S.rel) : R = S := by
  cases R; cases S; simp only [mk.injEq]; exact h

noncomputable instance instFintypePartRel (m : ℕ) : Fintype (PartRel m) := by
  classical
  refine Fintype.ofEquiv
    { r : Idx m → Idx m → Bool //
        (∀ a, r a a = true) ∧
        (∀ a b, r a b = true → r b a = true) ∧
        (∀ a b c, r a b = true → r b c = true → r a c = true) }
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun R => ⟨R.rel, R.refl, R.symm, R.trans⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Semantics of a partition-relation on `(u, w)`. -/
def PartRel.Holds {m : ℕ} (R : PartRel m) (u w : Fin m → ℕ) : Prop :=
  ∀ a b : Idx m, R.rel a b = true → evalPair u w a = evalPair u w b

/-- Two partition-relations with the same `Holds` predicate are equal. -/
theorem PartRel.ext_of_holds {m : ℕ} {R S : PartRel m}
    (h : ∀ u w, R.Holds u w ↔ S.Holds u w) : R = S := by
  ext a b
  suffices ∀ (P Q : PartRel m), (∀ u w, P.Holds u w → Q.Holds u w) →
      Q.rel a b = true → P.rel a b = true by
    cases hR : R.rel a b <;> cases hS : S.rel a b
    · rfl
    · exfalso; have := this R S (fun u w => (h u w).mp) hS; rw [hR] at this; exact Bool.false_ne_true this
    · exfalso; have := this S R (fun u w => (h u w).mpr) hR; rw [hS] at this; exact Bool.false_ne_true this
    · rfl
  intro P Q hPQ hab
  by_contra hP
  let val : Idx m → ℕ := fun x =>
    if P.rel x none = true then 0
    else if P.rel x a = true then 1
    else 2
  let u : Fin m → ℕ := fun i => val (some (.inl i))
  let w : Fin m → ℕ := fun i => val (some (.inr i))
  have hev : ∀ x : Idx m, evalPair u w x = val x := by
    intro x
    cases x with
    | none => simp [evalPair, val, P.refl]
    | some s => cases s <;> rfl
  have hP_holds : P.Holds u w := by
    intro x y hxy
    rw [hev, hev]
    have h1 : P.rel x none = P.rel y none := by
      cases hx : P.rel x none <;> cases hy : P.rel y none
      · rfl
      · exfalso; have := P.trans x y none hxy hy; rw [hx] at this; exact Bool.false_ne_true this
      · exfalso; have := P.trans y x none (P.symm x y hxy) hx; rw [hy] at this; exact Bool.false_ne_true this
      · rfl
    have h2 : P.rel x a = P.rel y a := by
      cases hx : P.rel x a <;> cases hy : P.rel y a
      · rfl
      · exfalso; have := P.trans x y a hxy hy; rw [hx] at this; exact Bool.false_ne_true this
      · exfalso; have := P.trans y x a (P.symm x y hxy) hx; rw [hy] at this; exact Bool.false_ne_true this
      · rfl
    simp only [val, h1, h2]
  have hQ_eq := hPQ u w hP_holds a b hab
  rw [hev, hev] at hQ_eq
  have hba : P.rel b a = false := Bool.eq_false_iff.mpr (fun h' => hP (P.symm b a h'))
  by_cases ha0 : P.rel a none = true
  · have hb0 : P.rel b none = false :=
      Bool.eq_false_iff.mpr (fun h' => hP (P.trans a none b ha0 (P.symm b none h')))
    simp [val, ha0, hb0, hba] at hQ_eq
  · have ha0' : P.rel a none = false := Bool.eq_false_iff.mpr ha0
    by_cases hb0 : P.rel b none = true
    · simp [val, ha0', P.refl a, hb0] at hQ_eq
    · have hb0' : P.rel b none = false := Bool.eq_false_iff.mpr hb0
      simp [val, ha0', P.refl a, hb0', hba] at hQ_eq

/-- Build the `PartRel` generated by an arbitrary relation on `Idx m`. -/
noncomputable def PartRel.ofGen {m : ℕ} (g : Idx m → Idx m → Prop) : PartRel m where
  rel := fun a b => by classical exact decide (Relation.EqvGen g a b)
  refl := fun a => by classical exact decide_eq_true (Relation.EqvGen.refl a)
  symm := fun a b h => by
    classical exact decide_eq_true (Relation.EqvGen.symm a b (of_decide_eq_true h))
  trans := fun a b c h1 h2 => by
    classical exact decide_eq_true (Relation.EqvGen.trans a b c (of_decide_eq_true h1) (of_decide_eq_true h2))

theorem PartRel.ofGen_holds_iff {m : ℕ} (g : Idx m → Idx m → Prop) (u w : Fin m → ℕ) :
    (PartRel.ofGen g).Holds u w ↔ ∀ a b, g a b → evalPair u w a = evalPair u w b := by
  constructor
  · intro h a b hab
    exact h a b (by classical exact decide_eq_true (Relation.EqvGen.rel a b hab))
  · intro h a b hab
    have heqv : Relation.EqvGen g a b := by
      classical exact of_decide_eq_true hab
    clear hab
    induction heqv with
    | rel x y hxy => exact h x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Three-column indices `(none = 0, left, mid, right)` for relational composition. -/
abbrev Idx3 (m : ℕ) := Option (Fin m ⊕ Fin m ⊕ Fin m)

def embedL {m : ℕ} : Idx m → Idx3 m
  | none => none
  | some (.inl i) => some (.inl i)
  | some (.inr i) => some (.inr (.inl i))

def embedR {m : ℕ} : Idx m → Idx3 m
  | none => none
  | some (.inl i) => some (.inr (.inl i))
  | some (.inr i) => some (.inr (.inr i))

def embedLR {m : ℕ} : Idx m → Idx3 m
  | none => none
  | some (.inl i) => some (.inl i)
  | some (.inr i) => some (.inr (.inr i))

def evalTriple {m : ℕ} (u v w : Fin m → ℕ) : Idx3 m → ℕ
  | none => 0
  | some (.inl i) => u i
  | some (.inr (.inl i)) => v i
  | some (.inr (.inr i)) => w i

/-- Generator on 3 columns joining `R` on `(left, mid)` and `S` on `(mid, right)`. -/
def compGen {m : ℕ} (R S : PartRel m) (x y : Idx3 m) : Prop :=
  (∃ a b : Idx m, R.rel a b = true ∧ x = embedL a ∧ y = embedL b) ∨
  (∃ a b : Idx m, S.rel a b = true ∧ x = embedR a ∧ y = embedR b)

/-- Relational composition of two partition-relations. -/
noncomputable def PartRel.comp {m : ℕ} (R S : PartRel m) : PartRel m where
  rel := fun a b => by classical exact decide (Relation.EqvGen (compGen R S) (embedLR a) (embedLR b))
  refl := fun a => by classical exact decide_eq_true (Relation.EqvGen.refl _)
  symm := fun a b h => by
    classical exact decide_eq_true (Relation.EqvGen.symm _ _ (of_decide_eq_true h))
  trans := fun a b c h1 h2 => by
    classical exact decide_eq_true (Relation.EqvGen.trans _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h2))

/-- **Key lemma of Step 3**: partition-relations are closed under relational composition over `ℕ`. -/
theorem PartRel.comp_holds_iff {m : ℕ} (R S : PartRel m) (u w : Fin m → ℕ) :
    (R.comp S).Holds u w ↔ ∃ v : Fin m → ℕ, R.Holds u v ∧ S.Holds v w := by
  classical
  constructor
  · intro hcomp
    let E := Relation.EqvGen (compGen R S)
    have hE_lr : ∀ a b : Idx m, E (embedLR a) (embedLR b) → evalPair u w a = evalPair u w b := by
      intro a b hab
      exact hcomp a b (decide_eq_true hab)
    -- Assign each middle coordinate `i` the value of any `embedLR a` in its `E`-class, or `0`.
    let v : Fin m → ℕ := fun i =>
      if h : ∃ a : Idx m, E (embedLR a) (some (.inr (.inl i))) then
        evalPair u w h.choose
      else 0
    have heval3 : ∀ x y : Idx3 m, E x y → evalTriple u v w x = evalTriple u v w y := by
      -- Define a canonical value on all of `Idx3 m` and show it equals `evalTriple u v w`.
      let canon : Idx3 m → ℕ := fun x =>
        if h : ∃ a : Idx m, E (embedLR a) x then evalPair u w h.choose else 0
      have hcanon_eq : ∀ x : Idx3 m, evalTriple u v w x = canon x := by
        intro x
        cases x with
        | none =>
          have hex : ∃ a : Idx m, E (embedLR a) none := ⟨none, Relation.EqvGen.refl none⟩
          simp only [canon, hex, ↓reduceDIte]
          exact (hE_lr hex.choose none hex.choose_spec).symm
        | some s =>
          cases s with
          | inl i =>
            have hex : ∃ a : Idx m, E (embedLR a) (some (.inl i)) :=
              ⟨some (.inl i), Relation.EqvGen.refl _⟩
            simp only [canon, hex, ↓reduceDIte]
            exact (hE_lr hex.choose (some (.inl i)) hex.choose_spec).symm
          | inr s2 =>
            cases s2 with
            | inl i => rfl
            | inr i =>
              have hex : ∃ a : Idx m, E (embedLR a) (some (.inr (.inr i))) :=
                ⟨some (.inr i), Relation.EqvGen.refl _⟩
              simp only [canon, hex, ↓reduceDIte]
              exact (hE_lr hex.choose (some (.inr i)) hex.choose_spec).symm
      intro x y hxy
      rw [hcanon_eq x, hcanon_eq y]
      by_cases hx : ∃ a : Idx m, E (embedLR a) x
      · have hy : ∃ a : Idx m, E (embedLR a) y :=
          ⟨hx.choose, Relation.EqvGen.trans _ _ _ hx.choose_spec hxy⟩
        simp only [canon, hx, hy, ↓reduceDIte]
        exact hE_lr hx.choose hy.choose
          (Relation.EqvGen.trans _ _ _ hx.choose_spec
            (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ hy.choose_spec)))
      · have hy : ¬ ∃ a : Idx m, E (embedLR a) y := fun ⟨a, ha⟩ =>
          hx ⟨a, Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hxy)⟩
        simp only [canon, hx, hy, ↓reduceDIte]
    refine ⟨v, fun a b hab => ?_, fun a b hab => ?_⟩
    · have h1 := heval3 (embedL a) (embedL b)
        (Relation.EqvGen.rel _ _ (.inl ⟨a, b, hab, rfl, rfl⟩))
      have hL : ∀ z : Idx m, evalTriple u v w (embedL z) = evalPair u v z := by
        intro z; cases z with | none => rfl | some s => cases s <;> rfl
      rwa [hL, hL] at h1
    · have h1 := heval3 (embedR a) (embedR b)
        (Relation.EqvGen.rel _ _ (.inr ⟨a, b, hab, rfl, rfl⟩))
      have hR : ∀ z : Idx m, evalTriple u v w (embedR z) = evalPair v w z := by
        intro z; cases z with | none => rfl | some s => cases s <;> rfl
      rwa [hR, hR] at h1
  · rintro ⟨v, hR, hS⟩ a b hab
    have heqv : Relation.EqvGen (compGen R S) (embedLR a) (embedLR b) := of_decide_eq_true hab
    have hstep : ∀ x y, compGen R S x y → evalTriple u v w x = evalTriple u v w y := by
      rintro x y (⟨p, q, hpq, rfl, rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩)
      · have hL : ∀ z : Idx m, evalTriple u v w (embedL z) = evalPair u v z := by
          intro z; cases z with | none => rfl | some s => cases s <;> rfl
        rw [hL, hL]; exact hR p q hpq
      · have hR' : ∀ z : Idx m, evalTriple u v w (embedR z) = evalPair v w z := by
          intro z; cases z with | none => rfl | some s => cases s <;> rfl
        rw [hR', hR']; exact hS p q hpq
    have hgen : ∀ x y : Idx3 m, Relation.EqvGen (compGen R S) x y →
        evalTriple u v w x = evalTriple u v w y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy => exact hstep x y hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hev : evalTriple u v w (embedLR a) = evalTriple u v w (embedLR b) :=
      hgen _ _ heqv
    have hLR : ∀ z : Idx m, evalTriple u v w (embedLR z) = evalPair u w z := by
      intro z; cases z with | none => rfl | some s => cases s <;> rfl
    rwa [hLR, hLR] at hev

theorem PartRel.comp_assoc {m : ℕ} (R S T : PartRel m) :
    (R.comp S).comp T = R.comp (S.comp T) := by
  apply PartRel.ext_of_holds
  intro u w
  simp only [PartRel.comp_holds_iff]
  constructor
  · rintro ⟨y, ⟨x, h1, h2⟩, h3⟩; exact ⟨x, h1, y, h2, h3⟩
  · rintro ⟨x, h1, y, h2, h3⟩; exact ⟨y, ⟨x, h1, h2⟩, h3⟩

/-- Positive powers of a partition-relation: `pow1 T k = T^{k+1}`. -/
noncomputable def PartRel.pow1 {m : ℕ} (T : PartRel m) : ℕ → PartRel m
  | 0 => T
  | k + 1 => (T.pow1 k).comp T

theorem PartRel.pow1_add {m : ℕ} (T : PartRel m) (a b : ℕ) :
    T.pow1 (a + b + 1) = (T.pow1 a).comp (T.pow1 b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, PartRel.pow1, ih, PartRel.pow1,
      PartRel.comp_assoc]

/-- **Periodicity of powers in the finite monoid `PartRel m`**: every `T^{k+1}` equals some
    `T^{k'+1}` with `k' ≤ k` and `k' < Fintype.card (PartRel m)`. -/
theorem PartRel.pow1_periodic {m : ℕ} (T : PartRel m) :
    ∀ k : ℕ, ∃ k' : ℕ, k' ≤ k ∧ k' < Fintype.card (PartRel m) ∧ T.pow1 k' = T.pow1 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < Fintype.card (PartRel m)
    · exact ⟨k, le_rfl, hlt, rfl⟩
    · let N := Fintype.card (PartRel m)
      have hcard : Fintype.card (PartRel m) < Fintype.card (Fin (N + 1)) := by
        simp [N]
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (N + 1) => T.pow1 x.val) hcard
      wlog hlt_ij : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt_ij)
          (fun h => hij (Fin.ext h.symm)))
      have hj_le_k : j.val ≤ k := by omega
      have hdiff_pos : 0 < j.val - i.val := by omega
      let k1 := k - (j.val - i.val)
      have hk1_lt : k1 < k := by omega
      have hpow_eq : T.pow1 k1 = T.pow1 k := by
        by_cases hjk : j.val = k
        · have : k1 = i.val := by omega
          rw [this, ← hjk, heq]
        · have hj_lt_k : j.val < k := lt_of_le_of_ne hj_le_k hjk
          let d := k - j.val - 1
          have hk_eq : k = j.val + d + 1 := by omega
          have hk1_eq : k1 = i.val + d + 1 := by omega
          rw [hk1_eq, hk_eq, PartRel.pow1_add, PartRel.pow1_add, heq]
      obtain ⟨k', hk'_le, hk'_lt, hk'_eq⟩ := ih k1 hk1_lt
      exact ⟨k', hk'_le.trans hk1_lt.le, hk'_lt, hk'_eq.trans hpow_eq⟩

/-- A quiet run of length `q ≥ 1` between endpoints `u` (in busy domain `k₀`) and `w` (in busy
    domain `k₁ = k₀ + q + 1`) subject to within-letter constraints `(Z, E)` at interior steps
    `1 ≤ t ≤ q` and mover constraints `M` at every step `t → t + 1` (`0 ≤ t ≤ q`). -/
def QuietRun {m : ℕ} (Z : Fin m → Prop) (E : Fin m → Fin m → Prop)
    (M : Fin m → Fin m → Prop) (q : ℕ) (u w : Fin m → ℕ) : Prop :=
  ∃ v : Fin (q + 2) → (Fin m → ℕ),
    v 0 = u ∧
    v ⟨q + 1, by omega⟩ = w ∧
    (∀ t : Fin q, (∀ i, Z i → v ⟨t.val + 1, by omega⟩ i = 0) ∧
                  (∀ i j, E i j → v ⟨t.val + 1, by omega⟩ i = v ⟨t.val + 1, by omega⟩ j)) ∧
    (∀ t : Fin (q + 1), ∀ i j, M i j → v ⟨t.val, by omega⟩ i = v ⟨t.val + 1, by omega⟩ j)

/-- The mover-step partition-relation `A` enforcing `M i j → u i = w j`. -/
noncomputable def movRel {m : ℕ} (M : Fin m → Fin m → Prop) : PartRel m :=
  PartRel.ofGen fun a b => ∃ i j : Fin m, M i j ∧ a = some (.inl i) ∧ b = some (.inr j)

/-- The combined one-step relation `T` enforcing `M` on `(u, w)` AND `(Z, E)` on `w`. -/
noncomputable def stepRel {m : ℕ} (Z : Fin m → Prop) (E : Fin m → Fin m → Prop)
    (M : Fin m → Fin m → Prop) : PartRel m :=
  PartRel.ofGen fun a b =>
    (∃ i j : Fin m, M i j ∧ a = some (.inl i) ∧ b = some (.inr j)) ∨
    (∃ i : Fin m, Z i ∧ a = some (.inr i) ∧ b = none) ∨
    (∃ i j : Fin m, E i j ∧ a = some (.inr i) ∧ b = some (.inr j))

theorem movRel_holds_iff {m : ℕ} (M : Fin m → Fin m → Prop) (u w : Fin m → ℕ) :
    (movRel M).Holds u w ↔ ∀ i j, M i j → u i = w j := by
  rw [movRel, PartRel.ofGen_holds_iff]
  constructor
  · intro h i j hij; exact h _ _ ⟨i, j, hij, rfl, rfl⟩
  · rintro h _ _ ⟨i, j, hij, rfl, rfl⟩; exact h i j hij

theorem stepRel_holds_iff {m : ℕ} (Z : Fin m → Prop) (E : Fin m → Fin m → Prop)
    (M : Fin m → Fin m → Prop) (u w : Fin m → ℕ) :
    (stepRel Z E M).Holds u w ↔
      (∀ i j, M i j → u i = w j) ∧ (∀ i, Z i → w i = 0) ∧ (∀ i j, E i j → w i = w j) := by
  rw [stepRel, PartRel.ofGen_holds_iff]
  constructor
  · intro h
    refine ⟨fun i j hij => h _ _ (.inl ⟨i, j, hij, rfl, rfl⟩),
            fun i hi => h _ _ (.inr (.inl ⟨i, hi, rfl, rfl⟩)),
            fun i j hij => h _ _ (.inr (.inr ⟨i, j, hij, rfl, rfl⟩))⟩
  · rintro ⟨hM, hZ, hE⟩ _ _ (⟨i, j, hij, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · exact hM i j hij
    · exact hZ i hi
    · exact hE i j hij

theorem PartRel.pow1_succ_left {m : ℕ} (T : PartRel m) (q : ℕ) :
    T.pow1 (q + 1) = T.comp (T.pow1 q) := by
  have := PartRel.pow1_add T 0 q
  simpa [PartRel.pow1, Nat.zero_add] using this

/-- Exact equivalence between a quiet run of length `q + 1` and `((stepRel Z E M).pow1 q).comp (movRel M)`. -/
theorem quietRun_iff_partRel {m : ℕ} (Z : Fin m → Prop) (E : Fin m → Fin m → Prop)
    (M : Fin m → Fin m → Prop) :
    ∀ (q : ℕ) (u w : Fin m → ℕ),
      QuietRun Z E M (q + 1) u w ↔
        (((stepRel Z E M).pow1 q).comp (movRel M)).Holds u w := by
  intro q
  induction q with
  | zero =>
    intro u w
    rw [PartRel.pow1, PartRel.comp_holds_iff]
    constructor
    · rintro ⟨v, hv0, hv2, hZE, hM⟩
      refine ⟨v ⟨1, by omega⟩, ?_, ?_⟩
      · rw [stepRel_holds_iff]
        refine ⟨fun i j hij => by rw [← hv0]; exact hM ⟨0, by omega⟩ i j hij,
                (hZE ⟨0, by omega⟩).1, (hZE ⟨0, by omega⟩).2⟩
      · rw [movRel_holds_iff]
        intro i j hij
        rw [← hv2]; exact hM ⟨1, by omega⟩ i j hij
    · rintro ⟨mid, hstep, hmov⟩
      rw [stepRel_holds_iff] at hstep
      rw [movRel_holds_iff] at hmov
      refine ⟨fun t => if t.val = 0 then u else if t.val = 1 then mid else w,
        rfl, rfl, ?_, ?_⟩
      · intro t; fin_cases t; exact ⟨hstep.2.1, hstep.2.2⟩
      · intro t; fin_cases t
        · exact hstep.1
        · exact hmov
  | succ q ih =>
    intro u w
    rw [PartRel.pow1_succ_left, PartRel.comp_assoc, PartRel.comp_holds_iff]
    constructor
    · rintro ⟨v, hv0, hvlast, hZE, hM⟩
      refine ⟨v ⟨1, by omega⟩, ?_, ?_⟩
      · rw [stepRel_holds_iff]
        refine ⟨fun i j hij => by rw [← hv0]; exact hM ⟨0, by omega⟩ i j hij,
                (hZE ⟨0, by omega⟩).1, (hZE ⟨0, by omega⟩).2⟩
      · rw [← ih]
        refine ⟨fun t => v ⟨t.val + 1, by omega⟩, rfl, hvlast, ?_, ?_⟩
        · intro t; exact hZE ⟨t.val + 1, by omega⟩
        · intro t; exact hM ⟨t.val + 1, by omega⟩
    · rintro ⟨v1, hstep, hrest⟩
      rw [stepRel_holds_iff] at hstep
      rw [← ih] at hrest
      obtain ⟨v', hv'0, hv'last, hZE', hM'⟩ := hrest
      refine ⟨fun t => if h0 : t.val = 0 then u else v' ⟨t.val - 1, by omega⟩,
        by simp, by simp [hv'last], ?_, ?_⟩
      · intro t
        by_cases ht : t.val = 0
        · simp only [ht, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
          change (∀ i, Z i → v' 0 i = 0) ∧ (∀ i j, E i j → v' 0 i = v' 0 j)
          rw [hv'0]
          exact ⟨hstep.2.1, hstep.2.2⟩
        · have ht1 : t.val + 1 ≠ 0 := by omega
          simp only [ht1, ↓reduceDIte, Nat.add_sub_cancel]
          have := hZE' ⟨t.val - 1, by omega⟩
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨t.val, by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at this
      · intro t i j hij
        by_cases ht : t.val = 0
        · simp only [ht, ↓reduceDIte, Nat.zero_add, one_ne_zero, Nat.sub_self]
          change u i = v' 0 j
          rw [hv'0]
          exact hstep.1 i j hij
        · have ht1 : t.val + 1 ≠ 0 := by omega
          simp only [ht, ht1, ↓reduceDIte, Nat.add_sub_cancel]
          have := hM' ⟨t.val - 1, by omega⟩ i j hij
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨t.val, by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at this

/-- **Main Step 3 Theorem**: Any quiet run of length `q ≥ 1` between two busy domains can be
    shortened to length `q'` with `1 ≤ q' ≤ min q (Fintype.card (PartRel m))`, preserving the
    quiet-run relation simultaneously for ALL active orbits and ALL exponents `k : ι`. -/
theorem quietRun_shorten_uniform {m : ℕ} {ι : Type*}
    (Z : Fin m → Prop) (E : Fin m → Fin m → Prop) (M : Fin m → Fin m → Prop)
    (q : ℕ) (hq : 1 ≤ q) (F : ι → (Fin m → ℕ) × (Fin m → ℕ))
    (hF : ∀ k, QuietRun Z E M q (F k).1 (F k).2) :
    ∃ q' : ℕ, 1 ≤ q' ∧ q' ≤ q ∧ q' ≤ Fintype.card (PartRel m) ∧
      ∀ k, QuietRun Z E M q' (F k).1 (F k).2 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨r', hr'_le, hr'_lt, hr'_eq⟩ := (stepRel Z E M).pow1_periodic r
  refine ⟨r' + 1, by omega, by omega, by omega, fun k => ?_⟩
  rw [quietRun_iff_partRel, hr'_eq, ← quietRun_iff_partRel]
  exact hF k

end PartRelSection

/-! ### Part 2: Structure of `StrictMono σ : ℕ → ℕ` (Steps 2 & 3) -/

section StrictMonoStructure

/-- First sentence of Step 3: if `σ : ℕ → ℕ` is strictly increasing and `σ s = s`, then every
    `t ≤ s` is also fixed. -/
theorem strictMono_fixed_below {σ : ℕ → ℕ} (hσ : StrictMono σ) {s : ℕ} (hs : σ s = s) :
    ∀ t ≤ s, σ t = t := by
  intro t ht
  have hle : t ≤ σ t := hσ.id_le t
  by_contra hne
  have hlt : t < σ t := lt_of_le_of_ne hle (Ne.symm hne)
  -- By induction on `s - t`: if `t < σ t`, then `σ t` would push past `s` at `s`.
  have hpush : ∀ k : ℕ, t + k ≤ s → t + k < σ (t + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hlt
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hσ (show t + k < t + (k + 1) by omega)
      omega
  have := hpush (s - t) (by omega)
  have hst : t + (s - t) = s := by omega
  rw [hst, hs] at this
  exact lt_irrefl s this

/-- Orbit iterates of a non-fixed point are strictly increasing and unbounded, partitioning `[f, ∞)`
    into domains `D_i = [σ^[i] f, σ^[i+1] f)` where `D_{i+1} = σ(D_i) ∪ (starts in D_{i+1})`. -/
theorem strictMono_domains_partition {σ : ℕ → ℕ} (hσ : StrictMono σ) {f : ℕ} (hf : f < σ f) :
    StrictMono (fun i : ℕ => σ^[i] f) ∧
    (∀ s : ℕ, ∃ i : ℕ, s < σ^[i] f) ∧
    (∀ s : ℕ, f ≤ s → ∃! i : ℕ, σ^[i] f ≤ s ∧ s < σ^[i + 1] f) ∧
    (∀ i s : ℕ, σ^[i + 1] f ≤ s → s < σ^[i + 2] f →
      s ∉ Set.range σ ∨ ∃ t : ℕ, σ^[i] f ≤ t ∧ t < σ^[i + 1] f ∧ σ t = s) := by
  have hstep : ∀ i : ℕ, σ^[i] f < σ^[i + 1] f := by
    intro i
    induction i with
    | zero => simpa using hf
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hσ ih
  have hmono : StrictMono (fun i : ℕ => σ^[i] f) := strictMono_nat_of_lt_succ hstep
  have hunb : ∀ s : ℕ, ∃ i : ℕ, s < σ^[i] f := fun s =>
    ⟨s + 1, lt_of_lt_of_le (Nat.lt_succ_self s) (hmono.id_le (s + 1))⟩
  have hpart : ∀ s : ℕ, f ≤ s → ∃! i : ℕ, σ^[i] f ≤ s ∧ s < σ^[i + 1] f := by
    intro s hs
    classical
    let k := Nat.find (hunb s)
    have hk : s < σ^[k] f := Nat.find_spec (hunb s)
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this] at hk; simp at hk; omega
    refine ⟨k - 1, ⟨?_, ?_⟩, ?_⟩
    · have hle : ¬ (s < σ^[k - 1] f) := Nat.find_min (hunb s) (by omega)
      omega
    · rwa [Nat.sub_add_cancel hk_pos]
    · intro j ⟨hj1, hj2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : j + 1 ≤ k - 1 := by omega
        have : σ^[j + 1] f ≤ σ^[k - 1] f := hmono.monotone hle
        have hnot : ¬ (s < σ^[k - 1] f) := Nat.find_min (hunb s) (by omega)
        omega
      · have hle : k ≤ j := by omega
        have : σ^[k] f ≤ σ^[j] f := hmono.monotone hle
        omega
  have hdecomp : ∀ i s : ℕ, σ^[i + 1] f ≤ s → s < σ^[i + 2] f →
      s ∉ Set.range σ ∨ ∃ t : ℕ, σ^[i] f ≤ t ∧ t < σ^[i + 1] f ∧ σ t = s := by
    intro i s hs1 hs2
    by_cases hmem : s ∈ Set.range σ
    · right
      obtain ⟨t, rfl⟩ := hmem
      refine ⟨t, ?_, ?_, rfl⟩
      · rw [Function.iterate_succ_apply'] at hs1
        exact hσ.le_iff_le.mp hs1
      · rw [Function.iterate_succ_apply'] at hs2
        exact hσ.lt_iff_lt.mp hs2
    · exact .inl hmem
  exact ⟨hmono, hunb, hpart, hdecomp⟩

/-- Relative order of active orbits inside a domain is invariant under `σ`. -/
theorem strictMono_orbit_order_invariant {σ : ℕ → ℕ} (hσ : StrictMono σ) (s₁ s₂ : ℕ) :
    s₁ < s₂ ↔ σ s₁ < σ s₂ :=
  hσ.lt_iff_lt.symm

/-- Last sentence of Step 2: if a set `S ⊆ ℕ` closed under `σ` and `σ⁻¹` is finite, then every
    element of `S` is fixed by `σ`. -/
theorem strictMono_full_orbit_finite_fixed {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {S : Set ℕ} (hclosed : ∀ s, s ∈ S ↔ σ s ∈ S) (hfin : S.Finite) :
    ∀ s ∈ S, σ s = s := by
  intro s hs
  by_contra hne
  have hlt : s < σ s := lt_of_le_of_ne (hσ.id_le s) (Ne.symm hne)
  have hstep : ∀ i : ℕ, σ^[i] s < σ^[i + 1] s := by
    intro i
    induction i with
    | zero => simpa using hlt
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hσ ih
  have hmono : StrictMono (fun i : ℕ => σ^[i] s) := strictMono_nat_of_lt_succ hstep
  have hmem : ∀ i : ℕ, σ^[i] s ∈ S := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hclosed _).mp ih
  have hinf : S.Infinite := Set.infinite_of_injective_forall_mem hmono.injective hmem
  exact hinf hfin

/-- Step 2 renumbering: if `S ⊆ ℕ` is infinite and closed under both `σ` and `σ⁻¹`, then
    renumbering `S` via `φ : ℕ ≃o S` lowers or keeps every seed (`k ≤ φ k`), induces a
    `StrictMono σ' : ℕ → ℕ`, and preserves `Set.range σ` exactly. -/
theorem strictMono_full_orbit_infinite_renumber {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {S : Set ℕ} (hclosed : ∀ s, s ∈ S ↔ σ s ∈ S) (hinf : S.Infinite) :
    ∃ (φ : ℕ ≃o S) (σ' : ℕ → ℕ),
      (∀ k : ℕ, k ≤ (φ k).val) ∧
      StrictMono σ' ∧
      (∀ k : ℕ, (φ (σ' k)).val = σ (φ k).val) ∧
      (∀ k : ℕ, k ∈ Set.range σ' ↔ (φ k).val ∈ Set.range σ) := by
  classical
  have hnth_mono : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hinf
  have hnth_mem : ∀ k : ℕ, Nat.nth (· ∈ S) k ∈ S := fun k => Nat.nth_mem_of_infinite hinf k
  have hsurj : Function.Surjective (fun k : ℕ => (⟨Nat.nth (· ∈ S) k, hnth_mem k⟩ : S)) := by
    rintro ⟨s, hs⟩
    exact ⟨Nat.count (· ∈ S) s, Subtype.ext (Nat.nth_count hs)⟩
  let φ : ℕ ≃o S :=
    StrictMono.orderIsoOfSurjective
      (fun k : ℕ => (⟨Nat.nth (· ∈ S) k, hnth_mem k⟩ : S))
      (fun a b hab => Subtype.mk_lt_mk.mpr (hnth_mono hab))
      hsurj
  let σ' : ℕ → ℕ := fun k => φ.symm ⟨σ (φ k).val, (hclosed _).mp (φ k).property⟩
  have hφ_mono : StrictMono (fun k : ℕ => (φ k).val) := fun a b hab => φ.strictMono hab
  have hle : ∀ k : ℕ, k ≤ (φ k).val := hφ_mono.id_le
  have hcomm : ∀ k : ℕ, (φ (σ' k)).val = σ (φ k).val := fun k => by
    simp [σ']
  have hσ' : StrictMono σ' := by
    intro a b hab
    have h1 : σ (φ a).val < σ (φ b).val := hσ (hφ_mono hab)
    rw [← hcomm a, ← hcomm b] at h1
    exact hφ_mono.lt_iff_lt.mp h1
  have hrange : ∀ k : ℕ, k ∈ Set.range σ' ↔ (φ k).val ∈ Set.range σ := by
    intro k
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(φ j).val, (hcomm j).symm⟩
    · rintro ⟨t, ht⟩
      have htS : t ∈ S := (hclosed t).mpr (ht ▸ (φ k).property)
      refine ⟨φ.symm ⟨t, htS⟩, ?_⟩
      apply hφ_mono.injective
      change (φ (σ' (φ.symm ⟨t, htS⟩))).val = (φ k).val
      rw [hcomm, OrderIso.apply_symm_apply]
      exact ht
  exact ⟨φ, σ', hle, hσ', hcomm, hrange⟩

end StrictMonoStructure

/-! ### Part 3: Exact linear characterization of finite `StrictMono` extension ("Movers on single terms") -/

section FiniteStrictMonoExt

/-- **End of Section 3 ("Movers on single terms")**: a finite list of seed-image constraints
    `s ↦ s̄` extends to a strictly increasing `σ : ℕ → ℕ` iff `s ≤ s̄` for each pair, equal seeds
    have equal images, and `t - s ≤ t̄ - s̄` whenever `s < t`. -/
theorem exists_strictMono_extending_iff (L : List (ℕ × ℕ)) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ p ∈ L, σ p.1 = p.2) ↔
      (∀ p ∈ L, p.1 ≤ p.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.1 < q.1 → q.1 - p.1 ≤ q.2 - p.2) := by
  constructor
  · rintro ⟨σ, hσ, hL⟩
    refine ⟨fun p hp => ?_, fun p hp q hq heq => ?_, fun p hp q hq hlt => ?_⟩
    · rw [← hL p hp]; exact hσ.id_le p.1
    · rw [← hL p hp, ← hL q hq, heq]
    · rw [← hL p hp, ← hL q hq]
      have hgap : ∀ d : ℕ, σ p.1 + d ≤ σ (p.1 + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have := hσ (show p.1 + d < p.1 + (d + 1) by omega)
          omega
      have := hgap (q.1 - p.1)
      have hadd : p.1 + (q.1 - p.1) = q.1 := by omega
      rw [hadd] at this
      omega
  · rintro ⟨hle, hfn, hgap⟩
    -- Define `σ n = n + max { p.2 - p.1 | p ∈ L, p.1 ≤ n }` (with empty max = 0).
    let shift : ℕ → ℕ := fun n =>
      (L.filter (fun p => decide (p.1 ≤ n))).foldl (fun acc p => max acc (p.2 - p.1)) 0
    have hfold_ge : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
        init ≤ l.foldl (fun acc p => max acc (p.2 - p.1)) init ∧
        ∀ p ∈ l, p.2 - p.1 ≤ l.foldl (fun acc p => max acc (p.2 - p.1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
      | cons a l ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init (a.2 - a.1))
        refine ⟨(le_max_left _ _).trans h1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (le_max_right _ _).trans h1
        · exact h2 p hp'
    have hfold_le : ∀ (l : List (ℕ × ℕ)) (init B : ℕ),
        init ≤ B → (∀ p ∈ l, p.2 - p.1 ≤ B) →
        l.foldl (fun acc p => max acc (p.2 - p.1)) init ≤ B := by
      intro l
      induction l with
      | nil => intro init B h _; exact h
      | cons a l ih =>
        intro init B hinit hB
        simp only [List.foldl_cons]
        exact ih (max init (a.2 - a.1)) B
          (max_le hinit (hB a List.mem_cons_self))
          (fun p hp => hB p (List.mem_cons_of_mem _ hp))
    have hshift_mono : Monotone shift := by
      intro a b hab
      apply hfold_le
      · exact Nat.zero_le _
      · intro p hp
        rw [List.mem_filter, decide_eq_true_eq] at hp
        have hp' : p ∈ L.filter (fun q => decide (q.1 ≤ b)) :=
          List.mem_filter.mpr ⟨hp.1, decide_eq_true (hp.2.trans hab)⟩
        exact (hfold_ge _ 0).2 p hp'
    let σ : ℕ → ℕ := fun n => n + shift n
    refine ⟨σ, ?_, ?_⟩
    · intro a b hab
      have hs := hshift_mono hab.le
      dsimp [σ]
      omega
    · intro p hp
      have hge : p.2 - p.1 ≤ shift p.1 := by
        have hp' : p ∈ L.filter (fun q => decide (q.1 ≤ p.1)) :=
          List.mem_filter.mpr ⟨hp, decide_eq_true le_rfl⟩
        exact (hfold_ge _ 0).2 p hp'
      have hle_s : shift p.1 ≤ p.2 - p.1 := by
        apply hfold_le
        · exact Nat.zero_le _
        · intro q hq
          rw [List.mem_filter, decide_eq_true_eq] at hq
          rcases lt_or_eq_of_le hq.2 with hlt | heq
          · have hg := hgap q hq.1 p hp hlt
            have hqle := hle q hq.1
            have hple := hle p hp
            omega
          · have heq2 := hfn q hq.1 p hp heq
            rw [heq, heq2]
      have hshift_eq : shift p.1 = p.2 - p.1 := le_antisymm hle_s hge
      have hple := hle p hp
      dsimp [σ]
      omega

end FiniteStrictMonoExt

/-! ### Part 4: Exponent decomposition and `+ ω^j` law on `MainMeasCalc.norm` (Step 4) -/

section ExponentDecomposition

/-- Exact closed form for `e + ω^j` on a normal-form exponent `l` (`MainMeasCalc.Dec l`):
    `norm (l ++ [j])` drops all entries strictly below `j` and appends `j`. -/
theorem norm_append_singleton_of_dec {l : List ℕ} (hl : MainMeasCalc.Dec l) (j : ℕ) :
    norm (l ++ [j]) = l.filter (fun x => decide (j ≤ x)) ++ [j] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ⟨ha, hdl⟩ := MainMeasCalc.dec_cons.mp hl
    have hcons : norm ((a :: l) ++ [j]) = put a (norm (l ++ [j])) := rfl
    rw [hcons, ih hdl]
    by_cases haj : j ≤ a
    · have hhead : (l.filter (fun x => decide (j ≤ x)) ++ [j]).head?.getD 0 ≤ a := by
        cases hf : l.filter (fun x => decide (j ≤ x)) with
        | nil => simpa using haj
        | cons b bs =>
          simp only [List.cons_append, List.head?_cons, Option.getD_some]
          have hb : b ∈ l := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
          exact (List.pairwise_cons.mp hl).1 b hb
      simp only [put, not_lt.mpr hhead, ↓reduceIte, List.filter_cons, decide_eq_true haj,
        List.cons_append]
    · have hlt : a < j := Nat.lt_of_not_ge haj
      have hnil : l.filter (fun x => decide (j ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hba : b ≤ a := (List.pairwise_cons.mp hl).1 b hb
        simp [show ¬ (j ≤ b) by omega]
      simp only [hnil, List.nil_append, put, List.head?_cons, Option.getD_some, hlt, ↓reduceIte,
        List.filter_cons, decide_eq_false (show ¬ (j ≤ a) by omega), Bool.false_eq_true]

/-- High part (`> j₀`) of a normal-form exponent is preserved by `+ ω^j` for `j ≤ j₀`. -/
theorem norm_append_singleton_hi {l : List ℕ} (hl : MainMeasCalc.Dec l) {j j₀ : ℕ} (hj : j ≤ j₀) :
    (norm (l ++ [j])).filter (fun x => decide (j₀ < x)) =
      l.filter (fun x => decide (j₀ < x)) := by
  rw [norm_append_singleton_of_dec hl j, List.filter_append, List.filter_filter]
  have h1 : (fun x => decide (j₀ < x) && decide (j ≤ x)) = (fun x => decide (j₀ < x)) := by
    funext x
    by_cases h : j₀ < x
    · simp [h, show j ≤ x by omega]
    · simp [h]
  rw [h1]
  simp [show ¬ (j₀ < j) by omega]

/-- Low coefficients (`c_i` for `i ≤ j₀`) under `+ ω^j` (`j ≤ j₀`): unchanged for `i > j`,
    incremented by `1` for `i = j`, and zeroed for `i < j`. -/
theorem norm_append_singleton_lo {l : List ℕ} (hl : MainMeasCalc.Dec l) {j i : ℕ} :
    (norm (l ++ [j])).count i =
      if j < i then l.count i
      else if i = j then l.count i + 1
      else 0 := by
  have hcount_filter : ∀ (xs : List ℕ) (p : ℕ → Bool),
      (xs.filter p).count i = if p i then xs.count i else 0 := by
    intro xs p
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hpx : p x = true
      · by_cases hxi : x = i
        · subst hxi; simp [hpx, ih]
        · simp [hpx, ih, hxi]
      · have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
        by_cases hxi : x = i
        · subst hxi; simp [hpx', ih]
        · simp [hpx', ih, hxi]
  rw [norm_append_singleton_of_dec hl j, List.count_append, hcount_filter]
  by_cases h1 : j < i
  · have hle : decide (j ≤ i) = true := by simp [Nat.le_of_lt h1]
    have hne : j ≠ i := Nat.ne_of_lt h1
    simp [h1, hle, List.count_singleton, beq_false_of_ne hne]
  · by_cases h2 : i = j
    · subst h2
      simp
    · have hlt : i < j := by omega
      have hle : decide (j ≤ i) = false := by simp; omega
      have hne : j ≠ i := by omega
      simp [h1, h2, hle, List.count_singleton, beq_false_of_ne hne]

end ExponentDecomposition

/-! ### Part 5: Verification of Section 1 mover counts on `compilePat` -/

section SectionOneCounts

def isAddEq {n : ℕ} : DiophEq n → Bool
  | .add _ _ _ => true
  | _ => false

def isMulEq {n : ℕ} : DiophEq n → Bool
  | .mul _ _ _ => true
  | _ => false

theorem eqExtraMovs_length (S : DiophSys) (idx : Fin S.eqs.length) :
    (eqExtraMovs S idx).length =
      (if isAddEq S.eqs[idx] then 1 else 0) + 3 * (if isMulEq S.eqs[idx] then 1 else 0) := by
  unfold eqExtraMovs
  cases h : S.eqs[idx] <;> simp [isAddEq, isMulEq]

theorem compilePat_movs_length (S : DiophSys) :
    (compilePat S).movs.length =
      1 + S.eqs.countP isAddEq + 3 * S.eqs.countP isMulEq := by
  simp only [compilePat, List.length_cons, List.length_flatMap]
  have hsum : ∀ (l : List (DiophEq S.vars)),
      (l.map (fun e => match e with | .one _ => 0 | .add _ _ _ => 1 | .mul _ _ _ => 3)).sum =
      l.countP isAddEq + 3 * l.countP isMulEq := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      cases e <;> simp [isAddEq, isMulEq, ih] <;> omega
  have hmap : ((List.finRange S.eqs.length).map (fun idx => (eqExtraMovs S idx).length)) =
      S.eqs.map (fun e => match e with | .one _ => 0 | .add _ _ _ => 1 | .mul _ _ _ => 3) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hi : i < S.eqs.length := by simpa using h2
      rw [eqExtraMovs_length S ⟨i, hi⟩]
      change (if isAddEq S.eqs[i] then 1 else 0) + 3 * (if isMulEq S.eqs[i] then 1 else 0) = _
      cases S.eqs[i] <;> simp [isAddEq, isMulEq]
  rw [hmap, hsum]
  omega

end SectionOneCounts

end LogicUnity.CrossRepo.GeminiMeasSmallClassAudit

#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.PartRel.comp_holds_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.PartRel.pow1_periodic
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.quietRun_shorten_uniform
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_fixed_below
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_domains_partition
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_full_orbit_finite_fixed
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_full_orbit_infinite_renumber
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.exists_strictMono_extending_iff
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_of_dec
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_hi
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_lo
#print axioms LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.compilePat_movs_length
