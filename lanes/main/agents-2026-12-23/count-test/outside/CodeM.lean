import SigM
import AvoidM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Models with their certificates as one set**: `dS Z` is the structure, `dF k Z` the function, `dP k Z` the set with number k coded by Z; `code_ex`; all are uniformly definable. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### 1. Coding -/

instance (k : ℕ) : Arf₁ fun x => Nat.pair k x := arf₁ (Primrec₂.natPair.comp (.const k) .id).to_comp
noncomputable def key {M : Str} (k : ℕ) (x : Num M) : Num M := sf₁ M (fun x => Nat.pair k x) x
theorem ut_key (k : ℕ) : Ut₁ fun P => key (M := P.M) k := ut_sf₁ _

section
variable {M : Str} [T : Tru M] [Th0 M]
theorem dt_key (k : ℕ) : Dt₁ (key (M := M) k) := dt_sf₁ _
theorem key_ne {i j : ℕ} (h : i ≠ j) (x y : Num M) : ¬ key i x = key j y :=
  (show ∀ x y : Num M, ¬ sf₁ M (fun x => Nat.pair i x) x = sf₁ M (fun x => Nat.pair j x) y by transfer fun x y e => h (Nat.pair_eq_pair.1 e).1) x y
theorem key_inj (k : ℕ) (x y : Num M) : key k x = key k y ↔ x = y :=
  (show ∀ x y : Num M, sf₁ M (fun x => Nat.pair k x) x = sf₁ M (fun x => Nat.pair k x) y ↔ x = y by transfer fun x y => ⟨fun e => (Nat.pair_eq_pair.1 e).2, fun e => e ▸ rfl⟩) x y
end

/-- The least value, or 0. -/
def Lv0 {M : Str} (R : Num M → Num M → Prop) (x y : Num M) : Prop := (R x y ∧ ∀ z, Ops.lt z y → ¬ R x z) ∨ ((∀ z, ¬ R x z) ∧ y = zero M)
open Classical in
noncomputable def lv {M : Str} (R : Num M → Num M → Prop) (x : Num M) : Num M := if h : ∃ y, Lv0 R x y then h.choose else zero M
theorem lv_iff {M : Str} [Tru M] [Th0 M] {R : Num M → Num M → Prop} (h : Dn₂ R) {x y : Num M} : y = lv R x ↔ Lv0 R x y := by
  have ex : ∃ y, Lv0 R x y := by
    by_cases e : ∃ y, R x y
    · obtain ⟨y, a, b⟩ := Dn₁.least (h.at x) e; exact ⟨y, .inl ⟨a, b⟩⟩
    · exact ⟨_, .inr ⟨fun z k => e ⟨z, k⟩, rfl⟩⟩
  have s : Lv0 R x (lv R x) := by unfold lv; rw [dif_pos ex]; exact ex.choose_spec
  refine ⟨fun e => e ▸ s, fun k => ?_⟩
  rcases k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases s with ⟨a', b'⟩ | ⟨a', b'⟩
  · rcases num_tri y (lv R x) with q | q | q
    · exact absurd a (b' _ q)
    · exact q
    · exact absurd a' (b _ q)
  · exact absurd a (a' _)
  · exact absurd a' (a _)
  · rw [b, b']
theorem lv_fun {M : Str} [Tru M] [Th0 M] {f : Num M → Num M} (h : Dt₁ f) : lv (fun x y => y = f x) = f := funext fun x => ((lv_iff h).2 (.inl ⟨rfl, fun z hz e => by rw [e] at hz; exact (num_irr _ hz)⟩)).symm

noncomputable def dS {M : Str} (Z : Num M → Prop) : Sr (Num M) where
  E x := Z (key 0 x)
  lt x y := Z (key 1 (Ops.pr x y))
  R1 x y := Z (key 2 (Ops.pr x y))
  R2 x y := Z (key 3 (Ops.pr x y))
  G x := Z (key 4 x)
noncomputable def dF {M : Str} (k : ℕ) (Z : Num M → Prop) : Num M → Num M := lv fun x y => Z (key k (Ops.pr x y))
def dP {M : Str} (k : ℕ) (Z : Num M → Prop) (x : Num M) : Prop := Z (key k x)

variable {Q : ∀ P : Pt, Num P.M → Num P.M → Prop}
theorem u3_dS (h : Un₂ Q) : U3 fun P q => dS (Q P q) := by
  have k := ut_key; have p := ut_pr
  have g : ∀ i, Un₂ fun P q x => Q P q (key i x) := fun i => by have k := k i; un
  have g' : ∀ i, Un₃ fun P q x y => Q P q (key i (Ops.pr x y)) := fun i => by have k := k i; un
  exact ⟨g 0, g' 1, g' 2, g' 3, g 4⟩
theorem u3_dP (h : Un₂ Q) (k : ℕ) : Un₂ fun P q => dP k (Q P q) := by have k := ut_key k; unfold dP; un
theorem u3_dF (h : Un₂ Q) (k : ℕ) : Ut₂ fun P q => dF k (Q P q) := by
  have p := ut_pr; have k' := ut_key k; have l := un_lt
  have g : Un₃ fun P q x y => Q P q (key k (Ops.pr x y)) := by un
  refine Un.congr (show Un₃ fun P q x y => Lv0 (fun x y => Q P q (key k (Ops.pr x y))) x y by unfold Lv0; un) fun d => ?_
  exact (lv_iff (Dn₃.at (g.dn d.1.1.1) d.1.1.2)).symm

/-- **All data as one set.** -/
theorem code_ex {M : Str} [Tru M] [Th0 M] {S : Sr (Num M)} (hS : DnS S) {f : ℕ → Num M → Num M} (hf : ∀ i, Dt₁ (f i)) {p : ℕ → Num M → Prop} (hp : ∀ i, Dn₁ (p i)) :
    ∃ Z : Real M, dS (member · Z) = S ∧ (∀ i < 4, dF (5 + i) (member · Z) = f i) ∧ ∀ i < 2, dP (9 + i) (member · Z) = p i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have pr := dt_pr (M := M); have k := dt_key (M := M)
  have u : ∀ (i : ℕ) {R : Num M → Prop}, Dn₁ R → Dn₁ fun z => ∃ x, z = key i x ∧ R x := by intro i R h; have k := k i; dn
  have b : ∀ (i : ℕ) {R : Num M → Num M → Prop}, Dn₂ R → Dn₁ fun z => ∃ x y, z = key i (Ops.pr x y) ∧ R x y := by intro i R h; have k := k i; dn
  obtain ⟨Z, hZ⟩ := Dn₁.set (R := fun z => (∃ x, z = key 0 x ∧ S.E x) ∨ (∃ x y, z = key 1 (Ops.pr x y) ∧ S.lt x y) ∨ (∃ x y, z = key 2 (Ops.pr x y) ∧ S.R1 x y) ∨
    (∃ x y, z = key 3 (Ops.pr x y) ∧ S.R2 x y) ∨ (∃ x, z = key 4 x ∧ S.G x) ∨ (∃ x y, z = key 5 (Ops.pr x y) ∧ y = f 0 x) ∨ (∃ x y, z = key 6 (Ops.pr x y) ∧ y = f 1 x) ∨
    (∃ x y, z = key 7 (Ops.pr x y) ∧ y = f 2 x) ∨ (∃ x y, z = key 8 (Ops.pr x y) ∧ y = f 3 x) ∨ (∃ x, z = key 9 x ∧ p 0 x) ∨ ∃ x, z = key 10 x ∧ p 1 x)
    (.or (u 0 h1) <| .or (b 1 h2) <| .or (b 2 h3) <| .or (b 3 h4) <| .or (u 4 h5) <| .or (b 5 (hf 0)) <| .or (b 6 (hf 1)) <| .or (b 7 (hf 2)) <| .or (b 8 (hf 3)) <| .or (u 9 (hp 0)) (u 10 (hp 1)))
  have pi : ∀ {a b c d : Num M}, Ops.pr a b = Ops.pr c d ↔ a = c ∧ b = d := fun {a b c d} => ⟨pr_inj _ _ _ _, fun e => by rw [e.1, e.2]⟩
  have e1 : ∀ {R : Num M → Prop} {x : Num M}, (∃ y, x = y ∧ R y) ↔ R x := fun {R x} => ⟨fun ⟨y, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩
  have e2 : ∀ {R : Num M → Num M → Prop} {x y : Num M}, (∃ x' y', (x = x' ∧ y = y') ∧ R x' y') ↔ R x y := fun {R x y} => ⟨fun ⟨_, _, ⟨e, e'⟩, h⟩ => e ▸ e' ▸ h, fun h => ⟨x, y, ⟨rfl, rfl⟩, h⟩⟩
  have ne : ∀ {i j : ℕ}, i ≠ j → ∀ x y : Num M, (key i x = key j y) = False := fun h x y => eq_false (key_ne h x y)
  refine ⟨Z, sr_ext (fun x => ?_) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) fun x => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show member (key 0 x) Z ↔ _
    rw [hZ]; simp (discharger := decide) only [ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
  · show member (key 1 (Ops.pr x y)) Z ↔ _
    rw [hZ]; simp (discharger := decide) only [ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
  · show member (key 2 (Ops.pr x y)) Z ↔ _
    rw [hZ]; simp (discharger := decide) only [ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
  · show member (key 3 (Ops.pr x y)) Z ↔ _
    rw [hZ]; simp (discharger := decide) only [ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
  · show member (key 4 x) Z ↔ _
    rw [hZ]; simp (discharger := decide) only [ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
  · have : (fun x y : Num M => member (key (5 + i) (Ops.pr x y)) Z) = fun x y => y = f i x := by
      funext x y; refine propext ?_
      rw [hZ]
      interval_cases i <;> simp (discharger := decide) only [Nat.add_zero, Nat.reduceAdd, ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]
    unfold dF; rw [this]; exact lv_fun (hf i)
  · funext x; refine propext ?_
    show member (key (9 + i) x) Z ↔ _
    rw [hZ]
    interval_cases i <;> simp (discharger := decide) only [Nat.add_zero, Nat.reduceAdd, ne, key_inj, pi, e1, e2, false_and, exists_false, false_or, or_false]

#print axioms code_ex
#print axioms u3_dF
end QiOutside
