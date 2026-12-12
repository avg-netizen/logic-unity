import LogicUnity.CrossRepo.WindowSearch
import Mathlib.Data.Fin.VecNotation

/-! Entry chart for the first long partner, with the successor of the
cap included as a negative control. The full finite row-one matrix is
proved; later ordinal-code comparisons do not use unknown row-one bits. -/
namespace LogicUnity.CrossRepo.Window
open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.OpusA
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def firstLongBase : O := longMinimum 1
noncomputable def firstLongDouble : O := firstLongBase + firstLongBase
noncomputable def firstLongPartner : O := firstLongBase ^ firstLongBase
noncomputable def firstLongCap : O := firstLongPartner + firstLongDouble

noncomputable def firstLongSeed : Fin 6 → O :=
  ![0, firstLongBase, firstLongDouble, firstLongPartner, firstLongCap, firstLongCap + 1]

private theorem firstLong_mul : firstLongBase * (2 : O) = firstLongDouble := by
  rw [←one_add_one_eq_two,mul_add_one,mul_one]
  rfl

theorem seed_caps (hR : presents (· ≤ 1) true R) :
    firstLongCap < epsilonIntersectionMin ∧
      RowOneExactCap R firstLongBase firstLongCap ∧
      RowOneExactCap R firstLongPartner firstLongCap := by
  simpa only [Nat.zero_add,Nat.cast_one,Nat.cast_ofNat,opow_one,firstLongBase,
    firstLongPartner,firstLongCap,←firstLong_mul] using longMinimum_exact_caps hR (by decide)
      le_rfl 0

/-- The explicit two omega-powers used by the finite term compiler. -/
theorem firstLongPartner_term (hR : presents (· ≤ 1) true R) :
    (ω : O) ^ ((ω : O) ^ firstLongDouble) = firstLongPartner := by
  have e := (longPartner_bound hR (longMinimum_realization hR 0).1).1
  rw [←firstLong_mul]
  simpa only [B,Nat.zero_add,Nat.cast_ofNat,Nat.cast_one,opow_one,
    firstLongPartner,firstLongBase] using longPartner_power e 0

private theorem seed_pos (hR : presents (· ≤ 1) true R) : 0 < firstLongBase :=
  (longMinimum_realization hR 0).1.1

private theorem seed_double_pos (hR : presents (· ≤ 1) true R) : 0 < firstLongDouble :=
  (seed_pos hR).trans_le le_self_add

private theorem seed_base_lt_double (hR : presents (· ≤ 1) true R) :
    firstLongBase < firstLongDouble :=
  lt_add_of_pos_right _ (seed_pos hR)

private theorem seed_partner_lt_cap (hR : presents (· ≤ 1) true R) :
    firstLongPartner < firstLongCap :=
  lt_add_of_pos_right _ (seed_double_pos hR)

private theorem seed_double_lt_partner (hR : presents (· ≤ 1) true R) :
    firstLongDouble < firstLongPartner := by
  have caps := (seed_caps hR).2.2
  have edge := (caps.2 _ caps.1).2 le_rfl
  have P := principal_of_reach hR le_rfl edge (seed_partner_lt_cap hR)
  have lt : firstLongBase < firstLongPartner := by
    simpa only [Nat.zero_add,Nat.cast_one,opow_one,firstLongBase,firstLongPartner]
      using (longMinimum_realization hR 0).1.2.1
  exact P lt lt

theorem firstLongSeed_strict (hR : presents (· ≤ 1) true R) : StrictMono firstLongSeed := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  fin_cases i
  · exact seed_pos hR
  · exact seed_base_lt_double hR
  · exact seed_double_lt_partner hR
  · exact seed_partner_lt_cap hR
  · exact lt_add_one _

private theorem seed_double_no (hR : presents (· ≤ 1) true R) {c : O}
    (lt : firstLongDouble < c) (h : R 1 firstLongDouble c) : False :=
  lt_irrefl _ ((principal_of_reach hR le_rfl h lt)
    (seed_base_lt_double hR) (seed_base_lt_double hR))

private theorem seed_cap_no (hR : presents (· ≤ 1) true R) {c : O}
    (lt : firstLongCap < c) (h : R 1 firstLongCap c) : False :=
  lt_irrefl _ ((principal_of_reach hR le_rfl h lt) (seed_partner_lt_cap hR)
    ((seed_double_lt_partner hR).trans (seed_partner_lt_cap hR)))

/-- Both nontrivial rows stop at slot four. There are no other strict
row-one edges in this window, including from zero or the decompositions. -/
theorem firstLongSeed_row (hR : presents (· ≤ 1) true R) (i j : Fin 6) :
    R 1 (firstLongSeed i) (firstLongSeed j) ↔
      i = j ∨ (i = 1 ∨ i = 3) ∧ i ≤ j ∧ j ≤ 4 := by
  have mono := firstLongSeed_strict hR
  have caps := seed_caps hR
  constructor
  · intro h
    have le := mono.le_iff_le.mp (presented_row_le hR le_rfl h)
    rcases le.eq_or_lt with rfl | lt
    · exact Or.inl rfl
    right
    have pick : i = 1 ∨ i = 3 := by
      have ord := mono lt
      fin_cases i
      · exfalso
        exact (lt_irrefl (0:O)) (positive_of_strict_rowOne hR le_rfl ord h)
      · exact Or.inl rfl
      · exact (seed_double_no hR ord h).elim
      · exact Or.inr rfl
      · exact (seed_cap_no hR ord h).elim
      · exact ((not_lt_of_ge (Fin.le_last j)) lt).elim
    refine ⟨pick,le,mono.le_iff_le.1 ?_⟩
    rcases pick with e | e <;> subst i
    · exact (caps.2.1.2 _ (mono.monotone le)).mp h
    · exact (caps.2.2.2 _ (mono.monotone le)).mp h
  · rintro (rfl | ⟨h,lo,hi⟩)
    · exact (hR.2 1 (by decide) le_rfl _ _).2
        ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩
    rcases h with e | e <;> subst i
    · exact (caps.2.1.2 _ (mono.monotone lo)).mpr (mono.monotone hi)
    · exact (caps.2.2.2 _ (mono.monotone lo)).mpr (mono.monotone hi)

theorem firstLongSeed_search (hR : presents (· ≤ 1) true R) :
    search (.long 0) (signedDiagram R 1 true firstLongSeed) = some 1 := by
  have hm (r : ℕ) (p : 0 < r) (le : r ≤ 0+2) :
      firstLongBase * (r : O) ∈ Set.range firstLongSeed := by
    have h : r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl
    · exact ⟨1,by simp [firstLongSeed]⟩
    · exact ⟨2,by exact firstLong_mul.symm⟩
  have hb : firstLongPartner ∈ Set.range firstLongSeed := ⟨3,rfl⟩
  have hc : firstLongPartner + firstLongBase * (2:O) ∈ Set.range firstLongSeed := by
    rw [firstLong_mul]
    exact ⟨4,rfl⟩
  have ht := search_long hR (firstLongSeed_strict hR) 0
  simp only [firstLongBase,firstLongPartner] at hm hb hc
  simp only [Nat.zero_add,Nat.cast_ofNat,Nat.cast_one,opow_one] at ht
  have ht := ht hm hb hc
  obtain ⟨i,e,h⟩ := ht
  have hi : i = 1 := (firstLongSeed_strict hR).injective h
  simpa [hi] using e

end LogicUnity.CrossRepo.Window
