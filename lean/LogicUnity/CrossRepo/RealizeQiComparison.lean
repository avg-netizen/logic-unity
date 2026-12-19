import LogicUnity.CrossRepo.RealizeQiWalk

/-!
# An executable order on the critical-point names in the compiler

The input has both application and composition. Enumeration of finite
tables stops at the first nonidentity residue. The termination proof
uses Leveled only, with no measure and no preassigned slot.
-/

namespace LogicUnity.CrossRepo.RealizeQiComparison
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeDyadicSlots RealizeDyadicApplication RealizeClosedShifts
open RealizeQiSource RealizeQiTrace

def prev (n x : ℕ) := if x = 1 then 2^n else x-1

def residue (n : ℕ) : Code → ℕ
  | .gen => 1
  | .app a b => value (2^n) (residue n a) (residue n b)
  | .comp a b => prev n (value (2^n) (residue n a) (value (2^n) (residue n b) 1))

theorem prev_first {n x : ℕ} (h : 0 < x ∧ x ≤ 2^n) :
    prev n (value (2^n) x 1) = x := by
  unfold prev
  rcases h.2.eq_or_lt with e|lt
  · rw [e,(value_source _).top Nat.one_pos Nat.one_le_two_pow, if_pos rfl]
  · rw [(value_source _).first h.1 lt, if_neg (by omega)]
    omega

variable (H : Leveled)

theorem computes (n : ℕ) (w : Code) :
    table (wordAt H w).val n = residue n w := by
  induction w with
  | gen => exact table_move H .gen n
  | app a b ia ib =>
    change table (query (wordAt H a).val (wordAt H b).val) n = _
    rw [(wordAt H a).prop.1.table_product (wordAt H b).prop.1, ia, ib, residue]
  | comp a b ia ib =>
    have ha := (wordAt H a).prop.1
    have hb := (wordAt H b).prop.1
    change table ((wordAt H a).val ∘ (wordAt H b).val) n = _
    rw [residue,← ia,← ib,← ha.table_comp hb, prev_first ((ha.comp hb).table_range n)]

@[simp] theorem level_start (n : ℕ) : level (start n) = n := by
  rw [← mark_top n, level_mark]

theorem cut_spec (f : Active H) (n : ℕ) :
    cut f = start (level (cut f)) ∧ (table f.val n = 2^n ↔ n ≤ level (cut f)) := by
  obtain ⟨a, ha⟩ := f.prop.1
  obtain ⟨m,eq₁,eq₂⟩ := ((ha.first (first_cut f)).and (ha.table_eq n)).exists
  rw [← eq₁,level_start,eq₂]
  exact ⟨rfl,sig_zero H _ _⟩

include H in
theorem terminates (w : Code) : ∃ n, residue n w ≠ 2^n := by
  refine ⟨level (slotOf H w) + 1, ?_⟩
  rw [ne_eq,← computes H, (cut_spec H (wordAt H w) _).2]
  exact Nat.not_succ_le_self _

def index (w : Code) : ℕ := Nat.find (terminates H w) - 1

theorem index_eq (w : Code) : index H w = level (slotOf H w) := by
  let t := level (slotOf H w)
  have spec (n : ℕ) : residue n w ≠ 2^n ↔ t < n := by
    rw [ne_eq,← computes H, (cut_spec H (wordAt H w) _).2, not_le]
    rfl
  have hi := Nat.find_min' (terminates H w) ((spec (t+1)).2 (Nat.lt_succ_self _))
  have lo := (spec _).1 (Nat.find_spec (terminates H w))
  unfold index
  change _ = t
  omega

theorem zero_iff (n : ℕ) (w : Code) : residue n w = 2^n ↔ n ≤ index H w := by
  rw [← computes H, index_eq]
  exact (cut_spec H (wordAt H w) n).2

theorem slot_eq (w : Code) : slotOf H w = start (index H w) := by
  rw [index_eq]
  exact (cut_spec H (wordAt H w) 0).1

theorem read_lt (a b : Code) : slotOf H a < slotOf H b ↔ index H a < index H b := by
  rw [slot_eq,slot_eq,start_mono.lt_iff_lt]

theorem read_eq (a b : Code) : slotOf H a = slotOf H b ↔ index H a = index H b := by
  rw [slot_eq,slot_eq,start_mono.injective.eq_iff]

def pure : LTerm → Code
  | .gen => .gen
  | .dot a b => .app (pure a) (pure b)

theorem residue_pure (n : ℕ) (a : LTerm) : residue n (pure a) = evalL n a := by
  induction a with
  | gen => rfl
  | dot a b ia ib => rw [pure,residue,ia,ib]; rfl

theorem index_pure (a : LTerm) : index H (pure a) = sig H a := by
  have e (n : ℕ) : n ≤ index H (pure a) ↔ n ≤ sig H a := by
    rw [← zero_iff,residue_pure,sig_zero]
  exact le_antisymm ((e _).1 le_rfl) ((e _).2 le_rfl)

def numeral (n : ℕ) := pure (dyadic n)

theorem index_numeral (n : ℕ) : index H (numeral n) = n := by
  have e (k : ℕ) : residue k (numeral n) = 2^k ↔ k ≤ n := by
    rw [numeral,residue_pure,dyadic_eval, positiveResidue_top_iff (Nat.two_pow_pos _)
      (Nat.two_pow_pos _)]
    exact ⟨fun h => (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
      (Nat.le_of_dvd (Nat.two_pow_pos _) h),fun h => pow_dvd_pow _ h⟩
  exact le_antisymm ((e _).1 ((zero_iff H _ _).2 le_rfl))
    ((zero_iff H _ _).1 ((e _).2 le_rfl))

theorem normal (w : Code) :
    ∃! n, slotOf H w = slotOf H (numeral n) := by
  simp only [read_eq,index_numeral]
  exact ⟨_,rfl,fun _ h => h.symm⟩

theorem ext (a b : Code) :
    wordAt H a = wordAt H b ↔ ∀ n, residue n a = residue n b := by
  simp only [← computes H]
  exact ⟨fun e _ => by rw [e],fun h => Subtype.ext
    ((wordAt H a).prop.1.ext (wordAt H b).prop.1 h)⟩

end LogicUnity.CrossRepo.RealizeQiComparison

#print axioms LogicUnity.CrossRepo.RealizeQiComparison.computes
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.index_eq
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.read_lt
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.read_eq
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.normal
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.ext
