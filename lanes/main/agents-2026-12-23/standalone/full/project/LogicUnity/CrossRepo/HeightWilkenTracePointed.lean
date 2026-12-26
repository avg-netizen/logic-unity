-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTracePointed; 51 of 100 lines, cut by cut.py.
-- Author: Codex (note A-R1817, which presents the file).
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.HeightWilkenTraceCompile
import LogicUnity.CrossRepo.HeightWilkenTraceFocusCopy
import LogicUnity.CrossRepo.HeightWilkenTraceMinimal

/-! # HeightWilkenTracePointed

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`interval`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open HeightChainUpper (Stack Replay FreeSplit Pieces pieces compile)

open RnChainVeblenCube (chainValue)

open RnSerialCalibration (rows2_rows1)

open RnAnFamily (rows1_between)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

open scoped Classical

variable {S U V : Finset O} {f g : O → O} {w z : O}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a : Trace}

variable {R : Rows} {A B : ℕ → O}

open Alexander313.Carlson (coreBound IsominimalOrdinalSet isominimal_core_iff_lt)

open RnWilken313 (rows presents_rows)

open RnCarlson313 (coord coord_le coord_covers)

open RnWilken2018Independence (packFinset pattern_packFinset coord_packFinset_eq)

open RnUnmarkedCore313 (isominimal_filter_le_of_hardWall carlsonHardWall_iff_wilken)

open HeightChainReachUpsilon (chainValue_lt_succ chainValue_hardWall coreBound_eq_iSup_chainValue)

open RnSerialCalibration (rows_refl rows_le hardWall_zero)

def LeastMark (N : ℕ) (H x : O) (p : Descriptor Trace) :=
  GoodMark N 0 p ∧ Marked rows (fun _ => 0) 0 p 0 H x ∧
    ∀ z, Marked rows (fun _ => 0) 0 p 0 H z → x ≤ z

theorem LeastMark.reflect {H : O} {p q : Descriptor Trace}
    (a : LeastMark N H x p) (b : LeastMark N H y q)
    (h : DescriptorLE (· ≤ ·) (encode N p) (encode N q)) :
    x ≤ y := by
  obtain ⟨z,l,r⟩ := Marked.copy_zero presents_rows a.1 b.1 b.2.1 h
  exact (a.2.2 _ r).trans l

theorem chain_below_core (n : ℕ) : chainValue (n+2) < coreBound := by
  rw [coreBound_eq_iSup_chainValue]
  exact (chainValue_lt_succ n).trans_le
    (Ordinal.le_iSup (fun m : ℕ => chainValue (m+2)) (n+1))

theorem least_mark (n : ℕ) (hx : 0 < x) (small : x ≤ chainValue (n+2)) :
    ∃ p, LeastMark (n+2) (chainValue (n+2)) x p := by
  have low := chain_below_core n
  obtain ⟨U,hxU,hU⟩ := (isominimal_core_iff_lt x).mpr (small.trans_lt low)
  let S := U.filter (· ≤ chainValue (n+2))
  have iso : IsominimalOrdinalSet S := isominimal_filter_le_of_hardWall hU
    ((carlsonHardWall_iff_wilken low).mpr (chainValue_hardWall n))
  have mem : x ∈ S := Finset.mem_filter.mpr ⟨hxU,small⟩
  have bound (y) (h : y ∈ S) : y ≤ chainValue (n+2) := (Finset.mem_filter.mp h).2
  have range (y) (h : y ∈ S.erase 0) : 0 < y ∧ y ≤ chainValue (n+2) := by
    obtain ⟨e,h⟩ := Finset.mem_erase.mp h
    exact ⟨lt_of_le_of_ne zero_le (Ne.symm e),bound _ h⟩
  have s : Stack rows (fun _ => 0) 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  obtain ⟨p,v,a,k⟩ := compile_mark (n := n+1) presents_rows s (fun _ _ => le_rfl)
    range (chainValue_lt_succ n) (Finset.mem_erase.mpr ⟨hx.ne',mem⟩)
  refine ⟨p,v,a,?_⟩
  intro z b
  obtain ⟨f,q,e⟩ := k _ _ _ _ b
  exact (pointed_minimal iso (fun _ h => (bound _ h).trans_lt low) mem hx q low).trans_eq e

/-- The comparison on finite labelled paths reflects the entire order
below a chain value, including the ordinals between consecutive walls.
A successor shifts the selected coordinate away from the omitted zero. -/
theorem interval (n : ℕ) :
    ∃ f : O → Descriptor (Tag (n+2)),
      (∀ y < chainValue (n+2), f y ∈ DescriptorSet (n+2) (tags (n+2))) ∧
      ∀ y z, y < z → z < chainValue (n+2) → ¬ DescriptorLE (· ≤ ·) (f z) (f y) := by
  classical
  have choose (y : O) :
      ∃ p, y < chainValue (n+2) → LeastMark (n+2) (chainValue (n+2)) (y+1) p := by
    by_cases l : y < chainValue (n+2)
    · obtain ⟨p,g⟩ := least_mark n (zero_le.trans_lt (lt_add_one y)) (Order.succ_le_of_lt l)
      exact ⟨p,fun _ => g⟩
    · exact ⟨vacant (.nil,[]),fun h => (l h).elim⟩
  choose f h using choose
  refine ⟨fun y => encode (n+2) (f y),fun y l => (h y l).1.mem (Nat.zero_le _),?_⟩
  intro y z l m p
  have le := (h z m).reflect (h y (l.trans m)) p
  exact (lt_add_one z).not_ge ((Order.succ_le_of_lt l).trans' le)

end LogicUnity.CrossRepo.HeightWilkenTrace
