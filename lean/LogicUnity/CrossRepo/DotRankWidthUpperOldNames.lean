import LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds
import LogicUnity.CrossRepo.PointerCoverEvaluate

namespace LogicUnity.CrossRepo.DotRankWidthUpperOldNames
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawPointerWords
open PointerCover.Stack Script DotRankWidthUpperScriptBounds
noncomputable section

theorem process_absent_size {i : ℕ} {s : Script} (N : ¬has i s) (x : Script) :
    (process i x s).size=x.size+s.size := by
  induction s generalizing x with
  | nil => simp [process,Script.size]
  | say p =>
    have H : p≠i := N
    simp [process,H,Script.size]
  | seq s t IH JH =>
    simp only [has,not_or] at N
    rw [process,JH N.2,(IH N.1 x)]
    simp [Script.size,add_assoc]
  | loop s a IH JH =>
    have NS : ¬has i s := N
    by_cases A : a.live=true
    · have B : (select i true s).live=false := by
        cases H : (select i true s).live
        · rfl
        · exact False.elim (NS ((selected_live i s).mp H))
      simp [process,A,B,Script.size,erase_size_eq NS]
    · have A0 : a.live=false := by cases E : a.live <;> simp_all
      simp only [process,A0,Bool.false_eq_true,if_false,Script.size,(dead a).mp A0,opow_zero,mul_one]
      exact IH NS x

private theorem process_avoids {j : ℕ} {x s : Script} (X : ¬has j x) (S : ¬has j s) :
    ¬has j (process i x s) := by
  induction s generalizing x with
  | nil => exact X
  | say p =>
    simp only [process]
    split
    · exact X
    · exact fun H=>H.elim X S
  | seq s t IH JH =>
    simp only [has,not_or] at S
    exact JH (IH X S.1) S.2
  | loop s a IH JH =>
    have SN : ¬has j s := S
    simp only [process]
    split
    · split
      · exact fun H=>H.elim X (erase_no_has SN)
      · exact fun H=>H.elim X (erase_no_has SN)
    · exact IH X SN

theorem read_avoids {j i : ℕ} {w : Word} (H : j∉w) :
    ¬has j (read i w) := by
  induction w generalizing i with
  | nil => exact id
  | cons p w IH =>
    have P : ¬has j (.say p) := by intro E;exact H (by simp [has] at E; simp [E])
    exact process_avoids P (IH (fun E=>H (List.mem_cons_of_mem _ E)))

theorem append_external {i p : ℕ} {w : Word} (H : p < i) (N : w≠[]) :
    read i (w++[p])=.seq (read i w) (.say p) := by
  induction w generalizing i with
  | nil => contradiction
  | cons q w IH =>
    cases w with
    | nil => simp [Script.read,process,show p≠i by omega]
    | cons r w =>
      change process i (.say q) (read (i+1) ((r::w)++[p]))=_
      rw [IH (H.trans (Nat.lt_succ_self _)) (by simp)]
      simp [process,Script.read,show p≠i by omega]

theorem append_self_cut {i : ℕ} {w : Word} (N : w≠[]) :
    read i (w++[i])=.loop (read i w) (.say 0) := by
  cases w with
  | nil => contradiction
  | cons q w =>
    cases w with
    | nil => simp [Script.read,process]
    | cons r w =>
      change process i (.say q) (read (i+1) ((r::w)++[i]))=_
      rw [append_external (Nat.lt_succ_self _) (by simp)]
      simp [process,Script.read]

private theorem multiplied_prefix {β : K} (B : 0<β) :
    (1+β)*ω=β*ω ∧ 1+β*ω=β*ω := by
  have U : 1≤β := by simpa using Order.add_one_le_of_lt B
  have E : 1+β*ω=β*ω := (add_eq_right_iff_mul_omega0_le).2 (mul_le_mul_left U _)
  have F : β+β*ω=β*ω := (add_eq_right_iff_mul_omega0_le).2 le_rfl
  refine ⟨le_antisymm ?_ (mul_le_mul_left le_add_self _),E⟩
  apply (add_le_right_iff_mul_omega0_le).mp
  rw [add_assoc,F,E]

/-- A structural counterexample to the conjecture that every semantic
reset needs a new low pointer: the generic root-and-link transformation
increases the pure shadow rank for *any* nonempty independent pure suffix. -/
theorem independent_suffix_reset {w : Word} (N : w≠[]) (H : 3∉w)
    (P : 0<(read 4 w).size) :
    (code ((0::w)++[3])).size < (code ((0::w)++[4,0])).size := by
  have A := read_avoids (i:=4) H
  have E := multiplied_prefix P
  unfold code
  change (process 3 (.say 0) (read 4 (w++[3]))).size <
    (process 3 (.say 0) (read 4 (w++[4,0]))).size
  rw [append_external (by decide : 3<4) N]
  rw [show ([4,0] : Word)=[4]++[0] by rfl,←List.append_assoc,
    append_external (by decide : 0<4) (by simp),append_self_cut N]
  rw [show process 3 (.say 0) (.seq (read 4 w) (.say 3)) =
      .loop (process 3 (.say 0) (read 4 w)) (.say 0) by rfl,
    show process 3 (.say 0) (.seq (.loop (read 4 w) (.say 0)) (.say 0)) =
      .seq (process 3 (.say 0) (.loop (read 4 w) (.say 0))) (.say 0) by rfl]
  simp only [Script.size,opow_one]
  rw [process_absent_size A,process_absent_size (show ¬has 3 (.loop (read 4 w) (.say 0)) from A)]
  simp only [Script.size,opow_one]
  rw [E.1,E.2]
  exact lt_add_one _

#print axioms independent_suffix_reset
end
end LogicUnity.CrossRepo.DotRankWidthUpperOldNames
