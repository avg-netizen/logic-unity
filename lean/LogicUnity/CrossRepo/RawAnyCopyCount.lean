import LogicUnity.CrossRepo.RawPointerWords

/-! Dyadic fundamental indices are not a restriction
for the word well-foundedness problem. Allowing every
positive number of replicas gives the same accessibility
question, even at each individual valid word. -/
namespace LogicUnity.CrossRepo.RawAnyCopyCount

open Relation LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawPointerWords RawNodeProjection RawStablePrefixAccess
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawCallOrder RawLiteralReach

def optionStep (w : Word) (count : ℕ) : Option Word :=
  match w.getLast? with
  | none => none
  | some 0 => if count=0 then some w.dropLast else none
  | some (a+1) =>
    let U := w.dropLast.take (a+1-3)
    let B := w.dropLast.drop (a+1-3)
    some (U++blocks (a+1) B (count+1))

theorem blocks_nested (a : ℕ) (B : Word) {m n : ℕ} (fit : m≤ n) :
    blocks a B m<+:blocks a B n := by
  induction fit with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (by rw [blocks]; exact List.prefix_append ..)

theorem encode_prefix {w z : Word} (h : w<+:z) : encode w<+:encode z := by
  obtain ⟨d,rfl⟩ := h
  simp only [encode,nodes_append,←List.append_assoc]
  exact List.prefix_append ..

theorem dyadic_extension {w q : Word} {i : ℕ} (h : optionStep w i=some q) :
    ∃ m z,step w m=some z ∧ q<+:z := by
  cases c : w.getLast? with
  | none => simp [optionStep,c] at h
  | some a =>
    cases a with
    | zero => exact ⟨i,q,by simpa only [optionStep,c,step] using h,List.prefix_rfl⟩
    | succ a =>
      let U := w.dropLast.take (a+1-3)
      let B := w.dropLast.drop (a+1-3)
      have eq : U++blocks (a+1) B (i+1)=q := by simpa only [optionStep,c,Option.some.injEq] using h
      have cut : i+1≤2^(i+1) := Nat.lt_two_pow_self.le
      have below := blocks_nested (a+1) B cut
      obtain ⟨D,d⟩ := below
      refine ⟨i,U++blocks (a+1) B (2^(i+1)),by simp [step,c,U,B],?_⟩
      refine ⟨D,?_⟩
      rw [←eq,List.append_assoc,d]

theorem option_contains {w q : Word} {m : ℕ} (h : step w m=some q) :
    StepR optionStep q w := by
  cases c : w.getLast? with
  | none => simp [step,c] at h
  | some a =>
    cases a with
    | zero => exact ⟨m,by simpa only [optionStep,c,step] using h⟩
    | succ a =>
      have count : 2^(m+1)-1+1=2^(m+1) := by have := Nat.two_pow_pos (m+1); omega
      exact ⟨2^(m+1)-1,by simpa only [optionStep,c,step,count] using h⟩

theorem exact_strict_child {w q : Word} (ok : Allowed w) (rank : Ranked (encode w))
    (h : StepR optionStep q w) :
    Allowed q ∧ TransGen (StepR rawStep) (encode q) (encode w) := by
  obtain ⟨i,ex⟩ := h
  obtain ⟨m,z,e,keep⟩ := dyadic_extension ex
  have raw : rawStep (encode w) m=some (encode z) := by rw [word_move ok m,e]; rfl
  have zs := word_move_valid ok e
  have vz := encode_valid_iff.mpr zs
  have p := encode_prefix keep
  have baseQ : base<+:encode q := List.prefix_append ..
  have vq := vz.prefix baseQ p
  refine ⟨encode_valid_iff.mp vq,?_⟩
  have edge : StepR rawStep (encode z) (encode w) := ⟨m,raw⟩
  by_cases idQ : encode q=encode z
  · exact idQ.symm ▸ .single edge
  · have less : (encode q).length<(encode z).length := by
      refine lt_of_le_of_ne p.length_le ?_
      intro e
      exact idQ (p.eq_of_length e)
    have rankZ := (Reaches.call edge).ranked rank
    have stableZ := pure_stable vz (encode_pure zs)
    have i := complete_proper_prefix_strict vz stableZ rankZ vq.base_len less
    have strict : TransGen (StepR rawStep) (encode q) (encode z) := by
      rw [←List.prefix_iff_eq_take.mp p] at i
      exact i
    exact strict.tail edge

theorem any_count_iff {w : Word} (ok : Allowed w) :
    Acc (StepR optionStep) w ↔ Acc (StepR step) w := by
  constructor
  · exact Subrelation.accessible (fun x=>by
      obtain ⟨m,e⟩ := x
      exact option_contains e)
  · intro terminates
    have rank := (rank_iff_word ok).mpr terminates
    have a := ((ranked_iff_acc (encode_valid_iff.mpr ok)).mp rank).transGen
    suffices aux : ∀ P,Acc (TransGen (StepR rawStep)) P →
        ∀ w,encode w=P→Allowed w→Ranked P→Acc (StepR optionStep) w from
      aux _ a w rfl ok rank
    intro P access
    induction access with
    | intro P _ ih =>
      intro w eq ok rank
      subst P
      refine .intro _ ?_
      intro q h
      obtain ⟨valid,strict⟩ := exact_strict_child ok rank h
      have reached : Reaches (encode w) (encode q) := strict.to_reflTransGen
      exact ih (encode q) strict q rfl valid (reached.ranked rank)

/-- Keep the root pop and allow only a specified set of
positive replica counts for a non-root terminal. -/
def Restricted (C : ℕ→Prop) (q w : Word) : Prop :=
  ∃ i,optionStep w i=some q ∧ (w.getLast?=some 0 ∨ C (i+1))

def Cofinal (C : ℕ→Prop) : Prop := ∀ b,∃ n,b≤ n ∧ C n

theorem cofinal_extension {C : ℕ→Prop} (co : Cofinal C)
    {w q : Word} {i : ℕ} (e : optionStep w i=some q) :
    ∃ z,Restricted C z w ∧ q<+:z := by
  cases c : w.getLast? with
  | none => simp [optionStep,c] at e
  | some a =>
    cases a with
    | zero => exact ⟨q,⟨i,e,.inl c⟩,List.prefix_rfl⟩
    | succ a =>
      let U := w.dropLast.take (a+1-3)
      let B := w.dropLast.drop (a+1-3)
      have eq : U++blocks (a+1) B (i+1)=q := by simpa only [optionStep,c,Option.some.injEq] using e
      obtain ⟨n,le,yes⟩ := co (i+1)
      have k : n-1+1=n := by omega
      refine ⟨U++blocks (a+1) B n,⟨n-1,by simp [optionStep,c,U,B,k],.inr (k.symm ▸ yes)⟩,?_⟩
      obtain ⟨D,d⟩ := blocks_nested (a+1) B le
      exact ⟨D,by rw [←eq,List.append_assoc,d]⟩

theorem keeps_dropLast {w q : Word} {i : ℕ} (e : optionStep w i=some q) :
    w.dropLast<+:q := by
  cases c : w.getLast? with
  | none => simp [optionStep,c] at e
  | some a =>
    cases a with
    | zero =>
      by_cases z : i=0
      · simpa only [optionStep,c,z,if_true,Option.some.injEq] using
          (show w.dropLast<+:q from (show w.dropLast=q by simpa [optionStep,c,z] using e) ▸ List.prefix_rfl)
      · simp [optionStep,c,z] at e
    | succ a =>
      let U := w.dropLast.take (a+1-3)
      let B := w.dropLast.drop (a+1-3)
      have eq : U++blocks (a+1) B (i+1)=q := by simpa only [optionStep,c,Option.some.injEq] using e
      have one : blocks (a+1) B 1=B := by
        have sh0 : LogicUnity.TrackA.Raw.sh (a+1) 0=id := by
          funext x
          simp [LogicUnity.TrackA.Raw.sh]
        simp [blocks,sh0]
      obtain ⟨D,d⟩ := blocks_nested (a+1) B (show 1≤ i+1 by omega)
      rw [one] at d
      exact ⟨D,by rw [←eq,←d,←List.append_assoc,List.take_append_drop]⟩

theorem nonempty_moves {C : ℕ→Prop} (co : Cofinal C) {w : Word} (nz : w≠[]) :
    ∃ q,Restricted C q w := by
  cases c : w.getLast? with
  | none => exact (nz (List.getLast?_eq_none_iff.mp c)).elim
  | some a =>
    cases a with
    | zero => exact ⟨w.dropLast,0,by simp [optionStep,c],.inl c⟩
    | succ a =>
      have e : ∃ q,optionStep w 0=some q := by simp [optionStep,c]
      obtain ⟨q,d⟩ := e
      obtain ⟨z,move,_⟩ := cofinal_extension co d
      exact ⟨z,move⟩

theorem prefix_reached {C : ℕ→Prop} (co : Cofinal C) {w : Word}
    (ac : Acc (Restricted C) w) {q : Word} (pref : q<+:w) :
    ReflTransGen (Restricted C) q w := by
  induction ac generalizing q with
  | intro w _ ih =>
    by_cases same : w=q
    · exact same ▸ .refl
    · have small : q.length< w.length := by
        refine lt_of_le_of_ne pref.length_le ?_
        exact fun e=>same (pref.eq_of_length e).symm
      have nz : w≠[] := by rintro rfl; simp at small
      obtain ⟨z,move⟩ := nonempty_moves co nz
      have sub : q<+:w.dropLast := List.prefix_of_prefix_length_le pref (List.dropLast_prefix _)
        (by rw [List.length_dropLast]; omega)
      have kept : w.dropLast<+:z := by
        obtain ⟨i,h,_⟩ := move
        exact keeps_dropLast h
      exact (ih z move (sub.trans kept)).tail move

theorem cofinal_counts_iff {C : ℕ→Prop} (co : Cofinal C) {w : Word} :
    Acc (Restricted C) w ↔ Acc (StepR optionStep) w := by
  constructor
  · intro ac
    have strictAcc := ac.transGen
    induction strictAcc with
    | intro w edges ih =>
      refine .intro _ ?_
      intro q native
      obtain ⟨i,h⟩ := native
      obtain ⟨z,e,pref⟩ := cofinal_extension co h
      have rz : Acc (Restricted C) z := Subrelation.accessible (fun h=>TransGen.single h) (edges z (.single e))
      have access := prefix_reached co rz pref
      rcases reflTransGen_iff_eq_or_transGen.mp access with rfl|t
      · exact ih _ (.single e) rz
      · exact ih _ (t.tail e) (Subrelation.accessible (fun h=>TransGen.single h) (edges _ (t.tail e)))
  · exact Subrelation.accessible (fun h=>by obtain ⟨i,e,_⟩ := h; exact ⟨i,e⟩)


theorem I1_cofinal_and_M {C : ℕ→Prop} (co : Cofinal C) :
    (∀ P,Valid P→Ranked P) ↔ (∀ w,Allowed w→Acc (Restricted C) w) ∧ NoRecurringM := by
  rw [I1_word_and_M]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro all w ok
    exact (cofinal_counts_iff co).mpr ((any_count_iff ok).mpr (all w ok))
  · intro all w ok
    exact (any_count_iff ok).mp ((cofinal_counts_iff co).mp (all w ok))

end LogicUnity.CrossRepo.RawAnyCopyCount

#print axioms LogicUnity.CrossRepo.RawAnyCopyCount.any_count_iff
