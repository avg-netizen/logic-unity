import LogicUnity.CrossRepo.DotCrossRootJunkWord
import LogicUnity.CrossRepo.RawPointerAccessible
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves
open scoped Ordinal
abbrev O := Ordinal.{0}

def openAt (w : Word) (p m : ℕ) : Word := w.take (p-3)++blocks p (w.drop (p-3)) (2^(m+1))

theorem step_snoc (w : Word) (p m : ℕ) :
    step (w++[p]) m=if p<3 then (if m=0 then some w else none) else some (openAt w p m) := by
  simp [step,openAt]

def pureMark (p : ℕ) : ℕ := if p=1 then 0 else p

def purify (w : Word) : Word := w.map pureMark

theorem purify_allowed {w : Word} (A : Allowed w) : RawPointerWords.Allowed (purify w) := by
  intro j h
  have H : j<w.length := by simpa [purify] using h
  simp only [purify,List.getElem_map]
  rcases A j H with z|e|P
  · exact .inl (by simp [pureMark,z])
  · exact .inl (by simp [pureMark,e])
  · exact .inr (by simpa [pureMark,show w[j]≠1 by omega] using P)

theorem pureMark_shift {a d p : ℕ} (H : 3≤a) :
    pureMark (sh a d p)=sh a d (pureMark p) := by
  by_cases E : p=1
  · subst p; simp [pureMark,sh,show 1<a by omega,show 0<a by omega]
  · have F : sh a d p≠1 := by unfold sh;split <;> omega
    rw [pureMark,if_neg F,pureMark,if_neg E]

theorem purify_blocks {a : ℕ} (H : 3≤a) (B : Word) (k : ℕ) :
    purify (blocks a B k)=blocks a (purify B) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show blocks a B (k+1)=blocks a B k++B.map (sh a (B.length*k)) from rfl,
      show blocks a (purify B) (k+1)=blocks a (purify B) k++(purify B).map (sh a ((purify B).length*k)) from rfl]
    unfold purify at ih ⊢
    rw [List.map_append,List.map_map,ih,List.length_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact pureMark_shift H

theorem purify_open (w : Word) {p : ℕ} (H : 3≤p) (m : ℕ) :
    purify (openAt w p m)=openAt (purify w) p m := by
  unfold openAt
  rw [show purify (w.take (p-3)++blocks p (w.drop (p-3)) (2^(m+1)))=
      purify (w.take (p-3))++purify (blocks p (w.drop (p-3)) (2^(m+1))) from List.map_append ..,
      purify_blocks H]
  simp [purify,List.map_take,List.map_drop]

theorem purify_move {w : Word} (A : Allowed w) {m : ℕ} {z : Word} (H : step w m=some z) :
    RawPointerWords.step (purify w) m=some (purify z) := by
  rcases List.eq_nil_or_concat w with rfl|⟨W,p,rfl⟩
  · simp [step] at H
  rw [List.concat_eq_append] at A H ⊢
  rw [step_snoc] at H
  have B := A W.length (by simp)
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at B
  have EQ : purify (W++[p])=purify W++[pureMark p] := by simp [purify]
  rw [EQ]
  rcases B with rfl|rfl|⟨P,Q⟩
  · simp [pureMark] at H ⊢
    rw [RawPointerAccessible.step_snoc_zero]
    rw [H.1,if_pos rfl,H.2]
  · simp [pureMark] at H ⊢
    rw [RawPointerAccessible.step_snoc_zero]
    rw [H.1,if_pos rfl,H.2]
  · rw [if_neg (by omega)] at H
    have zEq : openAt W p m=z := Option.some.inj H
    rw [pureMark,if_neg (by omega)]
    obtain ⟨a,rfl⟩ : ∃ a,p=a+1 := ⟨p-1,by omega⟩
    rw [RawPointerAccessible.step_snoc_succ]
    change some (openAt (purify W) (a+1) m)=some (purify z)
    rw [←purify_open W P,zEq]

/-- Actual ordinal-valued colored word calculus. The only difference from the
pure pointer recursion is the zero-cost deletion marker. -/
inductive RankW : Word → O → Prop
  | empty : RankW [] 0
  | junk {w : Word} {a : O} : RankW w a → RankW (w++[1]) a
  | root {w : Word} {a : O} : RankW w a → RankW (w++[0]) (a+1)
  | lim {w : Word} {p : ℕ} (P : 3≤p) (Q : p< w.length+3) (f : ℕ→O) :
      (∀ m,RankW (openAt w p m) (f m)) → RankW (w++[p]) (⨆ m,f m)

theorem allowed_prefix {w : Word} {p : ℕ} (A : Allowed (w++[p])) : Allowed w := by
  intro j h
  have H := A j (show j<(w++[p]).length by simp;omega)
  rw [List.getElem_append_left h] at H
  exact H

theorem root_case (w : Word) : Raw.case (tape (w++[0]))=.successor := by
  rw [tape_snoc,tag,if_neg (by decide : (0:ℕ)≠1),tape,case_node,if_pos rfl]

theorem junk_case' (w : Word) : Raw.case (tape (w++[1]))=.del := by
  rw [tape_snoc,tag,if_pos rfl]
  exact _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_case _ _ (by rw [tape_len];omega)

theorem limit_case (w : Word) {p : ℕ} (P : 3≤p) : Raw.case (tape (w++[p]))=.limit := by
  rw [tape_snoc,tag,if_neg (by omega),tape,case_node,if_neg (by omega)]

theorem rank_sound {w : Word} {a : O} (R : RankW w a) : Allowed w → HasRankRaw (tape w) a := by
  induction R with
  | empty => exact fun _=>.zero (by decide)
  | @junk w a r IH =>
    intro A
    refine .del (junk_case' w) ?_
    rw [tape_snoc,List.dropLast_concat]
    exact IH (allowed_prefix A)
  | @root w a r IH =>
    intro A
    refine .succ (root_case w) ?_
    rw [tape_snoc,List.dropLast_concat]
    exact IH (allowed_prefix A)
  | @lim w p P Q f r IH =>
    intro A
    have stepE (m : ℕ) : step (w++[p]) m=some (openAt w p m) := by rw [step_snoc,if_neg (by omega)]
    have run (m : ℕ) : E (tape (w++[p])) (m+1)=some (tape (openAt w p m)) := by
      have E := move A m
      rw [stepE m,Option.map_some,rawStep,limit_case w P] at E
      exact E
    exact .lim f _ (limit_case w P) run fun m=>IH m (move_valid A (stepE m))

theorem rank_exists (w : Word) (A : Allowed w) : ∃ a,RankW w a := by
  have wf:=RawPointerAccessible.pointer_words_accessible (purify w) (purify_allowed A)
  suffices ∀ x,Acc (StepR RawPointerWords.step) x→∀ w,purify w=x→Allowed w→∃ a,RankW w a from this _ wf w rfl A
  intro x h
  induction h with
  | intro x _ IH =>
    rintro w rfl A
    rcases List.eq_nil_or_concat w with rfl|⟨W,p,rfl⟩
    · exact ⟨0,.empty⟩
    rw [List.concat_eq_append] at IH A ⊢
    have row:=A W.length (by simp)
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at row
    rcases row with rfl|rfl|⟨P,Q⟩
    · have E : step (W++[0]) 0=some W := by rw [step_snoc];rfl
      obtain ⟨a,R⟩:=IH _ ⟨0,purify_move A E⟩ W rfl (allowed_prefix A)
      exact ⟨a+1,.root R⟩
    · have E : step (W++[1]) 0=some W := by rw [step_snoc];rfl
      obtain ⟨a,R⟩:=IH _ ⟨0,purify_move A E⟩ W rfl (allowed_prefix A)
      exact ⟨a,.junk R⟩
    · have E (m : ℕ) : step (W++[p]) m=some (openAt W p m) := by rw [step_snoc,if_neg (by omega)]
      have H (m : ℕ) := IH _ ⟨m,purify_move A (E m)⟩ (openAt W p m) rfl (move_valid A (E m))
      choose f hf using H
      exact ⟨_,.lim P Q f hf⟩

theorem rank_iff {w : Word} {a : O} (A : Allowed w) : HasRankRaw (tape w) a↔RankW w a := by
  constructor
  · intro R
    obtain ⟨b,h⟩:=rank_exists w A
    exact (hasRankRaw_unique (rank_sound h A) R) ▸ h
  · exact fun R=>rank_sound R A

theorem all_ranked (w : Word) (A : Allowed w) : Ranked (tape w) := by
  obtain ⟨a,h⟩:=rank_exists w A
  exact ⟨a,rank_sound h A⟩

#print axioms purify_move
#print axioms rank_iff
#print axioms all_ranked
end LogicUnity.CrossRepo.DotCrossRootJunkWord
