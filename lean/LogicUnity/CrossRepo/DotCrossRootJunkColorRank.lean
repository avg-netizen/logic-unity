import LogicUnity.CrossRepo.DotCrossRootJunkColorMove
import LogicUnity.CrossRepo.DotCrossRootJunkCompactRank
import LogicUnity.CrossRepo.RawValidCallOrder
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawNodeProjection RawCallOrder RawMacroLeaves RawLiteralReach
open _root_.LogicUnity.CrossRepo.DotCrossRootJunkCompactCore hiding blocks
open scoped Ordinal

/-- No transient M case anywhere in the literal cone. There may be
arbitrarily many deletion cases and limit cases. -/
def Clear (P : Pat) : Prop := ∀ Q,Reaches P Q→Raw.case Q≠.M

theorem Clear.call {P Q : Pat} (C : Clear P) (H : StepR rawStep Q P) : Clear Q :=
  fun R h=>C R ((Reaches.call H).trans h)

theorem clear_ranked {P : Pat} (V : Valid P) (C : Clear P) : Ranked P := by
  have R : Ranked (colored P) := (colorWord_tape V) ▸ all_ranked (colorWord P) (colorWord_allowed V)
  have A := (ranked_iff_acc (colored_valid V)).mp R
  apply (ranked_iff_acc V).mpr
  suffices ∀ X,Acc (StepR rawStep) X→∀ P,colored P=X→Valid P→Clear P→Acc (StepR rawStep) P from this _ A P rfl V C
  intro X H
  induction H with
  | intro X _ IH =>
    rintro P rfl V C
    refine Acc.intro _ ?_
    rintro Q ⟨m,E⟩
    exact IH _ ⟨m,colored_step V (C P (.refl _)) E⟩ Q rfl (raw_call_valid V E) (C.call ⟨m,E⟩)

theorem rank_color {P : Pat} {a : O} (R : HasRankRaw P a) : Valid P→Clear P→HasRankRaw (colored P) a := by
  induction R with
  | zero z => exact fun V _=>.zero (colored_zero V z)
  | @del P a D r IH =>
    intro V C
    have E : rawStep P 0=some P.dropLast := by simp [rawStep,D]
    have h:=IH (raw_call_valid V E) (C.call ⟨0,E⟩)
    rw [←colored_dropLast] at h
    exact .del (colored_del V D) h
  | @succ P a D r IH =>
    intro V C
    have E : rawStep P 0=some P.dropLast := by simp [rawStep,D]
    have h:=IH (raw_call_valid V E) (C.call ⟨0,E⟩)
    rw [←colored_dropLast] at h
    exact .succ (colored_succ V D) h
  | @trans P Q a D E r IH => exact fun _ C=>(C P (.refl _) D).elim
  | @lim P f q D E r IH =>
    intro V C
    have L (m : ℕ) : rawStep P m=some (q m) := by simp [rawStep,D,E m]
    have h (m : ℕ) := colored_E V D (E m)
    exact .lim f (fun m=>colored (q m)) (h 0).1 (fun m=>(h m).2)
      (fun m=>IH m (raw_call_valid V (L m)) (C.call ⟨m,L m⟩))

/-- All M-free raw cones, with arbitrarily wide deletion rows and
arbitrary crossed pointers, have exactly the colored-word rank. -/
theorem color_rank_iff {P : Pat} (V : Valid P) (C : Clear P) (a : O) :
    HasRankRaw P a ↔ RankW (colorWord P) a := by
  rw [←rank_iff (colorWord_allowed V),colorWord_tape V]
  constructor
  · exact fun R=>rank_color R V C
  · intro R
    obtain ⟨b,S⟩:=clear_ranked V C
    exact (hasRankRaw_unique (rank_color S V C) R) ▸ S

/-- A deletion-free literal tape of exactly the same rank, under
M-free recursion and the live-target condition. This is not restricted
to the original literal three-entry deletion marker. -/
theorem compact_color_rank_iff {P : Pat} (V : Valid P) (C : Clear P) (S : Safe (colorWord P)) (a : O) :
    HasRankRaw P a↔HasRankRaw (tape (compact (colorWord P))) a := by
  rw [color_rank_iff V C,←rank_iff (colorWord_allowed V),normalize_iff (colorWord_allowed V) S]

theorem pure_no_del {P : Pat} (V : Valid P) (H : Pure P) : Raw.case P≠.del := by
  intro D
  have L : 2<P.length := by
    have B:=V.base_len
    by_contra! N
    have E : P.length=2 := by omega
    simp [Raw.case,E] at D
  have j : P.length-1<P.length := by omega
  obtain ⟨p,Pp,r⟩:=(pure_rows V).mp H (P.length-1) j (by omega)
  have T : P.getLast?=some (nodeRow p P.length) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem j,r,show P.length-1+1=P.length by omega]
  have W : P=P.dropLast++[nodeRow p P.length] := (List.dropLast_append_getLast? _ (by rw [T];simp)).symm
  obtain ⟨X,F⟩:=(V.dropLast L).starts
  rw [W,←F,case_node] at D
  split at D <;> contradiction

theorem pure_reached {P Q : Pat} (R : Reaches P Q) : Valid P→Pure P→Valid Q∧Pure Q := by
  induction R with
  | refl => exact fun V H=>⟨V,H⟩
  | tail _ E IH =>
    intro V H
    exact IH (raw_call_valid V E.choose_spec) (pure_closed V H E)

theorem compact_color_no_del {P : Pat} (V : Valid P) (S : Safe (colorWord P)) :
    ∀ Q,Reaches (tape (compact (colorWord P))) Q→Raw.case Q≠.del := by
  intro Q R
  obtain ⟨v,p⟩:=pure_reached R (valid_iff.mpr (compact_allowed (colorWord_allowed V) S)) (compact_pure (colorWord_allowed V) S)
  exact pure_no_del v p

#print axioms clear_ranked
#print axioms color_rank_iff
#print axioms compact_color_rank_iff
#print axioms compact_color_no_del
end LogicUnity.CrossRepo.DotCrossRootJunkWord
