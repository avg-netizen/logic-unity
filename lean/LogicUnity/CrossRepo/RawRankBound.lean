import LogicUnity.CrossRepo.WideNativePortReduction

/-! Rank-preserving replay and true E openings preserve
a common upper bound. Actual calls between ranked
patterns cannot increase their numerical rank. -/
namespace LogicUnity.CrossRepo.RawRankBound

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach RawCallOrder
open LogicUnity.CrossRepo.WideNormalizationTrace WideNativePortReduction

def Bounded (β : Ordinal.{0}) (P : Pat) : Prop := ∃ α,HasRankRaw P α ∧ α≤β

theorem Bounded.ranked {β : Ordinal.{0}} {P : Pat} (h : Bounded β P) : Ranked P :=
  ⟨_,h.choose_spec.1⟩

theorem Bounded.value_le {β : Ordinal.{0}} {P : Pat} (h : Bounded β P) : value P≤β := by
  obtain ⟨α,r,a⟩ := h
  rwa [value_eq r]

theorem replay_bound {β : Ordinal.{0}} {P Q : Pat} {k : ℕ} (run : Replay k P Q) (h : Bounded β Q) :
    Bounded β P := by
  obtain ⟨α,r,b⟩ := h
  exact ⟨α,run.rank_iff.mpr r,b⟩

theorem bound_openings {β : Ordinal.{0}} {P : Pat} (lim : case P=.limit)
    (h : ∀ m,∃ Q,E P (m+1)=some Q ∧ Bounded β Q) : Bounded β P := by
  classical
  choose q eq x using h
  choose f r b using x
  exact ⟨⨆ m,f m,.lim f q lim eq r,Ordinal.iSup_le b⟩

theorem bound_on_call {P Q : Pat} {α : Ordinal.{0}} (move : StepR rawStep Q P)
    (rank : HasRankRaw P α) : Bounded α Q := by
  obtain ⟨i,e⟩ := move
  cases rank with
  | zero c => simp [rawStep,c] at e
  | del c prev =>
    by_cases a : i=0
    · have g : P.dropLast=Q := by simpa [rawStep,c,a] using e
      exact ⟨_,g ▸ prev,le_rfl⟩
    · simp [rawStep,c,a] at e
  | succ c prev =>
    by_cases a : i=0
    · have g : P.dropLast=Q := by simpa [rawStep,c,a] using e
      exact ⟨_,g ▸ prev,(lt_add_one _).le⟩
    · simp [rawStep,c,a] at e
  | trans c run prev =>
    by_cases a : i=0
    · have g := Option.some.inj (run.symm.trans (by simpa [rawStep,c,a] using e))
      exact ⟨_,g ▸ prev,le_rfl⟩
    · simp [rawStep,c,a] at e
  | lim f q c run h =>
    have g := Option.some.inj ((run i).symm.trans (by simpa [rawStep,c] using e))
    exact ⟨f i,g ▸ h i,Ordinal.le_iSup f i⟩

theorem bound_on_path {P Q : Pat} {β : Ordinal.{0}} (path : Reaches P Q) (rank : Bounded β P) :
    Bounded β Q := by
  induction path with
  | refl => exact rank
  | tail _ move ih =>
    obtain ⟨α,r,b⟩ := rank
    obtain ⟨γ,w,c⟩ := bound_on_call move r
    exact ih ⟨γ,w,c.trans b⟩

end LogicUnity.CrossRepo.RawRankBound
