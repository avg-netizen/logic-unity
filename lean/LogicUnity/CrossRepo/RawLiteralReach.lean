import LogicUnity.CrossRepo.RawNumericLeaves
import LogicUnity.CrossRepo.RawCallOrder
import LogicUnity.CrossRepo.WideNormalizationTrace

/-! Literal reachability is independent of a rank
assignment and may restrict a rank reduction to the
genuinely reachable instances of its raw interfaces. -/
namespace LogicUnity.CrossRepo.RawLiteralReach

open Relation Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawNumericLeaves WideNormalizationTrace

def Reaches (p q : Pat) : Prop := ReflTransGen (StepR rawStep) q p

theorem Reaches.refl (p : Pat) : Reaches p p := ReflTransGen.refl

theorem Reaches.trans {p q r : Pat} (h : Reaches p q) (k : Reaches q r) : Reaches p r := ReflTransGen.trans k h

theorem Reaches.call {p q : Pat} (h : StepR rawStep q p) : Reaches p q := .single h

theorem Reaches.openAt {p q : Pat} {m : ℕ} (cl : case p=.limit) (e : E p (m+1)=some q) :
    Reaches p q :=
  .call ⟨m,by simpa [rawStep,cl] using e⟩

theorem replay_reaches {p q : Pat} {n : ℕ} (h : Replay n p q) : Reaches p q := by
  induction h with
  | done => exact .refl _
  | transient hc hm _ ih =>
    exact (Reaches.call ⟨0,by simpa [rawStep,hc] using hm⟩).trans ih
  | remove hc _ ih =>
    exact (Reaches.call ⟨0,by simp [rawStep,hc]⟩).trans ih

theorem ranked_on_call {p q : Pat} (h : StepR rawStep q p) (ok : Ranked p) : Ranked q := by
  obtain ⟨α,hα⟩ := ok
  obtain ⟨m,h⟩ := h
  cases hα with
  | zero cl => simp [rawStep,cl] at h
  | del cl prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z] using h
      exact ⟨_,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | succ cl prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z] using h
      exact ⟨_,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | trans cl step prev =>
    by_cases z : m=0
    · have e := by simpa [rawStep,cl,z,step] using h
      exact ⟨_,e ▸ prev⟩
    · simp [rawStep,cl,z] at h
  | lim f children cl e ranks =>
    have same := Option.some.inj ((e m).symm.trans (by simpa [rawStep,cl] using h))
    exact ⟨f m,same ▸ ranks m⟩

theorem Reaches.ranked {p q : Pat} (h : Reaches p q) (ok : Ranked p) : Ranked q := by
  induction h with
  | refl => exact ok
  | tail _ edge ih => exact ih (ranked_on_call edge ok)

end LogicUnity.CrossRepo.RawLiteralReach

#print axioms LogicUnity.CrossRepo.RawLiteralReach.Reaches.ranked
