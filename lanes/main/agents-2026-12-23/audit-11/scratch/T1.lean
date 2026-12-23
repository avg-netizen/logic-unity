import LogicUnity.CrossRepo.RoadCrossRootToolMore
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
private abbrev O := Ordinal.{0}
namespace Tool
variable {P Q N : Pat} {x y : O} {i j k n m b cap a L : ℕ}

/-- **What the rule says about the rank `x` of a tape**: 0 without a call; every call has a rank; under rule 4 the calls exist for all numbers, and `x` is the supremum of their ranks. -/
def CallsOf (P : Pat) (x : O) : Prop := (Raw.case P = .zero → x = 0) ∧ (∀ i Q, rawStep P i = some Q → Ranked Q) ∧
  (Raw.case P = .limit → ∃ (q : ℕ → Pat) (f : ℕ → O), (∀ i, rawStep P i = some (q i) ∧ HasRankRaw (q i) (f i)) ∧ x = ⨆ i, f i)

theorem calls_of_rank (r : HasRankRaw P x) : CallsOf P x := by
  refine ⟨fun c => hasRankRaw_unique r (.zero c),fun i Q e => ranked_call ⟨x,r⟩ e,fun c => ?_⟩
  cases r with
  | lim f q c' w h => exact ⟨q,f,fun i => ⟨by simp only [rawStep,c']; exact w i,h i⟩,rfl⟩
  | zero d => rw [d] at c; cases c
  | del d _ => rw [d] at c; cases c
  | succ d _ => rw [d] at c; cases c
  | trans d _ _ => rw [d] at c; cases c

/-- **The counter at the end**, on every tape on which the run stops. -/
theorem Stops.counter (h : Stops P k j) : ((rstep 1 1)^[j] (P,k)).2 = k+j := by
  have go : ∀ i, i ≤ j → ((rstep 1 1)^[i] (P,k)).2 = k+i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro l
      rw [Function.iterate_succ_apply']
      have e := step_two (P:=((rstep 1 1)^[i] (P,k)).1) (h.2 i (by omega)) ((rstep 1 1)^[i] (P,k)).2
      rw [show rstep 1 1 ((rstep 1 1)^[i] (P,k)) = rstep 1 1 (((rstep 1 1)^[i] (P,k)).1,((rstep 1 1)^[i] (P,k)).2) from rfl,e,ih (by omega)]; omega
  exact go j le_rfl
end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.calls_of_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Stops.counter
