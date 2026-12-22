import LogicUnity.CrossRepo.RealizeCompletionMultiplicity
import LogicUnity.CrossRepo.RealizeCompletionSingle
import LogicUnity.CrossRepo.RealizeQiCompletion

/-!
# The exact middle instance

The specified colex-minimum question is a single stride-three
test at each smaller interior level. At a strictly higher roof
the same first five coordinates admit both the original reply
and the original roof itself as different replies.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

open RealizeQiCompletion (middle)

namespace Middle

theorem step : Step middle 3 :=
  ⟨RealizeQiCompletion.raw_step.2.2.2.1,by decide,by decide,by decide⟩

theorem one : (ask middle 3).length = 1 := rfl
theorem request : ask middle 3 = [2] := rfl
theorem target_eq : target middle 3 = RealizeQiCompletion.output := rfl

def input (H : Leveled) := minimum H middle step.valid

theorem minimal (H : Leveled) : input H ∈ front H middle := colex_front H step.valid

theorem admitted (H : Leveled) : Admitted middle (input H) := ((exact_front H).mp (minimal H)).1

def reply (H : Leveled) :=
  image H (RealizeQiComparison.pure (choice middle 3 (input H))) (read (input H) 2)

theorem selected (H : Leveled) : chosen H middle 3 (input H) = [reply H] := rfl

theorem feasible (H : Leveled) : step.Feasible H (input H) [reply H] :=
  step.chosen_ok H (admitted H)

def vector (xs : List ℕ) (i : ℕ) :=
  [read xs 0,read xs 1,read xs 2,read xs 3,read xs 4,i,read xs 5]

theorem insert (xs : List ℕ) (i : ℕ) : splice middle 3 xs [i] = vector xs i := rfl

theorem try_eq (xs : List ℕ) (i : ℕ) :
    tryReply middle 3 xs [i] = RealizeRowSolver.witness (vector xs i) 3 := rfl

theorem actual (H : Leveled) :
    forward H middle 3 (input H) = vector (input H) (reply H) := by
  rw [step.forward_eq H (admitted H),selected,insert]

theorem bounds (H : Leveled) : read (input H) 4 < reply H ∧ reply H < read (input H) 5 :=
  in_gap.mp ((step.interval (admitted H) (feasible H)).subset (List.mem_singleton_self _))

theorem criterion (H : Leveled) :
    forward H middle 3 (input H) ∈ front H RealizeQiCompletion.output ↔
      ∀ i, read (input H) 4 < i → i < reply H →
        RealizeRowSolver.witness (vector (input H) i) 3 = none := by
  rw [←target_eq,step.one (minimal H) (selected H)]
  constructor
  · intro h i _ lt
    rw [←try_eq]
    cases e : tryReply middle 3 (input H) [i] with
    | none => rfl
    | some w =>
      exact (h i lt ((step.try_iff (us:=[i]) H (admitted H) rfl).mp (by rw [e];rfl))).elim
  · intro h i lt f
    have b := (in_gap.mp ((step.interval (admitted H) f).subset (List.mem_singleton_self _))).1
    have u := (step.try_iff (us:=[i]) H (admitted H) rfl).mpr f
    rw [try_eq,h _ b lt] at u
    contradiction

theorem raised (H : Leveled) :
    ∃ ys, Admitted middle ys ∧ ys ∉ front H middle ∧
      (∀ i ≤ 4, read ys i = read (input H) i) ∧
      read (input H) 5 < read ys 5 ∧
      Admitted RealizeQiCompletion.output (vector ys (reply H)) ∧
      Admitted RealizeQiCompletion.output (vector ys (read (input H) 5)) ∧
      Smaller (vector ys (reply H)) (vector ys (read (input H) 5)) := by
  have a := admitted H
  have f := feasible H
  obtain ⟨ys,vs,b,d,n,e,u,v,l,h,_⟩ := step.raise a f (List.mem_singleton_self _)
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (v.len.trans one)
  have eq := List.mem_singleton.mp h
  subst w
  have lt := (in_gap.mp ((step.interval b v).subset h)).2
  refine ⟨ys,b,fun m => n (((exact_front H).mp m).2 _ a d),e,lt,step.lift b (u _ f),
    step.lift b v,(step.splice_compare b.length b.length f.len v.len).mpr
      ⟨reflexive _,l⟩,?_⟩
  intro z
  have i := congrArg (fun x => read x 5) z
  exact (bounds H).2.ne i

theorem unbounded (H : Leveled) (n : ℕ) :
    ∃ ys R, Admitted middle ys ∧ ys ∉ front H middle ∧
      (∀ i ≤ 4, read ys i = read (input H) i) ∧
      ([reply H] :: R).Pairwise Smaller ∧ R.length = n+1 ∧
      ∀ vs ∈ [reply H] :: R, Admitted RealizeQiCompletion.output (splice middle 3 ys vs) := by
  obtain ⟨ys,R,b,d,e,_,a,l,h⟩ := step.long_chain (admitted H) (feasible H) n
  exact ⟨ys,R,b,fun m => d.2 (((exact_front H).mp m).2 _ (admitted H) d.1),e,a,l,
    fun _ t => step.lift b (h _ t)⟩

end Middle

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.actual
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.criterion
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.raised
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.unbounded
