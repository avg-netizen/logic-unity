import LogicUnity.CrossRepo.RealizeCompletionFiber

/-!
# The actual forward transition

The output is exactly the prefix specified by the roadmap, using
the solver's selected word at k. The previously characterized lifts
use that same prefix of old coordinates.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

def forward (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  sample ((target P k).length+2)
    (numbers H (RealizeQiTrace.complete P (deck P xs) k))

def choice (P : Pat) (k : ℕ) (xs : List ℕ) : LTerm :=
  (output P xs).getD k .gen

def chosen (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  ((ask P k).map (read xs)).map (image H (RealizeQiComparison.pure (choice P k xs)))

@[simp] theorem len_chosen :
    (chosen H P k xs).length = (ask P k).length := by simp [chosen]

variable (s : Step P k)

include s in
theorem Step.hit (H : Leveled) (xs : List ℕ) :
    (wordsAt H P xs)[k]? =
      some (build H (RealizeQiComparison.pure (choice P k xs))) := by
  have b : k < (output P xs).length := by simpa [output] using s.fit
  rw [wordsAt,deck,read_load,choice,List.getD_eq_getElem _ _ b,List.getElem?_map,
    List.getElem?_eq_getElem b,Option.map_some,build,eval_pure]

theorem Step.chosen_ok (H : Leveled) (a : Admitted P xs) :
    s.Feasible H xs (chosen H P k xs) := by
  let v := RealizeQiComparison.pure (choice P k xs)
  have r := loaded_rows H a
  have l := s.fit.trans_eq r.length_eq
  have e : (wordsAt H P xs)[k] = build H v :=
    Option.some.inj ((List.getElem?_eq_getElem l).symm.trans (s.hit H xs))
  obtain ⟨d,_⟩ := s.adjust (θ:=extend xs) (ψ:=read xs) (fun _ h => extend_at a.length h)
  refine ⟨build H v,?_,?_⟩
  · rw [←d,←e]
    exact r.get s.fit l
  · exact List.map_congr_left fun _ _ => image_eq H v _

include s

theorem Step.forward_eq (H : Leveled) (a : Admitted P xs) :
    forward H P k xs = splice P k xs (chosen H P k xs) := by
  have e := (s.adjust (θ:=extend xs) (ψ:=read xs) (fun _ h => extend_at a.length h)).2
  have d := s.data (θ:=extend xs) (s.hit H xs)
  rw [e,show (initial H).act (build H (RealizeQiComparison.pure (choice P k xs))) =
      image H (RealizeQiComparison.pure (choice P k xs)) from funext (image_eq _ _)] at d
  rw [forward,←attained,RealizeQiTrace.complete,fill_eq,names]
  change sample _ (compData (initial H).act (extend xs) (wordsAt H P xs) _ _).1 = _
  rw [d]
  exact s.sample_splice a.length len_chosen

theorem Step.forward_ok (H : Leveled) (a : Admitted P xs) :
    Admitted (target P k) (forward H P k xs) := by
  rw [s.forward_eq H a]
  exact s.lift a (s.chosen_ok H a)

theorem Step.old (H : Leveled) (a : Admitted P xs) :
    project P k (forward H P k xs) = xs := by
  rw [s.forward_eq H a,s.project_splice a.length]

theorem Step.new (H : Leveled) (a : Admitted P xs) :
    replies P k (forward H P k xs) = chosen H P k xs := by
  rw [s.forward_eq H a,s.replies_splice _ len_chosen]

theorem Step.onto (H : Leveled) :
    Admitted P xs ↔ ∃ ys, Admitted (target P k) ys ∧ project P k ys = xs := by
  constructor
  · intro a
    exact ⟨_,s.forward_ok H a,s.old H a⟩
  · rintro ⟨ys,a,rfl⟩
    exact s.projected H a

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_eq
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_ok
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.onto
