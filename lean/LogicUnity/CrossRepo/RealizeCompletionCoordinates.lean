import LogicUnity.CrossRepo.RealizeCompletionProjection
import LogicUnity.CrossRepo.RealizeTapePointwise

/-!
# The order on the old and inserted coordinates

At the two prescribed lengths, pointwise comparison on the larger
chart is exactly the product comparison on its projection and replies.
No admission or generation hypothesis enters the order calculation.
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

variable (s : Step P k)
variable {us vs : List ℕ} {i : ℕ}

def splice (P : Pat) (k : ℕ) (xs us : List ℕ) :=
  sample ((target P k).length+2)
    (compPts (read xs) (k+1) (ask P k).length us)

theorem ext_read (l : xs.length = ys.length)
    (e : ∀ i, i < xs.length → read xs i = read ys i) : xs = ys := by
  apply List.ext_getElem l
  intro i a b
  simpa only [read_pos a,read_pos b] using e i a

theorem antisymm (h : xs ⊑ ys) (g : ys ⊑ xs) : xs = ys := by
  have l := h.length_eq
  exact ext_read l fun i a => le_antisymm ((pointwise_iff l).mp h i a)
    ((pointwise_iff l.symm).mp g i (a.trans_eq l))

@[simp] theorem len_project : (project P k ys).length = P.length+2 := by
  simp [project,sample]

@[simp] theorem len_replies : (replies P k ys).length = (ask P k).length := by
  simp [replies,answers]

@[simp] theorem len_splice : (splice P k xs us).length = (target P k).length+2 := by
  simp [splice,sample]

theorem read_project (b : i < P.length+2) :
    read (project P k ys) i = read ys (shift P k i) := read_sample b

theorem read_replies (b : i < (ask P k).length) :
    read (replies P k ys) i = read ys (k+2+i) := by
  rw [read_pos (by simpa using b : i < (replies P k ys).length)]
  simp only [replies,answers,List.getElem_map,List.getElem_range',one_mul]

include s

theorem Step.slot_lt (b : i < (ask P k).length) :
    k+2+i < (target P k).length+2 := by
  rw [s.size]
  have := s.fit
  omega

theorem Step.project_splice (l : xs.length = P.length+2) (us : List ℕ) :
    project P k (splice P k xs us) = xs := by
  refine ext_read (len_project.trans l.symm) ?_
  intro i hi
  rw [len_project] at hi
  rw [read_project hi,splice,read_sample (s.shift_lt hi)]
  exact compPts_bump _ _ _ _ _

theorem Step.replies_splice (xs : List ℕ) (l : us.length = (ask P k).length) :
    replies P k (splice P k xs us) = us := by
  refine ext_read (len_replies.trans l.symm) ?_
  intro i hi
  rw [len_replies] at hi
  rw [read_replies hi,splice,read_sample (s.slot_lt hi),compPts_mid l (by omega) (by omega),
    read_pos (hi.trans_eq l.symm)]
  congr 1
  omega

theorem Step.all_slots (b : i < (target P k).length+2) :
    (∃ j < P.length+2, shift P k j = i) ∨
      ∃ j < (ask P k).length, k+2+j = i := by
  rw [s.size] at b
  have := s.fit
  unfold shift bump
  by_cases e : i ≤ k+1
  · exact .inl ⟨i,by omega,if_neg (not_lt.mpr e)⟩
  by_cases f : i ≤ k+1+(ask P k).length
  · exact .inr ⟨i-(k+2),by omega,by omega⟩
  exact .inl ⟨i-(ask P k).length,by omega,by rw [if_pos (by omega)];omega⟩

theorem Step.compare (a : ys.length = (target P k).length+2)
    (b : zs.length = (target P k).length+2) :
    ys ⊑ zs ↔ project P k ys ⊑ project P k zs ∧ replies P k ys ⊑ replies P k zs := by
  rw [pointwise_iff (a.trans b.symm),pointwise_iff (len_project.trans len_project.symm),
    pointwise_iff (len_replies.trans len_replies.symm)]
  simp only [len_project,len_replies,a]
  constructor
  · intro h
    constructor
    · intro i hi
      rw [read_project hi,read_project hi]
      exact h _ (s.shift_lt hi)
    · intro i hi
      rw [read_replies hi,read_replies hi]
      exact h _ (s.slot_lt hi)
  · rintro ⟨f,g⟩ i hi
    rcases s.all_slots hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · simpa only [read_project hj] using f j hj
    · simpa only [read_replies hj] using g j hj

theorem Step.unique (a : ys.length = (target P k).length+2)
    (b : zs.length = (target P k).length+2)
    (x : project P k ys = project P k zs) (u : replies P k ys = replies P k zs) :
    ys = zs := by
  refine ext_read (a.trans b.symm) ?_
  intro i hi
  rcases s.all_slots (hi.trans_eq a) with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · simpa only [read_project hj] using congrArg (fun t => read t j) x
  · simpa only [read_replies hj] using congrArg (fun t => read t j) u

theorem Step.splice_split (a : ys.length = (target P k).length+2) :
    splice P k (project P k ys) (replies P k ys) = ys :=
  s.unique len_splice a (s.project_splice len_project _) (s.replies_splice _ len_replies)

theorem Step.splice_compare (a : xs.length = P.length+2) (b : ys.length = P.length+2)
    (u : us.length = (ask P k).length) (v : vs.length = (ask P k).length) :
    splice P k xs us ⊑ splice P k ys vs ↔ xs ⊑ ys ∧ us ⊑ vs := by
  rw [s.compare len_splice len_splice,s.project_splice a,s.project_splice b,
    s.replies_splice _ u,s.replies_splice _ v]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.compare
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.splice_split
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.splice_compare
