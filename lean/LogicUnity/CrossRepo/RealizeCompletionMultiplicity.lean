import LogicUnity.CrossRepo.RealizeCompletionRaise

/-!
# Fibers of arbitrarily large height at every nontrivial step

Every admitted input has a strictly larger admitted input agreeing
through slot k+1, on which all old replies are retained and any
one old reply can be extended to a strictly larger one. Iterating
gives long chains on a single input, even with a suffix present.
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

variable (s : Step P k) {us vs : List ℕ}

def Smaller (xs ys : List ℕ) := xs ⊑ ys ∧ xs ≠ ys

theorem Smaller.trans (h : Smaller xs ys) (t : Smaller ys zs) : Smaller xs zs := by
  refine ⟨transitive h.1 t.1,?_⟩
  rintro rfl
  exact h.2 (antisymm h.1 t.1)

theorem Step.enlarge (a : Admitted P xs) (f : s.Feasible H xs us) :
    ∃ ys vs, Admitted P ys ∧ Smaller xs ys ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧
      (∀ zs, s.Feasible H xs zs → s.Feasible H ys zs) ∧
      s.Feasible H ys vs ∧ Smaller us vs ∧ ¬s.Feasible H xs vs := by
  have m : us ≠ [] := fun e => s.nz (f.len.symm.trans (by rw [e];rfl))
  obtain ⟨ys,vs,b,d,h,g,u,v,l,_,n⟩ := s.raise a f (List.getLast_mem m)
  exact ⟨ys,vs,b,⟨d,h⟩,g,u,v,⟨l,fun e => n (e ▸ f)⟩,n⟩

theorem Step.long_chain (a : Admitted P xs) (f : s.Feasible H xs us) (n : ℕ) :
    ∃ ys R, Admitted P ys ∧ Smaller xs ys ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧
      (∀ zs, s.Feasible H xs zs → s.Feasible H ys zs) ∧
      (us :: R).Pairwise Smaller ∧ R.length = n+1 ∧
      ∀ vs ∈ us :: R, s.Feasible H ys vs := by
  induction n generalizing xs us with
  | zero =>
    obtain ⟨ys,vs,b,d,e,t,g,w,_⟩ := s.enlarge a f
    refine ⟨ys,[vs],b,d,e,t,by simp [w],rfl,?_⟩
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact t _ f
    · exact g
  | succ n ih =>
    obtain ⟨ys,vs,b,d,e,t,g,w,_⟩ := s.enlarge a f
    obtain ⟨zs,R,c,v,p,migrate,l,sz,ok⟩ := ih b g
    have continue_old : s.Feasible H zs us := by
      exact migrate _ (t _ f)
    refine ⟨zs,vs::R,c,d.trans v,fun i h => (p i h).trans (e i h),
      fun _ h => migrate _ (t _ h),List.pairwise_cons.mpr ⟨?_,l⟩,by simp [sz],?_⟩
    · intro r m
      rcases List.mem_cons.mp m with rfl|u
      · exact w
      · exact w.trans ((List.pairwise_cons.mp l).1 _ u)
    · intro r m
      rcases List.mem_cons.mp m with rfl|u
      · exact continue_old
      · exact ok _ u

theorem Step.ambiguous (a : Admitted P xs) (f : s.Feasible H xs us) :
    ∃ ys vs, Admitted P ys ∧ ys ∉ front H P ∧ Smaller xs ys ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧
      Admitted (target P k) (splice P k ys us) ∧
      Admitted (target P k) (splice P k ys vs) ∧
      Smaller (splice P k ys us) (splice P k ys vs) := by
  obtain ⟨ys,vs,b,d,e,t,g,w,_⟩ := s.enlarge a f
  refine ⟨ys,vs,b,fun m => d.2 (((exact_front H).mp m).2 _ a d.1),d,e,s.lift b (t _ f),
    s.lift b g,(s.splice_compare b.length b.length f.len g.len).mpr ⟨reflexive _,w.1⟩,?_⟩
  intro h
  have q := congrArg (replies P k) h
  rw [s.replies_splice _ f.len,s.replies_splice _ g.len] at q
  exact w.2 q

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.enlarge
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.long_chain
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.ambiguous
