import LogicUnity.CrossRepo.RealizeCompletionVerdict

/-!
# Literal equality of the completed charts of a fixed deck

The final sorted list contains the old chart and exactly the replies
to the initially active rows. This proves equality across all legal
orders reaching settlement, even for nonminimal presentations.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open JointPinsRoom.Full.Critical (load deck extend loaded)
variable {D F : Deck} {i r : ℕ} {ks js : List ℕ}

namespace Labels

theorem member : r ∈ xs ↔ ∃ i < xs.length, read xs i = r := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,l,h⟩
    exact ⟨i,l,(read_pos l).trans h⟩
  rintro ⟨i,l,h⟩
  exact ⟨i,l,(read_pos l).symm.trans h⟩

theorem split (s : Step P k) (l : ys.length = (target P k).length+2) :
    r ∈ ys ↔ r ∈ project P k ys ∨ r ∈ replies P k ys := by
  rw [member,member,member,l,len_project,len_replies]
  constructor
  · rintro ⟨i,u,t⟩
    rcases s.all_slots u with ⟨j,v,rfl⟩ | ⟨j,v,rfl⟩
    · exact .inl ⟨j,v,(read_project v).trans t⟩
    · exact .inr ⟨j,v,(read_replies v).trans t⟩
  rintro (⟨i,u,t⟩|⟨i,u,t⟩)
  · exact ⟨_,s.shift_lt u,(read_project u).symm.trans t⟩
  · exact ⟨_,s.slot_lt u,(read_replies u).symm.trans t⟩

def Collected (H : Leveled) (P : Pat) (D : Deck) (xs : List ℕ) (r : ℕ) :=
  r ∈ xs ∨ ∃ i, Step P i ∧ r ∈ response H P i D xs

theorem one (s : Step P k) (a : Tracks H P D xs) :
    Collected H (target P k) (RealizeQiTrace.complete P D k)
      (splice P k xs (response H P k D xs)) r ↔ Collected H P D xs r := by
  rw [Collected,split s len_splice,s.project_splice a.chart.length,
    s.replies_splice _ (a.reply s).len,Collected]
  constructor
  · rintro ((h|h)|⟨j,q,m⟩)
    · exact .inl h
    · exact .inr ⟨k,s,h⟩
    obtain ⟨i,p,n,rfl⟩ := s.prior q
    rw [s.keep_response p q n (s.project_splice a.chart.length _)
      (s.fit.trans_eq a.real.length.symm)] at m
    exact .inr ⟨i,p,m⟩
  rintro (h|⟨i,p,m⟩)
  · exact .inl (.inl h)
  by_cases n : i = k
  · subst i
    exact .inl (.inr m)
  have q := s.remaining p n
  refine .inr ⟨_,q,?_⟩
  rw [s.keep_response p q n (s.project_splice a.chart.length _)
    (s.fit.trans_eq a.real.length.symm)]
  exact m

theorem collected (a : Tracks H P D xs) (l : allowed P ks) :
    Collected H (endTape P ks) (RealizeQiTrace.finish ks P D) (result H P D ks) r ↔
      Collected H P D xs r := by
  induction ks generalizing P D xs with
  | nil =>
    change Collected H P D (sample (P.length+2) (numbers H D)) r ↔ _
    rw [a.readback]
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,t⟩,l⟩ := l
    change Collected H (endTape (target P k) ks)
      (RealizeQiTrace.finish ks (target P k) (RealizeQiTrace.complete P D k))
      (result H (target P k) (RealizeQiTrace.complete P D k) ks) r ↔ _
    by_cases u : requests P k = []
    · obtain ⟨d,e⟩ := empty_step b u
      rw [d] at l
      rw [d,e]
      exact ih a l
    have s := Step.mk a.chart.valid b t u
    exact (ih (a.step s) l).trans (one s a)

theorem complete_mem (a : Tracks H P D xs) (l : allowed P ks)
    (c : Settled (endTape P ks)) :
    r ∈ result H P D ks ↔ Collected H P D xs r := by
  rw [←collected a l,Collected]
  exact ⟨Or.inl,fun h => h.elim id fun ⟨i,s,_⟩ => (c i s).elim⟩

theorem unique (a : Tracks H P D xs)
    (l : allowed P ks) (c : Settled (endTape P ks))
    (q : allowed P js) (d : Settled (endTape P js)) :
    result H P D ks = result H P D js :=
  List.Pairwise.eq_of_mem_iff (a.run l).1.chart.sorted (a.run q).1.chart.sorted
    fun _ => (complete_mem a l c).trans (complete_mem a q d).symm

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.unique
