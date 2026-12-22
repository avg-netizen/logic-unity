import LogicUnity.CrossRepo.RealizeCompletionPullback

/-!
# Agreement through all later full completions

Two decks agree when they denote the same points at every position
and have identical codes on all suitable rows. Agreement is preserved
by every legal full completion. Projecting an arbitrary realized deck
back and completing once also gives agreement.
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
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j


structure Agree (C : ComposeLaws E) (j : E.A) (P : Pat) (D F : Deck) : Prop where
  left : Realized C j P D
  right : Realized C j P F
  points : (RealizeQiTrace.interpret C j D).1 = (RealizeQiTrace.interpret C j F).1
  codes : ∀ i, ∀ h : i < P.length, suitable P[i].1 = true → D.2[i]? = F.2[i]?

theorem Agree.refl (d : Realized C j P D) : Agree C j P D D :=
  ⟨d,d,rfl,fun _ _ _ => rfl⟩

theorem Agree.trans (a : Agree C j P D F) (b : Agree C j P F G) : Agree C j P D G :=
  ⟨a.left,b.right,a.points.trans b.points,
    fun i h s => (a.codes i h s).trans (b.codes i h s)⟩

omit [WellFoundedLT α] in
theorem split_function (ψ : ℕ → α) (i u : ℕ) :
    compPts (ψ ∘ bump i u) i u (answers i u ψ) = ψ := by
  funext y
  by_cases l : y ≤ i
  · rw [compPts_low l]
    simp only [Function.comp_apply,bump,if_neg (not_lt.mpr l)]
  by_cases d : y ≤ i+u
  · rw [compPts_mid (by simp [answers]) (by omega) d]
    simp only [answers,List.getElem_map,List.getElem_range',one_mul]
    congr 1
    omega
  rw [compPts_high (by omega)]
  simp only [Function.comp_apply,bump,if_pos (show i < y-u by omega),Nat.sub_add_cancel (by omega : u ≤ y)]

theorem empty_step (t : k < P.length) (e : requests P k = []) :
    target P k = P ∧ ∀ X, RealizeQiTrace.complete P X k = X := by
  have q : target P k = Raw.comp P (k+1) (requests P k) := by
    rw [target,fullcomp,requests,List.getD_eq_getElem _ _ t,Nat.add_sub_cancel,
      List.getElem?_eq_getElem t]
    rfl
  rw [q,e]
  exact ⟨rfl,fun X => by rw [RealizeQiTrace.complete,e];rfl⟩

variable (s : Step P k)

include s in
theorem Step.evaluate (h : Realized C j P D) :
    (observe (RealizeQiTrace.complete P D k)).1 =
      compPts (observe D).1 (k+1) (ask P k).length
        (((ask P k).map (observe D).1).map (E.act (eval C j (D.2.getD k .gen)))) := by
  rw [RealizeQiTrace.complete,fill_eq,s.data (get_word h s.fit)]

include s in
theorem Step.congruent (a : Agree C j P D F) :
    Agree C j (target P k) (RealizeQiTrace.complete P D k) (RealizeQiTrace.complete P F k) := by
  refine ⟨(a.left.complete s.fit s.suit).1,(a.right.complete s.fit s.suit).1,?_,?_⟩
  · rw [s.evaluate a.left,s.evaluate a.right,a.points,List.getD_eq_getElem?_getD,
      a.codes k s.fit s.suit,List.getD_eq_getElem?_getD]
  · intro i b q
    obtain ⟨r,h,d,rfl⟩ := s.from_suitable b q
    rw [s.code_carry (s.fit.trans_eq a.left.length.symm),
      s.code_carry (s.fit.trans_eq a.right.length.symm),a.codes r h d]

include s in
theorem Step.reconstruct (h : Realized C j (target P k) D) :
    Agree C j (target P k) (RealizeQiTrace.complete P (coarsen P k D) k) D := by
  have r := s.coarsened h
  refine ⟨(r.complete s.fit s.suit).1,h,?_,?_⟩
  · rw [s.evaluate r,List.getD_eq_getElem?_getD,coarsen_get s.fit,Option.getD_some]
    change compPts ((observe D).1 ∘ shift P k) (k+1) (ask P k).length
      (((ask P k).map ((observe D).1 ∘ shift P k)).map
        (E.act (eval C j (D.2.getD (carry P k k) .gen)))) = _
    rw [(s.acted h).2]
    exact split_function _ _ _
  · intro i b q
    obtain ⟨u,l,_,rfl⟩ := s.from_suitable b q
    rw [s.code_carry (s.fit.trans_eq r.length.symm),s.coarsen_code h l]

theorem Agree.next (a : Agree C j P D F) (b : k < P.length) (q : suitable P[k].1 = true) :
    Agree C j (target P k) (RealizeQiTrace.complete P D k) (RealizeQiTrace.complete P F k) := by
  by_cases t : requests P k ≠ []
  · exact (Step.mk a.left.valid b q t).congruent a
  · obtain ⟨u,v⟩ := empty_step b (not_ne_iff.mp t)
    rwa [u,v,v]

theorem Agree.finish (a : Agree C j P D F) (l : allowed P ks) :
    Agree C j (endTape P ks) (RealizeQiTrace.finish ks P D) (RealizeQiTrace.finish ks P F) := by
  induction ks generalizing P D F with
  | nil => exact a
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    exact ih (a.next b q) t

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.reconstruct
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Agree.finish
