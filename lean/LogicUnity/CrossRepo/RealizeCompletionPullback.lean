import LogicUnity.CrossRepo.RealizeCompletionSchedule

/-!
# Pulling an entire realized deck back through one completion

Keep the surviving words, in particular the actual last word in
the block. No re-solving, generation hypothesis or preferred
interpretation is needed for this operation.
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

variable (s : Step P k)

def keepWords {β : Type*} (P : Pat) (k : ℕ) (ws : List β) (z : β) :=
  (List.range P.length).map fun i => ws.getD (carry P k i) z

def coarsen (P : Pat) (k : ℕ) (D : Deck) : Deck :=
  (D.1 ∘ shift P k,keepWords P k D.2 .gen)

theorem get_word {T : Pat} (h : Realized C j T D)
    (d : i < T.length) :
    (observe D).2[i]? = some (eval C j (D.2.getD i .gen)) := by
  have b := d.trans_eq h.length.symm
  rw [RealizeQiTrace.interpret,List.getElem?_map,List.getElem?_eq_getElem b,
    List.getD_eq_getElem _ _ b]
  rfl

theorem acts_get {T : Pat} {r : Row × ℕ} (h : Realized C j T D) (e : T[i]? = some r) :
    RowActs E (eval C j (D.2.getD i .gen)) (r.1.map (observe D).1) r.2 := by
  have b := (List.getElem?_eq_some_iff.mp e).choose
  exact at_row h.rows e (get_word h b)

theorem coarsen_get (b : i < P.length) :
    (coarsen P k D).2[i]? = some (D.2.getD (carry P k i) .gen) := by
  simp only [coarsen,keepWords,List.getElem?_map,List.getElem?_eq_getElem
    (show i < (List.range P.length).length by simpa using b),List.getElem_range,Option.map_some]

include s

theorem Step.carry_lt (b : i < P.length) : carry P k i < (target P k).length := by
  rw [carry,s.size]
  split <;> omega

theorem Step.coarsen_code (h : Realized C j (target P k) D) (b : i < P.length) :
    (coarsen P k D).2[i]? = D.2[carry P k i]? := by
  have d := (s.carry_lt b).trans_eq h.length.symm
  rw [coarsen_get b,List.getD_eq_getElem _ _ d,List.getElem?_eq_getElem d]

theorem Step.acted (h : Realized C j (target P k) D) :
    let θ := (observe D).1 ∘ shift P k
    let w := eval C j (D.2.getD (carry P k k) .gen)
    RowActs E w ((P[k]'s.fit).1.map θ) (P[k]'s.fit).2 ∧
      ((ask P k).map θ).map (E.act w) = answers (k+1) (ask P k).length (observe D).1 := by
  have hit : (target P k)[carry P k k]? = some (lastRow P k) := by
    rw [carry,if_neg (lt_irrefl _),s.final_get]
  have a := acts_get h hit
  rw [lastRow,List.getD_eq_getElem _ _ s.fit] at a
  exact recover (s.valid.rows k s.fit) s.suit s.gap.1 s.gap.2 a

theorem Step.old_act (h : Realized C j (target P k) D) (b : i < P.length) :
    RowActs E (eval C j (D.2.getD (carry P k i) .gen))
      (P[i].1.map ((observe D).1 ∘ shift P k)) P[i].2 := by
  have d := List.getElem?_eq_getElem b
  rcases lt_trichotomy i k with l|rfl|l
  · have m : P[i].1.map ((observe D).1 ∘ shift P k) = P[i].1.map (observe D).1 := by
      apply List.map_congr_left
      intro x hx
      have p : x ≤ k+1 := ((s.valid.rows i b).entry_le hx).trans (by omega)
      simp only [Function.comp_apply,shift,bump,if_neg (not_lt.mpr p)]
    rw [m]
    exact acts_get h ((s.before l).trans d)
  · exact (s.acted h).1
  · have q := s.after l
    rw [d,Option.map_some] at q
    simpa only [laterRow,List.map_map,shift] using acts_get h q

theorem Step.coarsened (h : Realized C j (target P k) D) :
    Realized C j P (coarsen P k D) := by
  refine ⟨s.valid,h.mono.comp (bump_increasing _ _),?_⟩
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [RealizeQiTrace.interpret,coarsen,keepWords],?_⟩
  intro i b l
  have e : (observe (coarsen P k D)).2[i]? =
      some (eval C j (D.2.getD (carry P k i) .gen)) := by
    rw [RealizeQiTrace.interpret,List.getElem?_map,coarsen_get b]
    rfl
  have q := Option.some.inj ((List.getElem?_eq_getElem l).symm.trans e)
  change RowActs E (observe (coarsen P k D)).2[i] (P[i].1.map (observe (coarsen P k D)).1) P[i].2
  rw [q]
  exact s.old_act h b

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.acted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.coarsened
