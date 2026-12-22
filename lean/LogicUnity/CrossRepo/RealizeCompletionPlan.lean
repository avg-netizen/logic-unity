import LogicUnity.CrossRepo.RealizeCompletionPath

/-!
# A single initial word list realizing minima at every stage

Minimize each reply below the solver's answer on the current chart.
Then take the subsequence of terminal solver labels on the surviving
original rows. Starting once with those labels, the ordinary scheduler
realizes the prescribed minimal chart at every intermediate stage.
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
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

open JointPinsRoom.Full.Critical (load)

def adjustOne (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  if requests P k = [] then xs else corrected H P k xs

def revise (H : Leveled) : Pat → List ℕ → List ℕ → List ℕ
  | _,xs,[] => xs
  | P,xs,k::ks => revise H (target P k) (adjustOne H P k xs) ks

theorem revise_append (H : Leveled) (P : Pat) (xs as bs : List ℕ) :
    revise H P xs (as++bs) = revise H (endTape P as) (revise H P xs as) bs := by
  induction as generalizing P xs with
  | nil => rfl
  | cons k as ih =>
    rw [List.cons_append,revise,revise,ih]
    rfl

theorem adjust_spec (m : xs ∈ front H P) (b : k < P.length) (q : suitable P[k].1 = true) :
    adjustOne H P k xs ∈ front H (target P k) ∧
      projectAll P [k] (adjustOne H P k xs) = xs ∧
      adjustOne H P k xs ⊑ forward H P k xs := by
  have a := ((exact_front H).mp m).1
  rw [projectAll,projectAll,adjustOne]
  by_cases e : requests P k = []
  · rw [if_pos e,if_pos e,forward_empty H a b e,(empty_step b e).1]
    exact ⟨m,rfl,reflexive _⟩
  · rw [if_neg e,if_neg e]
    have t := (Step.mk a.valid b q e).repair_spec m
    exact ⟨t.1,t.2.1,t.2.2.1⟩

theorem revise_spec (m : xs ∈ front H P) (l : allowed P ks) :
    revise H P xs ks ∈ front H (endTape P ks) ∧
      projectAll P ks (revise H P xs ks) = xs := by
  induction ks generalizing P xs with
  | nil => exact ⟨m,rfl⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    obtain ⟨d,e,_⟩ := adjust_spec m b q
    obtain ⟨f,g⟩ := ih d t
    refine ⟨f,?_⟩
    rw [revise,projectAll,g]
    exact e

def plan (H : Leveled) (P : Pat) (xs ks : List ℕ) :=
  sourceWords P ks (revise H P xs ks)

theorem plan_spec (m : xs ∈ front H P) (l : allowed P ks)
    (C : ComposeLaws E) (j : E.A) :
    let ws := plan H P xs ks
    let y := revise H P xs ks
    let Q := endTape P ks
    let D := load xs ws
    ws.length = P.length ∧ List.Sublist ws (output Q y) ∧
      Realized C j P D ∧ Agree C j Q (RealizeQiTrace.finish ks P D) (deck Q y) := by
  have v := ((exact_front H).mp m).1.valid
  obtain ⟨h,q⟩ := revise_spec m l
  obtain ⟨b,d⟩ := sourceWords_shape v l (revise H P xs ks)
  have e := preselect_spec (H:=H) v l ((exact_front H).mp h).1 C j
  rw [q] at e
  exact ⟨b,d,e⟩

theorem plan_at_cut (m : xs ∈ front H P) (l : allowed P ks)
    (as bs : List ℕ) (e : ks = as++bs) :
    let D := load xs (plan H P xs ks)
    let Q := endTape P as
    let y := revise H P xs as
    y ∈ front H Q ∧ numbers H (RealizeQiTrace.finish as P D) = extend y := by
  subst ks
  have v := ((exact_front H).mp m).1.valid
  obtain ⟨a,b⟩ := (allowed_append P as bs).mp l
  have y := (revise_spec m a).1
  obtain ⟨f,d⟩ := revise_spec m l
  have g := prefix_values H v l ((exact_front H).mp f).1
  have t : projectAll (endTape P as) bs (revise H P xs (as++bs)) = revise H P xs as := by
    rw [revise_append]
    exact (revise_spec y b).2
  rw [d,t] at g
  exact ⟨y,g⟩

theorem plan_all (m : xs ∈ front H P) (l : allowed P ks) :
    ∃ ws : List LTerm, ws.length = P.length ∧ Realized (ops H) (root H) P (load xs ws) ∧
      ∀ as bs, ks = as++bs →
        sample ((endTape P as).length+2)
          (numbers H (RealizeQiTrace.finish as P (load xs ws))) ∈ front H (endTape P as) := by
  obtain ⟨n,_,r,_⟩ := plan_spec m l (ops H) (root H)
  refine ⟨plan H P xs ks,n,r,?_⟩
  intro as bs eq
  obtain ⟨f,h⟩ := plan_at_cut m l as bs eq
  rw [h,extend_sample ((exact_front H).mp f).1]
  exact f

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.adjust_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.plan_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.plan_at_cut
#print axioms LogicUnity.CrossRepo.RealizeCompletion.plan_all
