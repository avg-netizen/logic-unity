import LogicUnity.CrossRepo.RealizeCompletionProduct
import LogicUnity.CrossRepo.RealizeCompletionSaturated

/-!
# Characterizing success of an arbitrary realized deck

For a minimal input, a minimal settled endpoint forces every
initial reply to be minimal and suffices for success on all histories.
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


open JointPinsRoom.Full.Critical (load)
variable {D F : Deck} {i : ℕ} {ks : List ℕ}

theorem Tracks.complete_prepared (t : Tracks H P D xs) (m : xs ∈ front H P)
    (l : allowed P ks) (c : Settled (endTape P ks)) :
    result H P D ks ∈ front H (endTape P ks) ↔ Prepared H P D xs := by
  refine ⟨fun a => ?_,fun h => h.all l⟩
  obtain ⟨ws,_,p,u⟩ := t.improve_all m
  have r : result H P (load xs ws) ks ∈ front H (endTape P ks) := p.all l
  have e := ((exact_front H).mp a).2 _ ((exact_front H).mp r).1 (u.run l)
  have v := of_complete t u.left l c (by rw [e]; exact reflexive _)
  refine ⟨(exact_front H).mp m,t.real,t.names,?_⟩
  intro i s
  rw [antisymm (v.answers i s) (u.answers i s)]
  exact p.optimal i s

theorem Tracks.complete_all (t : Tracks H P D xs) (m : xs ∈ front H P)
    (l : allowed P ks) (c : Settled (endTape P ks)) :
    result H P D ks ∈ front H (endTape P ks) ↔
      ∀ js, allowed P js → result H P D js ∈ front H (endTape P js) :=
  ⟨fun h _ q => ((t.complete_prepared m l c).mp h).all q,fun h => h ks l⟩

theorem complete_product (t : Tracks H P D xs) (u : Tracks H P F ys)
    (l : allowed P ks) (c : Settled (endTape P ks)) :
    result H P D ks = result H P F ks ↔
      xs = ys ∧ ∀ i, Step P i → response H P i D xs = response H P i F ys := by
  constructor
  · intro e
    have g := of_complete t u l c (by rw [e]; exact reflexive _)
    have h := of_complete u t l c (by rw [e]; exact reflexive _)
    exact ⟨antisymm g.le h.le,fun i s => antisymm (g.answers i s) (h.answers i s)⟩
  · rintro ⟨rfl,d⟩
    have g : Compared H P D F xs xs :=
      ⟨t,u,reflexive _,fun i s => by rw [d i s]; exact reflexive _⟩
    have h : Compared H P F D xs xs :=
      ⟨u,t,reflexive _,fun i s => by rw [d i s]; exact reflexive _⟩
    exact antisymm (g.run l) (h.run l)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Tracks.complete_prepared
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Tracks.complete_all
#print axioms LogicUnity.CrossRepo.RealizeCompletion.complete_product
