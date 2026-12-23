import LogicUnity.CrossRepo.RealizeCompletionRecoverFront
import LogicUnity.CrossRepo.RealizeCompletionReverseSweep

/-!
# The least possible number of deterministic labels

Compare with an arbitrary finite family producing one chart per
member and history. It may also produce unwanted charts. Covering
the sweep alone forces at least one member per distinct label.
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

open RawCompletionConfluence (canonical)
variable {α : Type*} {L : List α} {out : α → List ℕ → List ℕ}

def Covers (H : Leveled) (P : Pat) (L : List α) (out : α → List ℕ → List ℕ) : Prop :=
  ∀ ks, allowed P ks → ∀ xs ∈ front H (endTape P ks), ∃ z ∈ L, out z ks = xs

theorem attained (H : Leveled) (v : Valid P) :
    Covers H P (labels H P) (fun ys ks => result H P (realize P ys) ks) := by
  intro ks l xs m
  obtain ⟨ys,d,_,e⟩ := covers_with_words v l m
  exact ⟨ys,d,e⟩

theorem label_count (H : Leveled) (P : Pat) :
    (labels H P).length = (front H (canonical P)).toFinset.card := by
  have count (M : List (List ℕ)) : M.dedup.length = M.toFinset.card := by
    have same : M.dedup.toFinset = M.toFinset := by
      ext
      simp only [List.mem_toFinset,List.mem_dedup]
    exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm.trans (congrArg Finset.card same)
  exact count _

theorem necessary (v : Valid P) (h : Covers H P L out) :
    labels H P ⊆ L.map (fun z => out z (schedule P)) := by
  intro ys m
  exact List.mem_map.mpr (h _ (schedule_allowed v) _ (mem_labels.mp m))

theorem minimum (v : Valid P) (h : Covers H P L out) :
    (labels H P).length ≤ L.length := by
  let A := L.map (fun z => out z (schedule P))
  have i : (front H (canonical P)).toFinset ⊆ A.toFinset := by
    intro ys m
    exact List.mem_toFinset.mpr (necessary v h (mem_labels.mpr (List.mem_toFinset.mp m)))
  rw [label_count]
  exact (Finset.card_le_card i).trans (A.toFinset_card_le.trans_eq (List.length_map ..))

theorem covers_iff (v : Valid P) {U : List (List ℕ)}
    (u : ∀ ys ∈ U, Admitted (canonical P) ys) :
    Covers H P U (fun ys ks => view (endTape P ks) ys) ↔ labels H P ⊆ U := by
  constructor
  · intro h ys m
    obtain ⟨z,d,e⟩ := h _ (schedule_allowed v) _ (mem_labels.mp m)
    have w := read_at_settlement H v (schedule_allowed v) (schedule_settled v) (u _ d)
    exact (w.symm.trans e) ▸ d
  intro h ks l xs m
  obtain ⟨ys,y,rfl⟩ := covers m
  rw [←invariant H v l] at y
  exact ⟨_,h y,rfl⟩

theorem count_at (v : Valid P) (l : allowed P ks) :
    (front H (endTape P ks)).toFinset.card ≤ (labels H P).length := by
  let A := (labels H P).map (view (endTape P ks))
  have i : (front H (endTape P ks)).toFinset ⊆ A.toFinset := by
    intro xs m
    obtain ⟨ys,d,e⟩ := covers (List.mem_toFinset.mp m)
    rw [←invariant H v l] at d
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,d,e⟩)
  exact (Finset.card_le_card i).trans (A.toFinset_card_le.trans_eq (List.length_map ..))

theorem strictly_more (H : Leveled) :
    ∃ P, Valid P ∧ (front H P).toFinset.card < (labels H P).length ∧
      ∀ {β : Type} (L : List β) (out : β → List ℕ → List ℕ), Covers H P L out →
        (front H P).toFinset.card < L.length := by
  obtain ⟨N,h⟩ := ReverseExample.consequences H
  obtain ⟨s,_,t,_⟩ := h (N+1) (Nat.lt_succ_self N)
  have g := t.trans_le (count_at (H:=H) s.valid
    (ks:=[38]) ⟨⟨s.fit,s.suit⟩,trivial⟩)
  exact ⟨_,s.valid,g,fun _ _ h => g.trans_le (minimum s.valid h)⟩

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.minimum
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.covers_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.strictly_more
