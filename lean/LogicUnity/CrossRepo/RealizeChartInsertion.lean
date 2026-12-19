import LogicUnity.CrossRepo.RealizeChartRange

/-! # Exact change of range under insertion, including bounded copies -/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p q f g : ℕ → ℕ}

local notation "s" => seed (M:=U)
open RawBLPWellFormed
open MixedIter (prefixIso prefix_seed prefix_shift uniform emb_eq_iff support_seed lt_seed_iff)

def Avoids (x : IterUlt U) (i d : ℕ) := ∀ k ∈ slots x, k ≤ i ∨ i+d < k

theorem slot_change (m : StrictMono p) (n : StrictMono q) {i d t : ℕ}
    (top : i < t) (agree : ∀ k ≤ t, q (bump i d k) = p k) {k : ℕ} (l : k ≤ t+d) :
    q k ∈ Set.range p ↔ k ≤ i ∨ i+d < k := by
  constructor
  · rintro ⟨b,e⟩
    have h : b ≤ t := by
      apply m.le_iff_le.mp
      rw [e,←agree _ le_rfl,bump,if_pos top]
      exact n.monotone l
    have a := n.injective ((agree b h).trans e)
    unfold bump at a
    split at a <;> omega
  · rintro (b|b)
    · have a := agree k (by omega)
      rw [bump,if_neg b.not_gt] at a
      exact ⟨_,a.symm⟩
    · have a := agree (k-d) (by omega)
      rw [bump,if_pos (by omega : i < k-d),Nat.sub_add_cancel (by omega)] at a
      exact ⟨_,a.symm⟩

namespace Representation
variable (D : Representation U Y)

theorem insert_bounded (m : StrictMono p) (n : StrictMono q) {i d t : ℕ}
    (top : i < t) (agree : ∀ k ≤ t, q (bump i d k) = p k) :
    (∀ x < s (t+1), D.includeOld n (shift U _ (bump_increasing i d) x) = D.includeOld m x) ∧
    ∀ x < s (t+d+1), D.includeOld n x ∈ Set.range (D.includeOld m) ↔ Avoids x i d := by
  refine ⟨(D.through m n _ _).mpr fun k l => agree k (Nat.le_of_lt_succ l),?_⟩
  intro x hx
  rw [D.compare,Avoids]
  exact forall_congr' fun k => forall_congr' fun a =>
    slot_change m n top agree (Nat.le_of_lt_succ ((slots_below x _).mp hx k a))

theorem insert_full (m : StrictMono p) (n : StrictMono q) {i d : ℕ}
    (agree : ∀ k, q (bump i d k) = p k) :
    D.includeOld n ∘ shift U _ (bump_increasing i d) = D.includeOld m ∧
    ∀ x, D.includeOld n x ∈ Set.range (D.includeOld m) ↔ Avoids x i d := by
  refine ⟨(D.factor m n _).mpr (funext agree),?_⟩
  intro x
  rw [D.compare,Avoids]
  exact forall_congr' fun k => forall_congr' fun _ =>
    slot_change m n (show i < i+k+1 by omega) (fun o _ => agree o) (by omega : k ≤ i+k+1+d)

end Representation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RealizeQiTrace AppSemanticCompletion ReflectionCompletion
section Words
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
  {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A}
  {P Q : Pat} {T : Deck} {k : ℕ}

theorem copy_slots (h : Realized C j P T) (r : Raw.copied P = some Q) :
    P.length ≤ Q.length ∧
    ∀ b ≤ P.length+1, (interpret C j (copy P T)).1 (bump P.length (Q.length-P.length) b) =
      (interpret C j T).1 b := by
  obtain ⟨u,v,l⟩ := h.copied r
  have m : P.length ≤ Q.length := by
    by_contra! a
    rw [l _ (by omega : Q.length+1 ≤ P.length)] at v
    exact a.ne (Nat.succ.inj (h.mono.injective v))
  refine ⟨m,fun b hb => ?_⟩
  rw [bump]
  split
  · rw [show b+(Q.length-P.length) = Q.length+1 by omega,
      show b = P.length+1 by omega]
    exact v
  exact l _ (by omega)

theorem completion_slots (h : Realized C j P T) (i : k < P.length) (b : ℕ) :
    (interpret C j (RealizeQiTrace.complete P T k)).1 (bump (k+1) (requests P k).length b) =
      (interpret C j T).1 b := by
  have len : k < (interpret C j T).2.length := by simp [interpret,h.length,i]
  rw [RealizeQiTrace.complete,fill_eq,compData]
  simp only [Nat.add_sub_cancel,List.length_insertionSort,List.getElem?_eq_getElem len]
  split
  · rename_i z
    rw [z]
    simp [bump]
  exact compPts_bump _ _ _ _ _

end Words

namespace Representation
variable (D : Representation U Y)
  {E : EmbeddingAlgebra ℕ} {C : ComposeLaws E} {j : E.A}
  {P Q : Pat} {T : Deck} {k : ℕ}

theorem copy_range (h : Realized C j P T) (r : Raw.copied P = some Q) :
    let a := D.includeOld h.mono
    let b := D.includeOld (h.copied r).1.mono
    let d := Q.length-P.length
    (∀ x < s (P.length+2), b (shift U _ (bump_increasing P.length d) x) = a x) ∧
    ∀ x < s (Q.length+2), b x ∈ Set.range a ↔ Avoids x P.length d := by
  obtain ⟨le,v⟩ := copy_slots h r
  have w := D.insert_bounded h.mono (h.copied r).1.mono (Nat.lt_succ_self _) v
  rw [show P.length+1+(Q.length-P.length)+1 = Q.length+2 by omega] at w
  exact w

theorem completion_range (h : Realized C j P T) (i : k < P.length) (suit : suitable P[k].1 = true) :
    let a := D.includeOld h.mono
    let b := D.includeOld (h.complete i suit).1.mono
    let d := (requests P k).length
    b ∘ shift U _ (bump_increasing (k+1) d) = a ∧
    ∀ x, b x ∈ Set.range a ↔ Avoids x (k+1) d :=
  D.insert_full h.mono (h.complete i suit).1.mono (completion_slots h i)

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.slot_change
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.insert_full
#print axioms LogicUnity.CrossRepo.RealizePair.copy_slots
#print axioms LogicUnity.CrossRepo.RealizePair.completion_slots
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.copy_range
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.completion_range
