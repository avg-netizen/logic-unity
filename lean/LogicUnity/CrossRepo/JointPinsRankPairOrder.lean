import LogicUnity.CrossRepo.JointPinsRankProbeFamily

/-!
# Ordering pairs by maximum, first and second coordinates

This order on pairs is preserved by the samples of an ordered
presentation on every finite set of arguments.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace PairOrder
open GenLos CompletionLos
variable {α β X D : Type*} [LinearOrder α] [LinearOrder β]

def key (α : Type*) [LinearOrder α] : α × α ↪ α ×ₗ (α ×ₗ α) :=
  ⟨fun p => toLex (max p.1 p.2, toLex p),fun _ _ h => congrArg Prod.snd h⟩

def Precedes (p q : α × α) := key α p < key α q

instance [WellFoundedLT α] : IsWellOrder (α × α) Precedes :=
  (RelEmbedding.preimage (key α) (· < ·)).isWellOrder

theorem precedes (p q : α × α) : Precedes p q ↔
    max p.1 p.2 < max q.1 q.2 ∨ max p.1 p.2 = max q.1 q.2 ∧
      (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  simp [Precedes,key,Prod.Lex.lt_iff]

def sample (f : α → β) (p : α × α) := (f p.1,f p.2)

theorem sample_iff (p q : α × α) {f : α → β}
    (h : Keeps [p.1,p.2,q.1,q.2] f) :
    Precedes p q ↔ Precedes (sample f p) (sample f q) := by
  let L := [p.1,p.2,q.1,q.2]
  have t {i j : α} (hi : i ∈ L) (hj : j ∈ L) : f (max i j) = max (f i) (f j) := by
    rcases lt_or_ge i j with r|r
    · rw [max_eq_right r.le,max_eq_right ((h _ hi _ hj).mp r).le]
    rw [max_eq_left r,max_eq_left (not_lt.mp (mt (h _ hi _ hj).mpr r.not_gt))]
  have t' {i j : α} (hi : i ∈ L) (hj : j ∈ L) : i = j ↔ f i = f j :=
    ⟨congrArg f,h.inj hi hj⟩
  have a : p.1 ∈ L := by simp [L]
  have b : p.2 ∈ L := by simp [L]
  have c : q.1 ∈ L := by simp [L]
  have d : q.2 ∈ L := by simp [L]
  have e : max p.1 p.2 ∈ L := (max_choice ..).elim (fun l => l.symm ▸ a) (fun l => l.symm ▸ b)
  have g : max q.1 q.2 ∈ L := (max_choice ..).elim (fun l => l.symm ▸ c) (fun l => l.symm ▸ d)
  simp only [precedes,sample,←t a b,←t c d,h _ e _ g,t' e g,h _ a _ c,t' a c,h _ b _ d]

end PairOrder

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.precedes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.sample_iff
