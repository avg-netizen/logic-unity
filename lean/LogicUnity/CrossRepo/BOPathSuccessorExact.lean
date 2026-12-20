import LogicUnity.CrossRepo.BOPathSuccessorNumeric

/-!
# Exact primitive recursive orders for every infinite stable rank

The order on all natural numbers has one numerical parameter.
A suitable parameter exists for every infinite rank, and zero
works uniformly for limit ranks. Membership and comparison on
the canonical domain have no such parameter.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


theorem padded_type (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) {d : ℕ}
    (p : Protects h a d) :
    PrimrecRel (rel P d) ∧ ∃ w : IsWellOrder ℕ (rel P d),
      @Ordinal.type ℕ (rel P d) w=a := by
  have t := h.padding r l p
  letI w := t.well (h.breaks d)
  exact ⟨rel_pr P d,w,t.exact (h.breaks d)⟩

theorem infinite_numeric (v : Valid P) (s : Stable P) (r : HasRankRaw P a) (l : ω≤a) :
    ∃ m, ∀ d≥m, PrimrecRel (rel P d) ∧ ∃ w : IsWellOrder ℕ (rel P d),
      @Ordinal.type ℕ (rel P d) w=a := by
  have h : Ready P := ⟨v,s,_,r⟩
  obtain ⟨m,t⟩ := h.protect a
  exact ⟨m,fun _ q=>padded_type h r l (fun i z=>t i (q.trans z))⟩

theorem limit_numeric (v : Valid P) (s : Stable P) (r : HasRankRaw P a)
    (l : Order.IsSuccLimit a) :
    PrimrecRel (rel P 0) ∧ ∃ w : IsWellOrder ℕ (rel P 0),
      @Ordinal.type ℕ (rel P 0) w=a := by
  have h : Ready P := ⟨v,s,_,r⟩
  exact padded_type h r (omega0_le_of_isSuccLimit l) (h.all l _)

theorem canonical_type (v : Valid P) (s : Stable P) (r : HasRankRaw P a) :
    ∃ w : IsWellOrder (Code P) (precedes P), @Ordinal.type (Code P) (precedes P) w=a ∧
      ∀ i : Code P, names P i.val (@Ordinal.typein (Code P) (precedes P) w i) := by
  have h : Ready P := ⟨v,s,_,r⟩
  letI w := h.well
  exact ⟨w,h.exact_type r,fun i=>by rw [h.exact_pos];exact (h.rep i).1⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.padded_type
#print axioms LogicUnity.CrossRepo.BOPath.Successor.infinite_numeric
#print axioms LogicUnity.CrossRepo.BOPath.Successor.limit_numeric
#print axioms LogicUnity.CrossRepo.BOPath.Successor.canonical_type
