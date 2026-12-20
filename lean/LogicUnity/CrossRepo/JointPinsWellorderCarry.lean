import LogicUnity.CrossRepo.JointPinsWellorderTick

/-!
# A model over X + ω bounds all slots over X by one orbit interval
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


variable {s : Finset (X ⊕ₗ ℕ) → B.A} (v : Roots B s)
variable {n i : ℕ}

def Carries (B : EmbeddingAlgebra α) (s : Finset (X ⊕ₗ ℕ) → B.A)
    (p : State X) (n : ℕ) (a : B.A) :=
  ∃ t, a = term B (padded s n p.1) t ∧ Packed (orbitIndex L p.1 n) p.2 t

theorem Carries.depth (h : Carries L B s p n a) :
    ∃ d, p.2 < d ∧ ExactDepth L B s p.1 n a d := by
  obtain ⟨t,e,h⟩ := h
  exact ⟨_,h.lt,_,e,rfl⟩

theorem ExactDepth.carries (h : ExactDepth L B s F n a (i+1)) :
    Carries L B s (F,i) n a := by
  obtain ⟨t,e,h⟩ := h
  exact ⟨t,e,packed_exact h⟩

include v

theorem Carries.add (h : Carries L B s p n a) (x : X) :
    Carries L B s (Limit.add (D:=Dₛ) zₛ p x) n a := by
  rcases p with ⟨F,i⟩
  by_cases u : x ∈ F
  · rwa [present _ u]
  obtain ⟨t,e,g⟩ := h
  change a = term B (padded s n F) t at e
  change Packed (orbitIndex L F n) i t at g
  rw [fresh _ u,read_slot]
  refine ⟨.dot (uL (pos F x)) t,?_,?_⟩
  · change a = term B (padded s n (insert x F)) _
    rw [e,v.padded n F x u,term_left,term,u_eval]
  have m := g.move L (uL (pos F x))
  rw [orbitIndex,orbit_move L ((limit_pos F x).trans (Nat.le_add_right _ _))] at m
  change Packed (orbitIndex L (insert x F) n) _ _
  rw [orbitIndex,Finset.card_insert_of_notMem u,Nat.add_right_comm F.card 1 n]
  exact m

theorem Carries.grow (h : Carries L B s p n a) (G : Finset X) :
    Carries L B s (Limit.grow (D:=Dₛ) zₛ G p) n a := by
  induction G using Finset.induction_on with
  | empty => rwa [empty]
  | insert x G _ ih =>
    rw [insert_any]
    exact Carries.add L v ih _

theorem Carries.down (h : Carries L B s p n a) (l : Less (D:=Dₛ) zₛ q p) :
    ∃ m c, Carries L B s (Limit.grow (D:=Dₛ) zₛ (q.1 ∪ p.1) q) m c ∧
      probe B (s ∅) c < probe B (s ∅) a := by
  let K := q.1 ∪ p.1
  let x := Limit.grow (D:=Dₛ) zₛ K q
  let y := Limit.grow (D:=Dₛ) zₛ K p
  have e : x.1 = y.1 := by
    dsimp only [x,y]
    rw [support,support,Finset.union_eq_left.mpr (show q.1 ⊆ K from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show p.1 ⊆ K from Finset.subset_union_right)]
  obtain ⟨d,j,b⟩ := (h.grow L v K).depth L
  have t : x.2+1 < d := lt_of_le_of_lt (Nat.succ_le_of_lt (show x.2 < y.2 from l)) j
  obtain ⟨m,c,u,v⟩ := b.lower L v t
  change ExactDepth L B s y.1 m c (x.2+1) at u
  rw [←e] at u
  exact ⟨m,c,u.carries L,v⟩

theorem carries_exists (p : State X) :
    ∃ n a, Carries L B s p n a ∧ probe B (s ∅) a < kappa B (s ∅) 2 := by
  let n := p.2+2
  let m := orbitIndex L p.1 n
  have le : n ≤ m := by
    rw [show m = sig L (uL (p.1.card+n)) from rfl,←address_nat L]
    exact (Nat.le_add_left _ _).trans (kappa_strictMono _ _).le_apply
  have t : p.2+1 < 2^m-1 := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold n at le
    omega
  have h : ExactDepth L B s p.1 n (padded s n p.1) (2^m-1) := ⟨.gen,rfl,rfl⟩
  obtain ⟨j,a,u,l⟩ := h.lower L v t
  exact ⟨j,a,u.carries L,l.trans (root_probe_lt v _)⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Carries.grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Carries.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.carries_exists
