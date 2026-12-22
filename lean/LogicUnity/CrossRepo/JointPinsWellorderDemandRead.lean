import LogicUnity.CrossRepo.JointPinsWellorderCoreDemandRoute
import LogicUnity.CrossRepo.JointPinsWellorderDirectBlockLeg

/-!
# Reading one position with its own bound and passing the remaining demands
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}

def Goes (p a : O) :=
  (∀ i, demand z a i ≤ demand z p (i+1)) ∧ (∀ q, p = (j) q → a = q)

theorem next_demand (p : O) : Seed z p (fun a => ∀ i, demand z a i ≤ demand z p (i+1)) := by
  apply seed_many z
  intro i
  have h := (demand_iff z (a:=p) (n:=i+1)).mp le_rfl
  exact Seed.mono z h (fun _ t => (demand_iff z).mpr t)

theorem goes (p : O) : Seed z p (Goes z p) := by
  apply Seed.both z (next_demand z p)
  by_cases e : ∃ q, p = (j) q
  · obtain ⟨q,h⟩ := e
    exact (seed_exact z h).mono z (fun _ l r t =>
      l.trans ((Horizon.index_strict z.val).injective (h.symm.trans t)))
  exact (next_demand z p).mono z (fun _ _ q t => (e ⟨q,t⟩).elim)

def Reads (p q : O) (k : Option ℕ) (a b : O) :=
  Goes z p a ∧ (p < q → a < b) ∧ ∀ i, k = some i → q = (U) (i+1) p → b = (U) i a

theorem reads (p q : O) (k : Option ℕ) : Pair z p q (Reads z p q k) := by
  have t : Pair z p q (fun a b => p < q → a < b) := by
    by_cases e : p < q
    · exact (Pair.reverse z (pair_permits z (k:=none) e)).mono z (fun _ _ h _ => h)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)
  apply Pair.first z _ (goes z p)
  apply Terms.pair_and z t
  cases k with
  | none => exact (Terms.pair_all z _ _).mono z (fun _ _ _ _ l => (by cases l))
  | some k =>
    by_cases e : q = (U) (k+1) p
    · subst q
      exact (shift_pair z p k).mono z (by rintro a b h i e _; cases e; exact h.symm)
    exact (Terms.pair_all z _ _).mono z (by rintro _ _ _ i h r; cases h; exact (e r).elim)

theorem sample (s : S.Countable) (v : ∀ a ∈ S, demand z a 0 ≤ d) :
    ∃ f : O → O, (∀ a, f ((U) 0 a) = a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ k, Reads z a b k (f a) (f b) := by
  classical
  letI : Nonempty O := ⟨κ 0⟩
  let inv := Function.invFun (j)
  have r : Function.LeftInverse inv (j) :=
    Function.leftInverse_invFun (Horizon.index_strict z.val).injective
  rcases S.eq_empty_or_nonempty with e|e
  · exact ⟨inv,r,by simp [e]⟩
  letI := s.to_subtype
  letI : Nonempty S := e.to_subtype
  have h (a : S) : FromBelow z d a.val := (demand_iff z).mp (v _ a.prop)
  obtain ⟨g,w⟩ := generated_sample z (fun a : S => a.val) h
    (fun a b => Reads z a.val b.val) (fun a b => reads z _ _)
  let f := fun a => if u : a ∈ S then g ⟨a,u⟩ else inv a
  refine ⟨f,?_,?_⟩
  · intro a
    change f ((j) a) = a
    unfold f
    split
    · rename_i u
      exact (w ⟨_,u⟩ ⟨_,u⟩ none).1.2 a rfl
    exact r a
  intro a t b u k
  simp only [f,dif_pos t,dif_pos u]
  exact w ⟨a,t⟩ ⟨b,u⟩ k

#print axioms next_demand
#print axioms goes
#print axioms reads
#print axioms sample

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
