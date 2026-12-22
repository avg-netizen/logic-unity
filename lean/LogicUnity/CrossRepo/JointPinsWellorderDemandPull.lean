import LogicUnity.CrossRepo.JointPinsWellorderDemandFiniteTests

/-!
# Pulling a gap point back with every later demand controlled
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
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled} {y : ℕ → Set.Iio o}
variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "validAt" => @CountableTest (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "γ" => RealizeAbstractTables.gamma A z

theorem pull_one (l : (U) 0 a ≤ p) (v : p ≤ (U) 0 b) :
    ∃ q, a ≤ q ∧ q ≤ b ∧ ∀ i, demand z q i ≤ demand z p (i+1) := by
  let G : SmallSet O := ⟨{(U) 0 a,p,(U) 0 b},by simp⟩
  let d := demand z p 0
  let f := reader z d G
  have m := (reader_spec z d G).strict.monotoneOn
  have h : p ∈ Allowed z d G.val := ⟨by simp [G],le_rfl⟩
  have r (c) (e : (U) 0 c ∈ G.val) : (U) 0 c ∈ Allowed z d G.val := by
    refine ⟨e,?_⟩
    rw [demand_hole]
    exact show (0 : Ordinal) ≤ d.val from bot_le
  refine ⟨f p,?_,?_,(reader_spec z d G).lower _ h⟩
  · exact ((reader_spec z d G).absorb a).symm.trans_le (m (r a (by simp [G])) h l)
  exact (m h (r b (by simp [G])) v).trans_eq ((reader_spec z d G).absorb b)

theorem pull_many (l : ((U) 0)^[n] a ≤ p) (v : p ≤ ((U) 0)^[n] b) :
    ∃ q, a ≤ q ∧ q ≤ b ∧ ∀ i, demand z q i ≤ demand z p (i+n) := by
  induction n generalizing p with
  | zero => exact ⟨_,l,v,fun _ => le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at l v
    obtain ⟨q,u,w,r⟩ := pull_one z l v
    obtain ⟨q',s,t,f⟩ := ih u w
    exact ⟨_,s,t,fun i => (f i).trans (r _)⟩

theorem shift_many (a : O) (i n : ℕ) :
    demand z (((U) 0)^[n] a) (i+n) = demand z a i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← show skipAt 0 (i+n) = i+n.succ by simp [skipAt,Nat.add_assoc],
      demand_skip,ih]

#print axioms pull_one
#print axioms pull_many
#print axioms shift_many

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
