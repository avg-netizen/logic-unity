import LogicUnity.CrossRepo.JointPinsWellorderDemandScan

/-!
# Reading the bounded positions in their original order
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
variable {m r : X → ℕ}

def Admits (m r : X → ℕ) (F : Finset X) (a : O) :=
  ∀ c ∈ F, tier z a (m c + pos F c) ≤ r c

theorem admits_nil (m r : X → ℕ) (a : O) : Admits z m r ∅ a := by
  intro c h
  exact (Finset.notMem_empty c h).elim

theorem admits_last (h : ∀ c ∈ F, c < x) :
    Admits z m r (insert x F) a ↔ Admits z m r F a ∧ tier z a (m x + F.card) ≤ r x := by
  constructor
  · intro t
    have w := t x (Finset.mem_insert_self ..)
    rw [pos_left le_rfl,max_pos h] at w
    refine ⟨fun c u => ?_,w⟩
    have q := t c (Finset.mem_insert_of_mem u)
    rwa [pos_left (h _ u).le] at q
  rintro ⟨t,u⟩ c v
  rcases Finset.mem_insert.mp v with rfl|p
  · rwa [pos_left le_rfl,max_pos h]
  rw [pos_left (h _ p).le]
  exact t _ p

variable [Countable X]
noncomputable def zone (m r : X → ℕ) (T : SmallSet O) (c : X)
    (s : ∀ x, x < c → SmallSet O) : SmallSet O :=
  ⟨T.val ∪ ⋃ x : Set.Iio c, scan z (m x) (r x) (s _ x.prop) '' (s _ x.prop).val,
    T.prop.union (Set.countable_iUnion fun x => (s _ x.prop).prop.image _)⟩

variable [WellFoundedLT X]
noncomputable def zones (m r : X → ℕ) (T : SmallSet O) : X → SmallSet O :=
  (wellFounded_lt (α:=X)).fix (zone z m r T)

noncomputable def scanAt (m r : X → ℕ) (T : SmallSet O) (c : X) :=
  scan z (m c) (r c) (zones z m r T c)

theorem zone_eq (c : X) : zones z m r T c = zone z m r T c (fun x _ => zones z m r T x) := by
  unfold zones
  rw [WellFounded.fix_eq]

theorem zone_base (c : X) (h : a ∈ T.val) : a ∈ (zones z m r T c).val := by
  rw [zone_eq]
  exact .inl h

theorem zone_later (l : c < e) (h : a ∈ (zones z m r T c).val) :
    scanAt z m r T c a ∈ (zones z m r T e).val := by
  rw [zone_eq z e]
  exact .inr (Set.mem_iUnion.mpr ⟨⟨c,l⟩,a,h,rfl⟩)

noncomputable def walk (m r : X → ℕ) (T : SmallSet O) (F : Finset X) (a : O) :=
  (F.sort (· ≥ ·)).foldr (scanAt z m r T) a

theorem walk_nil (m r : X → ℕ) (T : SmallSet O) (a : O) : walk z m r T ∅ a = a := by
  simp [walk]

theorem walk_last (u : ∀ c ∈ F, c < x) (a : O) :
    walk z m r T (insert x F) a = scanAt z m r T x (walk z m r T F a) := by
  rw [walk,Finset.sort_insert (· ≥ ·) (fun c h => (u c h).le) (max_fresh u)]
  rfl

theorem in_zone (u : ∀ c ∈ F, c < x) (h : a ∈ T.val) :
    walk z m r T F a ∈ (zones z m r T x).val := by
  induction F using Finset.induction_on_max generalizing x with
  | empty => rw [walk_nil]; exact zone_base z _ h
  | insert c G v ih =>
    rw [walk_last z v]
    exact zone_later z (u _ (Finset.mem_insert_self ..)) (ih v)

#print axioms admits_nil
#print axioms admits_last
#print axioms zone_eq
#print axioms zone_base
#print axioms zone_later
#print axioms walk_nil
#print axioms walk_last
#print axioms in_zone

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
