import LogicUnity.CrossRepo.JointPinsWellorderDemandRead

/-!
# Simultaneous readings with separate bounds at the selected coordinates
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

def Allowed (d : O) (S : Set O) := {a ∈ S | demand z a 0 ≤ d}

structure Reading (d : O) (S : Set O) (r : O → O) : Prop where
  strict : StrictMonoOn r (Allowed z d S)
  lower : ∀ a ∈ Allowed z d S, ∀ i, demand z (r a) i ≤ demand z a (i+1)
  absorb : ∀ a, r ((U) 0 a) = a
  shift : ∀ a ∈ Allowed z d S, ∀ k, r ((U) (k+1) a) = (U) k (r a)

theorem read_exists (d : O) (s : S.Countable) : ∃ r, Reading z d S r := by
  let H' := Allowed z d S
  let T := H' ∪ ⋃ k, (U) (k+1) '' H'
  have t : H'.Countable := s.mono (fun _ u => u.1)
  have w : T.Countable := t.union (Set.countable_iUnion fun _ => t.image _)
  have q : ∀ a ∈ T, demand z a 0 ≤ d := by
    rintro _ (u|u)
    · exact u.2
    obtain ⟨k,a,h,rfl⟩ := Set.mem_iUnion.mp u
    rw [← show skipAt (k+1) 0 = 0 by simp [skipAt],demand_skip]
    exact h.2
  obtain ⟨r,e,h⟩ := sample z w q
  refine ⟨r,?_,?_,e,?_⟩
  · exact fun _ a _ b l => (h _ (.inl a) _ (.inl b) none).2.1 l
  · exact fun _ a => (h _ (.inl a) _ (.inl a) none).1.1
  intro a b k
  exact (h _ (.inl b) _ (.inr (Set.mem_iUnion.mpr ⟨k,a,b,rfl⟩)) (some k)).2.2 k rfl rfl

open RootCover (SmallSet)

noncomputable def reader (d : O) (T : SmallSet O) : O → O :=
  (read_exists z d T.prop).choose

theorem reader_spec (d : O) (T : SmallSet O) : Reading z d T.val (reader z d T) :=
  (read_exists z d T.prop).choose_spec

variable [Countable X]
noncomputable def row (ρ : X → O) (T : SmallSet O) (c : X)
    (r : ∀ x, x < c → SmallSet O) : SmallSet O :=
  ⟨T.val ∪ ⋃ x : Set.Iio c, reader z (ρ x) (r _ x.prop) '' (r _ x.prop).val,
    T.prop.union (Set.countable_iUnion fun x => (r _ x.prop).prop.image _)⟩

variable [WellFoundedLT X]
noncomputable def rows (ρ : X → O) (T : SmallSet O) : X → SmallSet O :=
  (wellFounded_lt (α:=X)).fix (row z ρ T)

noncomputable def takeAt (ρ : X → O) (T : SmallSet O) (c : X) :=
  reader z (ρ c) (rows z ρ T c)

variable {T : SmallSet (Set.Iio o)}

theorem row_eq (c : X) : rows z ρ T c = row z ρ T c (fun x _ => rows z ρ T x) := by
  unfold rows
  rw [WellFounded.fix_eq]

theorem row_base (c : X) (h : a ∈ T.val) : a ∈ (rows z ρ T c).val := by
  rw [row_eq]
  exact .inl h

theorem row_later (l : c < e) (h : a ∈ (rows z ρ T c).val) :
    takeAt z ρ T c a ∈ (rows z ρ T e).val := by
  rw [row_eq z e]
  exact .inr (Set.mem_iUnion.mpr ⟨⟨c,l⟩,a,h,rfl⟩)

#print axioms read_exists
#print axioms reader_spec
#print axioms row_eq
#print axioms row_base
#print axioms row_later

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
