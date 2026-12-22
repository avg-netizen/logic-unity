import LogicUnity.CrossRepo.JointPinsWellorderDirectPrefix

/-!
# Moving a bounded portion of an earlier order below the final threshold
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}

def Tail (a : X) (K : Finset X) := ∀ x ∈ K, a ≤ x

theorem large_tail [NoMaxOrder X] (a : X) (n : ℕ) : ∃ K, Tail a K ∧ n ≤ K.card := by
  haveI : Nonempty X := ⟨a⟩
  induction n with
  | zero => exact ⟨∅,fun _ v => (Finset.notMem_empty _ v).elim,le_rfl⟩
  | succ n ih =>
    obtain ⟨F,t,l⟩ := ih
    obtain ⟨b,h⟩ := after (insert a F)
    have w : ∀ x ∈ F, x < b := fun _ v => h _ (Finset.mem_insert_of_mem v)
    refine ⟨insert b F,?_,by rw [Finset.card_insert_of_notMem (max_fresh w)]; exact Nat.succ_le_succ l⟩
    intro x m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact (h _ (Finset.mem_insert_self ..)).le
    exact t x m

theorem defer_many {P : Type*} (s : Insertion P) (t : Tail a K) (h : ∀ y ∈ G, y < a) (p : P) :
    (s.diagram X).send (K ∪ F) (K ∪ G) p = (s.diagram X).send F G p := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert b K w ih =>
    have m : ∀ y ∈ K ∪ G, y < b := fun y l =>
      (Finset.mem_union.mp l).elim (w y) (fun u => (h y u).trans_le (t _ (Finset.mem_insert_self ..)))
    rw [Finset.insert_union,Finset.insert_union,defer s m,
      ih (fun _ v => t _ (Finset.mem_insert_of_mem v))]

theorem pad_ok (t : Tail a K) :
    (ordinals z (Set.Iio a)).Unary (fun F d => (Shift).put (K ∪ scope a F) d) := by
  intro F G l d
  have m : K ∪ scope a F ⊆ K ∪ scope a G :=
    Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr l)
  have u := (Shift).move m d
  rw [defer_many (heights z) t (scope_small a G)] at u
  unfold scope at u
  rw [Insertion.send_map] at u
  exact u

noncomputable def pad (t : Tail a K) : Height z (Set.Iio a) → Height z X :=
  (pad_ok z t).desc

theorem pad_put (t : Tail a K) (F : Finset (Set.Iio a)) (d : O) :
    pad z t ((ordinals z (Set.Iio a)).put F d) = (Shift).put (K ∪ scope a F) d :=
  (pad_ok z t).put F d

theorem pad_strict (t : Tail a K) : StrictMono (pad z t) := by
  intro x y
  obtain ⟨F,d,i,rfl,rfl⟩ := (ordinals z (Set.Iio a)).together (ordinals z (Set.Iio a)) x y
  rw [pad_put,pad_put,put_lt,put_lt]
  exact id

theorem pad_below [NoMaxOrder X] (a : X) (x : Height z (Set.Iio a)) :
    ∃ K, ∃ t : Tail a K, pad z t x < threshold z X 0 := by
  obtain ⟨F,d,rfl⟩ := (ordinals z (Set.Iio a)).full x
  obtain ⟨n,l⟩ := orbit_cofinal z d
  obtain ⟨K,t,h⟩ := large_tail a n
  refine ⟨K,t,?_⟩
  rw [pad_put,below_threshold]
  exact l.trans_le ((kappa_strictMono A z).monotone
    (h.trans (Finset.card_le_card Finset.subset_union_left)))

#print axioms large_tail
#print axioms defer_many
#print axioms pad_ok
#print axioms pad_put
#print axioms pad_strict
#print axioms pad_below

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
