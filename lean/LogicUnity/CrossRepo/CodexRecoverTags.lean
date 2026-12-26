import LogicUnity.CrossRepo.CodexRecoverPower

/-!
# Two-point transfer with an arbitrary set of labels

A point matching all output equalities and the loop tests suffices.
When no edge joins distinct points, pair the projection with a fixed
natural number recording the position of each point in the order.
-/

namespace LogicUnity.CrossRepo.CodexRecoverTags

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open CodexRecoverSample CodexRecoverPower GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

open DotRecoverFullActualOrbitIff

variable {W : Set Code}
universe w

theorem no_edge (z : Self ho) (z' : Self ho') {J : Type w} [Finite J]
    {P : Pattern J} {x : J → O} (hx : Shows Cmp z W P x)
    (no : ∀ a ∈ W, ∀ i j, x i ≠ x j → atPoint z a (x i) ≠ x j) :
    Observes Cmp' z' W P := by
  letI : Fintype J := Fintype.ofFinite J
  let D (i : J) := Finset.univ.filter fun k => x k < x i
  let tag (i : J) := (data z').natO (D i).card
  have lt (i j) (h : x i < x j) : tag i < tag j := by
    change ((D i).card : Ordinal.{v}) < (D j).card
    apply Nat.cast_lt.mpr
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
    · intro sub
      have hi : i ∈ D j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact (lt_irrefl (x i)) (Finset.mem_filter.mp (sub hi)).2
  have eq (i j) : tag i = tag j ↔ x i = x j := by
    constructor
    · intro e
      exact le_antisymm (le_of_not_gt fun l => e.not_gt (lt _ _ l))
        (le_of_not_gt fun l => e.not_lt (lt _ _ l))
    · intro e
      simp only [tag,D,e]
  let y (i : J) := join z' (proj z z' (x i)) (tag i)
  have yl (i j) (h : x i < x j) : y i < y j :=
    ((join_left z' (tag i)).monotone (proj_mono z z' h.le)).trans_lt
      (join_right z' _ (lt i j h))
  refine ⟨y,fun i j => ?_,fun a ha i j => ?_⟩
  · rw [← hx.1 i j]
    refine ⟨fun h => ?_,yl i j⟩
    rcases lt_trichotomy (x i) (x j) with p|p|p
    · exact p
    · exact (h.ne (by unfold y; rw [p,(eq _ _).mpr p])).elim
    exact (h.not_gt (yl _ _ p)).elim
  · change atPoint z' a (y i) = y j ↔ _
    have fix : atPoint z' a (tag i) = tag i := (arithmetic z').nat (some a) _
    rw [← hx.2 _ ha i j]
    change atPoint z' a (join z' _ _) = join z' _ _ ↔ atPoint z a (x i) = x j
    rw [join_act,fix,join_inj,eq]
    by_cases e : x i = x j
    · rw [and_iff_left e,e]
      exact ((proj_bands z z' (x j)).fixed a).symm
    exact iff_of_false (fun p => e p.2) (no a ha i j e)

def Point (z : Self ho) (z' : Self ho') (W : Set Code) (x : O) (y : O') :=
  (∀ a ∈ W, ∀ b ∈ W, atPoint z a x = atPoint z b x ↔ atPoint z' a y = atPoint z' b y) ∧
  (∀ a ∈ W, atPoint z a x = x ↔ atPoint z' a y = y) ∧
  (∀ a ∈ W, ∀ b ∈ W, atPoint z b (atPoint z a x) = atPoint z a x ↔
    atPoint z' b (atPoint z' a y) = atPoint z' a y)

theorem signed_incl (z : Self ho) (z' : Self ho') (h : ∀ x, ∃ y, Point z z' W x y)
    {P : Pattern (Fin 2)} (obs : Observes Cmp z W P) : Observes Cmp' z' W P := by
  obtain ⟨x,hx⟩ := obs
  by_cases no : ∀ a ∈ W, ∀ i j, x i ≠ x j → atPoint z a (x i) ≠ x j
  · exact no_edge z z' hx no
  push Not at no
  obtain ⟨a,ha,i,j,ne,e⟩ := no
  have l : x i < x j := lt_of_le_of_ne ((point_mono z a).le_apply.trans_eq e) ne
  obtain ⟨t,eq,lo,up⟩ := h (x i)
  have lt : t < atPoint z' a t := lt_of_le_of_ne (point_mono z' a).le_apply
    (fun p => ne (((lo _ ha).mpr p.symm).symm.trans e))
  have ij : i ≠ j := fun p => ne (congrArg x p)
  have cases (k : Fin 2) : k = i ∨ k = j := by omega
  let y (k : Fin 2) := if k = i then t else atPoint z' a t
  have yi : y i = t := if_pos rfl
  have yj : y j = atPoint z' a t := if_neg (Ne.symm ij)
  refine ⟨y,fun r s => ?_,fun b hb r s => ?_⟩
  · rw [← hx.1 r s]
    rcases cases r with p|p <;> rcases cases s with q|q <;> rw [p,q] <;>
      simp [yi,yj,l,lt,l.not_gt,lt.not_gt]
  · rw [← hx.2 _ hb r s]
    change atPoint z' b (y r) = y s ↔ atPoint z b (x r) = x s
    rcases cases r with p|p <;> rcases cases s with q|q <;> rw [p,q]
    · rw [yi]
      exact (lo b hb).symm
    · rw [yi,yj,← e]
      exact (eq _ hb _ ha).symm
    · rw [yj,yi]
      exact iff_of_false (lt.trans_le (point_mono z' b).le_apply).ne'
        (l.trans_le (point_mono z b).le_apply).ne'
    · rw [yj,← e]
      exact (up _ ha _ hb).symm

#print axioms no_edge
#print axioms signed_incl

end LogicUnity.CrossRepo.CodexRecoverTags
