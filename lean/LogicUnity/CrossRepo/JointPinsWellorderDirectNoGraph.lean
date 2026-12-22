import LogicUnity.CrossRepo.JointPinsWellorderDirectCrossing

/-!
# Even the earlier action on levels has no internal graph after an omega block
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
open RealizeAbstractRestriction
local notation "Y₀" => X ⊕ₗ ℕ

def HasValue (ho : IsSuccPrelimit o) (h r x : M) :=
  ∃ y, Mem y h ∧ Level ho y ∧ Edge r x y

theorem map_hasValue (ho : IsSuccPrelimit o) (f : M ↪ₑ[membership] N) (h r x : M) :
    HasValue ho h r x ↔ HasValue ho (f h) (f r) (f x) := by
  have s : Shared (fun c : Fin 3 → M => HasValue ho (c 0) (c 1) (c 2))
      (fun c : Fin 3 → N => HasValue ho (c 0) (c 1) (c 2)) := by
    unfold HasValue
    apply Shared.ex
    apply Shared.conj (Shared.member _ _)
    exact Shared.conj (Shared.level ho _) (Shared.edge _ _ _)
  exact s.transfer f ![h,r,x]

/-- Only the pairs of old levels are prescribed. The putative code
could in principle contain arbitrary other pairs. -/
def OnOldLevels (f : Height z X → Height z X) (r : Stage z (X ⊕ₗ ℕ)) :=
  ∀ i j, Edge r (block z (point z i)) (block z (point z j)) ↔ f i = j

theorem closure {f : Height z X → Height z X} {r : Stage z X}
    (t : OnOldLevels z f (tailMap z n r)) {i : Height z X} (l : i < threshold z X n) :
    f i < threshold z X n := by
  have h : HasValue ho (head z (X ⊕ₗ ℕ)) (tailMap z n r) (block z (point z i)) :=
    ⟨block z (point z (f i)),inside_block z _,
      (block_level z _).mpr ((level_at z).mpr ⟨_,rfl⟩),(t i _).mpr rfl⟩
  rw [← tail_head z n,block_levels z i n l,← map_hasValue] at h
  obtain ⟨y,m,p,w⟩ := h
  obtain ⟨j,rfl⟩ := (level_at z).mp p
  rw [← rank_lt_level,retract z] at m
  have v := (map_edge (tailMap z n) _ _ _).mp w
  rw [← block_levels z _ n l,← block_levels z _ n m] at v
  exact ((t i j).mp v).trans_lt m

theorem no_graph (u : Move z X) (r : Stage z (X ⊕ₗ ℕ)) :
    ¬ OnOldLevels z (onLevels z u) r := by
  obtain ⟨n,c,l,rfl⟩ := late z r (critical z u)
  obtain ⟨i,h,e⟩ := crosses z u _ l
  exact fun t => (closure z t h).not_ge e

theorem no_restriction (u : Move z X) (r : Stage z (X ⊕ₗ ℕ)) :
    ¬ ∀ x y, Edge r (block z x) (block z y) ↔ action z u x = y := by
  intro t
  apply no_graph z u r
  intro i j
  rw [t,action_point,(retract z).injective.eq_iff]

theorem no_supported (u : Move z X) (v : Move z (X ⊕ₗ ℕ)) :
    ¬ ∀ i, action z v (block z (point z i)) = block z (point z (onLevels z u i)) := by
  intro t
  obtain ⟨r,h⟩ := has_graph z (threshold z (X ⊕ₗ ℕ) 0) v
  apply no_graph z u r
  intro i j
  rw [h,t,(block_injective z).eq_iff,(retract z).injective.eq_iff]
  exact and_iff_right (inside_block z _)

#print axioms map_hasValue
#print axioms closure
#print axioms no_graph
#print axioms no_restriction
#print axioms no_supported

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
