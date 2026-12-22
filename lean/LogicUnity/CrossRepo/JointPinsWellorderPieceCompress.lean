import LogicUnity.CrossRepo.JointPinsWellorderDemandBands
import LogicUnity.CrossRepo.JointPinsWellorderDirectGate

/-!
# Every internal level has a unique ordinal representative on its essential positions
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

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

theorem support_sub (F : Finset X) (a : O) : support z ((R).put F a) ⊆ F := by
  intro c t
  rw [support,Set.Finite.mem_toFinset] at t
  exact Classical.byContradiction fun h => t (need_outside z a h)

theorem drop_silent (l : x ∈ F) (u : x ∉ support z ((R).put F a)) :
    ∃ b, (R).put (F.erase x) b = (R).put F a := by
  have t : demand z a (pos F x) = origin := by
    rw [← need_inside z _ l]
    exact Classical.byContradiction fun r => u ((need_finite z _).mem_toFinset.mpr r)
  obtain ⟨b,v⟩ := (action_eq_range z _).mp ((demand_eq_zero z _ _).mp t)
  have p : pos (F.erase x) x = pos F x := by
    rw [← pos_left (b:=x) le_rfl,Finset.insert_erase l]
  have h := Stages.jump_put (heights z) (Finset.notMem_erase x F) b
  change (R).put (insert x (F.erase x)) ((U) (pos (F.erase x) x) b) = _ at h
  rw [p,v,Finset.insert_erase l] at h
  exact ⟨b,h.symm⟩

theorem compressed (y : Height z X) : ∃ a, (R).put (support z y) a = y := by
  obtain ⟨F,a,rfl⟩ := (R).full y
  induction F using Finset.strongInductionOn generalizing a with
  | _ F ih =>
    by_cases e : F ⊆ support z ((R).put F a)
    · rw [Finset.Subset.antisymm (support_sub z F a) e]
      exact ⟨a,rfl⟩
    obtain ⟨x,l,k⟩ := Finset.not_subset.mp e
    obtain ⟨b,u⟩ := drop_silent z l k
    rw [← u]
    exact ih _ (Finset.erase_ssubset l) b

noncomputable def label (y : Height z X) := (compressed z y).choose

theorem label_ok (y : Height z X) : (R).put (support z y) (label z y) = y :=
  (compressed z y).choose_spec

theorem label_unique (y : Height z X) (t : (R).put (support z y) a = y) :
    a = label z y :=
  (level_strict z _).injective (t.trans (label_ok z y).symm)

theorem support_push (e : X ↪o Y) (y : Height z X) :
    support z ((heights z).push e y) = (support z y).map e.toEmbedding := by
  ext c
  rw [support,Set.Finite.mem_toFinset,Set.mem_setOf_eq,Finset.mem_map]
  by_cases h : c ∈ Set.range e
  · obtain ⟨x,rfl⟩ := h
    rw [need_push]
    simp [support]
  rw [need_off z e y h]
  exact iff_of_false (fun t => t rfl) (fun ⟨x,_,u⟩ => h ⟨x,u⟩)

theorem label_push (e : X ↪o Y) (y : Height z X) :
    label z ((heights z).push e y) = label z y := by
  symm
  apply label_unique
  rw [support_push,← Insertion.push_put,label_ok]

theorem label_small {y : Height z X} (v : y < threshold z X 0) :
    label z y < κ (support z y).card := by
  rw [← below_threshold,label_ok]
  exact v

#print axioms support_sub
#print axioms drop_silent
#print axioms compressed
#print axioms label
#print axioms label_ok
#print axioms label_unique
#print axioms support_push
#print axioms label_push
#print axioms label_small

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
