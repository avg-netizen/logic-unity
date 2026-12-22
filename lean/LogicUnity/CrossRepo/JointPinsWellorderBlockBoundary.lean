import LogicUnity.CrossRepo.JointPinsWellorderBlockTranslation

/-!
# The prescription on late copies is equivalent to eventual translation for reindexings
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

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
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X
variable {f g : ℕ → ℕ}

open Reindex (route strict)

theorem list_follows (l : List ℕ) (v : route l ≠ id) :
    Follows z (rankMove z (X:=X) (strict l) v) l.length (reindex z (strict l)) := by
  induction l with
  | nil => exact (v rfl).elim
  | cons i l ih =>
    cases l with
    | nil =>
      have e : rankMove z (X:=X) (strict [i]) v = shift z i := rankMove_omit z i
      rw [e]
      exact omit_follows z i
    | cons j l =>
      have w : route (j::l) ≠ id :=
        fun e => (Reindex.head_moves j l).ne' (congrFun e j)
      have t := (omit_follows z i).comp (ih w)
      have m : (⇑(reindex z (X:=X) (skipAt_mono i))) ∘ (⇑(reindex z (strict (j::l)))) =
          ⇑(reindex z (strict (i::j::l))) := funext fun x => reindex_comp z _ _ x
      rw [m,← rankMove_omit,rankMove_comp z _ _ _ _ (show skipAt i ∘ route (j::l) ≠ id from v)] at t
      exact t

theorem late_iff (h : StrictMono f) (v : f ≠ id) :
    (∃ k, Follows z (rankMove z (X:=X) h v) k (reindex z h)) ↔
      RealizeRestriction.TotalMap f := by
  refine ⟨fun ⟨_,p⟩ => total_of_follows z h v p,?_⟩
  rintro ⟨_,_,_,_,t⟩
  obtain ⟨l,rfl⟩ := Reindex.translated h t
  exact ⟨_,list_follows z l v⟩

theorem translation_value (h : StrictMono f) (v : f ≠ id)
    (q : Admits z (rankMove z (X:=X) h v)) : reindex z h = extend q := by
  obtain ⟨k,t⟩ := (late_iff z (X:=X) h v).mpr ((total_iff z h v).mp q)
  have s := q.choose_spec.levels
  obtain ⟨N,p⟩ := s
  obtain ⟨M,w⟩ := t
  let n := max N M
  have b := w n (le_max_right ..) (point z (threshold z X n))
  rw [tail_head,head_fixed,action_point,p n (le_max_left ..),← tail_head z (n+k)] at b
  have e : k = q.choose := Nat.add_left_cancel
    ((threshold_strict z).injective ((retract z).injective ((tailMap z _).injective b)))
  have a : Follows z (rankMove z (X:=X) h v) q.choose (reindex z h) :=
    e ▸ (show Follows z (rankMove z (X:=X) h v) k (reindex z h) from ⟨M,w⟩)
  exact ElementaryEmbedding.ext (congrFun (a.unique (follows q)))

theorem local_iff (h : StrictMono f) (p : StrictMono g) (n : ℕ) :
    (∀ x : Stage z X, reindex z h (tailMap z n x) = reindex z p (tailMap z n x)) ↔
      ∀ i < n, f i = g i := by
  refine ⟨fun t i l => ?_,fun e => reindex_agree z h p e⟩
  have w := t (point z (threshold z X i))
  rw [← block_levels z _ n (threshold_strict z l),on_markers,on_markers] at w
  exact (threshold_strict z).injective ((retract z).injective (block_injective z w))

#print axioms list_follows
#print axioms late_iff
#print axioms translation_value
#print axioms local_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
