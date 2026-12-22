import LogicUnity.CrossRepo.JointPinsWellorderBlockInfinite

/-!
# Exact boundary of the translation rule among arbitrary reindexings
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

theorem weight_compare (c : Code) : weight c = RealizeRestriction.weight c := by
  induction c with
  | gen => rfl
  | app _ _ _ t => exact t
  | comp _ _ s t => rw [weight,RealizeRestriction.weight,s,t,Nat.add_comm]

theorem code_value [WellFoundedLT (Height z X)] (F : Finset X) (c : Code) :
    RealizeQiSource.eval (composition X z) (rootAt z F) c =
      (B X).put F (RealizeQiSource.eval C z c) := by
  induction c with
  | gen => rfl
  | app _ _ i j =>
    rw [RealizeQiSource.eval,i,j]
    exact application_put z F _ _
  | comp _ _ i j =>
    rw [RealizeQiSource.eval,i,j]
    exact compose_put z F _ _

theorem word_value [WellFoundedLT (Height z X)] (s : Word X) :
    Word.value (composition X z) (rootAt z) s = read z s := by
  induction s with
  | atSet F c => exact code_value z F c
  | app _ _ i j => rw [Word.value,i,j]; rfl
  | comp _ _ i j => rw [Word.value,i,j]; rfl

theorem rankMove_level (h : StrictMono f) (v : f ≠ id) (i : ℕ) :
    onLevels z (rankMove z h v) (threshold z X i) = threshold z X (f i) := by
  rw [rankMove,threshold,onLevels_put,Reindex.arrow_act]
  rfl

theorem total_from_levels (h : StrictMono f) (v : f ≠ id)
    (t : ∃ N, ∀ n, N ≤ n → onLevels z (rankMove z h v) (threshold z X n) =
      threshold z X (n+k)) : RealizeRestriction.TotalMap f := by
  obtain ⟨N,t⟩ := t
  have p : ∀ n, N ≤ n → f n = n+k := fun n l =>
    (threshold_strict z (X:=X)).injective ((rankMove_level z h v n).symm.trans (t n l))
  refine ⟨h,k,?_,N,p⟩
  cases k with
  | zero => exact (v (RealizeRestriction.eventual_id h p)).elim
  | succ => exact Nat.succ_pos _

theorem total_iff (h : StrictMono f) (v : f ≠ id) :
    Admits z (rankMove z (X:=X) h v) ↔ RealizeRestriction.TotalMap f := by
  constructor
  · rintro ⟨_,s⟩
    exact total_from_levels z h v s.levels
  intro s
  obtain ⟨c,e⟩ := (Reindex.program_iff z h v).mpr s
  rw [rankMove,←e]
  exact ⟨_,code_shift z ∅ c⟩

theorem head_fixed (h : StrictMono f) :
    reindex z h (head z (X ⊕ₗ ℕ)) = head z (X ⊕ₗ ℕ) := by
  rw [← tail_head z 0,fixes_cofinal]

theorem total_of_follows (h : StrictMono f) (v : f ≠ id)
    (t : Follows z (rankMove z (X:=X) h v) k (reindex z h)) :
    RealizeRestriction.TotalMap f := by
  apply total_from_levels z (X:=X) (k:=k) h v
  obtain ⟨N,t⟩ := t
  refine ⟨N,fun n l => ?_⟩
  have q := t n l (point z (threshold z X n))
  rw [tail_head,head_fixed,action_point,← tail_head z (n+k)] at q
  exact (retract z).injective ((tailMap z _).injective q.symm)

#print axioms weight_compare
#print axioms code_value
#print axioms word_value
#print axioms rankMove_level
#print axioms total_from_levels
#print axioms total_iff
#print axioms head_fixed
#print axioms total_of_follows

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
