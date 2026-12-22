import LogicUnity.CrossRepo.JointPinsWellorderBlockAgreement

/-!
# All increasing reindexings extend through an omega block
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

open Reindex (route strict match_word)

theorem restrict_old (h : StrictMono f) (v : f ≠ id) (x : Stage z X) :
    reindex z h (block z x) = block z (action z (rankMove z h v) x) := by
  obtain ⟨i,_,p,_⟩ := Reindex.first z h v
  obtain ⟨k,t⟩ := unbounded z (height z x)
  let n := max k (i+1)
  have l : height z x < threshold z X n :=
    t.trans_le ((threshold_strict z).monotone (le_max_left ..))
  have e : ∀ j < n, route (Reindex.word h n) j = f j := fun _ u => match_word h u.le
  have w : route (Reindex.word h n) ≠ id := by
    intro q
    have g := (e i (by unfold n; omega)).symm.trans (congrFun q i)
    exact p.ne g.symm
  have q := reindex_agree z (strict (Reindex.word h n)) h e x
  rw [← block_eq z x l,finite_old z _ w,rankMove_agree z (strict (Reindex.word h n)) w h v e x l] at q
  exact q.symm

theorem on_markers (h : StrictMono f) (i : ℕ) :
    reindex z h (block z (point z (threshold z X i))) =
      block z (point z (threshold z X (f i))) := by
  by_cases v : f = id
  · subst f
    obtain ⟨n,l⟩ := unbounded z (threshold z X i)
    rw [block_levels z _ n l,reindex_fixes z h (n:=n) (fun _ _ => rfl)]
    exact (block_levels z _ n l).symm
  rw [restrict_old z h v,action_point,rankMove]
  change block z (point z (onLevels z ((B X).put ∅ (Reindex.arrow z h v))
    ((ordinals z X).put ∅ (κ i)))) = _
  rw [onLevels_put,Reindex.arrow_act]
  rfl

theorem reindex_faithful (h : StrictMono f) (p : StrictMono g) :
    reindex z (X:=X) h = reindex z p ↔ f = g := by
  refine ⟨fun e => funext fun i => ?_,by rintro rfl; rfl⟩
  have q := (on_markers z (X:=X) h i).symm.trans
    ((congrArg (fun a : W₀ ↪ₑ[membership] W₀ => a (block z (point z (threshold z X i)))) e).trans
      (on_markers z (X:=X) p i))
  exact (threshold_strict z).injective ((retract z).injective (block_injective z q))

theorem fixes_cofinal (h : StrictMono f) (x : Stage z X) :
    reindex z h (tailMap z 0 x) = tailMap z 0 x :=
  reindex_fixes z h (fun i e => (Nat.not_lt_zero i e).elim) x

theorem reindex_outside (h : StrictMono f) (v : f ≠ id) (r : Stage z (X ⊕ₗ ℕ)) :
    ¬ ∀ x y, Edge r x y ↔ Mem x (head z (X ⊕ₗ ℕ)) ∧ reindex z h x = y := by
  intro t
  apply no_restriction z (rankMove z h v) r
  intro x y
  rw [t,restrict_old z h v,(block_injective z).eq_iff,and_iff_right (inside_block z _)]

#print axioms restrict_old
#print axioms on_markers
#print axioms reindex_faithful
#print axioms fixes_cofinal
#print axioms reindex_outside

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
