import LogicUnity.CrossRepo.JointPinsWellorderDirectApproximate
import LogicUnity.CrossRepo.JointPinsRankReindexCriterion

/-!
# Reindexing the appended tail and omitting a single stage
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

def relabel (X : Type) [LinearOrder X] (h : StrictMono f) :
    X ⊕ₗ ℕ ↪o X ⊕ₗ ℕ :=
  OrderEmbedding.ofStrictMono (fun v => toLex (Sum.map id f (ofLex v))) (by
    rintro (x|x) (y|y) l
    · exact l
    · exact Sum.Lex.inl_lt_inr _ _
    · exact (Sum.Lex.not_inr_le_inl l.le).elim
    exact Sum.Lex.inr_lt_inr_iff.mpr (h (Sum.Lex.inr_lt_inr_iff.mp l)))

def changeTail (F : Finset X) (h : StrictMono f) (n : ℕ) :=
  (endSupport F n).map (relabel X h).toEmbedding

theorem change_zero (F : Finset X) (h : StrictMono f) :
    changeTail F h 0 = endSupport F 0 := by
  rw [changeTail,endSupport,Finset.map_map]
  rfl

theorem change_succ (F : Finset X) (h : StrictMono f) (n : ℕ) :
    changeTail F h (n+1) = insert (tip X (f n)) (changeTail F h n) := by
  rw [changeTail,endSupport,Finset.map_insert]
  rfl

theorem change_fixed (F : Finset X) (h : StrictMono f) (l : ∀ j < n, f j = j) :
    changeTail F h n = endSupport F n := by
  induction n with
  | zero => exact change_zero F h
  | succ n ih =>
    rw [change_succ,l _ (Nat.lt_succ_self n),ih (fun j v => l j (by omega)),endSupport]

theorem change_agree (F : Finset X) (h : StrictMono f) (p : StrictMono g)
    (l : ∀ j < n, f j = g j) : changeTail F h n = changeTail F p n := by
  induction n with
  | zero => rw [change_zero,change_zero]
  | succ n ih =>
    rw [change_succ,change_succ,l _ (Nat.lt_succ_self n),ih (fun j v => l j (by omega))]

theorem skip_change (F : Finset X) (l : i ≤ n) :
    let r := changeTail F (skipAt_mono i) n
    tip X i ∉ r ∧ pos r (tip X i) = F.card+i ∧ insert (tip X i) r = endSupport F (n+1) := by
  dsimp only
  induction n,l using Nat.le_induction with
  | base =>
    rw [change_fixed F (n:=i) (skipAt_mono i) (fun j l => if_pos l),max_pos (tip_high F i),end_card]
    exact ⟨max_fresh (tip_high F i),rfl,rfl⟩
  | succ n l ih =>
    have m : tip X i < tip X (n+1) := Sum.Lex.inr_lt_inr_iff.mpr (by omega)
    have e : skipAt i n = n+1 := if_neg l.not_gt
    rw [change_succ,e]
    refine ⟨fun h => (Finset.mem_insert.mp h).elim m.ne ih.1,
      (pos_left (F:=changeTail F (skipAt_mono i) n) m.le).trans ih.2.1,?_⟩
    rw [Finset.insert_comm,ih.2.2]
    rfl

#print axioms change_zero
#print axioms change_succ
#print axioms change_fixed
#print axioms change_agree
#print axioms skip_change

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
