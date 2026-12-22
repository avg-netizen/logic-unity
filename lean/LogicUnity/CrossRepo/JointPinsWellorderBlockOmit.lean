import LogicUnity.CrossRepo.JointPinsWellorderBlockRelabel
import LogicUnity.CrossRepo.JointPinsWellorderBlockWords

/-!
# Omitting a stage is exactly the canonical extension of the corresponding shift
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

noncomputable def reindex (h : StrictMono f) :
    Stage z (X ⊕ₗ ℕ) ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) := push z (relabel X h)

theorem reindex_tail (h : StrictMono f) (F : Finset X) (n : ℕ) (x : Space o) :
    reindex z h (tailMap z n (place z F x)) = place z (changeTail F h n) x := by
  rw [reindex,tail_place,push_place]
  rfl

theorem reindex_agree (h : StrictMono f) (p : StrictMono g)
    (l : ∀ j < n, f j = g j) (x : Stage z X) :
    reindex z h (tailMap z n x) = reindex z p (tailMap z n x) := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  rw [reindex_tail,reindex_tail,change_agree F h p l]

theorem reindex_fixes (h : StrictMono f) (l : ∀ j < n, f j = j) (x : Stage z X) :
    reindex z h (tailMap z n x) = tailMap z n x := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  rw [reindex_tail,change_fixed F h l,tail_place]

theorem reindex_comp (h : StrictMono f) (p : StrictMono g) (x : Stage z (X ⊕ₗ ℕ)) :
    reindex z h (reindex z p x) = reindex z (h.comp p) x := by
  have e : (relabel X p).trans (relabel X h) = relabel X (h.comp p) := by
    ext (a|a) <;> rfl
  rw [reindex,reindex,push_comp,e]
  rfl

theorem omit_at (l : i ≤ n) (x : Stage z X) :
    reindex z (skipAt_mono i) (tailMap z n x) =
    tailMap z (n+1) (action z (shift z i) x) := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  obtain ⟨h,p,v⟩ := skip_change F l
  have q := place_move z (Finset.subset_insert (tip X i) (changeTail F (skipAt_mono i) n)) a
  have e := fresh_send z h a
  rw [p] at e
  rw [reindex_tail,shift_at z F,action_place,tail_place,←v]
  exact q.symm.trans (congrArg (place z (insert (tip X i) (changeTail F (skipAt_mono i) n))) e)

theorem omit_follows (i : ℕ) :
    Follows z (shift z (X:=X) i) 1 (reindex z (skipAt_mono i)) :=
  ⟨i,fun _ l => omit_at z l⟩

theorem shift_law (i : ℕ) : Shifts z (shift z (X:=X) i) 1 := by
  refine ⟨i,fun n l => ?_⟩
  rw [shift,shift,shift,application_put,Products.Abstract.jj _ l]

theorem omit_extends (i : ℕ) :
    reindex z (X:=X) (skipAt_mono i) = extend (u:=shift z i) ⟨_,shift_law z i⟩ :=
  ElementaryEmbedding.ext (congrFun ((omit_follows z i).unique (by_shift _ (shift_law z i))))

#print axioms reindex_tail
#print axioms reindex_agree
#print axioms reindex_fixes
#print axioms reindex_comp
#print axioms omit_at
#print axioms omit_follows
#print axioms shift_law
#print axioms omit_extends

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
