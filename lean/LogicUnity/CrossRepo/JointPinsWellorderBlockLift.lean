import LogicUnity.CrossRepo.JointPinsWellorderBlockShift

/-!
# Lifting translations to elementary maps of the omega block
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

def Follows (u : Move z X) (k : ℕ) (g : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)) :=
  ∃ N, ∀ n, N ≤ n → ∀ x, g (tailMap z n x) = tailMap z (n+k) (action z u x)

theorem late_rep (N : ℕ) (x : Stage z (X ⊕ₗ ℕ)) :
    ∃ n, N ≤ n ∧ ∃ a, tailMap z n a = x := by
  obtain ⟨n,t⟩ := tail_onto z x
  exact ⟨max N n,le_max_left ..,tail_raise z t (le_max_right ..)⟩

theorem shifted_step (u : Move z X)
    (e : application z u (shift z n) = shift z (n+k)) (x : Stage z X) :
    tailMap z (n+1+k) (action z u (action z (shift z n) x)) =
      tailMap z (n+k) (action z u x) := by
  rw [← action_app,e,show n+1+k = n+k+1 by omega]
  exact tail_step z _ _

theorem raise_pair (u : Move z X) {N : ℕ}
    (e : ∀ i, N ≤ i → application z u (shift z i) = shift z (i+k))
    (h : N ≤ n) (l : n ≤ j) (x : Stage z X) :
    ∃ y, tailMap z j y = tailMap z n x ∧
      tailMap z (j+k) (action z u y) = tailMap z (n+k) (action z u x) := by
  induction j, l using Nat.le_induction with
  | base => exact ⟨x,rfl,rfl⟩
  | succ j l ih =>
    obtain ⟨y,a,b⟩ := ih
    exact ⟨_,(tail_step z j y).trans a,(shifted_step z u (e j (h.trans l)) y).trans b⟩

variable {z} {u v : Move z X} {g f : Stage z (X ⊕ₗ ℕ) → Stage z (X ⊕ₗ ℕ)}

theorem Shifts.lift (h : Shifts z u k) : ∃ g, Follows z u k g := by
  obtain ⟨N,e⟩ := h
  choose r l a w using late_rep z (X:=X) N
  refine ⟨fun x => tailMap z (r x + k) (action z u (a x)),N,fun n t x => ?_⟩
  let y := tailMap z n x
  obtain ⟨p,i,c⟩ := raise_pair z u e (l y) (le_max_left (r y) n) (a y)
  obtain ⟨q,j,d⟩ := raise_pair z u e t (le_max_right (r y) n) x
  have s := (tailMap z _).injective ((i.trans (w y)).trans j.symm)
  exact c.symm.trans (s.symm ▸ d)


theorem Follows.unique (p : Follows z u k g) (q : Follows z u k f) : g = f := by
  obtain ⟨N,p⟩ := p
  obtain ⟨M,q⟩ := q
  funext x
  obtain ⟨n,h,a,rfl⟩ := late_rep z (max N M) x
  exact (p _ (by omega) _).trans (q _ (by omega) _).symm

#print axioms late_rep
#print axioms shifted_step
#print axioms raise_pair
#print axioms Shifts.lift
#print axioms Follows.unique

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
