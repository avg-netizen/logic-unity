import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
import LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitAncestralCase
open DotJointPinsReachLimitPivot DotJointPinsReachLimitMultiEscape DotJointPinsReachLimitRestoreOrigin
open DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitRowsOnlyEscape
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j u k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem split_with_least_ancestor_from_rows (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (R : SourceRow (o) d j t δ)
    (A : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : Reach j (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
      ∃ a, OriginOrSelf d j a ∧ ReachCofinal a a ∧ y i ⋖ y n ∧
        DirectPin a (y i) (y n) ∧ RootException d a n x y i ∧
        LeastUnmarkedAncestor d j (n,x,y) a := by
  rcases R e V s (reach_le Y) B Y Md with H|X
  · exact .inl H
  obtain ⟨K,Act,b,bj,Pin,Nb⟩ := X
  let S := {a | OriginOrSelf d j a ∧ ¬Marked (Response n x y E E) (y n) a a}
  have NE : S.Nonempty := ⟨b,bj.eq_or_lt.elim (fun e => Or.inl e)
    (fun h => Or.inr (Pin.trim hreg h Y)),Nb⟩
  obtain ⟨a,⟨O,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min S NE
  have M' : AnyMotion (o) d a := O.elim (fun a => a.symm ▸ M) (fun P => P.above hreg M)
  have C : Reach a j := O.elim (fun r => r.symm ▸ reach_refl j) (fun P => P.reach)
  have Ay := reach_trans C Y
  have Ra : SourceRow (o) d a t δ := O.elim (fun e => e.symm ▸ R)
    (fun P => A P.lt M' C)
  have Qa : ReachCofinal a a := by
    rcases O with rfl|P
    · have b' : b = a := by
        rcases bj.eq_or_lt with e|e
        · exact e
        exact (Min _ ⟨.inr (Pin.trim hreg e Y),Nb⟩ e).elim
      subst b
      exact Pin.cofinal
    exact P.cofinal
  have Ea : SourceRowsBefore (o) d a t δ := fun _ L M R =>
    A (L.trans_le (reach_le C)) M (reach_trans R C)
  have All (b) (P : PinnedFrom d b a) : Marked (Response n x y E E) (y n) b b := by
    by_contra No
    exact Min _ ⟨.inr (O.elim (fun e => e ▸ P) (fun T => pinned_trans hreg P T)),No⟩ P.lt
  obtain ⟨K,T,H⟩ := least_unmarked_exception_from_rows hreg U M' Qa Ra Ea e V s Ay B Md N All
  exact .inr ⟨_,O,Qa,K,T,H,O,N,fun b g Z => of_not_not fun H => Min _ ⟨Z,H⟩ g⟩

#print axioms split_with_least_ancestor_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
