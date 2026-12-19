import LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd

namespace LogicUnity.CrossRepo.DotWilkenBridgeRelativeKappaLast
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Wilken2021 (IsAddPrincipal)
open DotAnswerCoreWall (O admissible_epsilon)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd
noncomputable section
set_option maxHeartbeats 850000

/-- At an actual native relative index below the next epsilon, the
component root is obtained from the wall of the prefix by adjoining the
last nonzero Cantor principal. This includes the critical last principal a. -/
theorem relativeKappa_add_principal {a x y : O} (E : (ω:O)^a=a)
    (Y : IsAddPrincipal y) (B : x+y<nextEps a) :
    relKappa a (x+y)=relativeWallIndex a x+y := by
  have A := addIndec_of_eps E
  have Xc : x<nextEps a := le_self_add.trans_lt B
  obtain ⟨hx,bx⟩ := has_below_nextEps A (nextEps_spec a) Xc
  rcases lt_trichotomy y a with lo|eq|hi
  · exact (relKappa_cell_interior A hx bx y (pos_iff_ne_zero.2 Y.2) lo).2.1
  · subst y
    exact (relKappa_cell_endpoint A hx bx).2.1
  · let q := x/a
    let r := x%a
    let z := a*q
    have X : z+r=x := div_add_mod x a
    have Zc : z<nextEps a := (le_self_add.trans_eq X).trans_lt Xc
    have Rc : r<a := Ordinal.mod_lt x A.pos.ne'
    have W : relativeWallIndex a x=relativeWallIndex a z+r := by
      rw [←X]; exact relativeWall_add_subbase E Zc Rc
    have yc : y<nextEps a := le_add_self.trans_lt B
    obtain ⟨g,G⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 Y.1).resolve_left Y.2
    have ag : a<g := (opow_lt_opow_iff_right one_lt_omega0).1
      (by simpa only [E,←G] using hi)
    let b := g-a
    have b0 : 0<b := pos_iff_ne_zero.2 (fun h => ag.not_ge (Ordinal.sub_eq_zero_iff_le.1 h))
    have Y' : a*(ω:O)^b=y := by
      rw [←show (ω:O)^a=a from E,←opow_add,Ordinal.add_sub_cancel_of_le ag.le,←G]
    have rb : r<y := Rc.trans hi
    have Xy : x+y=a*(q+(ω:O)^b) := by
      rw [←X,add_assoc,Y.1.add_eq_right rb,mul_add,Y']
    have hp : a*(ω:O)^b<nextEps a := Y'.trans_lt yc
    obtain ⟨hz,bz⟩ := has_below_nextEps A (nextEps_spec a) Zc
    obtain ⟨hy,_⟩ := has_below_nextEps A (nextEps_spec a) hp
    have K := (relKappa_mul_add_opow_shift A b0 hz bz).2 hy
    have S := (relKappa_cell_endpoint A hz bz).2.1
    change relKappa a (z+a)=relativeWallIndex a z+a at S
    have F : a*(q+1)=z+a := mul_add_one _ _
    rw [F,S,relKappa_mul_opow_eq A _ (belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) hp),Y',
      add_assoc,Y.1.add_eq_right hi] at K
    rw [Xy,K,W,add_assoc,Y.1.add_eq_right rb]

#print axioms relativeKappa_add_principal
end
end LogicUnity.CrossRepo.DotWilkenBridgeRelativeKappaLast
