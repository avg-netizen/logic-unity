import LogicUnity.CrossRepo.DotWilkenBridgeNativeEndpointCell

namespace LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd
open Ordinal OriginalProblems.Patterns
open Wilken2021 (IsAddPrincipal)
open scoped Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 850000

def relativeWallIndex (a x : O) : O := relLh a (relKappa a x)

theorem relativeWall_lt_base {a x : O} (E : (ω:O)^a=a) (X : x<a) :
    relativeWallIndex a x=x := by
  obtain ⟨_,K,W,_⟩ := relKappa_of_lt_rho (addIndec_of_eps E) X
  unfold relativeWallIndex
  rw [K,relLh_eq_of_isLh W]

theorem relativeWall_add_subbase {a x r : O} (E : (ω:O)^a=a) (X : x<nextEps a)
    (R : r<a) : relativeWallIndex a (x+r)=relativeWallIndex a x+r := by
  rcases eq_zero_or_pos r with rfl|R0
  · simp
  have A := addIndec_of_eps E
  obtain ⟨h,b⟩ := has_below_nextEps A (nextEps_spec a) X
  obtain ⟨_,K,_,W,_⟩ := relKappa_cell_interior A h b r R0 R
  unfold relativeWallIndex
  rw [K,relLh_eq_of_isLh W]

theorem relativeWall_add_base {a x : O} (E : (ω:O)^a=a) (X : x<nextEps a) :
    relativeWallIndex a (x+a)=relativeWallIndex a x+a := by
  have A := addIndec_of_eps E
  obtain ⟨h,b⟩ := has_below_nextEps A (nextEps_spec a) X
  obtain ⟨_,K,_,W,_⟩ := relKappa_cell_endpoint A h b
  unfold relativeWallIndex
  rw [K,relLh_eq_of_isLh W]

theorem relativeWall_principal_grid {a b : O} (E : (ω:O)^a=a)
    (X : a*(ω:O)^b<nextEps a) :
    relativeWallIndex a (a*(ω:O)^b)=a*(ω:O)^b+relativeWallIndex a b := by
  have A := addIndec_of_eps E
  have H := belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) X
  unfold relativeWallIndex
  rw [rel_second_recurrence A H,relKappa_mul_opow_eq A _ H]

/-- Below its first epsilon, the native relative wall evaluator
takes an ordinal sum with a positive principal tail to the sum
of the two indexed wall values. The proof uses real relative
cell endpoints and shifted power cells, not an arithmetic law
assumed of the native row relations. -/
theorem relativeWall_add_principal {a x y : O} (E : (ω:O)^a=a)
    (Y : IsAddPrincipal y) (B : x+y<nextEps a) :
    relativeWallIndex a (x+y)=relativeWallIndex a x+relativeWallIndex a y := by
  have A := addIndec_of_eps E
  let q := x/a
  let r := x%a
  let z := a*q
  have X : z+r=x := div_add_mod x a
  have Xc : x<nextEps a := le_self_add.trans_lt B
  have Zc : z<nextEps a := (le_self_add.trans_eq X).trans_lt Xc
  have Rc : r<a := Ordinal.mod_lt x A.pos.ne'
  have W : relativeWallIndex a x=relativeWallIndex a z+r := by
    rw [←X]; exact relativeWall_add_subbase E Zc Rc
  have yc : y<nextEps a := le_add_self.trans_lt B
  rcases lt_trichotomy y a with lo|eq|hi
  · have yz : r+y<a := A.2 r y Rc lo
    rw [W,relativeWall_lt_base E lo,add_assoc]
    conv_lhs => rw [←X,add_assoc]
    exact relativeWall_add_subbase E Zc yz
  · subst y
    have fa := relativeWall_add_base (x:=0) E (zero_lt_one.trans (admissible_epsilon
      (nextEps_isEps a)).1)
    rw [relativeWall_lt_base E A.pos,zero_add] at fa
    exact (relativeWall_add_base E Xc).trans (by rw [fa])
  · obtain ⟨g,G⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 Y.1).resolve_left Y.2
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
    obtain ⟨hy,by'⟩ := has_below_nextEps A (nextEps_spec a) hp
    have K := (relLh_mul_add_opow_shift A b0 hz bz hy by').1
    change relativeWallIndex a (a*(q+(ω:O)^b))=
      relKappa a (a*(q+1))+relativeWallIndex a (a*(ω:O)^b) at K
    have S := (relKappa_cell_endpoint A hz bz).2.1
    change relKappa a (z+a)=relativeWallIndex a z+a at S
    have F : a*(q+1)=z+a := mul_add_one _ _
    rw [F,S,Y'] at K
    have reach := relativeWall_principal_grid E hp
    rw [Y'] at reach
    have ay : a<relativeWallIndex a y := hi.trans_le (le_self_add.trans_eq reach.symm)
    have rp : r<relativeWallIndex a y := Rc.trans ay
    rw [Xy,K,W,add_assoc,add_assoc]
    congr 1
    rw [reach,←add_assoc a y _,←add_assoc r y _,Y.1.add_eq_right hi,Y.1.add_eq_right rb]

theorem relativeWall_add {a x y : O} (E : (ω:O)^a=a) (B : x+y<nextEps a) :
    relativeWallIndex a (x+y)=relativeWallIndex a x+relativeWallIndex a y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases eq_zero_or_pos y with rfl|Y
    · simp [relativeWallIndex,relKappa_zero,relLh_zero (addIndec_of_eps E).pos]
    obtain ⟨z,b,F,_⟩ := RnCarlsonRecurrence.exists_add_opow_last y Y
    let p : O := ω^b
    have pp : IsAddPrincipal p := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
    have G : z+p=y := F.symm
    have zs : z<y := (lt_add_of_pos_right _ (opow_pos b omega0_pos)).trans_eq G
    have Xz : x+z<nextEps a := (add_lt_add_iff_left _).2 zs |>.trans B
    have yz : z+p<nextEps a := G.trans_lt (le_add_self.trans_lt B)
    have Xp : (x+z)+p<nextEps a := by rw [add_assoc,G]; exact B
    rw [←G] at B ⊢
    rw [←add_assoc,relativeWall_add_principal E pp Xp,
      ih _ zs Xz,relativeWall_add_principal E pp yz,add_assoc]

#print axioms relativeWall_add
#print axioms relativeWall_principal_grid
#print axioms relativeWall_add_principal
end
end LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd
