import LogicUnity.CrossRepo.WideOuterHeadPhase
import LogicUnity.CrossRepo.RawStableCopy

/-! Outer copies translate the old body and the complete
typed tail together. Names belonging to the older histories
are below the copy cut and are not translated. -/
namespace LogicUnity.CrossRepo.WideOuterHeadTail

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even replica_length)
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideWarmRibbon (X_head)
open LogicUnity.CrossRepo.WideOuterHeadPhase

def Head.shift (H : Head) (e : ℕ) : Head where
  a := H.a+e
  s := H.s
  t := H.t
  g := H.g
  l := H.l
  p := H.p
  old := H.old.trans_le (Nat.le_add_right ..)
  firstOrder := H.firstOrder
  firstBelow := H.firstBelow.trans_le (Nat.le_add_right ..)
  leadOrder := H.leadOrder
  leadCut := H.leadCut
  leadBelow := H.leadBelow.trans_le (Nat.le_add_right ..)

theorem Head.shift_zero (H : Head) : H.shift 0=H := by cases H; rfl
theorem Head.shift_add (H : Head) (e d : ℕ) : (H.shift e).shift d=H.shift (e+d) := by
  cases H
  simp only [Head.shift,Nat.add_assoc]

theorem first_outer_shift {H : Head} {u j : ℕ} (ua : H.a≤u) (uj : u≤j) (e : ℕ) :
    mapRow (sh H.a e) (firstRow H.s H.t u j)=firstRow H.s H.t (u+e) (j+e) := by
  have A := H.firstOrder
  have B := H.firstBelow
  have small : ∀ {x},x<H.a→sh H.a e x=x := fun h=>if_pos h
  have big : ∀ {x},H.a≤x→sh H.a e x=x+e := fun h=>if_neg (not_lt.mpr h)
  simp only [firstRow,X_head,mapRow,List.map_cons,List.map_nil,small (show H.s<H.a by omega),
    small (show H.t<H.a by omega),small (show H.t+1<H.a by omega),big ua,big (ua.trans uj),
    big (show H.a≤j+1 by omega),show j+1+e=j+e+1 by omega]

theorem replicas_outer_shift (H : Head) {u j : ℕ} (ua : H.a≤u) (uj : u≤j) (e q : ℕ) :
    (replicas H.s H.t u j q).map (mapRow (sh H.a e))=
      replicas H.s H.t (u+e) (j+e) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [replicas,replicas,List.map_append,ih,List.map_singleton,first_outer_shift ua (by omega) e]
    rw [show j+q+e=j+e+q by omega]

theorem lead_outer_shift {H : Head} {j : ℕ} (aj : H.a≤j) (e : ℕ) :
    mapRow (sh H.a e) (lead H.g H.l H.p H.a j (j+1))=
      lead H.g H.l H.p (H.a+e) (j+e) (j+e+1) := by
  have A := H.leadOrder
  have B := H.leadCut
  have C := H.leadBelow
  have small : ∀ {x},x<H.a→sh H.a e x=x := fun h=>if_pos h
  have big : ∀ {x},H.a≤x→sh H.a e x=x+e := fun h=>if_neg (not_lt.mpr h)
  simp only [lead,mapRow,List.map_cons,List.map_nil,small (show H.g<H.a by omega),
    small (show H.l<H.a by omega),small (show H.l+1<H.a by omega),small C,big le_rfl,big aj,
    big (show H.a≤j+1 by omega),big (show H.a≤j+1+1 by omega),
    show j+1+e=j+e+1 by omega,show j+1+1+e=j+e+1+1 by omega]

theorem rows_shift (H : Head) {j : ℕ} (aj : H.a≤j) (e : ℕ) (x : Symbol) :
    (H.rows j x).map (mapRow (sh H.a e))=(H.shift e).rows (j+e) x := by
  cases x with
  | first =>
    simp only [Head.rows,List.map_singleton,first_outer_shift le_rfl aj,Head.shift]
  | capsule q =>
    simp only [Head.rows,List.map_append,List.map_cons,List.map_nil,
      first_outer_shift le_rfl aj,lead_outer_shift aj,Head.shift]
    rw [replicas_outer_shift H aj (by omega : j≤j+2),show j+2+e=j+e+2 by omega]

theorem tape_shift (H : Head) {j : ℕ} (aj : H.a≤j) (e : ℕ) (w : List Symbol) :
    (H.tape j w).map (mapRow (sh H.a e))=(H.shift e).tape (j+e) w := by
  induction w generalizing j with
  | nil => rfl
  | cons x w ih =>
    simp only [Head.tape,List.map_append,rows_shift H aj,ih (aj.trans (Nat.le_add_right ..))]
    rw [show j+x.width+e=j+e+x.width by omega]

theorem gate_append (H : Head) (P : Pat) (w z : List Symbol) :
    gate H P (w++z)=gate H (P++H.tape (P.length+1) w) z := by
  have e : width (w++z)=width w+width z := by simp [width]
  simp only [gate,tape_append,List.length_append,tape_length,List.append_assoc,e]
  rw [show P.length+1+width w=P.length+width w+1 by omega]
  rw [show P.length+(width w+width z)+1=P.length+width w+width z+1 by omega]

end LogicUnity.CrossRepo.WideOuterHeadTail
