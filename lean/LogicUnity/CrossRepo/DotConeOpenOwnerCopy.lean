import LogicUnity.CrossRepo.DotConeOpenOwnerQuery

namespace LogicUnity.CrossRepo.DotConeOpenOwner
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick BA)
open DotConeLocalDialogue (ScopedControl embedD readCopy L ext Shift Local External Free
  frame2 extra L_shift_new L_length L_shift_plain3 L_old_double material0 material1 lift_extra liftLim)
open O10Gain2 (D S dy rep)
open O15Gain2 (C)

def seedO : CU := fun d => request1 d d
def muO : CC := fun u d => queryF1 u d d
def nuO (c : CC) : CC := fun u d => queryB1 c d u d

def copyO (c : CC) : ScopedControl → CC
  | .z => nuO c
  | .s y => fun u d => .lim fun n => dy (fun a => copyO a y) c n u d
  | .lim f => fun u d => .lim fun n => copyO c (f n) u d
  | .askS f => fun u d => .askS fun s => copyO c (f s) u d
  | .askOwner r f => fun u d => .askOwner r fun x => copyO c (f x) u d
termination_by structural y => y

private theorem shift_current {z : Zone} (p : Term z) (m n : ℕ) :
    (L m n p).lift (2+m+n) 1 = L m n (p.lift 2 1) := by
  induction p with
  | req c i k hi hk =>
    simp only [L,Term.lift] at hi hk ⊢
    congr 1
    · split_ifs <;> omega
  | _ => simp_all [L,Term.lift]

theorem seedO_ok : OWA .nil (seedO) := by
  intro p w a
  refine .mv (a := .req 1 p p) ?_ (a.req1 a)
  intro k i fs gs o e; subst o
  simpa [L,Term.lift,Term.X,Nat.add_comm] using
    (Term.Move.unit0 (fs:=ext k i fs gs) (own:=some (fs.length+1)) (i := L fs.length gs.length p))

theorem muO_ok : OBA .nil (muO) := by
  intro l u d p w a
  refine .mv (a := .unit p (.req 1 l (p.lift 2 1))) ?_ (d.reqLoc a a)
  intro k i fs gs o e; subst o
  apply Term.Move.unit
  have m := Term.Move.mark0 (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
    (l:=L fs.length gs.length l)
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m

theorem nuO_ok {b c} (h : OBA b c) :
    OBA (.copy b .nil) (nuO c) := by
  intro l u d p w a
  refine .mv (a := .unit p (.mark l (.req 1 b (p.lift 2 1)))) ?_ (h.reqLoc a d a)
  intro k i fs gs o e; subst o
  apply Term.Move.unit; apply Term.Move.mark
  have m := Term.Move.copy (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
    (b:=L fs.length gs.length b)
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m

theorem OBA.copyOFree {b c j y} (h : OBA b c) (p : OpenValue Free j y) :
    OBA (.copy b (j.lift 2 1)) (copyO c y) := by
  induction p generalizing b c with
  | nil => exact nuO_ok h
  | @leaf j y _ ih =>
    intro l u w p d a; rw [copyO]
    exact .lim (.unit (.mark (.copyLeaf b (j.lift 2 1)))) fun n =>
      rep (P := OBA) (f := fun z => .copy z (j.lift 2 1)) (g := fun c => copyO c y)
        h (fun r => ih r) (2^n) w a
  | lim e _ ih =>
    intro l u w p d a; rw [copyO]
    exact .lim (.unit (.mark (.deep (liftLim e 2 1)))) fun n => ih n h w a
  | @mv j j' y m _ ih =>
    intro l u w p d a
    refine .mv (a := .unit p (.mark l (.copy b (j'.lift 2 1)))) ?_ (ih h w a)
    intro k i fs gs o e; subst o
    exact .unit (.mark (.deep (lift_extra (m k) i p fs gs _ trivial)))
  | @ask j j' f m _ ih =>
    intro l u w p d a; rw [copyO]
    refine .ask (a := fun i => .unit p (.mark l (.copy b ((j' i).lift 2 1)))) ?_
      (fun u' => ih u' h w a)
    intro k i fs gs o e; subst o
    exact .unit (.mark (.deep (lift_extra (m k) i p fs gs _ trivial)))

  | @owner j j' f m _ ih =>
    intro l u w p d a; rw [copyO]
    refine .owner (a := fun k => .unit p (.mark l (.copy b ((j' k).lift 2 1)))) ?_
      (fun u' => ih u' h w a)
    intro k i fs gs o e; subst o
    exact .unit (.mark (.deep (lift_extra (m k) i p fs gs _ trivial)))

def pendingO : CU := fun d =>
  copyO muO (request1 .z d) seedO d

theorem pendingO_ok : OWA .kf pendingO := by
  intro p d a
  have f : OpenValue Free (.req 1 .nil p) (request1 .z d) :=
    OpenValue.req1 .nil a
  have hmu : OBA .nil (muO) := muO_ok
  have w := (OBA.copyOFree hmu f) seedO_ok a
  refine .mv (a := .unit p (.mark .nil (.copy .nil (.req 1 .nil (p.lift 2 1))))) ?_ w
  intro k i fs gs o e; subst o
  apply Term.Move.unit
  have m := Term.Move.kf (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m


/-- The exact open singleton pendant under the active copy, for any represented
body and input owner. The pendant is genuinely nonempty (.kf). -/
theorem copyPendingOne {b c} (h : BA b c) :
    BA (.copy b (.unit .nil .kf)) (readCopy [] c (pendingO .z)) :=
  ((pendingO_ok (OpenValue.nil (W := Local))).replay).sound h

theorem copyPendingOnePositive {b c} (h : BA b c) :
    BA (.copy b (.node (.unit .nil .kf) .nil)) (readCopy [] c (.s (pendingO .z))) :=
  (Replay.leaf ((pendingO_ok (OpenValue.nil (W := Local))).replay)).sound h

def pendingTwo : O15Gain2.U := readCopy [] O15Gain2.mu (pendingO .z) DotConeDialogueDirect.pendingOne

theorem pendingTwo_ok : DotConeDialogueDirect.WA (.donors 0) pendingTwo := by
  intro k v a
  have h := (copyPendingOne DotConeDialogueDirect.muOK) DotConeDialogueDirect.pendingOne_ok a
  refine .mv (j:=.unit k (.mark .kf (.copy .nil (.unit .nil .kf)))) ?_ h
  intro i fs
  exact .unit (.donors 0)

#print axioms pendingTwo_ok
#print axioms copyPendingOnePositive
#print axioms pendingO_ok
#print axioms copyPendingOne
end LogicUnity.CrossRepo.DotConeOpenOwner
