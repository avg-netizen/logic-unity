
import LogicUnity.CrossRepo.DotConeLocalDialogueQuery

namespace LogicUnity.CrossRepo.DotConeLocalDialogue
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick)
open O10Gain2 (S D dy rep)
open O15Gain2 (U C wood bark query queryB)

def seedAt (v : D) : U := fun d => requestLocal v d d
def muAt (v : D) : C := fun u d => queryLocal v u d d
def nuAt (v : D) (c : C) : C := fun u d => queryBLocal v c d u d

def copyAt (v : D) (c : C) : D → C
  | .z => nuAt v c
  | .s y => fun u d => .lim fun n => dy (fun a => copyAt v a y) c n u d
  | .lim f => fun u d => .lim fun n => copyAt v c (f n) u d
  | .ask f => fun u d => .ask fun s => copyAt v c (f s) u d
termination_by structural y => y

private theorem shift_current {z : Zone} (p : Term z) (m n : ℕ) :
    (L m n p).lift (2+m+n) 1 = L m n (p.lift 2 1) := by
  induction p with
  | req c i k hi hk =>
    simp only [L,Term.lift] at hi hk ⊢
    congr 1
    · split_ifs <;> omega
  | _ => simp_all [L,Term.lift]

theorem seedAt_ok {k v} (K : Thick k v) : WA k .nil (seedAt v) := by
  intro p w a
  refine .mv (a := .req 1 p p) ?_ (a.reqLocal K a)
  intro i fs gs o e; subst o
  simpa [L,Term.lift,Term.X,Nat.add_comm] using
    (Term.Move.unit0 (fs:=ext k i fs gs) (own:=some (fs.length+1)) (i := L fs.length gs.length p))

theorem muAt_ok {k v} (K : Thick k v) : BA k .nil (muAt v) := by
  intro l u d p w a
  refine .mv (a := .unit p (.req 1 l (p.lift 2 1))) ?_ (d.reqLoc K a a)
  intro i fs gs o e; subst o
  apply Term.Move.unit
  have m := Term.Move.mark0 (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
    (l:=L fs.length gs.length l)
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m

theorem nuAt_ok {k v b c} (K : Thick k v) (h : BA k b c) :
    BA k (.copy b .nil) (nuAt v c) := by
  intro l u d p w a
  refine .mv (a := .unit p (.mark l (.req 1 b (p.lift 2 1)))) ?_ (h.reqLoc K a d a)
  intro i fs gs o e; subst o
  apply Term.Move.unit; apply Term.Move.mark
  have m := Term.Move.copy (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
    (b:=L fs.length gs.length b)
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m

theorem BA.copyAtFree {k v b c j y} (K : Thick k v) (h : BA k b c) (p : Value k Free j y) :
    BA k (.copy b (j.lift 2 1)) (copyAt v c y) := by
  induction p generalizing b c with
  | nil => exact nuAt_ok K h
  | @leaf j y _ ih =>
    intro l u w p d a; rw [copyAt]
    exact .lim (.unit (.mark (.copyLeaf b (j.lift 2 1)))) fun n =>
      rep (P := BA k) (f := fun z => .copy z (j.lift 2 1)) (g := fun c => copyAt v c y)
        h (fun r => ih r) (2^n) w a
  | lim e _ ih =>
    intro l u w p d a; rw [copyAt]
    exact .lim (.unit (.mark (.deep (liftLim e 2 1)))) fun n => ih n h w a
  | @mv j j' y m _ ih =>
    intro l u w p d a
    refine .mv (a := .unit p (.mark l (.copy b (j'.lift 2 1)))) ?_ (ih h w a)
    intro i fs gs o e; subst o
    exact .unit (.mark (.deep (lift_extra m i p fs gs _ trivial)))
  | @ask j f j' m _ ih =>
    intro l u w p d a; rw [copyAt]
    refine .ask (a := fun i => .unit p (.mark l (.copy b ((j' i).lift 2 1)))) ?_
      (fun u' => ih u' h w a)
    intro i fs gs o e; subst o
    exact .unit (.mark (.deep (lift_extra m i p fs gs _ trivial)))

def pendingAt (v : D) : U := fun d =>
  copyAt v (muAt v) (requestLocal v .z d) (seedAt v) d

theorem pendingAt_ok {k v} (K : Thick k v) : WA k .kf (pendingAt v) := by
  intro p d a
  have f : Value k Free (.req 1 .nil p) (requestLocal v .z d) :=
    Value.reqLocal K .nil a
  have hmu : BA k .nil (muAt v) := muAt_ok K
  have w := (BA.copyAtFree K hmu f) (seedAt_ok K) a
  refine .mv (a := .unit p (.mark .nil (.copy .nil (.req 1 .nil (p.lift 2 1))))) ?_ w
  intro i fs gs o e; subst o
  apply Term.Move.unit
  have m := Term.Move.kf (gs:=ext k i fs gs) (F:=frame2 fs gs p) (own:=some (fs.length+1))
  rw [L_length,shift_current] at m
  simpa [L,Term.lift,Term.X,frame2,Nat.add_comm] using m


/-- The active frame is bound at the actual application of the head.
The head over a local request agrees with the empty inner unit head,
after its administrative unit-elimination call. -/
theorem copyLocalRequest {b c} (h : DotConeDialogueDirect.BA b c) :
    DotConeDialogueDirect.BA (.copy b (.req 1 .nil .nil))
      (DotConeDialogueDirect.copyLocalZero c) := by
  intro l u w k v a
  have T := (DotConeDialogueDirect.BA.copyFree h
    (DotConeDialogueDirect.FreeThick.req DotConeDialogueDirect.FreeThick.nil a)) w a
  refine .mv (j := .unit k (.mark l (.copy b (.req 0 .nil (k.lift 1 1))))) ?_ T
  intro i fs
  apply Term.Move.unit; apply Term.Move.mark; apply Term.Move.deep
  -- The query's actual result is independent of the owner form in which the request hangs.
  have ix : fs.length+1<(ext k i fs []).length := by rw [L_length];simp;omega
  have key := local_entry k i fs []
  have e := Term.Move.reqLeaf (fs:=ext k i fs []) (own:=some ((ext k i fs []).length-1))
    (c:=fs.length+1) (i := (.nil : Items)) ix
  rw [key,L_length,show 2+fs.length+([] : List Cap).length-(fs.length+1)=1 by simp;omega] at e
  have lift : (k.lift 1 fs.length).lift (fs.length+1) 1 = (k.lift 1 1).lift 1 fs.length := by
    have a := advance_lift k fs.length 0
    have b := L_shift_old k fs.length 0
    simpa [L] using a.trans b.symm
  simpa [ext,frame,Term.X,Term.lift,lift,Nat.add_comm] using e

def dynamicLocal (c : C) : C := fun u v =>
    .lim fun n => dy DotConeDialogueDirect.copyLocalZero c n u v

/-- Exact positive-limit clause on a concrete local-owner control. Each
newly repeated head sees its own owner, not the owner of the initial head. -/
theorem copyLocalPositive {b c} (h : DotConeDialogueDirect.BA b c) :
    DotConeDialogueDirect.BA (.copy b (.node (.req 1 .nil .nil) .nil)) (dynamicLocal c) := by
  intro l u w k v a
  exact .lim (.unit (.mark (.copyLeaf b (.req 1 .nil .nil)))) fun n =>
    rep (P := DotConeDialogueDirect.BA) (f := fun z => .copy z (.req 1 .nil .nil))
      (g := DotConeDialogueDirect.copyLocalZero) h (fun t => copyLocalRequest t) (2^n) w a

def frozenLocal (c : C) : C := fun u v =>
  DotConeDialogueDirect.copyDialog c (.s (O10Gain2.request .z v)) u v

inductive View where
  | stop | zero | succ (inner : View) | lim (inner : View) | ask (inner : View)
  deriving DecidableEq
def inspect (k : ℕ) (branch : ℕ) (probe : S) (t : D) : View :=
  match k with
  | 0 => .stop
  | k+1 => match t with
    | .z => .zero
    | .s y => .succ (inspect k branch probe y)
    | .lim f => .lim (inspect k branch probe (f branch))
    | .ask f => .ask (inspect k branch probe (f probe))

-- A proof will be added only once the concrete syntactic observation is verified.
#print axioms copyLocalPositive

end LogicUnity.CrossRepo.DotConeLocalDialogue
