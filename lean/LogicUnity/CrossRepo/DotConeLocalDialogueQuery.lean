
import LogicUnity.CrossRepo.DotConeLocalDialogueForest

namespace LogicUnity.CrossRepo.DotConeLocalDialogue
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick)
open O10Gain2 (S D dy rep)
open O15Gain2 (U C wood bark query queryB)

def queryLocal (v : D) (u : U) : D → U
  | .z => query u v
  | .s y => fun d => .lim fun n => dy (fun a => queryLocal v a y) u n d
  | .lim f => fun d => .lim fun n => queryLocal v u (f n) d
  | .ask f => fun d => .ask fun x => queryLocal v u (f x) d
termination_by structural y => y

def queryBLocal (v : D) (c : C) : D → C
  | .z => queryB c v
  | .s y => fun u d => .lim fun n => dy (fun a => queryBLocal v a y) c n u d
  | .lim f => fun u d => .lim fun n => queryBLocal v c (f n) u d
  | .ask f => fun u d => .ask fun x => queryBLocal v c (f x) u d
termination_by structural y => y

theorem WA.reqExt {k l u q y} (h : WA k l u) (p : Value k External q y) :
    WA k (.req 0 l (q.lift 2 1)) (query u y) := by
  induction p generalizing l u with
  | nil =>
    intro p v a; rw [query]
    exact .ask (a := fun i => .unit p (.node l (i.lift 0 3)))
      (fun i fs gs o e => by
        subst o
        apply Term.Move.unit
        change Term.Move (extra k i p fs gs) _
          (L fs.length gs.length (.req 0 l .nil)) (L fs.length gs.length (.node l (i.lift 0 3)))
        change Term.Move (extra k i p fs gs) _
          (L fs.length gs.length (.req 0 l .nil)) (.node (L fs.length gs.length l) (L fs.length gs.length (i.lift 0 3)))
        rw [L_shift_plain3]
        exact material0 (k:=k) l i p fs gs (some (fs.length+1)))
      (fun r => h.node r a)
  | @leaf j y _ ih =>
    intro p v a; rw [query]
    exact .lim (.unit (.reqLeaf 0 l (j.lift 2 1))) fun n =>
      rep (P := WA k) (f := fun z => .req 0 z (j.lift 2 1)) (g := fun z => query z y) h
        (fun d => ih d) (2^n) a
  | @mv _ j _ m _ ih =>
    intro p v a; exact .mv (a := .unit p (.req 0 l (j.lift 2 1)))
      (fun i fs gs o e => by subst o; exact .unit (.req (lift_extra m i p fs gs _ rfl))) (ih h a)
  | lim m _ ih =>
    intro p v a; rw [query]; exact .lim (.unit (.req (liftLim m 2 1))) fun n => ih n h a
  | @ask _ _ j m _ ih =>
    intro p v a; rw [query]
    exact .ask (a := fun i => .unit p (.req 0 l ((j i).lift 2 1)))
      (fun i fs gs o e => by subst o; exact .unit (.req (lift_extra m i p fs gs _ rfl)))
      (fun r => ih r h a)

theorem BA.reqExt {k b c q y} (h : BA k b c) (p : Value k External q y) :
    BA k (.req 0 b (q.lift 2 1)) (queryB c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p v a; rw [queryB]
    exact .ask (a := fun i => .unit p (.mark l (.node b (i.lift 0 3))))
      (fun i fs gs o e => by
        subst o
        apply Term.Move.unit
        apply Term.Move.mark
        change Term.Move (extra k i p fs gs) _
          (L fs.length gs.length (.req 0 b .nil)) (L fs.length gs.length (.node b (i.lift 0 3)))
        change Term.Move (extra k i p fs gs) _
          (L fs.length gs.length (.req 0 b .nil)) (.node (L fs.length gs.length b) (L fs.length gs.length (i.lift 0 3)))
        rw [L_shift_plain3]
        exact material0 (k:=k) b i p fs gs (some (fs.length+1)))
      (fun r => h.node r d a)
  | @leaf j y _ ih =>
    intro l u d p v a; rw [queryB]
    exact .lim (.unit (.mark (.reqLeaf 0 b (j.lift 2 1)))) fun n =>
      rep (P := BA k) (f := fun z => .req 0 z (j.lift 2 1)) (g := fun z => queryB z y) h
        (fun d => ih d) (2^n) d a
  | @mv _ j _ m _ ih =>
    intro l u d p v a; exact .mv (a := .unit p (.mark l (.req 0 b (j.lift 2 1))))
      (fun i fs gs o e => by subst o; exact .unit (.mark (.req (lift_extra m i p fs gs _ rfl)))) (ih h d a)
  | lim m _ ih =>
    intro l u d p v a; rw [queryB]
    exact .lim (.unit (.mark (.req (liftLim m 2 1)))) fun n => ih n h d a
  | @ask _ _ j m _ ih =>
    intro l u d p v a; rw [queryB]
    exact .ask (a := fun i => .unit p (.mark l (.req 0 b ((j i).lift 2 1))))
      (fun i fs gs o e => by subst o; exact .unit (.mark (.req (lift_extra m i p fs gs _ rfl))))
      (fun r => ih r h d a)


theorem WA.reqLoc {k l u q y v} (K : Thick k v) (h : WA k l u) (p : Value k Local q y) :
    WA k (.req 1 l (q.lift 2 1)) (queryLocal v u y) := by
  induction p generalizing l u with
  | nil =>
    intro p w a; rw [queryLocal]
    have q := (h.reqExt (old_into K)) a
    rw [L_old_double] at q
    exact .mv (a := .unit p (.req 0 l (k.lift 1 2)))
      (fun i fs gs o e => by subst o; exact .unit (material1 l i p fs gs _)) q
  | @leaf j y _ ih =>
    intro p w a; rw [queryLocal]
    exact .lim (.unit (.reqLeaf 1 l (j.lift 2 1))) fun n =>
      rep (P := WA k) (f := fun z => .req 1 z (j.lift 2 1)) (g := fun z => queryLocal v z y) h
        (fun d => ih d) (2^n) a
  | @mv _ j _ m _ ih =>
    intro p w a; exact .mv (a := .unit p (.req 1 l (j.lift 2 1)))
      (fun i fs gs o e => by subst o; exact .unit (.req (by
        have e := lift_extra m i p fs gs (some (fs.length+1)) rfl
        convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]))) (ih h a)
  | lim m _ ih =>
    intro p w a; rw [queryLocal]; exact .lim (.unit (.req (liftLim m 2 1))) fun n => ih n h a
  | @ask _ _ j m _ ih =>
    intro p w a; rw [queryLocal]
    exact .ask (a := fun i => .unit p (.req 1 l ((j i).lift 2 1)))
      (fun i fs gs o e => by subst o; exact .unit (.req (by
        have e := lift_extra m i p fs gs (some (fs.length+1)) rfl
        convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm])))
      (fun r => ih r h a)


theorem BA.reqLoc {k b c q y v} (K : Thick k v) (h : BA k b c) (p : Value k Local q y) :
    BA k (.req 1 b (q.lift 2 1)) (queryBLocal v c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p w a; rw [queryBLocal]
    have q := (h.reqExt (old_into K)) d a
    rw [L_old_double] at q
    exact .mv (a := .unit p (.mark l (.req 0 b (k.lift 1 2))))
      (fun i fs gs o e => by subst o; exact .unit (.mark (material1 b i p fs gs _))) q
  | @leaf j y _ ih =>
    intro l u d p w a; rw [queryBLocal]
    exact .lim (.unit (.mark (.reqLeaf 1 b (j.lift 2 1)))) fun n =>
      rep (P := BA k) (f := fun z => .req 1 z (j.lift 2 1)) (g := fun z => queryBLocal v z y) h
        (fun d => ih d) (2^n) d a
  | @mv _ j _ m _ ih =>
    intro l u d p w a; exact .mv (a := .unit p (.mark l (.req 1 b (j.lift 2 1))))
      (fun i fs gs o e => by subst o; exact .unit (.mark (.req (by
        have e := lift_extra m i p fs gs (some (fs.length+1)) rfl
        convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm])))) (ih h d a)
  | lim m _ ih =>
    intro l u d p w a; rw [queryBLocal]
    exact .lim (.unit (.mark (.req (liftLim m 2 1)))) fun n => ih n h d a
  | @ask _ _ j m _ ih =>
    intro l u d p w a; rw [queryBLocal]
    exact .ask (a := fun i => .unit p (.mark l (.req 1 b ((j i).lift 2 1))))
      (fun i fs gs o e => by subst o; exact .unit (.mark (.req (by
        have e := lift_extra m i p fs gs (some (fs.length+1)) rfl
        convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]))))
      (fun r => ih r h d a)


#print axioms WA.reqLoc
#print axioms BA.reqLoc
end LogicUnity.CrossRepo.DotConeLocalDialogue
