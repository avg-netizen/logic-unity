import LogicUnity.CrossRepo.DotConeOpenOwnerForest

namespace LogicUnity.CrossRepo.DotConeOpenOwner
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogueDirect (Thick frame)
open DotConeLocalDialogue (ScopedControl embedD L ext Shift Local External Free
  frame2 extra L_shift_plain3 L_old_double material0 material1 lift_extra liftLim)
open O10Gain2 (D S dy rep)

def queryF0 (u : CU) : ScopedControl → CU
  | .z => fun v => .askS fun x => woodS u x v
  | .s y => fun v => .lim fun n => dy (fun a => queryF0 a y) u n v
  | .lim f => fun v => .lim fun n => queryF0 u (f n) v
  | .askS f => fun v => .askS fun x => queryF0 u (f x) v
  | .askOwner r f => fun v => .askOwner r fun x => queryF0 u (f x) v
termination_by structural y => y

def queryF1 (u : CU) : ScopedControl → CU
  | .z => fun v => .askOwner 0 fun x => queryF0 u (embedD x) v
  | .s y => fun v => .lim fun n => dy (fun a => queryF1 a y) u n v
  | .lim f => fun v => .lim fun n => queryF1 u (f n) v
  | .askS f => fun v => .askS fun x => queryF1 u (f x) v
  | .askOwner r f => fun v => .askOwner r fun x => queryF1 u (f x) v
termination_by structural y => y

def queryB0 (c : CC) : ScopedControl → CC
  | .z => fun u v => .askS fun x => barkS c x u v
  | .s y => fun u v => .lim fun n => dy (fun a => queryB0 a y) c n u v
  | .lim f => fun u v => .lim fun n => queryB0 c (f n) u v
  | .askS f => fun u v => .askS fun x => queryB0 c (f x) u v
  | .askOwner r f => fun u v => .askOwner r fun x => queryB0 c (f x) u v
termination_by structural y => y

def queryB1 (c : CC) : ScopedControl → CC
  | .z => fun u v => .askOwner 0 fun x => queryB0 c (embedD x) u v
  | .s y => fun u v => .lim fun n => dy (fun a => queryB1 a y) c n u v
  | .lim f => fun u v => .lim fun n => queryB1 c (f n) u v
  | .askS f => fun u v => .askS fun x => queryB1 c (f x) u v
  | .askOwner r f => fun u v => .askOwner r fun x => queryB1 c (f x) u v
termination_by structural y => y

theorem OWA.reqExt {l u q y} (h : OWA l u) (p : OpenValue External q y) :
    OWA (.req 0 l (q.lift 2 1)) (queryF0 u y) := by
  induction p generalizing l u with
  | nil =>
    intro p v a
    rw [queryF0]
    refine .ask (a:=fun i=> .unit p (.node l (i.lift 0 3))) ?_ (fun r => h.node r a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    change Term.Move (extra k i p fs gs) _
      (L fs.length gs.length (.req 0 l .nil))
      (.node (L fs.length gs.length l) (L fs.length gs.length (i.lift 0 3)))
    rw [L_shift_plain3]
    exact material0 l i p fs gs _
  | @leaf j y _ ih =>
    intro p v a
    rw [queryF0]
    exact .lim (.unit (.reqLeaf 0 l (j.lift 2 1))) fun n =>
      rep (P := OWA) (f := fun z => .req 0 z (j.lift 2 1)) (g := fun z => queryF0 z y) h
        (fun d => ih d) (2^n) a
  | @mv _ q _ m _ ih =>
    intro p v a
    refine .mv (a:=.unit p (.req 0 l (q.lift 2 1))) ?_ (ih h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    exact .req (lift_extra (m k) i p fs gs _ rfl)
  | lim m _ ih =>
    intro p v a; rw [queryF0]
    exact .lim (.unit (.req (liftLim m 2 1))) fun n => ih n h a
  | @ask _ q f m _ ih =>
    intro p v a; rw [queryF0]
    refine .ask (a:=fun i=> .unit p (.req 0 l ((q i).lift 2 1))) ?_ (fun r => ih r h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    exact .req (lift_extra (m k) i p fs gs _ rfl)
  | @owner _ q f m _ ih =>
    intro p v a; rw [queryF0]
    refine .owner (a:=fun k=> .unit p (.req 0 l ((q k).lift 2 1))) ?_ (fun r => ih r h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    exact .req (lift_extra (m k) i p fs gs _ rfl)

theorem OBA.reqExt {b c q y} (h : OBA b c) (p : OpenValue External q y) :
    OBA (.req 0 b (q.lift 2 1)) (queryB0 c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p v a
    rw [queryB0]
    refine .ask (a:=fun i=> .unit p (.mark l (.node b (i.lift 0 3)))) ?_ (fun r => h.node r d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    change Term.Move (extra k i p fs gs) _
      (L fs.length gs.length (.req 0 b .nil))
      (.node (L fs.length gs.length b) (L fs.length gs.length (i.lift 0 3)))
    rw [L_shift_plain3]
    exact material0 b i p fs gs _
  | @leaf j y _ ih =>
    intro l u d p v a
    rw [queryB0]
    exact .lim (.unit (.mark (.reqLeaf 0 b (j.lift 2 1)))) fun n =>
      rep (P := OBA) (f := fun z => .req 0 z (j.lift 2 1)) (g := fun z => queryB0 z y) h
        (fun d => ih d) (2^n) d a
  | @mv _ q _ m _ ih =>
    intro l u d p v a
    refine .mv (a:=.unit p (.mark l (.req 0 b (q.lift 2 1)))) ?_ (ih h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    exact .req (lift_extra (m k) i p fs gs _ rfl)
  | lim m _ ih =>
    intro l u d p v a; rw [queryB0]
    exact .lim (.unit (.mark (.req (liftLim m 2 1)))) fun n => ih n h d a
  | @ask _ q f m _ ih =>
    intro l u d p v a; rw [queryB0]
    refine .ask (a:=fun i=> .unit p (.mark l (.req 0 b ((q i).lift 2 1)))) ?_ (fun r => ih r h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    exact .req (lift_extra (m k) i p fs gs _ rfl)
  | @owner _ q f m _ ih =>
    intro l u d p v a; rw [queryB0]
    refine .owner (a:=fun k=> .unit p (.mark l (.req 0 b ((q k).lift 2 1)))) ?_ (fun r => ih r h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    exact .req (lift_extra (m k) i p fs gs _ rfl)

theorem OWA.reqLoc {l u q y} (h : OWA l u) (p : OpenValue Local q y) :
    OWA (.req 1 l (q.lift 2 1)) (queryF1 u y) := by
  induction p generalizing l u with
  | nil =>
    intro p v a
    rw [queryF1]
    refine .owner (a:=fun k=> .unit p (.req 0 l (k.lift 1 2))) ?_ ?_
    · intro k i fs gs o e
      subst o
      apply Term.Move.unit
      exact material1 l i p fs gs _
    · intro k v hK
      have q := (h.reqExt (fromThick hK)) a
      rw [L_old_double] at q
      exact q
  | @leaf j y _ ih =>
    intro p v a
    rw [queryF1]
    exact .lim (.unit (.reqLeaf 1 l (j.lift 2 1))) fun n =>
      rep (P := OWA) (f := fun z => .req 1 z (j.lift 2 1)) (g := fun z => queryF1 z y) h
        (fun d => ih d) (2^n) a
  | @mv _ q _ m _ ih =>
    intro p v a
    refine .mv (a:=.unit p (.req 1 l (q.lift 2 1))) ?_ (ih h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]
  | lim m _ ih =>
    intro p v a; rw [queryF1]
    exact .lim (.unit (.req (liftLim m 2 1))) fun n => ih n h a
  | @ask _ q f m _ ih =>
    intro p v a; rw [queryF1]
    refine .ask (a:=fun i=> .unit p (.req 1 l ((q i).lift 2 1))) ?_ (fun r => ih r h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]
  | @owner _ q f m _ ih =>
    intro p v a; rw [queryF1]
    refine .owner (a:=fun k=> .unit p (.req 1 l ((q k).lift 2 1))) ?_ (fun r => ih r h a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]

theorem OBA.reqLoc {b c q y} (h : OBA b c) (p : OpenValue Local q y) :
    OBA (.req 1 b (q.lift 2 1)) (queryB1 c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p v a
    rw [queryB1]
    refine .owner (a:=fun k=> .unit p (.mark l (.req 0 b (k.lift 1 2)))) ?_ ?_
    · intro k i fs gs o e
      subst o
      apply Term.Move.unit
      apply Term.Move.mark
      exact material1 b i p fs gs _
    · intro k v hK
      have q := (h.reqExt (fromThick hK)) d a
      rw [L_old_double] at q
      exact q
  | @leaf j y _ ih =>
    intro l u d p v a
    rw [queryB1]
    exact .lim (.unit (.mark (.reqLeaf 1 b (j.lift 2 1)))) fun n =>
      rep (P := OBA) (f := fun z => .req 1 z (j.lift 2 1)) (g := fun z => queryB1 z y) h
        (fun d => ih d) (2^n) d a
  | @mv _ q _ m _ ih =>
    intro l u d p v a
    refine .mv (a:=.unit p (.mark l (.req 1 b (q.lift 2 1)))) ?_ (ih h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]
  | lim m _ ih =>
    intro l u d p v a; rw [queryB1]
    exact .lim (.unit (.mark (.req (liftLim m 2 1)))) fun n => ih n h d a
  | @ask _ q f m _ ih =>
    intro l u d p v a; rw [queryB1]
    refine .ask (a:=fun i=> .unit p (.mark l (.req 1 b ((q i).lift 2 1)))) ?_ (fun r => ih r h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]
  | @owner _ q f m _ ih =>
    intro l u d p v a; rw [queryB1]
    refine .owner (a:=fun k=> .unit p (.mark l (.req 1 b ((q k).lift 2 1)))) ?_ (fun r => ih r h d a)
    intro k i fs gs o e
    subst o
    apply Term.Move.unit
    apply Term.Move.mark
    apply Term.Move.req
    have e := lift_extra (m k) i p fs gs (some (fs.length+1)) rfl
    convert e using 1 <;> simp [L,extra,frame2,Nat.add_comm]

#print axioms OWA.reqLoc
#print axioms OBA.reqLoc
end LogicUnity.CrossRepo.DotConeOpenOwner
