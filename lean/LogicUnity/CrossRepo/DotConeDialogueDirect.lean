import LogicUnity.CrossRepo.DotConeDialogueExact
import LogicUnity.CrossRepo.DotConeDialogueReplay

/-! Direct two-class evaluator on scoped terms: the first class may use any scoped
first-class presentable input, not only embedded legacy terms. -/
namespace LogicUnity.CrossRepo.DotConeDialogueDirect
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueReplay (replayMove replayLim)
open O10Gain2 (S D dy ht rep hang request send)
open O15Gain2 (U C wood bark query queryB seed mu nu inner)

abbrev frame (i : Items) : List Cap := [⟨none,i⟩]
def scopedK : Items := .unit .nil (.mark .nil (.copy .nil (.node .nil .nil)))

inductive FullOwn : Items → D → Prop
  | nil : FullOwn .nil .z
  | leaf {k v} : FullOwn k v → FullOwn (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, FullOwn (f n) (v n)) → FullOwn k (.lim v)
  | ask {k} {f : S → D} {j : Items → Items} :
      (∀ i, Term.Move (frame i) (some 0) k (j i)) →
      (∀ {i x}, Presents i x → FullOwn (j i) (f x)) → FullOwn k (.ask f)
  | mv {k j v} : (∀ i, Term.Move (frame i) (some 0) k j) → FullOwn j v → FullOwn k v

private theorem onceLift {z : Zone} (t : Term z) (n : ℕ) : (t.lift 0 1).lift 1 n = t.lift 0 (n+1) := by
  induction t with
  | req c i k hi hk => simp [Term.lift,hi,hk,Nat.add_comm,Nat.add_left_comm]
  | _ => simp_all [Term.lift]

private theorem twice {z : Zone} (t : Term z) (n : ℕ) :
    (t.lift 0 2).lift 1 n = t.lift 0 (2+n) := by
  induction t with
  | req c i k hi hk => simp [Term.lift,hi,hk,←Nat.add_assoc]
  | _ => simp_all [Term.lift]

private theorem push {z : Zone} (t : Term z) (n : ℕ) :
    (t.lift 1 n).lift (n+1) 1 = (t.lift 1 1).lift 1 n := by
  induction t with
  | req c i k hi hk =>
    simp only [Term.lift,hi,hk]; congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

private theorem repLift {z : Zone} (n : ℕ) (f g : Term z → Term z)
    (h : ∀ i, (f i).lift 1 n = g (i.lift 1 n)) (m : ℕ) (t : Term z) :
    (Term.rep f m t).lift 1 n = Term.rep g m (t.lift 1 n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Term.rep_succ,h,ih,Term.rep_succ]

private theorem liftLim {z : Zone} {t : Term z} {f} (h : Term.Lim t f) (n : ℕ) :
    Term.Lim (t.lift 1 n) (fun j => (f j).lift 1 n) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit ih
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep ih
  | nodeLeaf i k =>
    simp only [repLift n (fun j => .node j k) (fun j => .node j (k.lift 1 n)) (fun _ => rfl)]
    exact .nodeLeaf ..
  | reqLeaf c i k =>
    simp only [repLift n (fun j => .req c j k) (fun j => .req (if c < 1 then c else c+n) j (k.lift 1 n)) (fun _ => rfl) _ i]
    exact .reqLeaf ..
  | unitLeaf i k =>
    simp only [repLift n (fun j => .unit j k) (fun j => .unit j (k.lift 1 n)) (fun _ => rfl)]
    exact .unitLeaf ..
  | markLeaf i k =>
    simp only [repLift n (fun j => .mark j k) (fun j => .mark j (k.lift 1 n)) (fun _ => rfl)]
    exact .markLeaf ..
  | copyLeaf i k =>
    simp only [repLift n (fun j => .copy j k) (fun j => .copy j (k.lift 1 n)) (fun _ => rfl)]
    exact .copyLeaf ..

def Shift (k : Items) (j : Items → Items) := ∀ (i : Items) (fs : List Cap),
  Term.Move (frame i ++ fs) (some 0) (k.lift 1 fs.length) ((j i).lift 1 fs.length)

inductive Thick : Items → D → Prop
  | nil : Thick .nil .z
  | leaf {k v} : Thick k v → Thick (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, Thick (f n) (v n)) → Thick k (.lim v)
  | ask {k f j} : Shift k j → (∀ {i x}, Presents i x → Thick (j i) (f x)) → Thick k (.ask f)
  | mv {k j v} : Shift k (fun _ => j) → Thick j v → Thick k v

theorem Thick.own {k v} (h : Thick k v) : FullOwn k v := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim m ih
  | @ask k f j m _ ih => exact .ask (j := j) (fun i => by simpa using m i []) ih
  | mv m _ ih => exact .mv (fun i => by simpa using m i []) ih

theorem Thick.node {k v j y} (h : Thick k v) (u : Presents j y) :
    Thick (.node k (j.lift 0 1)) (hang v y) := by
  induction u generalizing k v with
  | nil => rw [hang]; exact .leaf h
  | @leaf j y _ ih => rw [hang]; exact .lim (.nodeLeaf k (j.lift 0 1)) fun n => rep h (fun p => ih p) _
  | @move i j _ m _ ih =>
    refine .mv (j := .node k (j.lift 0 1)) ?_ (ih h)
    intro a fs; apply Term.Move.node
    have w := replayMove m (frame a ++ fs)
    simp [frame,onceLift] at w ⊢; exact w
  | lim l _ ih => rw [hang]; exact .lim (.node (replayLim l 1)) fun n => ih n h

theorem Thick.req {k v j y} (h : Thick k v) (u : Thick j y) :
    Thick (.req 0 k j) (request v y) := by
  induction u generalizing k v with
  | nil =>
    rw [request]
    refine .ask (j := fun i => .node k (i.lift 0 1)) ?_ (fun p => h.node p)
    intro i fs
    have a := Term.Move.reqLeaf (fs := frame i ++ fs) (own := some 0) (c := 0)
      (i := k.lift 1 fs.length) (by simp [frame])
    simp [frame,Term.X,Term.lift,onceLift] at a ⊢; exact a
  | @leaf j y _ ih => rw [request]; exact .lim (.reqLeaf 0 k j) fun n => rep h (fun p => ih p) _
  | mv m _ ih => exact .mv (fun i fs => .req (m i fs)) (ih h)
  | lim l _ ih => rw [request]; exact .lim (.req l) fun n => ih n h
  | @ask _ _ j m _ ih =>
    rw [request]; exact .ask (j := fun i => .req 0 k (j i)) (fun i fs => .req (m i fs)) (fun p => ih p h)

def WA (l : Forest) (u : U) := ∀ {k v}, Thick k v → Thick (.unit k l) (u v)
def BA (b : Body) (c : C) := ∀ {l u}, WA l u → WA (.mark l b) (c u)

theorem WA.node {l u j y} (h : WA l u) (p : Presents j y) :
    WA (.node l (j.lift 0 2)) (wood u y) := by
  induction p generalizing l u with
  | nil => intro k v a; rw [wood]; exact .lim (.unitLeaf k l) fun n => rep a (fun d => h d) _
  | @leaf j y _ ih =>
    intro k v a; rw [wood]; exact .lim (.unit (.nodeLeaf l (j.lift 0 2))) fun n =>
      rep (P := WA) (f := fun z => .node z (j.lift 0 2)) (g := fun z => wood z y) h (fun d => ih d) (2^n) a
  | @move _ j _ m _ ih =>
    intro k v a; refine .mv (j := .unit k (.node l (j.lift 0 2))) ?_ (ih h a)
    intro i fs; apply Term.Move.unit; apply Term.Move.node
    have w := replayMove m (frame i ++ fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)])
    rw [show (frame i ++ fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)]).length = 2+fs.length by
      simp [frame]; omega] at w
    simp only [twice]; exact w
  | lim m _ ih => intro k v a; rw [wood]; exact .lim (.unit (.node (replayLim m 2))) fun n => ih n h a

theorem BA.node {b c j y} (h : BA b c) (p : Presents j y) :
    BA (.node b (j.lift 0 2)) (bark c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d k v a; rw [bark]; exact .lim (.unit (.markLeaf l b)) fun n =>
      rep (P := WA) (f := fun z => .mark z b) (g := c) d (fun r => h r) (2^n) a
  | @leaf j y _ ih =>
    intro l u d k v a; rw [bark]; exact .lim (.unit (.mark (.nodeLeaf b (j.lift 0 2)))) fun n =>
      rep (P := BA) (f := fun z => .node z (j.lift 0 2)) (g := fun z => bark z y) h (fun r => ih r) (2^n) d a
  | @move _ j _ m _ ih =>
    intro l u d k v a; refine .mv (j := .unit k (.mark l (.node b (j.lift 0 2)))) ?_ (ih h d a)
    intro i fs; apply Term.Move.unit; apply Term.Move.mark; apply Term.Move.node
    have w := replayMove m (frame i ++ fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)])
    rw [show (frame i ++ fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)]).length = 2+fs.length by
      simp [frame]; omega] at w
    simp only [twice]; exact w
  | lim m _ ih => intro l u d k v a; rw [bark]; exact .lim (.unit (.mark (.node (replayLim m 2)))) fun n => ih n h d a

private abbrev stack (i k : Items) (fs : List Cap) :=
  frame i ++ fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)]

private theorem openReq {z : Zone} (_hz : z = .forest ∨ z = .body) (t : Term z)
    (i k : Items) (fs : List Cap) :
    Term.Move (stack i k fs) (some 0) (.req 0 (t.lift 1 fs.length) .nil)
      (Term.X none (t.lift 1 fs.length) ((i.lift 0 2).lift 1 fs.length)) := by
  have a := Term.Move.reqLeaf (fs := stack i k fs) (own := some 0) (c := 0)
    (i := t.lift 1 fs.length) (by simp [stack,frame])
  rw [twice,←show (stack i k fs).length = 2+fs.length by simp [stack,frame]; omega]
  exact a

private theorem shifted {j f} (m : Shift j f) (i k : Items) (fs : List Cap) :
    Term.Move (stack i k fs) (some 0) ((j.lift 1 1).lift 1 fs.length)
      (((f i).lift 1 1).lift 1 fs.length) := by
  have a := m i (fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)])
  rw [←List.append_assoc,List.length_append] at a
  have eq {z : Zone} (t : Term z) (n : ℕ) : (t.lift 1 1).lift 1 n = t.lift 1 (n+1) := by
    induction t with
    | req c i k hi hk => simp only [Term.lift,hi,hk]; congr 1; split_ifs <;> omega
    | _ => simp_all [Term.lift]
  rw [eq,eq]; exact a

theorem WA.req {l u j y} (h : WA l u) (p : Thick j y) :
    WA (.req 0 l (j.lift 1 1)) (query u y) := by
  induction p generalizing l u with
  | nil =>
    intro k v a; rw [query]
    exact .ask (j := fun i => .unit k (.node l (i.lift 0 2)))
      (fun i fs => .unit (openReq (.inl rfl) l i k fs)) (fun r => h.node r a)
  | @leaf j y _ ih =>
    intro k v a; rw [query]; exact .lim (.unit (.reqLeaf 0 l (j.lift 1 1))) fun n =>
      rep (P := WA) (f := fun z => .req 0 z (j.lift 1 1)) (g := fun z => query z y) h (fun d => ih d) (2^n) a
  | @mv _ j _ m _ ih =>
    intro k v a; exact .mv (j := .unit k (.req 0 l (j.lift 1 1)))
      (fun i fs => .unit (.req (shifted m i k fs))) (ih h a)
  | lim m _ ih =>
    intro k v a; rw [query]; exact .lim (.unit (.req (liftLim m 1))) fun n => ih n h a
  | @ask _ _ j m _ ih =>
    intro k v a; rw [query]; exact .ask (j := fun i => .unit k (.req 0 l ((j i).lift 1 1)))
      (fun i fs => .unit (.req (shifted m i k fs))) (fun p => ih p h a)

theorem BA.req {b c j y} (h : BA b c) (p : Thick j y) :
    BA (.req 0 b (j.lift 1 1)) (queryB c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d k v a; rw [queryB]
    exact .ask (j := fun i => .unit k (.mark l (.node b (i.lift 0 2))))
      (fun i fs => .unit (.mark (openReq (.inr rfl) b i k fs))) (fun r => h.node r d a)
  | @leaf j y _ ih =>
    intro l u d k v a; rw [queryB]; exact .lim (.unit (.mark (.reqLeaf 0 b (j.lift 1 1)))) fun n =>
      rep (P := BA) (f := fun z => .req 0 z (j.lift 1 1)) (g := fun z => queryB z y) h (fun r => ih r) (2^n) d a
  | @mv _ j _ m _ ih =>
    intro l u d k v a; exact .mv (j := .unit k (.mark l (.req 0 b (j.lift 1 1))))
      (fun i fs => .unit (.mark (.req (shifted m i k fs)))) (ih h d a)
  | lim m _ ih =>
    intro l u d k v a; rw [queryB]; exact .lim (.unit (.mark (.req (liftLim m 1)))) fun n => ih n h d a
  | @ask _ _ j m _ ih =>
    intro l u d k v a; rw [queryB]; exact .ask (j := fun i => .unit k (.mark l (.req 0 b ((j i).lift 1 1))))
      (fun i fs => .unit (.mark (.req (shifted m i k fs)))) (fun p => ih p h d a)

theorem seedOK : WA .nil seed := by
  intro k v a; unfold seed; rw [send]
  exact .ask (j := fun _ => .req 0 k k) (fun _ _ => .unit0) (fun _ => a.req a)

theorem muOK : BA .nil mu := by
  intro l u d k v a
  refine .mv (j := .unit k (.req 0 l (k.lift 1 1))) ?_ (d.req a a)
  intro i fs; apply Term.Move.unit
  have m := Term.Move.mark0 (gs := frame i ++ fs) (F := ⟨some 0,k.lift 1 fs.length⟩)
    (own := some 0) (l := l.lift 1 fs.length)
  rw [show (frame i ++ fs).length = fs.length+1 by simp [frame],push] at m
  exact m

theorem nuOK {b c} (h : BA b c) : BA (.copy b .nil) (nu c) := by
  intro l u d k v a
  refine .mv (j := .unit k (.mark l (.req 0 b (k.lift 1 1)))) ?_ (h.req a d a)
  intro i fs; apply Term.Move.unit; apply Term.Move.mark
  have m := Term.Move.copy (gs := frame i ++ fs) (F := ⟨some 0,k.lift 1 fs.length⟩)
    (own := some 0) (b := b.lift 1 fs.length)
  rw [show (frame i ++ fs).length = fs.length+1 by simp [frame],push] at m
  exact m

theorem innerThick : Thick scopedK inner := by
  exact .lim (.unit (.mark (.copyLeaf .nil .nil))) fun n =>
    rep (P := BA) (f := fun b => .copy b .nil) (g := nu) muOK (fun r => nuOK r) (2^n) seedOK .nil


theorem inner_fullOwn : FullOwn scopedK inner := innerThick.own

#print axioms Thick.node
#print axioms Thick.req
#print axioms WA.req
#print axioms BA.req
#print axioms inner_fullOwn

/-- Same replay interface as Thick, but the owner form of the current hanging
Items list is an input. A captured request can be run under a different owner
because its child uses the request's own form, not the surrounding form. -/
def FreeShift (k : Items) (j : Items → Items) := ∀ (i : Items) (fs : List Cap) (o),
  Term.Move (frame i ++ fs) o (k.lift 1 fs.length) ((j i).lift 1 fs.length)

inductive FreeThick : Items → D → Prop
  | nil : FreeThick .nil .z
  | leaf {k v} : FreeThick k v → FreeThick (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, FreeThick (f n) (v n)) → FreeThick k (.lim v)
  | ask {k f j} : FreeShift k j →
      (∀ {i x}, Presents i x → FreeThick (j i) (f x)) → FreeThick k (.ask f)
  | mv {k j v} : FreeShift k (fun _ => j) → FreeThick j v → FreeThick k v

theorem FreeThick.thick {k v} (a : FreeThick k v) : Thick k v := by
  induction a with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim e _ ih => exact .lim e ih
  | ask m _ ih => exact .ask (fun i fs => m i fs (some 0)) ih
  | mv m _ ih => exact .mv (fun i fs => m i fs (some 0)) ih

theorem FreeThick.node {k v j y} (h : FreeThick k v) (u : Presents j y) :
    FreeThick (.node k (j.lift 0 1)) (hang v y) := by
  induction u generalizing k v with
  | nil => rw [hang]; exact .leaf h
  | @leaf j y _ ih => rw [hang]; exact .lim (.nodeLeaf k (j.lift 0 1)) fun n => rep h (fun p => ih p) _
  | @move i j _ m _ ih =>
    refine .mv (j := .node k (j.lift 0 1)) ?_ (ih h)
    intro a fs o; apply Term.Move.node
    have w := replayMove m (frame a ++ fs)
    simp [frame,onceLift] at w ⊢; exact w
  | lim l _ ih => rw [hang]; exact .lim (.node (replayLim l 1)) fun n => ih n h

/-- The actual owner-neutral clause uses a Free left prefix but can copy an
arbitrary Thick right argument. Neither argument is collapsed to its height. -/
theorem FreeThick.req {k v j y} (h : FreeThick k v) (u : Thick j y) :
    FreeThick (.req 0 k j) (request v y) := by
  induction u generalizing k v with
  | nil =>
    rw [request]
    refine .ask (j := fun i => .node k (i.lift 0 1)) ?_ (fun p => h.node p)
    intro i fs o
    have a := Term.Move.reqLeaf (fs := frame i ++ fs) (own := o) (c := 0)
      (i := k.lift 1 fs.length) (by simp [frame])
    simp [frame,Term.X,Term.lift,onceLift] at a ⊢; exact a
  | @leaf j y _ ih => rw [request]; exact .lim (.reqLeaf 0 k j) fun n => rep h (fun p => ih p) _
  | mv m _ ih => exact .mv (fun i fs _ => .req (m i fs)) (ih h)
  | lim l _ ih => rw [request]; exact .lim (.req l) fun n => ih n h
  | @ask _ _ j m _ ih =>
    rw [request]; exact .ask (j := fun i => .req 0 k (j i)) (fun i fs _ => .req (m i fs)) (fun p => ih p h)

def copyDialog (c : C) : D → C
  | .z => nu c
  | .s y => fun u v => .lim fun n => dy (fun d => copyDialog d y) c n u v
  | .lim f => fun u v => .lim fun n => copyDialog c (f n) u v
  | .ask f => fun u v => .ask fun x => copyDialog c (f x) u v
termination_by structural y => y

private theorem shiftedFree {j f} (m : FreeShift j f) (i k : Items) (fs : List Cap) (o) :
    Term.Move (stack i k fs) o ((j.lift 1 1).lift 1 fs.length)
      (((f i).lift 1 1).lift 1 fs.length) := by
  have a := m i (fs ++ [(⟨some 0,k.lift 1 fs.length⟩ : Cap)]) o
  rw [←List.append_assoc,List.length_append] at a
  have eq {z : Zone} (t : Term z) (n : ℕ) : (t.lift 1 1).lift 1 n = t.lift 1 (n+1) := by
    induction t with
    | req c i k hi hk => simp only [Term.lift,hi,hk]; congr 1; split_ifs <;> omega
    | _ => simp_all [Term.lift]
  rw [eq,eq]; exact a

/-- Full two-class copy with a nonempty owner-neutral argument, including
arguments whose first move queries the exterior captured owner. -/
theorem BA.copyFree {b c j y} (h : BA b c) (p : FreeThick j y) :
    BA (.copy b (j.lift 1 1)) (copyDialog c y) := by
  induction p generalizing b c with
  | nil => exact nuOK h
  | @leaf j y _ ih =>
    intro l u w k v a; rw [copyDialog]
    exact .lim (.unit (.mark (.copyLeaf b (j.lift 1 1)))) fun n =>
      rep (P := BA) (f := fun z => .copy z (j.lift 1 1)) (g := fun d => copyDialog d y)
        h (fun r => ih r) (2^n) w a
  | lim e _ ih =>
    intro l u w k v a; rw [copyDialog]
    exact .lim (.unit (.mark (.deep (liftLim e 1)))) fun n => ih n h w a
  | @mv j j' y m _ ih =>
    intro l u w k v a
    exact .mv (j := .unit k (.mark l (.copy b (j'.lift 1 1))))
      (fun i fs => .unit (.mark (.deep (shiftedFree m i k fs _)))) (ih h w a)
  | @ask j f j' m _ ih =>
    intro l u w k v a; rw [copyDialog]
    exact .ask (j := fun i => .unit k (.mark l (.copy b ((j' i).lift 1 1))))
      (fun i fs => .unit (.mark (.deep (shiftedFree m i k fs _)))) (fun p => ih p h w a)

def pendingOne : U := fun v => copyDialog mu (request .z v) seed v

/-- The singleton pending forest is an exact higher operator on any represented
owner, not just a numeral or the empty owner. Its exposed copy argument is the
owner's actual forest, queried through cap zero. -/
theorem pendingOne_ok : WA .kf pendingOne := by
  intro k v a
  have w := (muOK.copyFree (FreeThick.req FreeThick.nil a)) seedOK a
  refine .mv (j := .unit k (.mark .nil (.copy .nil (.req 0 .nil (k.lift 1 1))))) ?_ w
  intro i fs
  apply Term.Move.unit
  have e := Term.Move.kf (gs := frame i ++ fs) (F := ⟨some 0,k.lift 1 fs.length⟩)
    (own := some 0)
  rw [show (frame i ++ fs).length = fs.length+1 by simp [frame],push] at e
  exact e

#print axioms FreeThick.req
#print axioms BA.copyFree
#print axioms pendingOne_ok


/-- A visible unit under a copy head sends an actual query to the copy's
own frame. It is not a query of the exterior zero frame until materialized.
This is the local-owner case at empty pending control, not the n+1 case. -/
def copyLocalZero (c : C) : C := fun u v => copyDialog c (request .z v) u v

theorem BA.copyLocalZero {b c} (h : BA b c) :
    BA (.copy b (.unit .nil .nil)) (copyLocalZero c) := by
  intro l u w k v a
  have out := (h.copyFree (FreeThick.req FreeThick.nil a)) w a
  let q := 1
  refine .mv (j := .unit k (.mark l (.copy b (.req q .nil .nil)))) ?_ ?_
  · intro i fs
    apply Term.Move.unit
    apply Term.Move.mark
    apply Term.Move.deep
    unfold q
    have e := Term.Move.unit0 (fs := stack i k fs) (own := some ((stack i k fs).length-1))
      (i := .nil)
    simpa [stack,frame,Term.lift,Term.X,Nat.add_comm] using e
  refine .mv (j := .unit k (.mark l (.copy b (.req 0 .nil (k.lift 1 1))))) ?_ out
  intro i fs
  apply Term.Move.unit
  apply Term.Move.mark
  apply Term.Move.deep
  let cs := stack i k fs
  have hc : fs.length+1 < cs.length := by simp [cs,frame]
  have elem : cs[fs.length+1]=(⟨some 0,k.lift 1 fs.length⟩ : Cap) := by
    change (frame i ++ fs ++ [⟨some 0,k.lift 1 fs.length⟩])[fs.length+1]=_
    rw [List.getElem_append_right (by simp [frame])]
    simp [frame]
  have move := Term.Move.reqLeaf (fs := cs) (own := some (cs.length-1)) (c:=fs.length+1)
    (i := (.nil : Items)) hc
  rw [elem,show cs.length-(fs.length+1)=1 by simp [cs,frame,Nat.add_comm]] at move
  change Term.Move cs (some (cs.length-1))
    ((Term.req q .nil .nil).lift 1 fs.length) ((Term.req 0 .nil (k.lift 1 1)).lift 1 fs.length)
  have eq : (k.lift 1 fs.length).lift (fs.length+1) 1 = (k.lift 1 1).lift 1 fs.length := push k _
  simpa [q,Term.lift,Term.X,eq,Nat.add_comm] using move

#print axioms BA.copyLocalZero

end LogicUnity.CrossRepo.DotConeDialogueDirect
