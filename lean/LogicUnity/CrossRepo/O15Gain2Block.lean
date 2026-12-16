import LogicUnity.CrossRepo.O15Gain2Layers

/-! Request dialogues that can be replayed below any extra frames.
The external request at 0 stays fixed; internal levels move by the stack length. -/
namespace LogicUnity.CrossRepo.O15Gain2
open O9Gain2 O10Gain2
open DeepRequests (Term Items Forest Body Cap)
open LogicUnity.Lanes.AstraA3 (Zone)

abbrev U := D → D
abbrev C := U → U

def wood (u : U) : S → U
  | .z => fun v => .lim (dy u v)
  | .s y => fun v => .lim fun n => dy (fun a => wood a y) u n v
  | .lim f => fun v => .lim fun n => wood u (f n) v
termination_by structural y => y

def bark (c : C) : S → C
  | .z => fun u v => .lim fun n => dy c u n v
  | .s y => fun u v => .lim fun n => dy (fun a => bark a y) c n u v
  | .lim f => fun u v => .lim fun n => bark c (f n) u v
termination_by structural y => y

def query (u : U) : D → U
  | .z => fun v => .ask fun x => wood u x v
  | .s y => fun v => .lim fun n => dy (fun a => query a y) u n v
  | .lim f => fun v => .lim fun n => query u (f n) v
  | .ask f => fun v => .ask fun x => query u (f x) v
termination_by structural y => y

def queryB (c : C) : D → C
  | .z => fun u v => .ask fun x => bark c x u v
  | .s y => fun u v => .lim fun n => dy (fun a => queryB a y) c n u v
  | .lim f => fun u v => .lim fun n => queryB c (f n) u v
  | .ask f => fun u v => .ask fun x => queryB c (f x) u v
termination_by structural y => y

def seed : U := fun v => send v .z
def mu : C := fun u v => query u v v
def nu (c : C) : C := fun u v => queryB c v u v
def inner : D := .lim fun n => dy nu mu n seed .z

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

private def Shift (k : Items) (j : Items → Items) := ∀ (i : Items) (fs : List Cap),
  Term.Move (frame i ++ fs) (some 0) (k.lift 1 fs.length) ((j i).lift 1 fs.length)

private inductive Thick : Items → D → Prop
  | nil : Thick .nil .z
  | leaf {k v} : Thick k v → Thick (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, Thick (f n) (v n)) → Thick k (.lim v)
  | ask {k f j} : Shift k j → (∀ {i x}, Presents i x → Thick (j i) (f x)) → Thick k (.ask f)
  | mv {k j v} : Shift k (fun _ => j) → Thick j v → Thick k v

private theorem Thick.own {k v} (h : Thick k v) : Own k v := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim m ih
  | @ask k f j m _ ih => exact .ask (j := j) (fun i => by simpa using m i []) ih
  | mv m _ ih => exact .mv (fun i => by simpa using m i []) ih

private theorem Thick.node {k v j y} (h : Thick k v) (u : Presents j y) :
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

private theorem Thick.req {k v j y} (h : Thick k v) (u : Thick j y) :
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

private def WA (l : Forest) (u : U) := ∀ {k v}, Thick k v → Thick (.unit k l) (u v)
private def BA (b : Body) (c : C) := ∀ {l u}, WA l u → WA (.mark l b) (c u)

private theorem WA.node {l u j y} (h : WA l u) (p : Presents j y) :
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

private theorem BA.node {b c j y} (h : BA b c) (p : Presents j y) :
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

private theorem WA.req {l u j y} (h : WA l u) (p : Thick j y) :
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

private theorem BA.req {b c j y} (h : BA b c) (p : Thick j y) :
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

private theorem seedOK : WA .nil seed := by
  intro k v a; unfold seed; rw [send]
  exact .ask (j := fun _ => .req 0 k k) (fun _ _ => .unit0) (fun _ => a.req a)

private theorem muOK : BA .nil mu := by
  intro l u d k v a
  refine .mv (j := .unit k (.req 0 l (k.lift 1 1))) ?_ (d.req a a)
  intro i fs; apply Term.Move.unit
  have m := Term.Move.mark0 (gs := frame i ++ fs) (F := ⟨some 0,k.lift 1 fs.length⟩)
    (own := some 0) (l := l.lift 1 fs.length)
  rw [show (frame i ++ fs).length = fs.length+1 by simp [frame],push] at m
  exact m

private theorem nuOK {b c} (h : BA b c) : BA (.copy b .nil) (nu c) := by
  intro l u d k v a
  refine .mv (j := .unit k (.mark l (.req 0 b (k.lift 1 1)))) ?_ (h.req a d a)
  intro i fs; apply Term.Move.unit; apply Term.Move.mark
  have m := Term.Move.copy (gs := frame i ++ fs) (F := ⟨some 0,k.lift 1 fs.length⟩)
    (own := some 0) (b := b.lift 1 fs.length)
  rw [show (frame i ++ fs).length = fs.length+1 by simp [frame],push] at m
  exact m

theorem innerOwn : Own DeepRequests.Checks.K' inner := by
  apply Thick.own
  exact .lim (.unit (.mark (.copyLeaf .nil .nil))) fun n =>
    rep (P := BA) (f := fun b => .copy b .nil) (g := nu) muOK (fun r => nuOK r) (2^n) seedOK .nil

theorem blockExact : BOCutSeries.gain 2 = mass (ht (O12Gain2.run inner .z)) :=
  blockEq.symm.trans (rootRank blockGood (action .nil innerOwn).2.tree)

#print axioms innerOwn
#print axioms blockExact
end LogicUnity.CrossRepo.O15Gain2
