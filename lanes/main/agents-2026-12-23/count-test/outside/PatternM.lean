import Pattern

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**An insertion keeps the laws, for structures of a model.** M is a model of ACA₀ with all true arithmetic. A structure N on the numbers of M is given by sets of M
(`DnS N`). `cut N b` is the part of N on the points x with [x] < b and the lists below b; it is a number (`cut_code`). For parts, `ins_true` is a sentence
about numbers and is moved to M (`ins_code`). Every fact of `Ins N Q` appears in `Ins (cut N b) Q` for all large b (`Lim`), and so the laws pass to N. -/
namespace QiOutside

open Pat

open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str}

/-! ### 1. The operations are computable -/

instance : Arf₁ sgl := arf₁ (Primrec.encode.comp (Primrec.list_cons.comp .id (.const []))).to_comp
instance : Arf₂ Nat.pair := arf₂ (Primrec₂.natPair).to_comp
instance : Ari₂ me := ari₂ (R := me) (PrimrecPred.computablePred
  (LogicUnity.CoreTwo.memL Primrec.fst (L_prim.comp Primrec.snd)))
instance (i : ℕ) : Arf₁ fun c => gt c i := arf₁ ((Primrec.list_getD 0).comp L_prim (.const i)).to_comp

noncomputable instance : Ops (Num M) := ⟨below, sf₁ M ln, sf₂ M gt, sf₁ M sgl, sf₂ M Nat.pair, sr₂ M me, fun i => sf₁ M fun c => gt c i⟩

/-- The structure with the number D: five lists. -/
def ofc {α : Type} [o : Ops α] (D : α) : Sr α where
  E x := o.mem x (o.cp 0 D)
  lt x y := o.mem (o.pr x y) (o.cp 1 D)
  R1 x y := o.mem (o.pr x y) (o.cp 2 D)
  R2 x y := o.mem (o.pr x y) (o.cp 3 D)
  G x := o.mem x (o.cp 4 D)

/-! The structures as conjunctions, since `transfer` reads formulas. -/
section conj
variable {α : Type} [o : Ops α]

def cLin (S : Sr α) : Prop := (∀ x y, S.lt x y → S.E x ∧ S.E y) ∧ (∀ x, ¬ S.lt x x) ∧ (∀ x y z, S.lt x y → S.lt y z → S.lt x z) ∧
  ∀ x y, S.E x → S.E y → x = y ∨ S.lt x y ∨ S.lt y x
def cLw (S : Sr α) : Prop := (∀ x l, S.R1 x l → S.E x ∧ PT S l ∧ LL S.lt (o.sg x) l) ∧ (∀ x y, S.R2 x y → S.E x ∧ S.E y ∧ S.lt x y) ∧
  (∀ x l t, S.R1 x t → PT S l → LL S.lt (o.sg x) l → LE S.lt l t → S.R1 x l) ∧ (∀ x y, S.R2 x y → S.R1 x (o.sg y)) ∧
  (∀ x y l, S.R1 x (o.sg y) → S.R1 y l → S.R1 x l) ∧ (∀ x y z, S.R2 x y → S.R2 y z → S.R2 x z) ∧
  ∀ x y z, S.R2 x z → S.R1 y (o.sg z) → S.lt x y → S.R2 x y
def cLwF (S : Sr α) : Prop := (∀ x l, S.R1 x l → S.E x ∧ PT S l ∧ LL S.lt (o.sg x) l) ∧ (∀ x y, S.R2 x y → S.E x ∧ S.E y ∧ S.lt x y) ∧
  (∀ x y, S.R2 x y → S.R1 x (o.sg y)) ∧ (∀ x y t l, S.R1 x t → S.lt x y → LE S.lt (o.sg y) t → S.R1 y l → S.R1 x l) ∧
  (∀ x y z, S.R2 x y → S.R2 y z → S.R2 x z) ∧ ∀ x y z t, S.R2 x z → S.R1 y t → LE S.lt (o.sg z) t → S.lt x y → S.lt y z → S.R2 x y
def cOk (S : Sr α) (Q : α) : Prop := S.E (o.cp 0 Q) ∧ (∀ x, nw Q x → ¬ S.E x) ∧
  (∀ i j, o.lt i j → o.lt j (o.ln (o.cp 1 Q)) → ¬ o.gt (o.cp 1 Q) i = o.gt (o.cp 1 Q) j) ∧
  (∀ x t, p1 Q x t → nw Q x ∧ InsP S Q t ∧ LL (InsL S Q) (o.sg x) t) ∧
  (∀ x t i, p1 Q x t → o.lt i (o.ln t) → nw Q (o.gt t i) ∨ S.lt (o.gt t i) (o.cp 0 Q)) ∧
  (∀ x y, p2 Q x y → ql Q x y ∧ ∃ t, p1 Q x t ∧ LE (InsL S Q) (o.sg y) t) ∧
  (∀ x y, px Q x y → nw Q y ∧ S.R2 x (o.cp 0 Q)) ∧ (∀ x, mu Q x → nw Q x) ∧
  (∀ x y t t', p1 Q x t → p1 Q y t' → ql Q x y → LE (InsL S Q) (o.sg y) t → ∃ u, p1 Q x u ∧ LE (InsL S Q) t' u) ∧
  (∀ x y z, p2 Q x y → p2 Q y z → p2 Q x z) ∧
  (∀ x y z t, p2 Q x z → ql Q x y → ql Q y z → p1 Q y t → LE (InsL S Q) (o.sg z) t → p2 Q x y) ∧
  (∀ x y z, px Q x y → p2 Q y z → vi S Q x z) ∧
  (∀ x y z t, px Q x z → ql Q y z → p1 Q y t → LE (InsL S Q) (o.sg z) t → vi S Q x y) ∧
  (∀ x y t, mu Q y → ql Q x y → p1 Q x t → LE (InsL S Q) (o.sg y) t → mu Q x) ∧
  (∀ x y, mu Q y → S.R2 x (o.cp 0 Q) → vi S Q x y) ∧ ∀ x y z, p2 Q x z → ql Q x y → ql Q y z → mu Q y → p2 Q x y

theorem lin_iff {S : Sr α} : LinS S ↔ cLin S := ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
theorem lw_iff {S : Sr α} : Lw S ↔ cLw S := ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
theorem lwf_iff {S : Sr α} : LwF S ↔ cLwF S := ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
theorem ok_iff {S : Sr α} {Q : α} : Ok S Q ↔ cOk S Q :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q⟩⟩
end conj

/-! ### 2. Transfer, one definition at a time

`QS C S S'`: the structures S on ℕ and S' on M, both with variables from C, are given by the same formulas. Each definition gets one rule. -/

section transfer
variable [T : Tru M] {C : Cx M}

/-- Relations with two places, in the context C. -/
def Q2 (C : Cx M) (r : C.E → ℕ → ℕ → Prop) (r' : C.D → Num M → Num M → Prop) : Prop := Q C.more.more (fun e => r e.1.1 e.1.2 e.2) fun d => r' d.1.1 d.1.2 d.2
def Q1 (C : Cx M) (r : C.E → ℕ → Prop) (r' : C.D → Num M → Prop) : Prop := Q C.more (fun e => r e.1 e.2) fun d => r' d.1 d.2

/-- Other variables. -/
theorem Q.ren {K : Cx M} {G : K.E → Prop} {G' : K.D → Prop} (a : Q K G G') (s : C.E → K.E) (s' : C.D → K.D) (σ : Fin K.n → Fin C.n)
    (h : ∀ e i, K.vE (s e) i = C.vE e (σ i)) (h' : ∀ d i, K.vD (s' d) i = C.vD d (σ i)) : Q C (fun e => G (s e)) fun d => G' (s' d) := by
  obtain ⟨p, a, b⟩ := a
  refine ⟨p.sub fun i => .var (σ i), fun e => (p.holds_sub _ _ _).trans ?_, fun d => (p.holds_sub _ _ _).trans ?_⟩
  · show _ ↔ G (s e)
    rw [← a (s e)]; exact Iff.of_eq (congrArg _ (funext fun i => (h e i).symm))
  · show _ ↔ G' (s' d)
    rw [← b (s' d)]; exact Iff.of_eq (congrArg _ (funext fun i => (h' d i).symm))

theorem Q1.wk {r r'} (a : Q1 C r r') : Q1 C.more (fun e => r e.1) fun d => r' d.1 := Q.wk₂ (G := fun e x => r e x) (G' := fun d x => r' d x) a
theorem Q2.wk {r r'} (a : Q2 C r r') : Q2 C.more (fun e => r e.1) fun d => r' d.1 :=
  Q.ren (C := C.more.more.more) a (fun e => ((e.1.1.1, e.1.2), e.2)) (fun d => ((d.1.1.1, d.1.2), d.2)) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ))
    (fun e i => by refine Fin.cases rfl (fun i => ?_) i; refine Fin.cases rfl (fun i => rfl) i)
    fun e i => by refine Fin.cases rfl (fun i => ?_) i; refine Fin.cases rfl (fun i => rfl) i
theorem Q1.at {r r'} {f f'} (a : Q1 C r r') (b : Qt C f f') : Q C (fun e => r e (f e)) fun d => r' d (f' d) := Q.app (G := r) (G' := r') a b
theorem Q2.at {r r'} {f g f' g'} (a : Q2 C r r') (b : Qt C f f') (c : Qt C g g') : Q C (fun e => r e (f e) (g e)) fun d => r' d (f' d) (g' d) :=
  Q.app (G := fun e x => r e x (g e)) (G' := fun d x => r' d x (g' d)) (Q.app (C := C.more) (G := fun e x => r e.1 e.2 x) (G' := fun d x => r' d.1 d.2 x) a c.wk) b

structure QS (C : Cx M) (S : C.E → Sr ℕ) (S' : C.D → Sr (Num M)) : Prop where
  E : Q1 C (fun e => (S e).E) fun d => (S' d).E
  lt : Q2 C (fun e => (S e).lt) fun d => (S' d).lt
  R1 : Q2 C (fun e => (S e).R1) fun d => (S' d).R1
  R2 : Q2 C (fun e => (S e).R2) fun d => (S' d).R2
  G : Q1 C (fun e => (S e).G) fun d => (S' d).G

theorem QS.wk {S S'} (a : QS C S S') : QS C.more (fun e => S e.1) fun d => S' d.1 := ⟨a.E.wk, a.lt.wk, a.R1.wk, a.R2.wk, a.G.wk⟩
theorem QS.drop {S : C.more.E → Sr ℕ} {S' : C.more.D → Sr (Num M)} (no : ∀ e, S e = S (e.1, 0)) (no' : ∀ d, S' d = S' (d.1, zero M))
    (a : QS C (fun e => S (e, 0)) fun d => S' (d, zero M)) : QS C.more S S' := by
  have e : (fun e : C.more.E => S (e.1, 0)) = S := funext fun d => (no d).symm
  have e' : (fun d : C.more.D => S' (d.1, zero M)) = S' := funext fun d => (no' d).symm
  exact e ▸ e' ▸ a.wk
theorem Qt.drop' {f : C.more.E → ℕ} {f' : C.more.D → Num M} (no : ∀ e, f e = f (e.1, 0)) (no' : ∀ d, f' d = f' (d.1, Z2BM4.DiagramColumns.zero M))
    (a : Qt C (fun e => f (e, 0)) fun d => f' (d, Z2BM4.DiagramColumns.zero M)) : Qt C.more f f' := by
  have e : (fun e : C.more.E => f (e.1, 0)) = f := funext fun d => (no d).symm
  have e' : (fun d : C.more.D => f' (d.1, Z2BM4.DiagramColumns.zero M)) = f' := funext fun d => (no' d).symm
  exact e ▸ e' ▸ a.wk

section rules
variable {f g h q : C.E → ℕ} {f' g' h' q' : C.D → Num M} {S : C.E → Sr ℕ} {S' : C.D → Sr (Num M)}

theorem Q.olt (a : Qt C f f') (b : Qt C g g') : Q C (fun e => Ops.lt (f e) (g e)) fun d => Ops.lt (f' d) (g' d) := .lt a b
theorem Q.omem (a : Qt C f f') (b : Qt C g g') : Q C (fun e => Ops.mem (f e) (g e)) fun d => Ops.mem (f' d) (g' d) := .rel₂ (R := me) inferInstance a b
theorem Qt.oln (a : Qt C f f') : Qt C (fun e => Ops.ln (f e)) fun d => Ops.ln (f' d) := .fn₁ (F := ln) inferInstance a
theorem Qt.osg (a : Qt C f f') : Qt C (fun e => Ops.sg (f e)) fun d => Ops.sg (f' d) := .fn₁ (F := sgl) inferInstance a
theorem Qt.ogt (a : Qt C f f') (b : Qt C g g') : Qt C (fun e => Ops.gt (f e) (g e)) fun d => Ops.gt (f' d) (g' d) := .fn₂ (F := QiOutside.gt) inferInstance a b
theorem Qt.opr (a : Qt C f f') (b : Qt C g g') : Qt C (fun e => Ops.pr (f e) (g e)) fun d => Ops.pr (f' d) (g' d) := .fn₂ (F := Nat.pair) inferInstance a b
theorem Qt.ocp (i : ℕ) (a : Qt C f f') : Qt C (fun e => Ops.cp i (f e)) fun d => Ops.cp i (f' d) := .fn₁ (F := fun c => QiOutside.gt c i) inferInstance a
theorem QS.aE (s : QS C S S') (a : Qt C f f') : Q C (fun e => (S e).E (f e)) fun d => (S' d).E (f' d) := s.E.at a
theorem QS.aG (s : QS C S S') (a : Qt C f f') : Q C (fun e => (S e).G (f e)) fun d => (S' d).G (f' d) := s.G.at a
theorem QS.al (s : QS C S S') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => (S e).lt (f e) (g e)) fun d => (S' d).lt (f' d) (g' d) := s.lt.at a b
theorem QS.a1 (s : QS C S S') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => (S e).R1 (f e) (g e)) fun d => (S' d).R1 (f' d) (g' d) := s.R1.at a b
theorem QS.a2 (s : QS C S S') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => (S e).R2 (f e) (g e)) fun d => (S' d).R2 (f' d) (g' d) := s.R2.at a b

macro "ts_atom" : tactic => `(tactic| first
  | assumption
  | exact Qt.last _
  | apply Q.and
  | apply Q.or
  | apply Q.not
  | apply Q.all
  | apply Q.ex
  | apply Q.imp
  | apply Q.eq
  | apply Q.olt
  | apply Q.omem
  | apply Qt.oln
  | apply Qt.osg
  | apply Qt.ogt
  | apply Qt.opr
  | apply Qt.ocp
  | apply QS.aE
  | apply QS.al
  | apply QS.a1
  | apply QS.a2
  | apply QS.aG
  | exact QS.lt (by assumption)
  | refine Qt.drop' (fun _ => rfl) (fun _ => rfl) ?_
  | refine QS.drop (fun _ => rfl) (fun _ => rfl) ?_)
/-- One step of `transfer`, for formulas with structures. -/
macro "ts" : tactic => `(tactic| repeat' with_reducible ts_atom)

theorem Q.sLL {r r'} (s : Q2 C r r') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => LL (r e) (f e) (g e)) fun d => LL (r' d) (f' d) (g' d) := by
  have k := (s.wk.at (a.wk.ogt (Qt.last C)) (b.wk.ogt (Qt.last C)))
  unfold LL
  exact .ex (.and (.all (.imp (.olt (.last _) (Qt.last _).wk) (.eq (.ogt a.wk.wk (.last _)) (.ogt b.wk.wk (.last _)))))
    (.and (.olt (.last _) b.wk.oln) (.or (.eq (.last _) a.wk.oln) (.and (.olt (.last _) a.wk.oln) k))))
theorem Q.sLE {r r'} (s : Q2 C r r') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => LE (r e) (f e) (g e)) fun d => LE (r' d) (f' d) (g' d) :=
  .or (.eq a b) (.sLL s a b)
theorem Q.sPT (s : QS C S S') (a : Qt C f f') : Q C (fun e => PT (S e) (f e)) fun d => PT (S' d) (f' d) := by unfold PT; ts
theorem Q.snw (c : Qt C q q') (a : Qt C f f') : Q C (fun e => nw (q e) (f e)) fun d => nw (q' d) (f' d) := .omem a (c.ocp 1)
theorem Q.sp1 (c : Qt C q q') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => p1 (q e) (f e) (g e)) fun d => p1 (q' d) (f' d) (g' d) := .omem (a.opr b) (c.ocp 2)
theorem Q.sp2 (c : Qt C q q') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => p2 (q e) (f e) (g e)) fun d => p2 (q' d) (f' d) (g' d) := .omem (a.opr b) (c.ocp 3)
theorem Q.spx (c : Qt C q q') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => px (q e) (f e) (g e)) fun d => px (q' d) (f' d) (g' d) := .omem (a.opr b) (c.ocp 4)
theorem Q.smu (c : Qt C q q') (a : Qt C f f') : Q C (fun e => mu (q e) (f e)) fun d => mu (q' d) (f' d) := .omem a (c.ocp 5)
theorem Q.sql (c : Qt C q q') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => ql (q e) (f e) (g e)) fun d => ql (q' d) (f' d) (g' d) := by unfold ql; ts
theorem Q.svi (s : QS C S S') (c : Qt C q q') (a : Qt C f f') (b : Qt C g g') : Q C (fun e => vi (S e) (q e) (f e) (g e)) fun d => vi (S' d) (q' d) (f' d) (g' d) := by
  unfold vi px; ts

theorem Q2.lt (s : QS C S S') : Q2 C (fun e => (S e).lt) fun d => (S' d).lt := s.lt
theorem Q2.insL (s : QS C S S') (c : Qt C q q') : Q2 C (fun e => InsL (S e) (q e)) fun d => InsL (S' d) (q' d) := by
  have s := s.wk.wk
  have c := c.wk.wk
  have x := (Qt.last C).wk
  have y := Qt.last C.more
  exact .or (s.al x y) (.or (.and (.snw c y) (s.al x (c.ocp 0))) (.or (.and (.snw c x) (.or (.eq y (c.ocp 0)) (s.al (c.ocp 0) y))) (.sql c x y)))
theorem Q.sinsP (s : QS C S S') (c : Qt C q q') (a : Qt C f f') : Q C (fun e => InsP (S e) (q e) (f e)) fun d => InsP (S' d) (q' d) (f' d) := by
  have k := (Q2.insL s c).wk.wk.at (a.wk.wk.ogt (Qt.last C.more)) (a.wk.wk.ogt (Qt.last C).wk)
  unfold InsP InsE
  refine .and (.all (.imp ?_ (.or ?_ (.snw c.wk ?_)))) (.all (.all (.imp ?_ (.imp ?_ (.or ?_ k)))))
  all_goals ts
theorem QS.insR1 (s : QS C S S') (c : Qt C q q') : Q2 C (fun e => (Ins (S e) (q e)).R1) fun d => (Ins (S' d) (q' d)).R1 := by
  have s := s.wk.wk
  have c := c.wk.wk
  have x := (Qt.last C).wk
  have y := Qt.last C.more
  have l := Q2.insL s c
  have l' := Q2.insL s.wk c.wk
  have z := Qt.last C.more.more
  exact .and (.sinsP s c y) (.and (.sLL l x.osg y) (.or (.and (s.aE x) (.ex (.and (s.wk.a1 x.wk z) (.sLE l' y.wk z))))
    (.and (.snw c x) (.or (.ex (.and (.sp1 c.wk x.wk z) (.sLE l' y.wk z))) (.and (.smu c x) (.or (.sLE l y (c.ocp 0).osg)
      (.ex (.and (s.wk.a1 (c.wk.ocp 0) z) (.sLE l' y.wk z)))))))))
/-- **The insertion**, once for all uses. -/
theorem QS.ins (s : QS C S S') (c : Qt C q q') : QS C (fun e => Ins (S e) (q e)) fun d => Ins (S' d) (q' d) where
  E := .or s.E (.snw c.wk (Qt.last C))
  lt := .insL s c
  R1 := s.insR1 c
  R2 := .or s.R2 (.or (.and (.snw c.wk.wk (Qt.last _)) (.svi s.wk.wk c.wk.wk (Qt.last C).wk (Qt.last _))) (.sp2 c.wk.wk (Qt.last C).wk (Qt.last _)))
  G := s.G
theorem QS.ofc (a : Qt C f f') : QS C (fun e => ofc (f e)) fun d => ofc (f' d) where
  E := .omem (.last C) (a.wk.ocp 0)
  lt := .omem ((Qt.last C).wk.opr (.last _)) (a.wk.wk.ocp 1)
  R1 := .omem ((Qt.last C).wk.opr (.last _)) (a.wk.wk.ocp 2)
  R2 := .omem ((Qt.last C).wk.opr (.last _)) (a.wk.wk.ocp 3)
  G := .omem (.last C) (a.wk.ocp 4)

macro "tp_atom" : tactic => `(tactic| first
  | ts_atom
  | apply Q.sLL
  | apply Q.sLE
  | apply Q.sPT
  | apply Q.snw
  | apply Q.sp1
  | apply Q.sp2
  | apply Q.spx
  | apply Q.smu
  | apply Q.sql
  | apply Q.svi
  | apply Q.sinsP
  | apply Q2.lt
  | apply Q2.insL)
macro "tp" : tactic => `(tactic| repeat' with_reducible tp_atom)

theorem Q.cLin (s : QS C S S') : Q C (fun e => cLin (S e)) fun d => cLin (S' d) := by unfold QiOutside.cLin; tp
theorem Q.cLw (s : QS C S S') : Q C (fun e => cLw (S e)) fun d => cLw (S' d) := by unfold QiOutside.cLw; tp
theorem Q.cLwF (s : QS C S S') : Q C (fun e => cLwF (S e)) fun d => cLwF (S' d) := by unfold QiOutside.cLwF; tp
theorem Q.cOk (s : QS C S S') (c : Qt C q q') : Q C (fun e => cOk (S e) (q e)) fun d => cOk (S' d) (q' d) := by unfold QiOutside.cOk; tp
end rules

/-- A statement for every α with `Ops` passes from ℕ to M. -/
theorem trG (P : (α : Type) → [Ops α] → Prop) (a : Q (Cx.nil M) (fun _ => P ℕ) fun _ => P (Num M)) (h : P ℕ) : P (Num M) := Q.transfer a h

/-- **The sentence, in M.** -/
theorem ins_code (D V : Num M) (h1 : LwF (ofc D)) (h2 : LinS (ofc D)) (h3 : Ok (ofc D) V) : LinS (Ins (ofc D) V) ∧ Lw (Ins (ofc D) V) := by
  have d := (Qt.last (Cx.nil M)).wk
  have q := Qt.last (Cx.nil M).more
  have k := trG (M := M) (fun α _ => ∀ D V : α, cLwF (ofc D) → cLin (ofc D) → cOk (ofc D) V → cLin (Ins (ofc D) V) ∧ cLw (Ins (ofc D) V))
    (.all (.all (.imp (.cLwF (.ofc d)) (.imp (.cLin (.ofc d)) (.imp (.cOk (.ofc d) q) (.and (.cLin ((QS.ofc d).ins q)) (.cLw ((QS.ofc d).ins q))))))))
    fun D V h1 h2 h3 => (ins_true (S := ofc D) (Q := V) (lwf_iff.2 h1) (lin_iff.2 h2) (ok_iff.2 h3)).imp lin_iff.1 lw_iff.1
  exact (k D V (lwf_iff.1 h1) (lin_iff.1 h2) (ok_iff.1 h3)).imp lin_iff.2 lw_iff.2
end transfer
#print axioms ins_code
end QiOutside
