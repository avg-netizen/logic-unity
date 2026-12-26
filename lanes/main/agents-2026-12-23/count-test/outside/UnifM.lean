import AvoidM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Definable uniformly in the model.** `Dn` of `Finite.lean` says that a relation on the numbers of one model has a formula, with sets of the model as parameters. For the agreement of
coded models one formula is needed for all models and for all values of a set variable Z. `Un` says this; the tactic `un` proves it, with the same rules as `dn`. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- A model with a set. -/
structure Pt where
  M : Str
  T : Tru M
  H : Th0 M
  Z : Real M
attribute [instance] Pt.T Pt.H

/-- The variables of a statement: a model, a set, and n numbers. -/
structure Ux where
  n : ℕ
  D : Type 1
  π : D → Pt
  v : ∀ d, Fin n → Num (π d).M
abbrev Ux.more (C : Ux) : Ux := ⟨C.n + 1, (d : C.D) × Num (C.π d).M, fun d => C.π d.1, fun d => Fin.cons d.2 (C.v d.1)⟩
abbrev Ux.nil : Ux := ⟨0, Pt, fun P => P, fun _ => Fin.elim0⟩

variable {C : Ux}

/-- **One formula defines G in all models and for all Z.** -/
def Un (C : Ux) (G : C.D → Prop) : Prop := ∃ p : Fm C.n, ∀ d, p.holds (member · (C.π d).Z) (C.v d) ↔ G d
def Ut (C : Ux) (f : ∀ d, Num (C.π d).M) : Prop := Un C.more fun d => d.2 = f d.1

namespace Un
variable {G H : C.D → Prop}

theorem congr (a : Un C G) (h : ∀ d, G d ↔ H d) : Un C H := by
  obtain ⟨p, g⟩ := a; exact ⟨p, fun d => (g d).trans (h d)⟩
theorem not (a : Un C G) : Un C fun d => ¬ G d := by
  obtain ⟨p, g⟩ := a; exact ⟨.neg p, fun d => not_congr (g d)⟩
theorem and (a : Un C G) (b : Un C H) : Un C fun d => G d ∧ H d := by
  obtain ⟨p, g⟩ := a; obtain ⟨q, h⟩ := b; exact ⟨.conj p q, fun d => and_congr (g d) (h d)⟩
theorem or (a : Un C G) (b : Un C H) : Un C fun d => G d ∨ H d := (a.not.and b.not).not.congr fun _ => by tauto
theorem imp (a : Un C G) (b : Un C H) : Un C fun d => G d → H d := (a.and b.not).not.congr fun _ => by tauto
theorem iff (a : Un C G) (b : Un C H) : Un C fun d => G d ↔ H d := ((a.imp b).and (b.imp a)).congr fun _ => by tauto
theorem const (C : Ux) (p : Prop) : Un C fun _ => p := by
  by_cases h : p
  · exact ⟨.eq .zero .zero, fun _ => by simp [Fm.holds, h]⟩
  · exact ⟨.neg (.eq .zero .zero), fun _ => by simp [Fm.holds, h]⟩
theorem all {G : ∀ d : C.D, Num (C.π d).M → Prop} (a : Un C.more fun d => G d.1 d.2) : Un C fun d => ∀ x, G d x := by
  obtain ⟨p, g⟩ := a; exact ⟨.all p, fun d => forall_congr' fun x => g ⟨d, x⟩⟩
theorem ex {G : ∀ d : C.D, Num (C.π d).M → Prop} (a : Un C.more fun d => G d.1 d.2) : Un C fun d => ∃ x, G d x :=
  (all (G := fun d x => ¬ G d x) a.not).not.congr fun _ => by push Not; rfl
theorem wk (a : Un C G) : Un C.more fun d => G d.1 := by
  obtain ⟨p, g⟩ := a
  exact ⟨p.sub fun i => .var i.succ, fun d => (p.holds_sub _ _ _).trans (g d.1)⟩
theorem wk₂ {G : ∀ d : C.D, Num (C.π d).M → Prop} (a : Un C.more fun d => G d.1 d.2) : Un C.more.more fun d => G d.1.1 d.2 := by
  obtain ⟨p, g⟩ := a
  refine ⟨p.sub (Fin.cons (.var 0) fun i => .var i.succ.succ), fun d => (p.holds_sub _ _ _).trans ?_⟩
  rw [← g ⟨d.1.1, d.2⟩]
  refine Iff.of_eq ?_
  congr 1; funext i; refine Fin.cases rfl (fun i => rfl) i
theorem app {G : ∀ d : C.D, Num (C.π d).M → Prop} {f : ∀ d : C.D, Num (C.π d).M} (a : Un C.more fun d => G d.1 d.2) (b : Ut C f) : Un C fun d => G d (f d) :=
  (ex (G := fun d x => x = f d ∧ G d x) (Un.and b a)).congr fun _ => by simp
theorem mem {f : ∀ d : C.D, Num (C.π d).M} (b : Ut C f) : Un C fun d => member (f d) (C.π d).Z :=
  app (G := fun d x => member x (C.π d).Z) ⟨.mem (.var 0), fun _ => Iff.rfl⟩ b
end Un

namespace Ut
variable {f g : ∀ d : C.D, Num (C.π d).M}
theorem last (C : Ux) : Ut C.more fun d => d.2 := ⟨.eq (.var 0) (.var 1), fun _ => Iff.rfl⟩
theorem wk (a : Ut C f) : Ut C.more fun d => f d.1 := Un.wk₂ (G := fun d x => x = f d) a
theorem zero (C : Ux) : Ut C fun d => Z2BM4.DiagramColumns.zero (C.π d).M := ⟨.eq (.var 0) .zero, fun _ => Iff.rfl⟩
theorem drop {f' : ∀ d : C.more.D, Num (C.more.π d).M} (no : ∀ d, f' d = f' ⟨d.1, Z2BM4.DiagramColumns.zero _⟩) (a : Ut C fun d => f' ⟨d, Z2BM4.DiagramColumns.zero _⟩) : Ut C.more f' := by
  have e : (fun d : C.more.D => f' ⟨d.1, Z2BM4.DiagramColumns.zero _⟩) = f' := funext fun d => (no d).symm
  exact e ▸ a.wk
end Ut
theorem Un.drop {K' : C.more.D → Prop} (no : ∀ d, K' d = K' ⟨d.1, Z2BM4.DiagramColumns.zero _⟩) (a : Un C fun d => K' ⟨d, Z2BM4.DiagramColumns.zero _⟩) : Un C.more K' := by
  have e : (fun d : C.more.D => K' ⟨d.1, Z2BM4.DiagramColumns.zero _⟩) = K' := funext fun d => (no d).symm
  exact e ▸ a.wk
theorem Un.eq {f g : ∀ d : C.D, Num (C.π d).M} (a : Ut C f) (b : Ut C g) : Un C fun d => f d = g d := Un.app (G := fun d x => x = g d) b a

def Un₀ (R : Pt → Prop) : Prop := Un Ux.nil fun d => R d
def Un₁ (R : ∀ P : Pt, Num P.M → Prop) : Prop := Un Ux.nil.more fun d => R d.1 d.2
def Un₂ (R : ∀ P : Pt, Num P.M → Num P.M → Prop) : Prop := Un Ux.nil.more.more fun d => R d.1.1 d.1.2 d.2
def Un₃ (R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop) : Prop := Un Ux.nil.more.more.more fun d => R d.1.1.1 d.1.1.2 d.1.2 d.2
def Ut₁ (F : ∀ P : Pt, Num P.M → Num P.M) : Prop := Un₂ fun P a y => y = F P a
def Ut₂ (F : ∀ P : Pt, Num P.M → Num P.M → Num P.M) : Prop := Un₃ fun P a b y => y = F P a b

section subst
variable {f g h : ∀ d : C.D, Num (C.π d).M}
theorem Un.rel₀ {R : Pt → Prop} (r : Un₀ R) : Un C fun d => R (C.π d) := by
  obtain ⟨p, hp⟩ := r
  exact ⟨p.sub Fin.elim0, fun d => (p.holds_sub _ _ _).trans ((Iff.of_eq (by congr 1; funext i; exact i.elim0)).trans (hp (C.π d)))⟩
theorem Un.rel₁ {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) (a : Ut C f) : Un C fun d => R (C.π d) (f d) := by
  refine Un.app (G := fun d x => R (C.π d) x) ?_ a
  obtain ⟨p, hp⟩ := r
  refine ⟨p.sub ![.var 0], fun d => (p.holds_sub _ _ _).trans ((Iff.of_eq ?_).trans (hp ⟨C.π d.1, d.2⟩))⟩
  congr 1; funext i; fin_cases i; rfl
theorem Un.rel₂ {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (r : Un₂ R) (a : Ut C f) (b : Ut C g) : Un C fun d => R (C.π d) (f d) (g d) := by
  refine Un.app (G := fun d x => R (C.π d) x (g d)) ?_ a
  refine Un.app (C := C.more) (G := fun d x => R (C.π d.1) d.2 x) ?_ b.wk
  obtain ⟨p, hp⟩ := r
  refine ⟨p.sub ![.var 0, .var 1], fun d => (p.holds_sub _ _ _).trans ((Iff.of_eq ?_).trans (hp ⟨⟨C.π d.1.1, d.1.2⟩, d.2⟩))⟩
  congr 1; funext i; fin_cases i <;> rfl
theorem Un.rel₃ {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop} (r : Un₃ R) (a : Ut C f) (b : Ut C g) (c : Ut C h) : Un C fun d => R (C.π d) (f d) (g d) (h d) := by
  refine Un.app (G := fun d x => R (C.π d) x (g d) (h d)) ?_ a
  refine Un.app (C := C.more) (G := fun d x => R (C.π d.1) d.2 x (h d.1)) ?_ b.wk
  refine Un.app (C := C.more.more) (G := fun d x => R (C.π d.1.1) d.1.2 d.2 x) ?_ c.wk.wk
  obtain ⟨p, hp⟩ := r
  refine ⟨p.sub ![.var 0, .var 1, .var 2], fun d => (p.holds_sub _ _ _).trans ((Iff.of_eq ?_).trans (hp ⟨⟨⟨C.π d.1.1.1, d.1.1.2⟩, d.1.2⟩, d.2⟩))⟩
  congr 1; funext i; fin_cases i <;> rfl
theorem Ut.fn₁ {F : ∀ P : Pt, Num P.M → Num P.M} (r : Ut₁ F) (a : Ut C f) : Ut C fun d => F (C.π d) (f d) :=
  Un.rel₂ (C := C.more) (R := fun P a y => y = F P a) r a.wk (Ut.last C)
theorem Ut.fn₂ {F : ∀ P : Pt, Num P.M → Num P.M → Num P.M} (r : Ut₂ F) (a : Ut C f) (b : Ut C g) : Ut C fun d => F (C.π d) (f d) (g d) :=
  Un.rel₃ (C := C.more) (R := fun P a b y => y = F P a b) r a.wk b.wk (Ut.last C)
end subst

/-! ### True arithmetic is uniform -/

theorem un_sr₂ (R : ℕ → ℕ → Prop) [r : Ari₂ R] : Un₂ fun P => sr₂ P.M R := by
  obtain ⟨p, hp⟩ := r.out
  refine ⟨(p.sub ![.var 1, .var 0]).clean, fun d => (Fm.clean_holds _ _ _).trans ((p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_)))⟩
  unfold sr₂; congr 1; funext i; fin_cases i <;> rfl
theorem un_sr₃ (R : ℕ → ℕ → ℕ → Prop) [r : Ari₃ R] : Un₃ fun P => sr₃ P.M R := by
  obtain ⟨p, hp⟩ := r.out
  refine ⟨(p.sub ![.var 2, .var 1, .var 0]).clean, fun d => (Fm.clean_holds _ _ _).trans ((p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_)))⟩
  unfold sr₃; congr 1; funext i; fin_cases i <;> rfl
theorem un_sr₁ (R : ℕ → Prop) [r : Ari₁ R] : Un₁ fun P => sr₁ P.M R := by
  obtain ⟨p, hp⟩ := r.out
  refine ⟨(p.sub ![.var 0]).clean, fun d => (Fm.clean_holds _ _ _).trans ((p.holds_sub _ _ _).trans ((sr_iff hp _).trans (Iff.of_eq ?_)))⟩
  unfold sr₁; congr 1; funext i; fin_cases i <;> rfl
theorem ut_sf₁ (F : ℕ → ℕ) [r : Arf₁ F] : Ut₁ fun P => sf₁ P.M F := by
  have := r.out; exact (un_sr₂ fun a y => y = F a).congr fun d => sf₁_iff r _ _
theorem ut_sf₂ (F : ℕ → ℕ → ℕ) [r : Arf₂ F] : Ut₂ fun P => sf₂ P.M F := by
  have := r.out; exact (un_sr₃ fun a b y => y = F a b).congr fun d => sf₂_iff r _ _ _
theorem un_below : Un₂ fun P => below (M := P.M) :=
  ⟨.neg (.all (.neg (.eq (.add (.var 2) (.succ (.var 0))) (.var 1)))), fun d => by
    show ¬ (∀ x, ¬ _) ↔ _
    push Not; exact Iff.rfl⟩
theorem ut_succ : Ut₁ fun P => succ (M := P.M) := ⟨.eq (.var 0) (.succ (.var 1)), fun d => Iff.rfl⟩

/-! ### Lists and tasks -/
open Pat

theorem ut_ln : Ut₁ fun P => (Ops.ln (α := Num P.M)) := ut_sf₁ _
theorem ut_gt : Ut₂ fun P => (Ops.gt (α := Num P.M)) := ut_sf₂ _
theorem un_lt : Un₂ fun P => (Ops.lt (α := Num P.M)) := un_below
theorem un_me : Un₂ fun P => (Ops.mem (α := Num P.M)) := un_sr₂ me
theorem ut_pr : Ut₂ fun P => (Ops.pr (α := Num P.M)) := ut_sf₂ Nat.pair
theorem ut_sg : Ut₁ fun P => (Ops.sg (α := Num P.M)) := ut_sf₁ sgl
theorem ut_cp (i : ℕ) : Ut₁ fun P => (Ops.cp (α := Num P.M) i) := ut_sf₁ fun c => QiOutside.gt c i

open Lean Elab Tactic Meta in
/-- A relation or function for which definability is a hypothesis or a known lemma. -/
elab "un_hyp" : tactic => withMainContext do
  let tryOne (hd : Name) (s : TSyntax `term) : TacticM Bool := do
    let lem := if hd == ``Un₃ then ``Un.rel₃ else if hd == ``Un₂ then ``Un.rel₂ else if hd == ``Un₁ then ``Un.rel₁ else if hd == ``Un₀ then ``Un.rel₀ else if hd == ``Ut₂ then ``Ut.fn₂ else if hd == ``Ut₁ then ``Ut.fn₁ else .anonymous
    if lem == .anonymous then return false
    let st ← saveState
    try
      evalTactic (← `(tactic| with_reducible apply $(mkIdent lem) $s))
      return true
    catch _ => st.restore; return false
  for d in (← getLCtx).decls.toList.reverse do
    if let some d := d then
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        if let some hd := t.getAppFn.constName? then
          if ← tryOne hd (← Term.exprToSyntax d.toExpr) then return
  for (hd, s) in [(``Un₂, ``un_lt), (``Un₂, ``un_me), (``Ut₁, ``ut_ln), (``Ut₂, ``ut_gt), (``Ut₂, ``ut_pr), (``Ut₁, ``ut_sg), (``Un₂, ``un_below), (``Ut₁, ``ut_succ)] do
    if ← tryOne hd (mkIdent s) then return
  if ← tryOne ``Ut₁ (← `(ut_cp _)) then return
  throwError "un_hyp"

macro "un_atom" : tactic => `(tactic| first
  | assumption
  | exact Ut.last _
  | exact Ut.zero _
  | apply Un.and
  | apply Un.or
  | apply Un.iff
  | apply Un.not
  | apply Un.all
  | apply Un.ex
  | apply Un.imp
  | apply Un.eq
  | apply Un.mem
  | (apply Ut.drop; focus exact fun _ => rfl)
  | un_hyp)
macro "un" : tactic => `(tactic| ((try unfold Ut₁); (try unfold Ut₂); (try unfold Un₀); (try unfold Un₁); (try unfold Un₂); (try unfold Un₃); repeat' with_reducible un_atom))

variable {e e' : ∀ P : Pt, Num P.M → Prop} {r r' : ∀ P : Pt, Num P.M → Num P.M → Prop}
theorem un_LL (h : Un₂ r) : Un₂ fun P l l' => LL (r P) l l' := by unfold LL; un
theorem un_LE (h : Un₂ r) : Un₂ fun P l l' => Pat.LE (r P) l l' := by
  have a := un_LL h
  unfold Pat.LE
  exact .or (.eq (Ut.last _).wk (Ut.last _)) a
theorem un_nw : Un₂ fun P => (nw (α := Num P.M)) := by show Un₂ fun P (V x : Num P.M) => nw V x; unfold nw; un
theorem un_ql : Un₃ fun P => (ql (α := Num P.M)) := by show Un₃ fun P (V x y : Num P.M) => ql V x y; unfold ql; un
theorem un_p1 : Un₃ fun P => (p1 (α := Num P.M)) := by show Un₃ fun P (V x y : Num P.M) => p1 V x y; unfold p1; un
theorem un_p2 : Un₃ fun P => (p2 (α := Num P.M)) := by show Un₃ fun P (V x y : Num P.M) => p2 V x y; unfold p2; un
theorem un_px : Un₃ fun P => (px (α := Num P.M)) := by show Un₃ fun P (V x y : Num P.M) => px V x y; unfold px; un
theorem un_mu : Un₂ fun P => (mu (α := Num P.M)) := by show Un₂ fun P (V x : Num P.M) => mu V x; unfold mu; un

#print axioms un_LE
#print axioms un_ql
end QiOutside
