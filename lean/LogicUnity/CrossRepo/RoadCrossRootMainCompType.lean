import LogicUnity.CrossRepo.RoadCrossRootMainCompRaw
import LogicUnity.CrossRepo.RoadCrossRootMainOpen
/-!
# Data types of the programs as `Primcodable` types

Written by `computable/scratch/gen.py`: for each type the layer `…V` of its constructors, computable constructors and destructors, and the rule for case distinctions.
-/
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

theorem RC.absurd {e : γ → σ} (h : ∀ c, ¬ I c) : RC F I R e := ⟨fun _ => none,Computable.const _,fun c i => (h c i).elim⟩
theorem RC.step {e : γ → σ} {o : γ → Option ρ} {f : γ → ρ → σ} (h : RC F I R o) (hf : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2)
    (k : RC F (fun c => I c ∧ o c = none) R e) (q : ∀ c x, I c → o c = some x → e c = f c x) : RC F I R e :=
  (RC.optCases (g:=f) h k hf).congr fun c i => by
    cases x : o c with
    | none => rfl
    | some a => exact q c a i x
theorem RC.stepU {e : γ → σ} {o : γ → Option Unit} {f : γ → σ} (h : RC F I R o) (hf : RC F (fun c => I c ∧ o c = some ()) R f)
    (k : RC F (fun c => I c ∧ o c = none) R e) (q : ∀ c, I c → o c = some () → e c = f c) : RC F I R e :=
  ((h.app c_isSome).cond (hf.mono fun c h => ⟨h.1,by have := h.2; revert this; cases o c <;> simp⟩) (k.mono fun c h => ⟨h.1,by have := h.2; revert this; cases o c <;> simp⟩)).congr fun c i => by
    cases x : o c with
    | none => rfl
    | some a => exact q c i x
/-! ### `Ordering` -/
abbrev ordV : Type := Unit ⊕ Unit ⊕ Unit
def ordMk : ordV → Ordering
  | .inl () => .lt
  | .inr (.inl ()) => .eq
  | .inr (.inr (())) => .gt
def ordView : Ordering → ordV
  | .lt  => .inl ()
  | .eq  => .inr (.inl ())
  | .gt  => .inr (.inr (()))
theorem ord_mkview (t : Ordering) : ordMk (ordView t) = t := by cases t <;> rfl
theorem ord_viewmk (v : ordV) : ordView (ordMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
def ordEquiv : Ordering ≃ ordV := ⟨ordView,ordMk,ord_mkview,ord_viewmk⟩
noncomputable instance : Primcodable (Ordering) := Primcodable.ofEquiv _ ordEquiv
theorem ord_view_comp : Computable (ordView : Ordering → ordV) := (Primrec.of_equiv (e:=ordEquiv)).to_comp
theorem ord_mk_comp : Computable (ordMk : ordV → Ordering) := (Primrec.of_equiv_symm (e:=ordEquiv)).to_comp
def ord_d0 : Ordering → Option (Unit)
  | .lt => some ()
  | _ => none
theorem ord_d0_comp : Computable (ord_d0 : Ordering → Option (Unit)) := by
  have h : Computable fun v : ordV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ord_view_comp).of_eq fun t => by cases t <;> rfl
def ord_d1 : Ordering → Option (Unit)
  | .eq => some ()
  | _ => none
theorem ord_d1_comp : Computable (ord_d1 : Ordering → Option (Unit)) := by
  have h : Computable fun v : ordV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ord_view_comp).of_eq fun t => by cases t <;> rfl
def ord_d2 : Ordering → Option (Unit)
  | .gt => some ()
  | _ => none
theorem ord_d2_comp : Computable (ord_d2 : Ordering → Option (Unit)) := by
  have h : Computable fun v : ordV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ord_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.ordCases {t : γ → Ordering} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .lt) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .eq) R f1)
    (h2 : RC F (fun c => I c ∧ t c = .gt) R f2) :
    RC F I R fun c => Ordering.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => ord_d0 (t c)) ((h.app ord_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [ord_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ord_d0])
  refine RC.stepU (o:=fun c => ord_d1 (t c)) ((h.app ord_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [ord_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ord_d1])
  refine RC.stepU (o:=fun c => ord_d2 (t c)) ((h.app ord_d2_comp).mono fun c h => h.1.1) (h2.mono fun c h => ⟨h.1.1.1,by have := h.2; revert this; cases t c <;> simp [ord_d2]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ord_d2])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [ord_d0,ord_d1,ord_d2]
/-! ### `Case` -/
abbrev caseV : Type := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit
def caseMk : caseV → Case
  | .inl () => .zero
  | .inr (.inl ()) => .del
  | .inr (.inr (.inl ())) => .successor
  | .inr (.inr (.inr (.inl ()))) => .limit
  | .inr (.inr (.inr (.inr (())))) => .M
def caseView : Case → caseV
  | .zero  => .inl ()
  | .del  => .inr (.inl ())
  | .successor  => .inr (.inr (.inl ()))
  | .limit  => .inr (.inr (.inr (.inl ())))
  | .M  => .inr (.inr (.inr (.inr (()))))
theorem case_mkview (t : Case) : caseMk (caseView t) = t := by cases t <;> rfl
theorem case_viewmk (v : caseV) : caseView (caseMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
def caseEquiv : Case ≃ caseV := ⟨caseView,caseMk,case_mkview,case_viewmk⟩
noncomputable instance : Primcodable (Case) := Primcodable.ofEquiv _ caseEquiv
theorem case_view_comp : Computable (caseView : Case → caseV) := (Primrec.of_equiv (e:=caseEquiv)).to_comp
theorem case_mk_comp : Computable (caseMk : caseV → Case) := (Primrec.of_equiv_symm (e:=caseEquiv)).to_comp
def case_d0 : Case → Option (Unit)
  | .zero => some ()
  | _ => none
theorem case_d0_comp : Computable (case_d0 : Case → Option (Unit)) := by
  have h : Computable fun v : caseV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp case_view_comp).of_eq fun t => by cases t <;> rfl
def case_d1 : Case → Option (Unit)
  | .del => some ()
  | _ => none
theorem case_d1_comp : Computable (case_d1 : Case → Option (Unit)) := by
  have h : Computable fun v : caseV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp case_view_comp).of_eq fun t => by cases t <;> rfl
def case_d2 : Case → Option (Unit)
  | .successor => some ()
  | _ => none
theorem case_d2_comp : Computable (case_d2 : Case → Option (Unit)) := by
  have h : Computable fun v : caseV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp case_view_comp).of_eq fun t => by cases t <;> rfl
def case_d3 : Case → Option (Unit)
  | .limit => some ()
  | _ => none
theorem case_d3_comp : Computable (case_d3 : Case → Option (Unit)) := by
  have h : Computable fun v : caseV => (match v with | .inr (.inr (.inr (.inl x))) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp case_view_comp).of_eq fun t => by cases t <;> rfl
def case_d4 : Case → Option (Unit)
  | .M => some ()
  | _ => none
theorem case_d4_comp : Computable (case_d4 : Case → Option (Unit)) := by
  have h : Computable fun v : caseV => (match v with | .inr (.inr (.inr (.inr (x)))) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp case_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.caseCases {t : γ → Case} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → σ} {f3 : γ → σ} {f4 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .zero) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .del) R f1)
    (h2 : RC F (fun c => I c ∧ t c = .successor) R f2)
    (h3 : RC F (fun c => I c ∧ t c = .limit) R f3)
    (h4 : RC F (fun c => I c ∧ t c = .M) R f4) :
    RC F I R fun c => Case.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) (f4 c) := by
  refine RC.stepU (o:=fun c => case_d0 (t c)) ((h.app case_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [case_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [case_d0])
  refine RC.stepU (o:=fun c => case_d1 (t c)) ((h.app case_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [case_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [case_d1])
  refine RC.stepU (o:=fun c => case_d2 (t c)) ((h.app case_d2_comp).mono fun c h => h.1.1) (h2.mono fun c h => ⟨h.1.1.1,by have := h.2; revert this; cases t c <;> simp [case_d2]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [case_d2])
  refine RC.stepU (o:=fun c => case_d3 (t c)) ((h.app case_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun c h => ⟨h.1.1.1.1,by have := h.2; revert this; cases t c <;> simp [case_d3]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [case_d3])
  refine RC.stepU (o:=fun c => case_d4 (t c)) ((h.app case_d4_comp).mono fun c h => h.1.1.1.1) (h4.mono fun c h => ⟨h.1.1.1.1.1,by have := h.2; revert this; cases t c <;> simp [case_d4]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [case_d4])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [case_d0,case_d1,case_d2,case_d3,case_d4]
/-! ### `Walk.DState` -/
abbrev dstV : Type := ((List Walk.Step) × Calc.Digits × Pat)
def dstMk : dstV → Walk.DState
  | (x0,x1,x2) => .mk x0 x1 x2
def dstView : Walk.DState → dstV
  | .mk x0 x1 x2 => (x0,x1,x2)
theorem dst_mkview (t : Walk.DState) : dstMk (dstView t) = t := by cases t <;> rfl
theorem dst_viewmk (v : dstV) : dstView (dstMk v) = v := by
  rcases v with ⟨_,_,_⟩ <;> rfl
def dstEquiv : Walk.DState ≃ dstV := ⟨dstView,dstMk,dst_mkview,dst_viewmk⟩
noncomputable instance : Primcodable (Walk.DState) := Primcodable.ofEquiv _ dstEquiv
theorem dst_view_comp : Computable (dstView : Walk.DState → dstV) := (Primrec.of_equiv (e:=dstEquiv)).to_comp
theorem dst_mk_comp : Computable (dstMk : dstV → Walk.DState) := (Primrec.of_equiv_symm (e:=dstEquiv)).to_comp
@[rcomp] theorem dst_mk : Computable fun p : (List Walk.Step) × Calc.Digits × Pat => (.mk p.1 p.2.1 p.2.2 : Walk.DState) := by
  have h : Computable fun p : (List Walk.Step) × Calc.Digits × Pat => (p : dstV) := by comp
  exact dst_mk_comp.comp h
def dst_d0 : Walk.DState → Option ((List Walk.Step) × Calc.Digits × Pat)
  | .mk x0 x1 x2 => some (x0,x1,x2)
theorem dst_d0_comp : Computable (dst_d0 : Walk.DState → Option ((List Walk.Step) × Calc.Digits × Pat)) := by
  have h : Computable fun v : dstV => (match v with | x => some x : Option ((List Walk.Step) × Calc.Digits × Pat)) := by comp
  exact (h.comp dst_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.dstCases {t : γ → Walk.DState} {f0 : γ → (List Walk.Step) → Calc.Digits → Pat → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × ((List Walk.Step) × Calc.Digits × Pat) => I p.1 ∧ t p.1 = .mk p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    RC F I R fun c => Walk.DState.casesOn (motive:=fun _ => σ) (t c) (f0 c) := by
  refine RC.step (o:=fun c => dst_d0 (t c)) (f:=fun c p => f0 c p.1 p.2.1 p.2.2) ((h.app dst_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [dst_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [dst_d0] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [dst_d0]
/-! ### `Calc.Line` -/
abbrev lineV : Type := (ℕ × Pat × Pat × Pat)
def lineMk : lineV → Calc.Line
  | (x0,x1,x2,x3) => .mk x0 x1 x2 x3
def lineView : Calc.Line → lineV
  | .mk x0 x1 x2 x3 => (x0,x1,x2,x3)
theorem line_mkview (t : Calc.Line) : lineMk (lineView t) = t := by cases t <;> rfl
theorem line_viewmk (v : lineV) : lineView (lineMk v) = v := by
  rcases v with ⟨_,_,_,_⟩ <;> rfl
def lineEquiv : Calc.Line ≃ lineV := ⟨lineView,lineMk,line_mkview,line_viewmk⟩
noncomputable instance : Primcodable (Calc.Line) := Primcodable.ofEquiv _ lineEquiv
theorem line_view_comp : Computable (lineView : Calc.Line → lineV) := (Primrec.of_equiv (e:=lineEquiv)).to_comp
theorem line_mk_comp : Computable (lineMk : lineV → Calc.Line) := (Primrec.of_equiv_symm (e:=lineEquiv)).to_comp
@[rcomp] theorem line_mk : Computable fun p : ℕ × Pat × Pat × Pat => (.mk p.1 p.2.1 p.2.2.1 p.2.2.2 : Calc.Line) := by
  have h : Computable fun p : ℕ × Pat × Pat × Pat => (p : lineV) := by comp
  exact line_mk_comp.comp h
def line_d0 : Calc.Line → Option (ℕ × Pat × Pat × Pat)
  | .mk x0 x1 x2 x3 => some (x0,x1,x2,x3)
theorem line_d0_comp : Computable (line_d0 : Calc.Line → Option (ℕ × Pat × Pat × Pat)) := by
  have h : Computable fun v : lineV => (match v with | x => some x : Option (ℕ × Pat × Pat × Pat)) := by comp
  exact (h.comp line_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.lineCases {t : γ → Calc.Line} {f0 : γ → ℕ → Pat → Pat → Pat → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (ℕ × Pat × Pat × Pat) => I p.1 ∧ t p.1 = .mk p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    RC F I R fun c => Calc.Line.casesOn (motive:=fun _ => σ) (t c) (f0 c) := by
  refine RC.step (o:=fun c => line_d0 (t c)) (f:=fun c p => f0 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app line_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [line_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [line_d0] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [line_d0]
/-! ### `Calc.Gen.Op` -/
abbrev gopV : Type := Unit ⊕ Unit ⊕ Unit
def gopMk : gopV → Calc.Gen.Op
  | .inl () => .opn
  | .inr (.inl ()) => .cls
  | .inr (.inr (())) => .inn
def gopView : Calc.Gen.Op → gopV
  | .opn  => .inl ()
  | .cls  => .inr (.inl ())
  | .inn  => .inr (.inr (()))
theorem gop_mkview (t : Calc.Gen.Op) : gopMk (gopView t) = t := by cases t <;> rfl
theorem gop_viewmk (v : gopV) : gopView (gopMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
def gopEquiv : Calc.Gen.Op ≃ gopV := ⟨gopView,gopMk,gop_mkview,gop_viewmk⟩
noncomputable instance : Primcodable (Calc.Gen.Op) := Primcodable.ofEquiv _ gopEquiv
theorem gop_view_comp : Computable (gopView : Calc.Gen.Op → gopV) := (Primrec.of_equiv (e:=gopEquiv)).to_comp
theorem gop_mk_comp : Computable (gopMk : gopV → Calc.Gen.Op) := (Primrec.of_equiv_symm (e:=gopEquiv)).to_comp
def gop_d0 : Calc.Gen.Op → Option (Unit)
  | .opn => some ()
  | _ => none
theorem gop_d0_comp : Computable (gop_d0 : Calc.Gen.Op → Option (Unit)) := by
  have h : Computable fun v : gopV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp gop_view_comp).of_eq fun t => by cases t <;> rfl
def gop_d1 : Calc.Gen.Op → Option (Unit)
  | .cls => some ()
  | _ => none
theorem gop_d1_comp : Computable (gop_d1 : Calc.Gen.Op → Option (Unit)) := by
  have h : Computable fun v : gopV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp gop_view_comp).of_eq fun t => by cases t <;> rfl
def gop_d2 : Calc.Gen.Op → Option (Unit)
  | .inn => some ()
  | _ => none
theorem gop_d2_comp : Computable (gop_d2 : Calc.Gen.Op → Option (Unit)) := by
  have h : Computable fun v : gopV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp gop_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.gopCases {t : γ → Calc.Gen.Op} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .opn) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .cls) R f1)
    (h2 : RC F (fun c => I c ∧ t c = .inn) R f2) :
    RC F I R fun c => Calc.Gen.Op.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => gop_d0 (t c)) ((h.app gop_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [gop_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [gop_d0])
  refine RC.stepU (o:=fun c => gop_d1 (t c)) ((h.app gop_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [gop_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [gop_d1])
  refine RC.stepU (o:=fun c => gop_d2 (t c)) ((h.app gop_d2_comp).mono fun c h => h.1.1) (h2.mono fun c h => ⟨h.1.1.1,by have := h.2; revert this; cases t c <;> simp [gop_d2]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [gop_d2])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [gop_d0,gop_d1,gop_d2]
/-! ### `Calc.Gen.Dir` -/
abbrev dirV : Type := Unit ⊕ Unit ⊕ Unit ⊕ Unit
def dirMk : dirV → Calc.Gen.Dir
  | .inl () => .l
  | .inr (.inl ()) => .r
  | .inr (.inr (.inl ())) => .c
  | .inr (.inr (.inr (()))) => .s
def dirView : Calc.Gen.Dir → dirV
  | .l  => .inl ()
  | .r  => .inr (.inl ())
  | .c  => .inr (.inr (.inl ()))
  | .s  => .inr (.inr (.inr (())))
theorem dir_mkview (t : Calc.Gen.Dir) : dirMk (dirView t) = t := by cases t <;> rfl
theorem dir_viewmk (v : dirV) : dirView (dirMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
def dirEquiv : Calc.Gen.Dir ≃ dirV := ⟨dirView,dirMk,dir_mkview,dir_viewmk⟩
noncomputable instance : Primcodable (Calc.Gen.Dir) := Primcodable.ofEquiv _ dirEquiv
theorem dir_view_comp : Computable (dirView : Calc.Gen.Dir → dirV) := (Primrec.of_equiv (e:=dirEquiv)).to_comp
theorem dir_mk_comp : Computable (dirMk : dirV → Calc.Gen.Dir) := (Primrec.of_equiv_symm (e:=dirEquiv)).to_comp
def dir_d0 : Calc.Gen.Dir → Option (Unit)
  | .l => some ()
  | _ => none
theorem dir_d0_comp : Computable (dir_d0 : Calc.Gen.Dir → Option (Unit)) := by
  have h : Computable fun v : dirV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp dir_view_comp).of_eq fun t => by cases t <;> rfl
def dir_d1 : Calc.Gen.Dir → Option (Unit)
  | .r => some ()
  | _ => none
theorem dir_d1_comp : Computable (dir_d1 : Calc.Gen.Dir → Option (Unit)) := by
  have h : Computable fun v : dirV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp dir_view_comp).of_eq fun t => by cases t <;> rfl
def dir_d2 : Calc.Gen.Dir → Option (Unit)
  | .c => some ()
  | _ => none
theorem dir_d2_comp : Computable (dir_d2 : Calc.Gen.Dir → Option (Unit)) := by
  have h : Computable fun v : dirV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp dir_view_comp).of_eq fun t => by cases t <;> rfl
def dir_d3 : Calc.Gen.Dir → Option (Unit)
  | .s => some ()
  | _ => none
theorem dir_d3_comp : Computable (dir_d3 : Calc.Gen.Dir → Option (Unit)) := by
  have h : Computable fun v : dirV => (match v with | .inr (.inr (.inr (x))) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp dir_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.dirCases {t : γ → Calc.Gen.Dir} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → σ} {f3 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .l) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .r) R f1)
    (h2 : RC F (fun c => I c ∧ t c = .c) R f2)
    (h3 : RC F (fun c => I c ∧ t c = .s) R f3) :
    RC F I R fun c => Calc.Gen.Dir.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) := by
  refine RC.stepU (o:=fun c => dir_d0 (t c)) ((h.app dir_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [dir_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [dir_d0])
  refine RC.stepU (o:=fun c => dir_d1 (t c)) ((h.app dir_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [dir_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [dir_d1])
  refine RC.stepU (o:=fun c => dir_d2 (t c)) ((h.app dir_d2_comp).mono fun c h => h.1.1) (h2.mono fun c h => ⟨h.1.1.1,by have := h.2; revert this; cases t c <;> simp [dir_d2]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [dir_d2])
  refine RC.stepU (o:=fun c => dir_d3 (t c)) ((h.app dir_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun c h => ⟨h.1.1.1.1,by have := h.2; revert this; cases t c <;> simp [dir_d3]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [dir_d3])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [dir_d0,dir_d1,dir_d2,dir_d3]
/-! ### `Compose.Op` -/
abbrev copV : Type := Unit ⊕ Unit ⊕ Unit
def copMk : copV → Compose.Op
  | .inl () => .exp
  | .inr (.inl ()) => .mul
  | .inr (.inr (())) => .pow
def copView : Compose.Op → copV
  | .exp  => .inl ()
  | .mul  => .inr (.inl ())
  | .pow  => .inr (.inr (()))
theorem cop_mkview (t : Compose.Op) : copMk (copView t) = t := by cases t <;> rfl
theorem cop_viewmk (v : copV) : copView (copMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
def copEquiv : Compose.Op ≃ copV := ⟨copView,copMk,cop_mkview,cop_viewmk⟩
noncomputable instance : Primcodable (Compose.Op) := Primcodable.ofEquiv _ copEquiv
theorem cop_view_comp : Computable (copView : Compose.Op → copV) := (Primrec.of_equiv (e:=copEquiv)).to_comp
theorem cop_mk_comp : Computable (copMk : copV → Compose.Op) := (Primrec.of_equiv_symm (e:=copEquiv)).to_comp
def cop_d0 : Compose.Op → Option (Unit)
  | .exp => some ()
  | _ => none
theorem cop_d0_comp : Computable (cop_d0 : Compose.Op → Option (Unit)) := by
  have h : Computable fun v : copV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp cop_view_comp).of_eq fun t => by cases t <;> rfl
def cop_d1 : Compose.Op → Option (Unit)
  | .mul => some ()
  | _ => none
theorem cop_d1_comp : Computable (cop_d1 : Compose.Op → Option (Unit)) := by
  have h : Computable fun v : copV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp cop_view_comp).of_eq fun t => by cases t <;> rfl
def cop_d2 : Compose.Op → Option (Unit)
  | .pow => some ()
  | _ => none
theorem cop_d2_comp : Computable (cop_d2 : Compose.Op → Option (Unit)) := by
  have h : Computable fun v : copV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp cop_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.copCases {t : γ → Compose.Op} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .exp) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .mul) R f1)
    (h2 : RC F (fun c => I c ∧ t c = .pow) R f2) :
    RC F I R fun c => Compose.Op.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => cop_d0 (t c)) ((h.app cop_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [cop_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [cop_d0])
  refine RC.stepU (o:=fun c => cop_d1 (t c)) ((h.app cop_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [cop_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [cop_d1])
  refine RC.stepU (o:=fun c => cop_d2 (t c)) ((h.app cop_d2_comp).mono fun c h => h.1.1) (h2.mono fun c h => ⟨h.1.1.1,by have := h.2; revert this; cases t c <;> simp [cop_d2]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [cop_d2])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [cop_d0,cop_d1,cop_d2]
@[rcomp] theorem c_DState_walk : Computable fun p : Walk.DState => p.walk := (Computable.fst.comp dst_view_comp).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_DState_pre : Computable fun p : Walk.DState => p.pre := (Computable.fst.comp (Computable.snd.comp dst_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_DState_block : Computable fun p : Walk.DState => p.block := (Computable.snd.comp (Computable.snd.comp dst_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_idx : Computable fun p : Calc.Line => p.idx := (Computable.fst.comp line_view_comp).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_left : Computable fun p : Calc.Line => p.left := (Computable.fst.comp (Computable.snd.comp line_view_comp)).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_right : Computable fun p : Calc.Line => p.right := (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp line_view_comp))).of_eq fun p => by cases p; rfl
@[rcomp] theorem c_Line_body : Computable fun p : Calc.Line => p.body := (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp line_view_comp))).of_eq fun p => by cases p; rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
