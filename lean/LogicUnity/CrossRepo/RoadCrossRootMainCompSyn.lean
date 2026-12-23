import LogicUnity.CrossRepo.RoadCrossRootMainCompTab
/-!
# The syntax of the recursive class: the programs are computable

Trees, insertions and words: their tapes and their descriptions.
The statements `c_…`, `r_…`, `m_…` are generated, one for each definition on which the translator depends, and proved by the tactics of `RoadCrossRootMainCompTac`. `c_f` says that `f` is `Computable`; `r_f`, for an `f` with functions or budgeted searches among its arguments, is a rule for `RC`; `m_f` is a mutual recursion. The parts with a heading are written by hand.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ### Trees, insertions and words: the tapes of the recursive class -/
/-- The piece `m` of a word along the right side. -/
def pk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat a _,0 => some a
  | .cat _ b,m+1 => pk b m
  | _,_ => none
/-- What stands after the piece `m`. -/
def tk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat _ b,0 => some b
  | .cat _ b,m+1 => tk b m
  | _,_ => none
@[rceq] theorem parts_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.parts m j = (pk w m).elim [] fun a => a.den j := by
  fun_induction pk w m with
  | case1 => rw [Calc.Gen.Wd.parts]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.parts,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.parts] <;> first | assumption | rfl
@[rceq] theorem tl_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.tl m j = (tk w m).elim [] fun a => a.den j := by
  fun_induction tk w m with
  | case1 => rw [Calc.Gen.Wd.tl]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.tl,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.tl] <;> first | assumption | rfl
theorem pk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, pk w m = some a → tsz a < tsz w := by
  fun_induction pk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
theorem tk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, tk w m = some a → tsz a < tsz w := by
  fun_induction tk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
@[rcomp] theorem c_pk : Computable fun p : Calc.Gen.Wd × ℕ => pk p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_tk : Computable fun p : Calc.Gen.Wd × ℕ => tk p.1 p.2 := by comp_rec fun p => p.2
@[rceq] theorem step_eq (s : Calc.Gen.Sp) (j : ℕ) : s.step j = Calc.Gen.Sp.casesOn (motive_2:=fun _ => Pat) s (BOPath.Above.Product.epsStep j) fun i p q => Calc.Gen.stp i p.rows q.rows j := by
  cases s <;> rw [Calc.Gen.Sp.step]
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := pk_sz _ _ ($hc).2; simp_all <;> omega))
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := tk_sz _ _ ($hc).2; simp_all <;> omega))
theorem den_three : (Computable fun p : Calc.Gen.Tr => p.rows) ∧ (Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) ∧
    Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.rows) (g:=fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) (k:=fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p.1) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_rows : Computable fun p : Calc.Gen.Tr => p.rows := den_three.1
@[rcomp] theorem c_Wd_den : Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2 := den_three.2.1
@[rcomp] theorem c_Wd_mkpos : Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := den_three.2.2

@[rcomp] theorem c_Calc_Gen_pureD : Computable fun p : PointerCover.Stack.Expr => @Calc.Gen.pureD p := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_leading : Computable fun p : PointerCover.Stack.Cnf => @PointerCover.Stack.Mixed.Normal.leading p := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_collapse : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Cnf => @PointerCover.Stack.Mixed.Normal.collapse p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
theorem m_PointerCover_Stack_Mixed_Normal_tidy : (RC F (fun p : γ × PointerCover.Stack.Expr => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.Mixed.Normal.tidy p.2) ∧ (RC F (fun p : γ × PointerCover.Stack.Cnf => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.Mixed.Normal.tidySum p.2) := fix_two (fun p => tsz p.2) (fun p => tsz (show PointerCover.Stack.Cnf from p.2)) (by rel_mut) (by rel_mut)
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_tidy : Computable fun p : PointerCover.Stack.Expr => @PointerCover.Stack.Mixed.Normal.tidy p := RC.plain ((m_PointerCover_Stack_Mixed_Normal_tidy (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_tidySum : Computable fun p : PointerCover.Stack.Cnf => @PointerCover.Stack.Mixed.Normal.tidySum p := RC.plain ((m_PointerCover_Stack_Mixed_Normal_tidy (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).2.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_form : Computable fun p : PointerCover.Stack.Mixed => @PointerCover.Stack.Mixed.Normal.form p := by comp
@[rcomb] theorem r_Comp_lft {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Comp.lft (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => @Comp.lft (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_PointerCover_Stack_Diagram_baseStep {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @PointerCover.Stack.Diagram.baseStep (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_firstRows {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.firstRows (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_rename {f0 : γ → ℕ → ℕ} {a1 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.rename (f0 c) (a1 c) := by rel
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_unjump : Computable fun p : ℕ × ℕ => @PointerCover.Stack.Mixed.Parse.unjump p.1 p.2 := by comp
@[rcomb] theorem r_PointerCover_Stack_cost {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @PointerCover.Stack.cost (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_width {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → RawPointerWords.Word} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @PointerCover.Stack.width (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_addr {a0 : γ → ℕ} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → RawPointerWords.Word} {a4 : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.addr (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_emit {a0 : γ → ℕ} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → RawPointerWords.Word} {a4 : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.emit (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_write {a0 : γ → ℕ} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → RawPointerWords.Word} {a4 : γ → RawPointerWords.Word} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.write (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × RawPointerWords.Word × RawPointerWords.Word) => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.write p.2.1 (f1 p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by rel_rec fun p => p.2.2.2.2.length
  exact k.sub (RC.id.pair (h0.pair (h2.pair (h3.pair h4)))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_PointerCover_Stack_body {a0 : γ → ℕ} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → RawPointerWords.Word} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @PointerCover.Stack.body (a0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_build {a0 : γ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → RawPointerWords.Word} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @PointerCover.Stack.build (a0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_indexed {a0 : γ → Pat} {f1 : γ → ℕ → Pat} {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} {a4 : γ → RawPointerWords.Word} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.indexed (a0 c) (f1 c) (f2 c) (a3 c) (a4 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_Diagram_following {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {f3 : γ → ℕ → Pat} {a4 : γ → ℕ} {a5 : γ → RawPointerWords.Word} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f3 p.1 p.2) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @PointerCover.Stack.Diagram.following (f0 c) (a1 c) (a2 c) (f3 c) (a4 c) (a5 c) := by rel
@[rcomb] theorem r_Comp_rowsQ {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → PointerCover.Stack.Mixed} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Comp.rowsQ (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × PointerCover.Stack.Mixed) => I p.1) (fun p => R p.1) fun p => @Comp.rowsQ (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => tsz p.2.2
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_Event_child : Computable fun p : PointerCover.Stack.Mixed.Parse.Event => @PointerCover.Stack.Mixed.Parse.Event.child p := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_spell : Computable fun p : PointerCover.Stack.Mixed.Parse.Events => @PointerCover.Stack.Mixed.Parse.spell p := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_unshift : Computable fun p : ℕ × ℕ × ℕ => @PointerCover.Stack.Mixed.Parse.unshift p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_readLine {α0 : Type} [Primcodable α0] {f1 : γ → PointerCover.Stack.Mixed.Parse.Reader} {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} {a4 : γ → List ℕ} {a5 : γ → Pat} {f6 : γ → PointerCover.Stack.Mixed.Parse.Event → Pat → Option α0} (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F (fun p : γ × (PointerCover.Stack.Mixed.Parse.Event × Pat) => I p.1) (fun p => R p.1) fun p => f6 p.1 p.2.1 p.2.2) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.readLine α0 (f1 c) (f2 c) (a3 c) (a4 c) (a5 c) (f6 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_readStream {f0 : γ → PointerCover.Stack.Mixed.Parse.Reader} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → ℕ} {a4 : γ → List ℕ} {a5 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.readStream (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × (List ℕ) × Pat) => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.Mixed.Parse.readStream (f0 p.1) (f1 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h2.pair (h3.pair (h4.pair h5)))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_finish {f0 : γ → ℕ → Pat} {f1 : γ → PointerCover.Stack.Mixed.Parse.Reader} {a2 : γ → PointerCover.Stack.Mixed} {a3 : γ → PointerCover.Stack.Mixed} {a4 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.finish (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_readMove {f0 : γ → ℕ → Pat} {f1 : γ → PointerCover.Stack.Mixed.Parse.Reader} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.readMove (f0 c) (f1 c) (a2 c) := by rel
@[rcomb] theorem r_Comp_descQ {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Comp.descQ (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Comp.descQ (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_PointerCover_Stack_Mixed_Parse_readRows {f0 : γ → ℕ → Pat} {a1 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @PointerCover.Stack.Mixed.Parse.readRows (f0 c) (a1 c) := by rel
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_extendBase : Computable fun p : Pat × ℕ => @PointerCover.Stack.Mixed.Parse.extendBase p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Parse_decode : Computable fun p : Pat × Pat => @PointerCover.Stack.Mixed.Parse.decode p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_Normal_describe : Computable fun p : Pat × Pat => @PointerCover.Stack.Mixed.Normal.describe p.1 p.2 := by comp
@[rcomp] theorem c_RawNodeProjection_skeletal : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @RawNodeProjection.skeletal p := by comp
@[rcomp] theorem c_RawNodeProjection_skeleton : Computable fun p : Pat => @RawNodeProjection.skeleton p := by comp
@[rcomp] theorem c_Calc_pureOK : Computable fun p : Pat => @Calc.pureOK p := by comp
@[rcomp] theorem c_PointerCover_Stack_code : Computable fun p : RawPointerWords.Word => @PointerCover.Stack.code p := by comp
@[rcomp] theorem c_PointerCover_Stack_note : Computable fun p : RawPointerWords.Word => @PointerCover.Stack.note p := by comp
@[rcomp] theorem c_RawPointerWords_pointer : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @RawPointerWords.pointer p := by comp
@[rcomp] theorem c_RawPointerWords_decode : Computable fun p : Pat => @RawPointerWords.decode p := by comp
@[rcomp] theorem c_PointerCover_Stack_score : Computable fun p : Pat => @PointerCover.Stack.score p := by comp
@[rcomp] theorem c_Compose_Tm_scoreTm : Computable fun p : Pat => @Compose.Tm.scoreTm p := by comp
@[rcomp] theorem c_Compose_Tm_pureAlt : Computable fun p : Pat => @Compose.Tm.pureAlt p := by comp
@[rcomp] theorem c_Compose_Tm_lead : Computable fun p : Compose.Tm => @Compose.Tm.lead p := by comp
@[rcomp] theorem c_Compose_Tm_mulPow : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.mulPow p.1 p.2 := by comp
@[rcomb] theorem r_Compose_Tm_selfAlt {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Compose.Tm.selfAlt (f0 c) (a1 c) := by rel
@[rcomp] theorem c_BOPath_Above_Product_advance : Computable fun p : Pat => @BOPath.Above.Product.advance p := by comp
@[rcomp] theorem c_Compose_Tm_nextTm : Computable fun p : Compose.Tm => @Compose.Tm.nextTm p := by comp
@[rcomb] theorem r_Compose_Tm_nextAlt {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Compose.Tm.nextAlt (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Calc_firstSome {α0 : Type} [Primcodable α0] {f1 : γ → ℕ → Option α0} {a2 : γ → ℕ} (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Calc.firstSome α0 (f1 c) (a2 c) := by 
  have k : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => @Calc.firstSome α0 (f1 p.1) p.2 := by rel_rec fun p => p.2
  exact k.sub (RC.id.pair h2) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Compose_Tm_unjump : Computable fun p : ℕ × ℕ × ℕ => @Compose.Tm.unjump p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Compose_Tm_unlayer : Computable fun p : ℕ × ℕ × Pat => @Compose.Tm.unlayer p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Compose_Tm_nat : Computable fun p : Compose.Tm => @Compose.Tm.nat p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Compose_Tm_indexTm : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.indexTm p.1 p.2 := by comp
@[rcomb] theorem r_Compose_Tm_cutAt {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Tm.cutAt (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_Tm_expo {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Tm.expo (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Compose.Tm.expo (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_RawFrozenSuffixCopy_Lift : Computable fun p : ℕ × Pat => @RawFrozenSuffixCopy.Lift p.1 p.2 := by comp
@[rcomp] theorem c_BOPath_Above_stack : Computable fun p : Pat × Pat => @BOPath.Above.stack p.1 p.2 := by comp
@[rcomp] theorem c_Calc_reps : Computable fun p : Pat × ℕ => @Calc.reps p.1 p.2 := by comp
@[rcomp] theorem c_Calc_sumRows : Computable fun p : Calc.Digits => @Calc.sumRows p := by comp_rec fun p => p.length
@[rcomb] theorem r_Walk_firstOk {f0 : γ → ℕ → Bool} {a1 : γ → ℕ} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.firstOk (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => @Walk.firstOk (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Walk_cutWalk : Computable fun p : Walk.DState × ℕ => @Walk.cutWalk p.1 p.2 := by comp
@[rcomb] theorem r_TrackA_Raw_optMap {α0 : Type} [Primcodable α0] {α1 : Type} [Primcodable α1] {f2 : γ → α0 → Option α1} {a3 : γ → List α0} (h2 : RC F (fun p : γ × ((α0)) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @LogicUnity.TrackA.Raw.optMap α0 α1 (f2 c) (a3 c) := by 
  have k : RC F (fun p : γ × ((List α0)) => I p.1) (fun p => R p.1) fun p => @LogicUnity.TrackA.Raw.optMap α0 α1 (f2 p.1) p.2 := by rel_rec fun p => p.2.length
  exact k.sub (RC.id.pair h3) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_TrackA_Raw_apEntry : Computable fun p : LogicUnity.TrackA.Raw.Row × ℕ × ℕ => @LogicUnity.TrackA.Raw.apEntry p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_TrackA_Raw_ap : Computable fun p : LogicUnity.TrackA.Raw.Row × LogicUnity.TrackA.Raw.Row × ℕ => @LogicUnity.TrackA.Raw.ap p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_TrackA_Raw_copiedWith : Computable fun p : Pat × LogicUnity.TrackA.Raw.Row × ℕ => @LogicUnity.TrackA.Raw.copiedWith p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_TrackA_Raw_copied : Computable fun p : Pat => @LogicUnity.TrackA.Raw.copied p := by comp
@[rcomp] theorem c_TrackA_Raw_kind : Computable fun p : Pat => @LogicUnity.TrackA.Raw.kind p := by comp
@[rcomp] theorem c_TrackA_Raw_case : Computable fun p : Pat => @LogicUnity.TrackA.Raw.case p := by comp
@[rcomp] theorem c_Walk_childRows : Computable fun p : Pat × ℕ => @Walk.childRows p.1 p.2 := by comp
@[rcomp] theorem c_Calc_initial : Computable fun p : Pat => @Calc.initial p := by comp
@[rcomp] theorem c_Walk_copyWalk : Computable fun p : Walk.DState × Pat × ℕ => @Walk.copyWalk p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Walk_dstep {f0 : γ → List Walk.Step → Bool} {a1 : γ → ℕ} {a2 : γ → Walk.DState} (h0 : RC F (fun p : γ × ((List Walk.Step)) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.dstep (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Walk_dloop {f0 : γ → List Walk.Step → Bool} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Walk.DState} (h0 : RC F (fun p : γ × ((List Walk.Step)) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.dloop (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × Walk.DState) => I p.1) (fun p => R p.1) fun p => @Walk.dloop (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_ceilingRows {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.ceilingRows (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Walk_digitsAt {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {f2 : γ → List Walk.Step → Bool} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F (fun p : γ × ((List Walk.Step)) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.digitsAt (f0 c) (a1 c) (f2 c) (a3 c) := by rel
@[rcomp] theorem c_Walk_strictS : Computable fun p : Pat × Walk.Step => @Walk.strictS p.1 p.2 := by comp
@[rcomp] theorem c_Walk_cdrops : Computable fun p : Pat × (List Walk.Step) => @Walk.cdrops p.1 p.2 := by comp_rec fun p => p.2.length
@[rcomp] theorem c_Walk_cscanE : Computable fun p : ℕ × Pat × Pat × (List Walk.Step) × (List Walk.Step) => @Walk.cscanE p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by comp_rec fun p => p.1
@[rcomb] theorem r_Walk_ltE {f0 : γ → ℕ → Pat} {a1 : γ → Walk.CutAddr} {a2 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.ltE (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Walk_nameOracle {f0 : γ → ℕ → Pat} {a1 : γ → Walk.CutAddr} {a2 : γ → ℕ} {a3 : γ → List Walk.Step} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.nameOracle (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Walk_digitsOf {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.digitsOf (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Compose_Tm_readName {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Tm.readName (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_Tm_pathLeaf {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Tm.pathLeaf (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_leafG : Computable fun p : ℕ × Pat => @Calc.Gen.leafG p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_asExpr : Computable fun p : Calc.Gen.Desc => @Calc.Gen.asExpr p := by comp
@[rcomp] theorem c_Calc_powN : Computable fun p : NONote => @Calc.powN p := by comp
@[rcomp] theorem c_Calc_Gen_noteOf : Computable fun p : PointerCover.Stack.Cnf => @Calc.Gen.noteOf p := by comp_rec fun p => tsz (show PointerCover.Stack.Cnf from p)
@[rcomp] theorem c_Calc_Gen_Desc_add : Computable fun p : Calc.Gen.Desc × PointerCover.Stack.Cnf => @Calc.Gen.Desc.add p.1 p.2 := by comp
@[rcomp] theorem c_Calc_wDigit : Computable fun p : ℕ => @Calc.wDigit p := by comp
@[rcomp] theorem c_Calc_Gen_opAmt : Computable fun p : Calc.Gen.Op × PointerCover.Stack.Cnf => @Calc.Gen.opAmt p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_fineB : Computable fun p : ℕ × PointerCover.Stack.Expr => @Calc.Gen.fineB p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_fineSumB : Computable fun p : ℕ × PointerCover.Stack.Cnf => @Calc.Gen.fineSumB p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_headS : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Cnf => @Calc.Gen.headS p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_maxE : Computable fun p : PointerCover.Stack.Expr × PointerCover.Stack.Expr => @Calc.Gen.maxE p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_topE : Computable fun p : PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Cnf => @Calc.Gen.topE p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_idxS : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × ℕ × PointerCover.Stack.Expr => @Calc.Gen.idxS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by comp_rec fun p => p.2.2.2.1
@[rcomp] theorem c_Calc_Gen_idxDS : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × Calc.Gen.Desc => @Calc.Gen.idxDS p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_finish : Computable fun p : Calc.Gen.Op × ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × Calc.Gen.Desc × PointerCover.Stack.Cnf => @Calc.Gen.finish p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_finS : Computable fun p : Calc.Gen.Op × Calc.Gen.SKey × Calc.Gen.Desc × PointerCover.Stack.Cnf => @Calc.Gen.finS p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_cmpG : Computable fun p : Calc.Gen.Desc × Calc.Gen.Desc => @Calc.Gen.cmpG p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_under : Computable fun p : Calc.Gen.Desc × PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Expr => @Calc.Gen.under p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_lowLead : Computable fun p : Calc.Gen.Desc × PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Cnf => @Calc.Gen.lowLead p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_sameK : Computable fun p : Calc.Gen.Key × Calc.Gen.Key => @Calc.Gen.sameK p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_lowOK : Computable fun p : Calc.Gen.Desc × ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr × PointerCover.Stack.Cnf => @Calc.Gen.lowOK p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_absorb : Computable fun p : Calc.Gen.Desc × Calc.Gen.Key × Calc.Gen.Key × PointerCover.Stack.Cnf => @Calc.Gen.absorb p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_absorbS : Computable fun p : Calc.Gen.Desc × Calc.Gen.SKey × Calc.Gen.SKey × PointerCover.Stack.Cnf => @Calc.Gen.absorbS p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_toNote : Computable fun p : Compose.Tm => @Calc.Gen.toNote p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_smallG : Computable fun p : ℕ × Pat => @Calc.Gen.smallG p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_rpO : Computable fun p : ℕ × ℕ => @Calc.Gen.rpO p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_Calc_Gen_rpN : Computable fun p : ℕ × ℕ => @Calc.Gen.rpN p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_towO : Computable fun p : ℕ => @Calc.Gen.towO p := by comp_rec fun p => p
@[rcomp] theorem c_Calc_Gen_towN : Computable fun p : ℕ => @Calc.Gen.towN p := by comp
@[rcomp] theorem c_Calc_Gen_Wd_shut : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.shut p := by comp
@[rcomp] theorem c_Calc_Gen_Sp_has : Computable fun p : Pat × Calc.Gen.Sp => @Calc.Gen.Sp.has p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Wd_has : Computable fun p : Pat × Calc.Gen.Wd => @Calc.Gen.Wd.has p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_Calc_Gen_sameS : Computable fun p : Calc.Gen.SKey × Calc.Gen.SKey => @Calc.Gen.sameS p.1 p.2 := by comp
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
