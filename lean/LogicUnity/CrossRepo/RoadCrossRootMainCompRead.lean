import LogicUnity.CrossRepo.RoadCrossRootMainCompSyn
/-!
# The readers: the programs are computable

The reader of the recursive class, the readers of terms, and the clause `clauseK` for the leaves.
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

/-! ### The sums of the words: the reader of the recursive class -/
/-- The last insertion of a word. -/
def lstS : Calc.Gen.Wd → Option Calc.Gen.Sp
  | .one s => some s
  | .put s _ => some s
  | .sm s _ _ => some s
  | .cat _ b => lstS b
  | .cap s _ => some s
  | .inn s _ => some s
  | .ptr s _ _ => some s
  | .ovr s _ _ _ => some s
  | .nst s _ _ _ => some s
  | .hi s _ _ => some s
  | .mk s _ _ _ => some s
@[rceq] theorem fin_eq (w : Calc.Gen.Wd) (k : Calc.Gen.SKey) : w.fin k = ((lstS w).bind fun s => s.key.map (Calc.Gen.sameS k)).getD false := by
  fun_induction lstS w with
  | case4 a b ih => rw [Calc.Gen.Wd.fin,ih]
  | _ => rw [Calc.Gen.Wd.fin]; rfl
theorem lstS_sz (w : Calc.Gen.Wd) : ∀ {s}, lstS w = some s → tsz s < tsz w := by
  fun_induction lstS w with
  | case4 a b ih => intro s h; have := ih h; simp; omega
  | _ => intro s h; cases h; simp <;> omega
@[rcomp] theorem c_lstS : Computable fun w : Calc.Gen.Wd => lstS w := by comp_rec fun w => tsz w
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := lstS_sz _ ($hc).2; simp_all <;> omega))
theorem desc_three : (Computable fun p : Calc.Gen.Tr => p.desc) ∧ (Computable fun p : Calc.Gen.Sp => p.key) ∧
    Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.desc) (g:=fun p : Calc.Gen.Sp => p.key) (k:=fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_desc : Computable fun p : Calc.Gen.Tr => p.desc := desc_three.1
@[rcomp] theorem c_Sp_key : Computable fun p : Calc.Gen.Sp => p.key := desc_three.2.1
@[rcomp] theorem c_Wd_inc : Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := desc_three.2.2

@[rcomp] theorem c_Calc_Gen_catT : Computable fun p : (List (ℕ × Calc.Gen.Wd)) => @Calc.Gen.catT p := by comp
@[rcomp] theorem c_Calc_Gen_keyLt : Computable fun p : Calc.Gen.Key × Calc.Gen.Key => @Calc.Gen.keyLt p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_skeyLt : Computable fun p : Calc.Gen.SKey × Calc.Gen.SKey => @Calc.Gen.skeyLt p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Wd_atoms : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.atoms p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_Wd_big : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.big p := by comp
@[rcomp] theorem c_Calc_Gen_markA : Computable fun p : ℕ × (List (ℕ × Calc.Gen.Wd)) => @Calc.Gen.markA p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_findCut : Computable fun p : ℕ × Calc.Gen.Wd × ℕ => @Calc.Gen.findCut p.1 p.2.1 p.2.2 := by comp_rec fun p => tsz p.2.1
@[rcomp] theorem c_Calc_Gen_markS : Computable fun p : ℕ × (List (ℕ × Calc.Gen.Wd)) => @Calc.Gen.markS p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Wd_splits : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.splits p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_unwT : Computable fun p : ℕ × ℕ × ℕ × Calc.Gen.Wd => @Calc.Gen.unwT p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_Calc_Gen_joinT : Computable fun p : (List Calc.Gen.Wd) => @Calc.Gen.joinT p := by comp_rec fun p => p.length
@[rcomp] theorem c_Calc_Gen_unrel : Computable fun p : ℕ × ℕ × Pat => @Calc.Gen.unrel p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_headOK : Computable fun p : Pat => @Calc.Gen.headOK p := by comp
@[rcomp] theorem c_Calc_Gen_nextOK : Computable fun p : ℕ × Pat => @Calc.Gen.nextOK p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_isPureT : Computable fun p : Calc.Gen.Tr => @Calc.Gen.isPureT p := by comp
@[rcomb] theorem r_Calc_Gen_spsAt {f0 : γ → Pat → Option Calc.Gen.Tr} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.spsAt (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_scanT {a0 : γ → ℕ} {f1 : γ → Pat → Option Calc.Gen.Tr} {a2 : γ → ℕ} {a3 : γ → ℕ} {a4 : γ → Pat} {a5 : γ → List (ℕ × Calc.Gen.Wd)} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Calc.Gen.scanT (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × ℕ × Pat × (List (ℕ × Calc.Gen.Wd))) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.scanT p.2.1 (f1 p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h0.pair (h2.pair (h3.pair (h4.pair h5))))) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_Gen_Sp_trees : Computable fun p : Calc.Gen.Sp => @Calc.Gen.Sp.trees p := by comp
@[rcomp] theorem c_Calc_Gen_Wd_trees : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.trees p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_Wd_max : Computable fun p : Calc.Gen.Desc × Calc.Gen.Wd => @Calc.Gen.Wd.max p.1 p.2 := by comp
@[rcomp] theorem c_Calc_innRows : Computable fun p : Pat => @Calc.innRows p := by comp
@[rcomp] theorem c_Calc_Gen_guessT : Computable fun p : ℕ × ℕ × Pat => @Calc.Gen.guessT p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_Calc_Gen_treeF : Computable fun p : ℕ × Pat => @Calc.Gen.treeF p.1 p.2 := by comp
@[rcomp] theorem c_Walk_countMv : Computable fun p : ℕ × (List Bool) => @Walk.countMv p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Walk_countBl : Computable fun p : ℕ × ℕ × (List Bool) => @Walk.countBl p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_Walk_unK : Computable fun p : ℕ × (List Bool) => @Walk.unK p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Walk_isNode : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @Walk.isNode p := by comp
@[rcomp] theorem c_Walk_stepS : Computable fun p : Pat => @Walk.stepS p := by comp
@[rcomp] theorem c_Calc_Gen_srcG : Computable fun p : Pat => @Calc.Gen.srcG p := by comp
@[rcomp] theorem c_Calc_Gen_cutRows : Computable fun p : Calc.Gen.Op × Pat => @Calc.Gen.cutRows p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_cutOp : Computable fun p : Calc.Gen.Op × ℕ × Pat => @Calc.Gen.cutOp p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_unl : Computable fun p : ℕ × ℕ × Pat => @Calc.Gen.unl p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Calc_Gen_candAt {f0 : γ → Pat → Option Calc.Gen.Desc} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → ℕ} {a4 : γ → ℕ} {a5 : γ → ℕ} {a6 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) : RC F I R fun c => @Calc.Gen.candAt (f0 c) (a1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) := by rel
@[rcomb] theorem r_Calc_Gen_cands {f0 : γ → Pat → Option Calc.Gen.Desc} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.cands (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_Cand_key : Computable fun p : Calc.Gen.Cand => @Calc.Gen.Cand.key p := by comp
@[rcomp] theorem c_Calc_Gen_SCand_key : Computable fun p : Calc.Gen.SCand => @Calc.Gen.SCand.key p := by comp
@[rcomp] theorem c_Calc_Gen_Cand_step : Computable fun p : Calc.Gen.Cand × ℕ => @Calc.Gen.Cand.step p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_SCand_step : Computable fun p : Calc.Gen.SCand × ℕ => @Calc.Gen.SCand.step p.1 p.2 := by comp
@[rcomb] theorem r_Calc_Gen_wants {a0 : γ → Option Pat} {f1 : γ → Pat → Bool} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) : RC F I R fun c => @Calc.Gen.wants (a0 c) (f1 c) := by rel
@[rcomp] theorem c_Calc_Gen_SCand_has : Computable fun p : Pat × Calc.Gen.SCand => @Calc.Gen.SCand.has p.1 p.2 := by comp
@[rcomb] theorem r_Calc_Gen_atomT {a0 : γ → ℕ} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → Calc.Gen.Desc} {a3 : γ → Option Pat} {a4 : γ → Calc.Gen.SKey} {a5 : γ → Calc.Gen.SCand} {a6 : γ → ℕ} {a7 : γ → Pat} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) : RC F I R fun c => @Calc.Gen.atomT (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) := by rel
@[rcomp] theorem c_Calc_Gen_splits : Computable fun p : (Option Pat) => @Calc.Gen.splits p := by comp
@[rcomb] theorem r_Calc_Gen_readSp {f0 : γ → Option Pat → ℕ → Pat → Option PointerCover.Stack.Cnf} {a1 : γ → List ℕ} {a2 : γ → Option Pat} {a3 : γ → ℕ} {a4 : γ → Pat} (h0 : RC F (fun p : γ × ((Option Pat) × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2.1 p.2.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @Calc.Gen.readSp (f0 c) (a1 c) (a2 c) (a3 c) (a4 c) := by 
  have k : RC F (fun p : γ × ((List ℕ) × (Option Pat) × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.readSp (f0 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by rel_rec fun p => p.2.1.length
  exact k.sub (RC.id.pair (h1.pair (h2.pair (h3.pair h4)))) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_Gen_cdn : Computable fun p : (Option Bool) × ℕ => @Calc.Gen.cdn p.1 p.2 := by comp
@[rcomb] theorem r_Calc_Gen_rdA {f0 : γ → Option Pat → Calc.Gen.SKey → ℕ → Pat → Option PointerCover.Stack.Cnf} {a1 : γ → List Calc.Gen.SCand} {a2 : γ → Calc.Gen.Desc} {a3 : γ → ℕ} {a4 : γ → ℕ} {a5 : γ → Option Bool} {a6 : γ → Option Pat} {a7 : γ → Calc.Gen.SKey} {a8 : γ → ℕ} {a9 : γ → Pat} {a10 : γ → ℕ} (h0 : RC F (fun p : γ × ((Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) (h9 : RC F I R a9) (h10 : RC F I R a10) : RC F I R fun c => @Calc.Gen.rdA (f0 c) (a1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) (a9 c) (a10 c) := by 
  have k : RC F (fun p : γ × ((List Calc.Gen.SCand) × Calc.Gen.Desc × ℕ × ℕ × (Option Bool) × (Option Pat) × Calc.Gen.SKey × ℕ × Pat × ℕ) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.rdA (f0 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2 := by rel_rec fun p => p.2.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair (h8.pair (h9.pair h10)))))))))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_rdT {f0 : γ → Option Pat → Calc.Gen.SKey → ℕ → Pat → Option PointerCover.Stack.Cnf} {a1 : γ → List Calc.Gen.SCand} {a2 : γ → Calc.Gen.Desc} {a3 : γ → ℕ} {a4 : γ → ℕ} {a5 : γ → ℕ} {a6 : γ → Option Pat} {a7 : γ → Calc.Gen.SKey} {a8 : γ → ℕ} {a9 : γ → Pat} {a10 : γ → ℕ} (h0 : RC F (fun p : γ × ((Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) (h9 : RC F I R a9) (h10 : RC F I R a10) : RC F I R fun c => @Calc.Gen.rdT (f0 c) (a1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) (a9 c) (a10 c) := by 
  have k : RC F (fun p : γ × ((List Calc.Gen.SCand) × Calc.Gen.Desc × ℕ × ℕ × ℕ × (Option Pat) × Calc.Gen.SKey × ℕ × Pat × ℕ) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.rdT (f0 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2 := by rel_rec fun p => p.2.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair (h8.pair (h9.pair h10)))))))))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_shutT {a0 : γ → ℕ} {f1 : γ → Bool → Option Pat → Calc.Gen.SKey → ℕ → Pat → Option PointerCover.Stack.Cnf} {a2 : γ → List Calc.Gen.SCand} {a3 : γ → Calc.Gen.Desc} {a4 : γ → Bool} {a5 : γ → Option Pat} {a6 : γ → Calc.Gen.SKey} {a7 : γ → ℕ} {a8 : γ → Pat} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × (Bool × (Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) : RC F I R fun c => @Calc.Gen.shutT (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) := by rel
@[rcomb] theorem r_Calc_Gen_wordT {a0 : γ → ℕ} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → List Calc.Gen.SCand} {a3 : γ → Calc.Gen.Desc} {a4 : γ → ℕ} {a5 : γ → Bool} {a6 : γ → Option Pat} {a7 : γ → Calc.Gen.SKey} {a8 : γ → ℕ} {a9 : γ → Pat} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) (h9 : RC F I R a9) : RC F I R fun c => @Calc.Gen.wordT (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) (a9 c) := by 
  have k : RC F (fun p : γ × (ℕ × (List Calc.Gen.SCand) × Calc.Gen.Desc × ℕ × Bool × (Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.wordT p.2.1 (f1 p.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by rel_rec fun p => p.2.2.2.2.1
  exact k.sub (RC.id.pair (h0.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair (h8.pair h9))))))))) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_Gen_boundsT : Computable fun p : (List Calc.Gen.SCand) × ℕ × Pat => @Calc.Gen.boundsT p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Calc_Gen_rowT {a0 : γ → ℕ} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → Calc.Gen.Op} {a3 : γ → Calc.Gen.Desc} {a4 : γ → ℕ} {a5 : γ → Pat} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Calc.Gen.rowT (a0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by rel
@[rcomp] theorem c_Calc_Gen_readT : Computable fun p : ℕ × ℕ × Pat => @Calc.Gen.readT p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_Calc_Gen_treeD : Computable fun p : ℕ × Pat => @Calc.Gen.treeD p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_treeG : Computable fun p : ℕ × Pat => @Calc.Gen.treeG p.1 p.2 := by comp
@[rcomp] theorem c_DotCrossRootGapCompile_name : Computable fun p : ℕ × NONote => @DotCrossRootGapCompile.name p.1 p.2 := by comp
@[rcomp] theorem c_Walk_toE : Computable fun p : Walk.CutAddr => @Walk.toE p := by comp
theorem m_Calc_lastStage : (RC F (fun p : γ × PointerCover.Stack.Expr => I p.1) (fun p => R p.1) fun p => @Calc.lastStage p.2) ∧ (RC F (fun p : γ × PointerCover.Stack.Cnf => I p.1) (fun p => R p.1) fun p => @Calc.lastSum p.2) := fix_two (fun p => tsz p.2) (fun p => tsz (show PointerCover.Stack.Cnf from p.2)) (by rel_mut) (by rel_mut)
@[rcomp] theorem c_Calc_lastStage : Computable fun p : PointerCover.Stack.Expr => @Calc.lastStage p := RC.plain ((m_Calc_lastStage (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_Calc_lastSum : Computable fun p : PointerCover.Stack.Cnf => @Calc.lastSum p := RC.plain ((m_Calc_lastStage (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).2.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_Walk_done : Computable fun p : Pat × Pat => @Walk.done p.1 p.2 := by comp
@[rcomp] theorem c_Walk_pick : Computable fun p : Pat × Pat × ℕ => @Walk.pick p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Walk_navStep : Computable fun p : ℕ × Pat × Pat => @Walk.navStep p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Walk_nav : Computable fun p : ℕ × Pat × Pat => @Walk.nav p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Walk_lessRun : Computable fun p : Pat × Pat × ℕ => @Walk.lessRun p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Walk_lessC {a0 : γ → Pat} {a1 : γ → Pat} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Walk.lessC (a0 c) (a1 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_earlierR {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → Calc.Line} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (hn : RC F I R n) : RC F I R fun c => (@Walk.earlierR (a0 c) (a1 c) (a2 c) (a3 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_chooseBaseR {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → List Calc.Line} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (hn : RC F I R n) : RC F I R fun c => (@Walk.chooseBaseR (a0 c) (a1 c) (a2 c) (a3 c)).run (n c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat × Pat × (List Calc.Line) × ℕ) => I p.1) (fun p => R p.1) fun p => (@Walk.chooseBaseR p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1).run p.2.2.2.2.2 := by rel_rec fun p => p.2.2.2.2.1.length
  exact k.sub (RC.id.pair (h0.pair (h1.pair (h2.pair (h3.pair hn))))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_debitR {a0 : γ → Pat} {a1 : γ → List Pat} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Walk.debitR (a0 c) (a1 c)).run (n c) := by rel
@[rcomp] theorem c_Calc_countIn : Computable fun p : Pat × Calc.Digits => @Calc.countIn p.1 p.2 := by comp
@[rcomp] theorem c_Calc_collectDigits : Computable fun p : (List Pat) => @Calc.collectDigits p := by comp_rec fun p => p.length
@[rcomp] theorem c_BOPath_Above_Product_back : Computable fun p : ℕ × ℕ => @BOPath.Above.Product.back p.1 p.2 := by comp
@[rcomb] theorem r_BOPath_Above_Product_feed {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @BOPath.Above.Product.feed (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Walk_spendStepR {f0 : γ → ℕ → Pat} {a1 : γ → Pat × List Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Walk.spendStepR (f0 c) (a1 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_spendR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → List Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@Walk.spendR (f0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomb] theorem r_Calc_writeAtPair {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.writeAtPair (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Walk_passStepR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@Walk.passStepR (f0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_passR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@Walk.passR (f0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomb] theorem r_Calc_scanAt {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.scanAt (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_padded : Computable fun p : (List Pat) => @Calc.padded p := by comp
@[rcomb] theorem r_Walk_afterScanR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → List Pat} {a4 : γ → Pat × Bool} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) : RC F I R fun c => (@Walk.afterScanR (f0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_runScanR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → Pat} {a4 : γ → List Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) : RC F I R fun c => (@Walk.runScanR (f0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_runMoveR {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → Pat} {a4 : γ → List Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) : RC F I R fun c => (@Walk.runMoveR (f0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
@[rcomb] theorem r_Walk_recordR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Calc.Result} {a3 : γ → Calc.Result} {a4 : γ → Calc.Letters} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) : RC F I R fun c => (@Walk.recordR (f0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
@[rcomp] theorem c_ONote_sub : Computable fun p : ONote × ONote => @ONote.sub p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomb] theorem r_Calc_cutP {f0 : γ → ONote → Pat} {a1 : γ → Pat} {a2 : γ → ONote} {a3 : γ → ONote} (h0 : RC F (fun p : γ × ONote => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.cutP (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (Pat × ONote × ONote) => I p.1) (fun p => R p.1) fun p => @Calc.cutP (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => tsz p.2.2.2
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_smallTower : Computable fun p : ℕ => @Calc.smallTower p := by comp
@[rcomp] theorem c_Calc_towerExp : Computable fun p : ℕ => @Calc.towerExp p := by comp_rec fun p => p
@[rcomp] theorem c_Calc_cutT : Computable fun p : ℕ × ONote => @Calc.cutT p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Calc_lev : Computable fun p : ONote => @Calc.lev p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_cutOf : Computable fun p : ONote => @Calc.cutOf p := by comp
@[rcomp] theorem c_Calc_putLetter : Computable fun p : Calc.Result × Pat × Calc.Letters => @Calc.putLetter p.1 p.2.1 p.2.2 := by comp
theorem m_Calc_Gen_writeC {f0 : γ → ℕ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) : (RC F (fun p : γ × (PointerCover.Stack.Expr × ℕ) => I p.1) (fun p => R p.1) fun p => (@Calc.Gen.writeC (f0 p.1) p.2.1).run p.2.2) ∧ (RC F (fun p : γ × (PointerCover.Stack.Cnf × ℕ) => I p.1) (fun p => R p.1) fun p => (@Calc.Gen.writeCS (f0 p.1) p.2.1).run p.2.2) := fix_two (fun p => tsz p.2.1) (fun p => tsz (show PointerCover.Stack.Cnf from p.2.1)) (by rel_mut) (by rel_mut)
@[rcomb] theorem r_Calc_Gen_writeC {f0 : γ → ℕ → Pat} {a1 : γ → PointerCover.Stack.Expr} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Calc.Gen.writeC (f0 c) (a1 c)).run (n c) := (m_Calc_Gen_writeC h0).1.sub (RC.id.pair (h1.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_writeCS {f0 : γ → ℕ → Pat} {a1 : γ → PointerCover.Stack.Cnf} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Calc.Gen.writeCS (f0 c) (a1 c)).run (n c) := (m_Calc_Gen_writeC h0).2.sub (RC.id.pair (h1.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_nameFor {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.nameFor (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Walk_atRootR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@Walk.atRootR (f0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomb] theorem r_Calc_Gen_idxNameC {f0 : γ → ℕ → Pat} {a1 : γ → PointerCover.Stack.Expr} {a2 : γ → PointerCover.Stack.Cnf} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@Calc.Gen.idxNameC (f0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomp] theorem c_Calc_Gen_nameC : Computable fun p : ℕ × Calc.Gen.Desc => @Calc.Gen.nameC p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_treeC : Computable fun p : ℕ × Pat => @Calc.Gen.treeC p.1 p.2 := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_coloredCNF : Computable fun p : PointerCover.Stack.Script => @DotCrossRootJunkWord.coloredCNF p := by comp_rec fun p => tsz p
@[rcomp] theorem c_DotCrossRootJunkWord_wordNote : Computable fun p : DotCrossRootJunkWord.Word => @DotCrossRootJunkWord.wordNote p := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_noMOK : Computable fun p : Pat => @DotCrossRootJunkWord.noMOK p := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_label : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @DotCrossRootJunkWord.label p := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_colorWord : Computable fun p : Pat => @DotCrossRootJunkWord.colorWord p := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_compileState : Computable fun p : Pat => @DotCrossRootJunkWord.compileState p := by comp
@[rcomp] theorem c_DotCrossRootJunkWord_noteFor : Computable fun p : Pat => @DotCrossRootJunkWord.noteFor p := by comp
@[rcomp] theorem c_Compose_Tm_push : Computable fun p : Pat × Calc.Digits => @Compose.Tm.push p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Tm_digs : Computable fun p : Compose.Tm => @Compose.Tm.digs p := by comp_rec fun p => tsz p
@[rcomb] theorem r_Compose_Tm_termName {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Compose.Tm} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Tm.termName (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_DotCrossRootJunkWord_clearName : Computable fun p : ℕ × Pat => @DotCrossRootJunkWord.clearName p.1 p.2 := by comp
@[rcomp] theorem c_DotCrossRootGapTermParse_noteOf : Computable fun p : Compose.Tm => @DotCrossRootGapTermParse.noteOf p := by comp_rec fun p => tsz p
@[rcomp] theorem c_DotCrossRootGapTermParse_absorbedIndex : Computable fun p : Compose.Tm × Compose.Tm => @DotCrossRootGapTermParse.absorbedIndex p.1 p.2 := by comp
@[rcomp] theorem c_DotCrossRootGapTermParse_fullIndex : Computable fun p : Compose.Tm × Compose.Tm => @DotCrossRootGapTermParse.fullIndex p.1 p.2 := by comp
@[rcomb] theorem r_DotCrossRootGapTermParse_extraCut {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @DotCrossRootGapTermParse.extraCut (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_DotCrossRootGapTermParse_cutAtG {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @DotCrossRootGapTermParse.cutAtG (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_DotCrossRootGapTermParse_expoG {f0 : γ → Pat → Option Compose.Tm} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @DotCrossRootGapTermParse.expoG (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @DotCrossRootGapTermParse.expoG (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_atomL {f0 : γ → Pat → Option NONote} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → Calc.Gen.Desc} {a3 : γ → Option Pat} {a4 : γ → Calc.Gen.SKey} {a5 : γ → Calc.Gen.SCand} {a6 : γ → ℕ} {a7 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) : RC F I R fun c => @Calc.Gen.atomL (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) := by rel
@[rcomb] theorem r_Calc_Gen_shutL {f0 : γ → Pat → Option NONote} {f1 : γ → Bool → Option Pat → Calc.Gen.SKey → ℕ → Pat → Option PointerCover.Stack.Cnf} {a2 : γ → List Calc.Gen.SCand} {a3 : γ → Calc.Gen.Desc} {a4 : γ → Bool} {a5 : γ → Option Pat} {a6 : γ → Calc.Gen.SKey} {a7 : γ → ℕ} {a8 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × (Bool × (Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) : RC F I R fun c => @Calc.Gen.shutL (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) := by rel
@[rcomb] theorem r_Calc_Gen_wordL {f0 : γ → Pat → Option NONote} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → List Calc.Gen.SCand} {a3 : γ → Calc.Gen.Desc} {a4 : γ → ℕ} {a5 : γ → Bool} {a6 : γ → Option Pat} {a7 : γ → Calc.Gen.SKey} {a8 : γ → ℕ} {a9 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) (h7 : RC F I R a7) (h8 : RC F I R a8) (h9 : RC F I R a9) : RC F I R fun c => @Calc.Gen.wordL (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) (a7 c) (a8 c) (a9 c) := by 
  have k : RC F (fun p : γ × ((List Calc.Gen.SCand) × Calc.Gen.Desc × ℕ × Bool × (Option Pat) × Calc.Gen.SKey × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.wordL (f0 p.1) (f1 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 := by rel_rec fun p => p.2.2.2.1
  exact k.sub (RC.id.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair (h8.pair h9)))))))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_rowL {f0 : γ → Pat → Option NONote} {f1 : γ → Pat → Option Calc.Gen.Desc} {a2 : γ → Calc.Gen.Op} {a3 : γ → Calc.Gen.Desc} {a4 : γ → ℕ} {a5 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Calc.Gen.rowL (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by rel
@[rcomb] theorem r_Calc_Gen_readL {f0 : γ → Pat → Option Calc.Gen.Desc} {f1 : γ → Pat → Option NONote} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.readL (f0 c) (f1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.readL (f0 p.1) (f1 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h2.pair h3)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_treeL {f0 : γ → Pat → Option Calc.Gen.Desc} {f1 : γ → Pat → Option NONote} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.treeL (f0 c) (f1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_pickQ : Computable fun p : Pat × Pat × ℕ => @Calc.Gen.pickQ p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Calc_Gen_navQ : Computable fun p : ℕ × Pat × Pat => @Calc.Gen.navQ p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Calc_Gen_endpointQ : Computable fun p : ℕ × Pat => @Calc.Gen.endpointQ p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_pathQ : Computable fun p : ℕ × Pat => @Calc.Gen.pathQ p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_leafQ : Computable fun p : ℕ × Pat => @Calc.Gen.leafQ p.1 p.2 := by comp
@[rcomp] theorem c_Walk_validBound : Computable fun p : ℕ => @Walk.validBound p := by comp
@[rcomp] theorem c_Walk_tapeFuel : Computable fun p : ℕ => @Walk.tapeFuel p := by comp
@[rcomp] theorem c_Calc_Gen_rowsFuel : Computable fun p : ℕ => @Calc.Gen.rowsFuel p := by comp
@[rcomp] theorem c_Calc_Gen_budget : Computable fun p : Pat => @Calc.Gen.budget p := by comp
@[rcomp] theorem c_Calc_Gen_smallQ : Computable fun p : ℕ × Pat => @Calc.Gen.smallQ p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_treeT : Computable fun p : Pat => @Calc.Gen.treeT p := by comp
@[rcomp] theorem c_Calc_Gen_descT : Computable fun p : Pat => @Calc.Gen.descT p := by comp
@[rcomp] theorem c_Calc_Gen_lowTm : Computable fun p : Pat => @Calc.Gen.lowTm p := by comp
@[rcomp] theorem c_Calc_Gen_gapT : Computable fun p : Pat => @Calc.Gen.gapT p := by comp
@[rcomp] theorem c_DotCrossRootGapTerm_botG : Computable fun p : (Option NONote) => @DotCrossRootGapTerm.botG p := by comp
@[rcomp] theorem c_DotCrossRootGapTerm_towG : Computable fun p : (Option NONote) × ℕ => @DotCrossRootGapTerm.towG p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_DotCrossRootGapTerm_pTG : Computable fun p : ℕ × Compose.Tm => @DotCrossRootGapTerm.pTG p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_DotCrossRootGapTerm_pTapeG : Computable fun p : Compose.Tm => @DotCrossRootGapTerm.pTapeG p := by comp
@[rcomp] theorem c_DotCrossRootGapTerm_digsG : Computable fun p : Compose.Tm => @DotCrossRootGapTerm.digsG p := by comp_rec fun p => tsz p
@[rcomb] theorem r_DotCrossRootGapTerm_termNameG {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Compose.Tm} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @DotCrossRootGapTerm.termNameG (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_gapN : Computable fun p : ℕ × Pat => @Calc.Gen.gapN p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_clauseK : Computable fun p : ℕ × Pat => @Calc.Gen.clauseK p.1 p.2 := by comp
@[rcomp] theorem c_Walk_cwalk : Computable fun p : Pat × (List Walk.Step) => @Walk.cwalk p.1 p.2 := by comp_rec fun p => p.2.length
@[rcomp] theorem c_Calc_Gen_isName : Computable fun p : Walk.CutAddr => @Calc.Gen.isName p := by comp
@[rcomp] theorem c_Calc_Gen_cutNm : Computable fun p : Walk.CutAddr × Walk.CutAddr => @Calc.Gen.cutNm p.1 p.2 := by comp
@[rcomb] theorem r_Walk_nameOfCut {f0 : γ → ℕ → Pat} {f1 : γ → Walk.CutAddr → Bool} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Walk.CutAddr => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Walk.nameOfCut (f0 c) (f1 c) (a2 c) := by rel
@[rcomb] theorem r_Walk_lessB {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.lessB (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomp] theorem c_Compose_lst : Computable fun p : ℕ × ℕ => @Compose.lst p.1 p.2 := by comp_rec fun p => p.1
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
