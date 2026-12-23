import LogicUnity.CrossRepo.RoadCrossRootMainCompHand
/-!
# The tapes and the table: the programs are computable

Rows, copies, walks, comparison of normal terms, writers, and the table `tabS`.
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

@[rcomb] theorem r_List_findIdx_go {α0 : Type} [Primcodable α0] {f1 : γ → α0 → Bool} {a2 : γ → List α0} {a3 : γ → ℕ} (h1 : RC F (fun p : γ × ((α0)) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @List.findIdx.go α0 (f1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × ((List α0) × ℕ) => I p.1) (fun p => R p.1) fun p => @List.findIdx.go α0 (f1 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1.length
  exact k.sub (RC.id.pair (h2.pair h3)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_List_takeWhile {α0 : Type} [Primcodable α0] {f1 : γ → α0 → Bool} {a2 : γ → List α0} (h1 : RC F (fun p : γ × ((α0)) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @List.takeWhile α0 (f1 c) (a2 c) := by 
  have k : RC F (fun p : γ × ((List α0)) => I p.1) (fun p => R p.1) fun p => @List.takeWhile α0 (f1 p.1) p.2 := by rel_rec fun p => p.2.length
  exact k.sub (RC.id.pair h2) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_List_dropWhile {α0 : Type} [Primcodable α0] {f1 : γ → α0 → Bool} {a2 : γ → List α0} (h1 : RC F (fun p : γ × ((α0)) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @List.dropWhile α0 (f1 c) (a2 c) := by 
  have k : RC F (fun p : γ × ((List α0)) => I p.1) (fun p => R p.1) fun p => @List.dropWhile α0 (f1 p.1) p.2 := by rel_rec fun p => p.2.length
  exact k.sub (RC.id.pair h2) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_TrackA_Raw_nodeRow : Computable fun p : ℕ × ℕ => @LogicUnity.TrackA.Raw.nodeRow p.1 p.2 := by comp
@[rcomp] theorem c_BOPath_Above_Product_slot : Computable fun p : Pat => @BOPath.Above.Product.slot p := by comp
@[rcomp] theorem c_BOPath_Above_Product_sequence : Computable fun p : Pat × Pat × ℕ => @BOPath.Above.Product.sequence p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_TrackA_Raw_mapRow {f0 : γ → ℕ → ℕ} {a1 : γ → LogicUnity.TrackA.Raw.Row × ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @LogicUnity.TrackA.Raw.mapRow (f0 c) (a1 c) := by rel
@[rcomp] theorem c_TrackA_Raw_sh : Computable fun p : ℕ × ℕ × ℕ => @LogicUnity.TrackA.Raw.sh p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_BOPath_Above_Product_jump : Computable fun p : ℕ × ℕ × ℕ => @BOPath.Above.Product.jump p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_BOPath_Above_Product_relabel : Computable fun p : ℕ × ℕ × Pat => @BOPath.Above.Product.relabel p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_BOPath_Above_Product_placed {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @BOPath.Above.Product.placed (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_BOGainMultiplication_stub : Computable fun p : ℕ => @BOGainMultiplication.stub p := by comp
@[rcomp] theorem c_DotCrossRootGapScalar_t0 : Computable fun p : ℕ => @DotCrossRootGapScalar.t0 p := by comp
@[rcomp] theorem c_DotCrossRootGapScalar_seg : Computable fun p : Pat × ℕ => @DotCrossRootGapScalar.seg p.1 p.2 := by comp
@[rcomp] theorem c_DotCrossRootGapEmit_emit : Computable fun p : Pat × Calc.Digits => @DotCrossRootGapEmit.emit p.1 p.2 := by comp_rec fun p => p.2.length
@[rcomp] theorem c_Calc_ready : Computable fun p : Pat => @Calc.ready p := by comp
@[rcomp] theorem c_BOGainLimit_rooted : Computable fun p : ℕ => @BOGainLimit.rooted p := by comp
@[rcomp] theorem c_BOPath_Above_Product_product : Computable fun p : Pat × Pat => @BOPath.Above.Product.product p.1 p.2 := by comp
@[rcomb] theorem r_Calc_emitDigits {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Calc.Digits} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.emitDigits (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (Pat × Calc.Digits) => I p.1) (fun p => R p.1) fun p => @Calc.emitDigits (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.2.length
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_epsilonBody : Computable fun p : Calc.Digits => @Calc.epsilonBody p := by comp
@[rcomp] theorem c_Calc_finitePowerBlocks : Computable fun p : ℕ => @Calc.finitePowerBlocks p := by comp
@[rcomp] theorem c_Walk_natOf : Computable fun p : ONote => @Walk.natOf p := by comp
@[rcomp] theorem c_Compose_Tm_epsDig : Computable fun p : ONote => @Compose.Tm.epsDig p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Compose_Tm_bot : Computable fun p : (Option NONote) => @Compose.Tm.bot p := by comp
@[rcomp] theorem c_Compose_Tm_top : Computable fun p : Compose.Tm => @Compose.Tm.top p := by comp_rec fun p => tsz p
@[rcomp] theorem c_NONote_cmp : Computable fun p : NONote × NONote => @NONote.cmp p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Tm_vsEps : Computable fun p : Compose.Tm × NONote => @Compose.Tm.vsEps p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Tm_cmp : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.cmp p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Tm_split : Computable fun p : Compose.Tm => @Compose.Tm.split p := by comp
@[rcomp] theorem c_Compose_Tm_cons : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.cons p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Tm_place : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.place p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Tm_add : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.add p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Tm_pow : Computable fun p : Compose.Tm => @Compose.Tm.pow p := by comp
@[rcomp] theorem c_Compose_Tm_eT : Computable fun p : (Option NONote) × ℕ => @Compose.Tm.eT p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_Compose_Tm_findN : Computable fun p : (Option NONote) × Compose.Tm × ℕ × ℕ => @Compose.Tm.findN p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.2.2.1
@[rcomp] theorem c_Compose_Tm_sz : Computable fun p : Compose.Tm => @Compose.Tm.sz p := by comp_rec fun p => tsz p
@[rcomp] theorem c_BOPath_Above_Product_layer : Computable fun p : ℕ × Pat × Pat => @BOPath.Above.Product.layer p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Compose_Tm_tow : Computable fun p : (Option NONote) × ℕ => @Compose.Tm.tow p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_Compose_Tm_sub : Computable fun p : Compose.Tm × Compose.Tm => @Compose.Tm.sub p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Tm_pT : Computable fun p : ℕ × Compose.Tm => @Compose.Tm.pT p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Compose_Tm_pTape : Computable fun p : Compose.Tm => @Compose.Tm.pTape p := by comp
@[rcomp] theorem c_Compose_Tm_rep : Computable fun p : Compose.Tm × ℕ × Compose.Tm => @Compose.Tm.rep p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_Compose_Tm_ofNote : Computable fun p : ONote => @Compose.Tm.ofNote p := by comp_rec fun p => tsz p
@[rcomp] theorem c_DotCrossRootGapCompile_digitBlock : Computable fun p : ONote => @DotCrossRootGapCompile.digitBlock p := by comp
@[rcomp] theorem c_DotCrossRootGapCompile_digits : Computable fun p : ONote => @DotCrossRootGapCompile.digits p := by comp_rec fun p => tsz p
@[rcomp] theorem c_DotCrossRootGapCompile_tape : Computable fun p : NONote => @DotCrossRootGapCompile.tape p := by comp
@[rcomp] theorem c_ONote_addAux : Computable fun p : ONote × (ℕ+) × ONote => @ONote.addAux p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_ONote_add : Computable fun p : ONote × ONote => @ONote.add p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_PointerCover_Stack_pow : Computable fun p : NONote => @PointerCover.Stack.pow p := by comp
@[rcomp] theorem c_Compose_noteAt : Computable fun p : (Compose.Te ℕ) => @Compose.noteAt p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Compose_trm : Computable fun p : ℕ × ℕ => @Compose.trm p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Compose_noteTab : Computable fun p : ℕ => @Compose.noteTab p := by comp
@[rcomp] theorem c_BOPath_Above_Product_readAt : Computable fun p : ℕ × ℕ × ℕ => @BOPath.Above.Product.readAt p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_BOPath_Above_Product_movePosition {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @BOPath.Above.Product.movePosition (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Compose_posBase {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Compose.posBase (f0 c) (a1 c) := by rel
@[rcomp] theorem c_Calc_formOK : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @Calc.formOK p := by comp
@[rcomb] theorem r_BOPath_Above_Product_capStep {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @BOPath.Above.Product.capStep (f0 c) (a1 c) := by rel
@[rcomb] theorem r_BOPath_Above_Product_largeRows {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @BOPath.Above.Product.largeRows (f0 c) (a1 c) := by rel
@[rcomb] theorem r_PointerCover_Stack_lifted {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @PointerCover.Stack.lifted (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_family {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @family (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Walk_rootFrom {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.rootFrom (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (Pat × ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => @Walk.rootFrom (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_rootFor {f0 : γ → ℕ → Pat} {a1 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Walk.rootFor (f0 c) (a1 c) := by rel
@[rcomp] theorem c_Walk_pickT : Computable fun p : Pat × Pat × ℕ => @Walk.pickT p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Walk_navTStep : Computable fun p : ℕ × Pat × Pat => @Walk.navTStep p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Walk_cstep : Computable fun p : Pat × Walk.Step => @Walk.cstep p.1 p.2 := by comp
@[rcomp] theorem c_Walk_navT : Computable fun p : ℕ × Pat × Pat => @Walk.navT p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomb] theorem r_Walk_endpointE {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.endpointE (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_digitsOk {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Calc.Digits} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.digitsOk (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_tapePair {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.tapePair (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Compose_runTab {f0 : γ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Compose.runTab (f0 c) (f1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_atomTab {a0 : γ → List Pat} {f1 : γ → ℕ → Pat} {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.atomTab (a0 c) (f1 c) (f2 c) (a3 c) := by rel
@[rcomp] theorem c_Calc_Gen_tabS : Computable fun p : ℕ => @Calc.Gen.tabS p := by comp
@[rcomb] theorem r_Comp_dnQ {f0 : γ → ℕ → ℕ → Pat} {f1 : γ → Calc.Gen.Pc} {a2 : γ → ℕ} {a3 : γ → ℕ} {a4 : γ → List ℕ} {a5 : γ → ℕ} (h0 : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ((List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Comp.dnQ (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × (List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => @Comp.dnQ (f0 p.1) (f1 p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h2.pair (h3.pair (h4.pair h5)))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_ncl {f0 : γ → Calc.Gen.Pc} {f1 : γ → Calc.Gen.Pc} {a2 : γ → List ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ((List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ((List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.ncl (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomp] theorem c_Calc_Gen_zr : Computable fun p : (List ℕ) × ℕ => @Calc.Gen.zr p.1 p.2 := by comp_rec fun p => p.1.length
@[rcomb] theorem r_Calc_Gen_tailQ {f0 : γ → Calc.Gen.Pc} {f1 : γ → ℕ → Pat} {a2 : γ → List ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ((List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.tailQ (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Calc_Gen_hiP {f0 : γ → Calc.Gen.Pc} {f1 : γ → ℕ → Pat} {a2 : γ → List ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ((List ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.hiP (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Calc_Gen_wordP {f0 : γ → ℕ → Pat} {a1 : γ → List ℕ} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.wordP (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_highS {f0 : γ → ℕ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.highS (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomp] theorem c_Calc_Gen_Wd_dep : Computable fun p : Calc.Gen.Wd × (List Calc.Gen.Dir) × Bool => @Calc.Gen.Wd.dep p.1 p.2.1 p.2.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Calc_Gen_Wd_dS : Computable fun p : Calc.Gen.Wd × (List Calc.Gen.Dir) => @Calc.Gen.Wd.dS p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomb] theorem r_BOPath_Above_Product_writeAt {f0 : γ → ℕ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @BOPath.Above.Product.writeAt (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_BOPath_Above_Product_inscribe {f0 : γ → ℕ → ℕ → Pat} {a1 : γ → Pat} {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @BOPath.Above.Product.inscribe (f0 c) (a1 c) (f2 c) (a3 c) := by rel
@[rcomp] theorem c_Calc_Gen_stp : Computable fun p : ℕ × Pat × Pat × ℕ => @Calc.Gen.stp p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomb] theorem r_Calc_img {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.img (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Calc_pb {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.pb (f0 c) (a1 c) := by rel
@[rcomb] theorem r_BOPath_Above_Product_withReader {f0 : γ → ℕ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @BOPath.Above.Product.withReader (f0 c) (f1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_seqB {f0 : γ → ℕ → Pat} {a1 : γ → Pat} {a2 : γ → ℕ} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.seqB (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomp] theorem c_PointerCover_Stack_cnfIsNilOrd : Computable fun p : PointerCover.Stack.Cnf => @PointerCover.Stack.cnfIsNilOrd p := by comp
@[rcomp] theorem c_PointerCover_Stack_cmpNONote : Computable fun p : NONote × NONote => @PointerCover.Stack.cmpNONote p.1 p.2 := by comp
@[rcomb] theorem r_PointerCover_Stack_cmpHead {f0 : γ → PointerCover.Stack.Expr → PointerCover.Stack.Expr → Ordering} {a1 : γ → Option PointerCover.Stack.Expr} {a2 : γ → NONote} {a3 : γ → Option PointerCover.Stack.Expr} {a4 : γ → NONote} (h0 : RC F (fun p : γ × (PointerCover.Stack.Expr × PointerCover.Stack.Expr) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @PointerCover.Stack.cmpHead (f0 c) (a1 c) (a2 c) (a3 c) (a4 c) := by rel
theorem m_PointerCover_Stack_cmpExprFuel : (RC F (fun p : γ × (ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr) => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.cmpExprFuel p.2.1 p.2.2.1 p.2.2.2) ∧ (RC F (fun p : γ × (ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf) => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.cmpCnfFuel p.2.1 p.2.2.1 p.2.2.2) ∧ (RC F (fun p : γ × (ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Expr) => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.cmpCnfExprFuel p.2.1 p.2.2.1 p.2.2.2) := fix_three (fun p => p.2.1) (fun p => p.2.1) (fun p => p.2.1) (by rel_mut) (by rel_mut) (by rel_mut)
@[rcomp] theorem c_PointerCover_Stack_cmpExprFuel : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr => @PointerCover.Stack.cmpExprFuel p.1 p.2.1 p.2.2 := RC.plain ((m_PointerCover_Stack_cmpExprFuel (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_cmpCnfFuel : Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => @PointerCover.Stack.cmpCnfFuel p.1 p.2.1 p.2.2 := RC.plain ((m_PointerCover_Stack_cmpExprFuel (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).2.1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_cmpCnfExprFuel : Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Expr => @PointerCover.Stack.cmpCnfExprFuel p.1 p.2.1 p.2.2 := RC.plain ((m_PointerCover_Stack_cmpExprFuel (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).2.2.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
theorem m_PointerCover_Stack_Expr_wt : (RC F (fun p : γ × PointerCover.Stack.Expr => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.Expr.wt p.2) ∧ (RC F (fun p : γ × PointerCover.Stack.Cnf => I p.1) (fun p => R p.1) fun p => @PointerCover.Stack.cnfWt p.2) := fix_two (fun p => tsz p.2) (fun p => tsz (show PointerCover.Stack.Cnf from p.2)) (by rel_mut) (by rel_mut)
@[rcomp] theorem c_PointerCover_Stack_Expr_wt : Computable fun p : PointerCover.Stack.Expr => @PointerCover.Stack.Expr.wt p := RC.plain ((m_PointerCover_Stack_Expr_wt (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_cnfWt : Computable fun p : PointerCover.Stack.Cnf => @PointerCover.Stack.cnfWt p := RC.plain ((m_PointerCover_Stack_Expr_wt (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).2.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
@[rcomp] theorem c_PointerCover_Stack_cmpExpr : Computable fun p : PointerCover.Stack.Expr × PointerCover.Stack.Expr => @PointerCover.Stack.cmpExpr p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_cmpOptExp : Computable fun p : (Option PointerCover.Stack.Expr) × NONote × (Option PointerCover.Stack.Expr) × NONote => @PointerCover.Stack.cmpOptExp p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_cnfAddOnto : Computable fun p : (Option PointerCover.Stack.Expr) × NONote × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => @PointerCover.Stack.cnfAddOnto p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => tsz (show PointerCover.Stack.Cnf from p.2.2.2)
@[rcomp] theorem c_PointerCover_Stack_cnfAdd : Computable fun p : PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => @PointerCover.Stack.cnfAdd p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_cnfMulPow : Computable fun p : PointerCover.Stack.Cnf × NONote => @PointerCover.Stack.cnfMulPow p.1 p.2 := by comp
@[rcomp] theorem c_ONote_ofNat : Computable fun p : ℕ => @ONote.ofNat p := by comp
@[rcomp] theorem c_NONote_ofNat : Computable fun p : ℕ => @NONote.ofNat p := by comp
@[rcomp] theorem c_ONote_mul : Computable fun p : ONote × ONote => @ONote.mul p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_PointerCover_Stack_cnf : Computable fun p : PointerCover.Stack.Script => @PointerCover.Stack.cnf p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Comp_scriptL : Computable fun p : (List PointerCover.Stack.Expr) × PointerCover.Stack.Script => @Comp.scriptL p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_PointerCover_Stack_Script_live : Computable fun p : PointerCover.Stack.Script => @PointerCover.Stack.Script.live p := by comp_rec fun p => tsz p
@[rcomp] theorem c_PointerCover_Stack_Script_select : Computable fun p : ℕ × Bool × PointerCover.Stack.Script => @PointerCover.Stack.Script.select p.1 p.2.1 p.2.2 := by comp_rec fun p => tsz p.2.2
@[rcomp] theorem c_PointerCover_Stack_Script_process : Computable fun p : ℕ × PointerCover.Stack.Script × PointerCover.Stack.Script => @PointerCover.Stack.Script.process p.1 p.2.1 p.2.2 := by comp_rec fun p => tsz p.2.2
@[rcomp] theorem c_PointerCover_Stack_Script_read : Computable fun p : ℕ × (List ℕ) => @PointerCover.Stack.Script.read p.1 p.2 := by comp_rec fun p => p.2.length
@[rcomp] theorem c_PointerCover_Stack_Mixed_toExpr : Computable fun p : ℕ × PointerCover.Stack.Mixed => @PointerCover.Stack.Mixed.toExpr p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_PointerCover_Stack_Mixed_cmp : Computable fun p : PointerCover.Stack.Mixed × PointerCover.Stack.Mixed => @PointerCover.Stack.Mixed.cmp p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_exactEq : Computable fun p : PointerCover.Stack.Mixed × PointerCover.Stack.Mixed => @PointerCover.Stack.Mixed.exactEq p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Src_term : Computable fun p : Calc.Src => @Calc.Src.term p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Src_sameR : Computable fun p : Calc.Src × Calc.Src => @Calc.Src.sameR p.1 p.2 := by comp
@[rcomp] theorem c_PointerCover_Stack_Mixed_exactLt : Computable fun p : PointerCover.Stack.Mixed × PointerCover.Stack.Mixed => @PointerCover.Stack.Mixed.exactLt p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Src_lessR : Computable fun p : Calc.Src × Calc.Src => @Calc.Src.lessR p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Src_lv4 : Computable fun p : Calc.Src => @Calc.Src.lv4 p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Src_ht4 : Computable fun p : Calc.Src => @Calc.Src.ht4 p := by comp_rec fun p => tsz p
@[rcomb] theorem r_Calc_Src_im4 {f0 : γ → ℕ → Pat} {a1 : γ → Calc.Src} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Src.im4 (f0 c) (a1 c) := by 
  have k : RC F (fun p : γ × Calc.Src => I p.1) (fun p => R p.1) fun p => @Calc.Src.im4 (f0 p.1) p.2 := by rel_rec fun p => tsz p.2
  exact k.sub (RC.id.pair h1) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_BOPath_Above_Product_closeAt : Computable fun p : Pat × Pat => @BOPath.Above.Product.closeAt p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_opRows : Computable fun p : Calc.Gen.Op × Pat × Pat => @Calc.Gen.opRows p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Calc_Gen_nestS {f0 : γ → ℕ → Pat} {f1 : γ → ℕ → Pat} {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.nestS (f0 c) (f1 c) (f2 c) (a3 c) := by rel
@[rcomb] theorem r_Calc_Gen_innStep {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.innStep (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Calc_two {f0 : γ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Calc.two (f0 c) (f1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_ptrStep {f0 : γ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.ptrStep (f0 c) (f1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_rowsTo : Computable fun p : ℕ × ℕ × ℕ => @Calc.Gen.rowsTo p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.2
@[rcomp] theorem c_Calc_Gen_Wd_wide : Computable fun p : Calc.Gen.Wd => @Calc.Gen.Wd.wide p := by comp_rec fun p => tsz p
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
