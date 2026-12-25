f='RoadCrossRootNamesOrdE.lean'
t=open(f).read()
a="end LogicUnity.CrossRepo.RoadCrossRoot.NOrdE\n#print"
assert t.count(a)==1
t=t[:t.index(a)]+"""
/-! ## The class -/

/-- All ways to build a block or a word of `OrdE`. -/
def DE (a : Ob) (ps : List Ob) : Prop :=
  (ps = [] ∧ (a.1 = true ∧ Wide.BlkA a.2)) ∨
  (∃ p p', ps = [p,p'] ∧ (p.1 && !p'.1 && decide (p.2 ≠ [])) = true ∧ a = appH (p,p')) ∨
  (∃ v, ps = [v] ∧ (a.1 = true ∧ v.1 = true ∧ OutsideFour.Back a.2 v.2)) ∨
  (ps = [] ∧ a = (false,[stub 5])) ∨
  (∃ v : Ob, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ a = (false,relabel 0 1 v.2)) ∨
  (∃ v : Ob, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ a = (false,relabel 1 1 v.2)) ∨
  (∃ p p' : Ob, ps = [p,p'] ∧ (!p.1 && !p'.1) = true ∧ a = (false,p.2++putR (p'.2,5+p.2.length))) ∨
  (∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,capR v.2)) ∨
  (∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,lapR v.2))

theorem blkA_re : REPred Wide.BlkA := by
  have h : Computable fun U : Pat => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U := by comp
  refine (pred_of (p:=Wide.BlkA) h fun U => ?_).to_re
  rw [← Wide.blkA_iff,Wide.blkAQ,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
theorem right_blkA (h : NamesC) : Right RO fun a : Ob => a.1 = true ∧ Wide.BlkA a.2 := by
  obtain ⟨f,c,n⟩ := namesA_of_namesC h
  have s : Computable fun U : Pat => stem ++ U := by comp
  have key : Right BN Wide.BlkA := right_of_re blkA_re (c.comp s) fun U k => by
    obtain ⟨x,b,l⟩ := Wide.BlkA.block k
    obtain ⟨i,m,d⟩ := n (stem++U) x (.extra b.root.valid (.inr ⟨U,rfl,k⟩)) b.root.valid b.rank l
    exact ⟨i,m,x,b,d⟩
  obtain ⟨p,cp,s,t⟩ := key
  refine ⟨fun k a => cond a.1 ((p k a.2).map nmL) none,Computable.cond (Computable.fst.comp .snd)
    (Computable.option_map (cp.comp .fst (Computable.snd.comp .snd)) (nmL_computable.comp .snd).to₂) (Computable.const none),fun k a l e => ?_,fun a k => ?_⟩
  · obtain ⟨a,U⟩ := a
    cases a with
    | false => cases e
    | true =>
      obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp (show (p k U).map nmL = some l from e)
      exact .inl ⟨rfl,s _ _ _ e⟩
  · obtain ⟨a,U⟩ := a
    obtain ⟨rfl,k⟩ := k
    obtain ⟨n,e⟩ := t U k
    exact ⟨n,by simpa using e⟩

/-- **Blocks and words of the class are well named**, if `NamesC` and `JumpP` hold. -/
theorem right_DE (h : NamesC) (g : JumpP) : Right RO (Cls DE) := by
  obtain ⟨t,T⟩ := tools h g
  exact ((right_blkA h).leaf.or ((op_app T).or (op_back.or (op_selfW.or ((op_coef (g:=1) (.inl ⟨rfl,rfl⟩)).or
    ((op_coef (g:=2) (.inr ⟨rfl,rfl⟩)).or (op_catW.or ((op_capW T).or (op_lapW T))))))))).cls

def obj : Obj → Ob
  | .bl U => (true,U)
  | .wo T => (false,T 5)
theorem one_mem {α : Type} {p : α → Prop} {a : α} (h : p a) : ∀ v ∈ [a], p v := fun _ m => List.mem_singleton.mp m ▸ h
theorem two_mem {α : Type} {p : α → Prop} {a b : α} (h : p a) (k : p b) : ∀ v ∈ [a,b], p v := fun v m => by
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  · exact one_mem k v m
theorem in_cls {o : Obj} (h : In Wide.BlkA o) : Cls DE (obj o) := by
  induction h with
  | leaf h => exact .mk (ps:=[]) (.inl ⟨rfl,rfl,h⟩) fun _ m => by cases m
  | @app U S _ hw l u w =>
    obtain ⟨F,m,k,law,_⟩ := In.good (fun _ h => Wide.BlkA.block h) hw
    refine .mk (ps:=[(true,U),(false,S 5)]) (.inr (.inl ⟨_,_,rfl,by simpa using List.length_pos_iff.mp l,?_⟩)) (two_mem u w)
    change (true,U++S (slot U)) = (true,U++putR (S 5,slot U))
    rw [law_put law (slot_gt l)]
  | @back U W s _ w => exact .mk (ps:=[(true,W)]) (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,s⟩))) (one_mem w)
  | self => exact .mk (ps:=[]) (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) fun _ m => by cases m
  | @mul V _ l v => exact .mk (ps:=[(true,V)]) (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,by simpa using List.length_pos_iff.mp l,rfl⟩))))) (one_mem v)
  | @pow V _ l v => exact .mk (ps:=[(true,V)]) (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,by simpa using List.length_pos_iff.mp l,rfl⟩)))))) (one_mem v)
  | @cat S S' _ hw u w =>
    obtain ⟨F,m,k,law,_⟩ := In.good (fun _ h => Wide.BlkA.block h) hw
    refine .mk (ps:=[(false,S 5),(false,S' 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,?_⟩))))))) (two_mem u w)
    change (false,S 5++S' (5+(S 5).length)) = (false,S 5++putR (S' 5,5+(S 5).length))
    rw [law_put law (show 4 < 5+(S 5).length by omega)]
  | @cap S _ u => exact .mk (ps:=[(false,S 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl⟩)))))))) (one_mem u)
  | @lap S _ u => exact .mk (ps:=[(false,S 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,rfl,rfl,rfl⟩)))))))) (one_mem u)

theorem right_blkE (h : NamesC) (g : JumpP) : Right BN BlkE := by
  obtain ⟨p,c,s,t⟩ := right_DE h g
  refine ⟨fun k U => (p k (true,U)).map hd,Computable.option_map (c.comp .fst ((Computable.const true).pair .snd)) (hd_computable.comp .snd).to₂,fun k U i e => ?_,fun U k => ?_⟩
  · obtain ⟨l,e,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (s _ _ _ e).bl
  · obtain ⟨n,e⟩ := t _ (in_cls k)
    exact ⟨n,by simpa using e⟩
/-- **One program names the ranks of all tapes of `OrdE`, and it is never wrong**, if `NamesC` and `JumpP` hold. -/
theorem right_ordE (h : NamesC) (g : JumpP) : Right TN OrdE := right_ordOf (right_blkE h g)

/-! ## The converse -/

theorem total_of_partial {α σ : Type} [Primcodable α] [Primcodable σ] {f : α →. σ} (hf : Partrec f) {t : α → Bool} (ct : Computable t) (d : σ)
    (h : ∀ a, t a = true → (f a).Dom) : ∃ g : α → σ, Computable g ∧ ∀ a, t a = true → g a ∈ f a := by
  classical
  have dom : ∀ a, (cond (t a) (f a) (Part.some d)).Dom := fun a => by
    cases e : t a with
    | false => trivial
    | true => exact h a e
  refine ⟨fun a => (cond (t a) (f a) (Part.some d)).get (dom a),?_,fun a e => ?_⟩
  · exact (Partrec.cond ct hf (Computable.const d).partrec).of_eq_tot fun a => Part.get_mem _
  · have s : ∀ w, w ∈ cond (t a) (f a) (Part.some d) → w ∈ f a := by rw [e]; exact fun _ h => h
    exact s _ (Part.get_mem (dom a))

/-- The rows of a word with the effect of the jump k, n. -/
def wr (q : ℕ × ℕ) : Pat := capR^[q.2] (lapR^[q.1] (capR [stub 5]))
theorem wr_computable : Computable wr := by
  have a : Computable fun q : ℕ × ℕ => lapR^[q.1] (capR [stub 5]) := (iterate_comp lapR_computable).comp ((Computable.const _).pair .fst)
  exact (iterate_comp capR_computable).comp (a.pair .snd)
theorem wr_word (k n : ℕ) : ∃ S F m m', In Wide.BlkA (.wo S) ∧ OutsideFour.Law S F m m' ∧ S 5 = wr (k,n) ∧ ∀ x, ω ≤ x → F x = ε_ (ix x+am k n) := by
  have base : ∃ S F m m', In Wide.BlkA (.wo S) ∧ OutsideFour.Law S F m m' ∧ S 5 = wr (k,0) ∧ ∀ x, ω ≤ x → F x = ε_ (ix x+am k 0) := by
    induction k with
    | zero => exact ⟨_,_,_,_,.cap .self,Law.stub.cap,rfl,fun x o => by rw [am_zero,add_zero]; exact lim_sp o⟩
    | succ k ih =>
      obtain ⟨S,F,m,m',i,law,e,v⟩ := ih
      refine ⟨_,_,_,_,.lap i,law.lap,?_,fun x o => ?_⟩
      · change lapR (S 5) = lapR^[k+1] (capR [stub 5])
        rw [Function.iterate_succ_apply',e]; rfl
      · have ok : OkL [.jmp k 0] := fun s m => by rw [List.mem_singleton.mp m]; trivial
        have hx := one_lt_omega0.le.trans o
        rw [Lim_congr (G:=run [.jmp k 0]) v (fun z l => omega_run ok l) o,lap_law ok o]
        simp [lapV,clV,isE,run,OS.f,Dx,Dm,Dp,big,cx,cm,cp,deg,top,dg,lm,lx,hx]
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨S,F,m,m',i,law,e,v⟩ := ih
    refine ⟨_,_,_,_,.cap i,law.cap,?_,fun x o => ?_⟩
    · change capR (S 5) = capR^[n+1] _
      rw [Function.iterate_succ_apply',e]; rfl
    · have hx := one_lt_omega0.le.trans o
      rw [lim_formE (D:=1) le_rfl (fun z l => by rw [v z l,max_eq_left (one_lt_omega0.le.trans l)]) o,max_eq_left hx]

theorem ix_top (h : ω ≤ x) : ix (ω^Ordinal.log ω x) = ix x := by
  have x0 : x ≠ 0 := (omega0_pos.trans_le h).ne'
  refine le_antisymm (ix_mono (opow_log_le_self _ x0)) (lt_iff.mp ?_)
  set c := ix (ω^Ordinal.log ω x) with hc
  have l : (ω:O)^Ordinal.log ω x < ε_ c := ix_lt _
  have l2 : (ω:O)^Ordinal.log ω x*ω < ε_ c := OutsideFour.eps_mul_lt l (omega0_lt_epsilon _)
  refine (lt_opow_succ_log_self one_lt_omega0 x).trans_le ?_
  rw [Order.succ_eq_add_one,opow_add,opow_one]; exact l2.le

theorem jump_of_names (h : Names OrdE) : JumpP := by
  have hC : NamesC := h.mono fun _ k => OutsideFour.toE (Wide.OrdC.toA k)
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨B,cB,hB⟩ := block_program hC
  obtain ⟨L,cL,hL⟩ := lead_program
  obtain ⟨w,hw⟩ := ex_name om_low
  let tp : CutAddr × ℕ × ℕ → Pat := fun q => stem++(B (L q.1)++putR (wr q.2,slot (B (L q.1))))
  have ctp : Computable tp := by
    have h : Computable fun q : Pat × Pat => stem++(q.1++putR (q.2,slot q.1)) := by unfold putR; comp
    exact h.comp ((cB.comp (cL.comp .fst)).pair (wr_computable.comp .snd))
  let t : CutAddr × ℕ × ℕ → Bool := fun q => isName q.1 && !(ord3 (q.1,w) == 0)
  have ct : Computable t := by
    have a : Computable fun i : CutAddr => isName i := by comp
    exact Primrec.and.to_comp.comp (a.comp .fst) (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (Computable.fst.pair (Computable.const w))) 0))
  have key : ∀ i x k n, ω ≤ x → Nm i x → ∃ j ∈ f (tp (i,k,n)), Nm j (ε_ (ix x+am k n)) := by
    intro i x k n o d
    have x0 : x ≠ 0 := (omega0_pos.trans_le o).ne'
    obtain ⟨mU,bU⟩ := hB _ _ (hL i x d x0)
    have big : ω ≤ (ω:O)^Ordinal.log ω x := by
      have := (opow_le_iff_le_log one_lt_omega0 x0).mp (show (ω:O)^(1:O) ≤ x by rwa [opow_one])
      simpa using opow_le_opow_right omega0_pos this
    have pos : 0 < (B (L i)).length := by
      refine List.length_pos_iff.mpr fun e => ?_
      rw [e] at bU
      have := hasRankRaw_unique bU.rank BOPath.Above.Product.unit.rank
      exact absurd (one_lt_omega0.trans_le big) (by rw [this]; exact lt_irrefl _)
    obtain ⟨S,F,m,m',iS,law,e,v⟩ := wr_word k n
    have iU : BlkE (B (L i)) := .leaf (by
      have h := Wide.OrdC.toA (P:=stem++B (L i))
      exact BlkC.toA mU)
    have iE : BlkE (B (L i)++putR (wr (k,n),slot (B (L i)))) := by
      have q := In.app iU iS pos
      rwa [law_put law (slot_gt pos),e] at q
    have b := law.act bU pos
    rw [law_put law (slot_gt pos),e,v _ big,ix_top o] at b
    obtain ⟨y,b',l⟩ := OutsideFour.BlkE.low iE
    rw [hasRankRaw_unique b'.rank b.rank] at l
    exact hf _ _ (OutsideFour.BlkE.ordE iE) b.root.valid b.rank l
  obtain ⟨g,cg,hg⟩ := total_of_partial (cf.comp ctp) ct w fun q e => by
    obtain ⟨i,k,n⟩ := q
    simp only [t,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    obtain ⟨x,d⟩ := isName_iff.mp e.1
    have o : ω ≤ x := not_lt.mp fun l => e.2 (ord_lt l d hw)
    obtain ⟨j,m,_⟩ := key i x k n o d
    exact Part.dom_iff_mem.mpr ⟨j,m⟩
  refine ⟨g,cg,fun i x k n o d => ?_⟩
  obtain ⟨j,m,q⟩ := key i x k n o d
  have e : t (i,k,n) = true := by
    have : ord3 (i,w) ≠ 0 := fun h => absurd (lt_of h d hw) o.not_gt
    simp [t,isName_iff.mpr ⟨x,d⟩,this]
  rw [Part.mem_unique (hg _ e) m]; exact q

/-- **Names for `OrdE` are names for `OrdC` and the epsilon steps on names.** -/
theorem ordE_iff : Names OrdE ↔ NamesC ∧ JumpP :=
  ⟨fun h => ⟨h.mono fun _ k => OutsideFour.toE (Wide.OrdC.toA k),jump_of_names h⟩,fun h => (right_ordE h.1 h.2).names⟩
end LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordE_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.right_ordE
"""
open(f,'w').write(t)
