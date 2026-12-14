import LogicUnity.CrossRepo.RawCompletionStripFamily

/-! A single literal limit tape has cofinal E children that require
arbitrarily many actual high completions in their next M calls. -/
namespace LogicUnity.CrossRepo.RawCompletionStripLimit

open LogicUnity.TrackA.Raw Ordinal
open LogicUnity.CrossRepo RawBLPWellFormed RawCompletionPrefix RawCompletionStripFamily
open RawOrderedCopy RawAncestrySignatures RawStableCopy RawStableSweep RawCallOrder RawNormalizationReduction
open LogicUnity.Lanes.AstraA2

private def suffix (i : ℕ) : Pat :=
  [root i,root (i+1),root (i+2),leaf (i+1) (i+3),root (i+4)]

def limitSeed : Pat := opened 1++[leaf 10 11]

private theorem valid_app {P : Pat} {r : Row×ℕ} (v : Valid P)
    (h : RowAt (P.length+1) r) : Valid (P++[r]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i hi
  by_cases fit : i<P.length
  · rw [List.getElem_append_left fit]
    exact v.rows i fit
  · have t : i=P.length := by simp at hi; omega
    subst i
    rw [List.getElem_append_right le_rfl]
    simpa only [Nat.sub_self,List.getElem_cons_zero] using h

private theorem suffix_copied (n : ℕ) :
    copied (opened (n+1))=some (opened n++suffix (10+n)) := by
  rw [opened_snoc,copied_concat (by rw [opened_len]; omega)]
  change (optMap (fun r : Row × ℕ => (ap r.1 (awake (10+n)).1 2).map (fun s => (s,r.2)))
    (((opened n++[awake (10+n)]).drop 3).take 5)).map
    (fun xs => (opened n++[awake (10+n)]).dropLast++xs)=_
  have seg : ((opened n++[awake (10+n)]).drop 3).take 5 =
      [root 4,root 5,root 6,leaf 5 7,root 8] := by
    rw [opened,List.append_assoc,List.drop_append_of_le_length (by decide : 3≤context.length),
      List.take_append_of_le_length (by decide : 5≤(context.drop 3).length)]
    decide
  rw [seg,List.dropLast_concat]
  simp (disch := omega) [awake,suffix,root,leaf,ap,apEntry,fromEnd,optMap,
    List.getElem?_cons_zero,List.getElem?_cons_succ] <;> omega

private theorem bump_suffix {j i : ℕ} (above : j < i) (small : 2 ≤ j) :
    (suffix i).map (laterRow j 1)=suffix (i+1) := by
  simp [suffix,root,leaf,laterRow,bump] <;> omega

private theorem finish_suffix (p q : ℕ) :
    fullcomp (middle (p+1) q++suffix (10+(p+1)+2*q)) (10+p) =
      middle p (q+1)++suffix (10+p+2*(q+1)) := by
  have idx : 9+p<(opened (p+1)).length := by rw [opened_len]; omega
  have rowEq : (opened (p+1))[9+p]'idx=awake (10+p) := by
    simp only [opened_snoc,List.getElem_append_right
      (show (opened p).length ≤ 9+p by rw [opened_len]),opened_len,Nat.sub_self,List.getElem_cons_zero]
  have yes : suitable (opened (p+1))[9+p].1=true := by rw [rowEq]; simp [suitable,awake]
  have action := fullcomp_append (D := closedStrip (10+(p+1)) q++suffix (10+(p+1)+2*q))
    (opened_valid (p+1)) idx yes
  have ins : inserted (opened (p+1)) 4 9=[6] := by
    rw [← ctx_inserted]
    exact (inserted_prefix ctx_valid (List.prefix_append ..) (by decide)).symm
  dsimp only at action
  rw [rowEq] at action
  change fullcomp (opened (p+1)++(closedStrip (10+(p+1)) q++suffix (10+(p+1)+2*q))) (9+p+1)=
    fullcomp (opened (p+1)) (9+p+1)++
      (closedStrip (10+(p+1)) q++suffix (10+(p+1)+2*q)).map
        (laterRow (9+p+1) (inserted (opened (p+1)) 4 9).length) at action
  have tailRewrite :
      (suffix (10+(p+1)+2*q)).map (laterRow (10+p) 1) =
        suffix (10+p+2*(q+1)) := by
    rw [bump_suffix (by omega) (by omega)]
    congr 1
    omega
  have b := bump_closed (j := 10+p) (i := 10+(p+1)) (by omega) (by omega) q
  have index : 10+(p+1)+1=10+p+2 := by omega
  rw [index] at b
  rw [show 9+p+1=10+p by omega,ins,show ([6]:Row).length=1 from rfl,
    complete_last,List.map_append,b,tailRewrite] at action
  simpa only [middle,closed_cons,List.append_assoc] using action

theorem finish_suffix_all (p q : ℕ) :
    ((List.range' 9 p).reverse.foldl (fun X i=>fullcomp X (i+1))
      (middle p q++suffix (10+p+2*q))) = closed (p+q)++suffix (10+2*(p+q)) := by
  induction p generalizing q with
  | zero => simp [middle,opened,openStrip,closed]
  | succ p ih =>
    rw [List.range'_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,show 9+1*p+1=10+p by omega,finish_suffix,ih]
    simp [Nat.add_assoc,Nat.add_comm 1]

private theorem suffix_head (n : ℕ) :
    schedule (opened n++suffix (10+n)) (opened n).length=
      schedule (opened n) (opened n).length := by
  unfold schedule
  apply List.filter_congr
  intro i hi
  have h : i<(opened n).length := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,List.getD_eq_getElem?_getD]

private theorem passive_fullcomp (P : Pat) {i : ℕ} (h : i<P.length) (rootShape : P[i]=root (i+1))
    (ctxP : context<+:P) :
    fullcomp P (i+1)=P := by
  have ins : inserted P 1 2=[] := by
    rw [← inserted_prefix ctx_valid ctxP (by decide : 2≤context.length)]
    decide
  unfold fullcomp
  rw [Nat.add_sub_cancel,List.getElem?_eq_getElem h,rootShape]
  change comp P (i+1) (inserted P 1 2)=P
  rw [ins]
  simp [comp]

private theorem fold_passive (P : Pat) (ctxP : context<+:P)
    {i : ℕ} (hi : i<P.length) (h : P[i]=root (i+1)) :
    ((schedule P (i+1)).foldl (fun X j=>fullcomp X (j+1)) P) =
      (schedule P i).foldl (fun X j=>fullcomp X (j+1)) P := by
  have su : suitable (root (i+1)).1=true := by simp [root,suitable]
  rw [schedule_succ,List.getD_eq_getElem _ _ hi,h,su,if_pos rfl,List.singleton_append,
    List.foldl_cons,passive_fullcomp P hi h ctxP]

private theorem fold_leaf (P : Pat)
    {i p : ℕ} (hi : i<P.length) (h : P[i]=leaf p (i+1)) :
    ((schedule P (i+1)).foldl (fun X j=>fullcomp X (j+1)) P) =
      (schedule P i).foldl (fun X j=>fullcomp X (j+1)) P := by
  have su : suitable (leaf p (i+1)).1=false := by simp [leaf,suitable]
  rw [schedule_succ,List.getD_eq_getElem _ _ hi,h,su,if_neg (by decide),List.nil_append]

private theorem sweep_suffix (n : ℕ) :
    (schedule (opened n++suffix (10+n)) (opened n++suffix (10+n)).length).foldl
        (fun X i=>fullcomp X (i+1)) (opened n++suffix (10+n)) =
      closed n++suffix (10+2*n) := by
  let P := opened n++suffix (10+n)
  let k := (opened n).length
  have kEq : k=9+n := opened_len n
  have sz : P.length=k+5 := by simp [P,k,suffix]
  have ctxP : context<+:P := (List.prefix_append ..).trans (List.prefix_append ..)
  have row (j : ℕ) (jn : j<5) : P[k+j]'(by rw [sz]; omega) =
      (suffix (10+n))[j]'(by simpa [suffix] using jn) := by
    change (opened n++suffix (10+n))[(opened n).length+j] =
      (suffix (10+n))[j]
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    rfl
  have s0 : P[k]'(by omega)=root (k+1) := by
    simpa [suffix,kEq,show 9+n+1=10+n by omega] using row 0 (by decide)
  have s1 : P[k+1]'(by omega)=root (k+1+1) := by
    simpa [suffix,kEq,show 9+n+1+1=10+n+1 by omega] using row 1 (by decide)
  have s2 : P[k+2]'(by omega)=root (k+2+1) := by
    simpa [suffix,kEq,show 9+n+2+1=10+n+2 by omega] using row 2 (by decide)
  have s3 : P[k+3]'(by omega)=leaf (k+2) (k+4) := by
    simpa [suffix,kEq,show 9+n+2=10+n+1 by omega,show 9+n+4=10+n+3 by omega] using row 3 (by decide)
  have s4 : P[k+4]'(by omega)=root (k+4+1) := by
    simpa [suffix,kEq,show 9+n+4+1=10+n+4 by omega] using row 4 (by decide)
  change (schedule P P.length).foldl _ P=_
  rw [sz,show k+5=k+4+1 by omega,fold_passive P ctxP (by omega) s4,
    show k+4=k+3+1 by omega,fold_leaf P (by omega) s3,
    show k+3=k+2+1 by omega,fold_passive P ctxP (by omega) s2,
    fold_passive P ctxP (by omega) s1,fold_passive P ctxP (by omega) s0]
  change (schedule (opened n++suffix (10+n)) (opened n).length).foldl _ P=_
  rw [suffix_head,opened_len,schedule_opened,List.foldl_append]
  have form : P=middle n 0++suffix (10+n+2*0) := by simp [P,middle,closedStrip]
  rw [form,finish_suffix_all,Nat.add_zero]
  exact fold_ctx _ _ (fun i hi => by
    rw [ctx_len]
    unfold schedule at hi
    exact List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hi).1))

theorem opened_M (n : ℕ) :
    M (opened (n+1))=some (closed n++suffix (10+2*n)) := by
  unfold M
  rw [suffix_copied]
  exact congrArg some (sweep_suffix n)

private theorem root_shift {a i k : ℕ} (a3 : 3 ≤ a) (ai : a ≤ i) :
    mapRow (sh a k) (root i) = root (i+k) := by
  simp [root,mapRow,sh,show 0 < a by omega,show 1 < a by omega,show 2 < a by omega,
    not_lt.mpr ai,show ¬ (i+1 < a) by omega,Nat.add_assoc]
  omega

private theorem two_copies {a : ℕ} (a3 : 3≤a) (k : ℕ) :
    RawTransientClosure.copies a [root a,root (a+1)] k = RawCompletionRankShift.roots a (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,Nat.mul_succ,RawCompletionRankShift.roots_append]
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil]
    rw [root_shift a3 (by omega : a≤a),root_shift a3 (by omega : a≤a+1)]
    rw [show RawCompletionRankShift.roots (a+2*k) 2 =
      [root (a+2*k),root (a+2*k+1)] from rfl]
    rw [show a+1+2*k=a+2*k+1 by omega]

private theorem limit_rank_two_roots {W : Pat} (baseW : base<+:W)
    {γ : Ordinal.{0}} (r : HasRankRaw W γ) (vW : Valid W) (a : ℕ) (aW : a=W.length+1)
    (a3 : 3≤a) :
    HasRankRaw (W++[root a,root (a+1),leaf a (a+2)]) (γ+ω) := by
  let Y := W++[root a,root (a+1)]
  let P := W++[root a,root (a+1),leaf a (a+2)]
  have ylen : Y.length+1=a+2 := by simp [Y,aW]
  have frame : P=Y++[nodeRow a (Y.length+1)] := by
    simp [P,Y,nodeRow,show a≠0 by omega,leaf,List.append_assoc,← aW]
  have vy : Valid Y := by
    have Yshape : Y=(W++[root a])++[root (a+1)] := by simp [Y,List.append_assoc]
    rw [Yshape]
    apply valid_app
    · apply valid_app vW
      rw [← aW]
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [root,Increasing,fromEnd,StepAllowed] <;> omega
    · have owner : (W++[root a]).length+1=a+1 := by simp [aW]
      rw [owner]
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [root,Increasing,fromEnd,StepAllowed] <;> omega
  have v : Valid P := by
    rw [frame]
    apply valid_app vy
    rw [ylen]
    simp only [nodeRow,if_neg (show a≠0 by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [Increasing,fromEnd,StepAllowed] <;> omega
  have lim : case P=.limit := by
    obtain ⟨D,h⟩ := baseW
    rw [frame]
    exact (by simpa [Y,h,←List.append_assoc,show a≠0 by omega] using
      case_node (D++[root a,root (a+1)]) a (Y.length+1))
  have exponent (m : ℕ) :
      E P (m+1)=some (W++RawCompletionRankShift.roots a (2*2^(m+1))) := by
    have aY : a≤Y.length := by omega
    have step := RawTransientClosure.node_step (frame ▸ v) a3 aY m
    have tk : Y.take (a-1)=W := by rw [show a-1=W.length by omega]; exact List.take_left
    have dr : Y.drop (a-1)=[root a,root (a+1)] := by
      rw [show a-1=W.length by omega]; exact List.drop_left
    rw [←frame,rawStep,lim,tk,dr,two_copies a3] at step
    exact step
  have eq : (⨆ m : ℕ, γ+((2*2^(m+1):ℕ):Ordinal))=γ+ω := by
    rw [← Ordinal.add_iSup]
    congr 1
    apply le_antisymm (Ordinal.iSup_le (fun _ => (natCast_lt_omega0 _).le))
    apply omega0_le.mpr
    intro n
    have pow := (Nat.lt_two_pow_self (n := n)).le
    have high : n≤2*2^(n+1) := by rw [pow_succ]; omega
    exact (show (n:Ordinal)≤((2*2^(n+1):ℕ):Ordinal) from by exact_mod_cast high).trans
      (Ordinal.le_iSup (fun m : ℕ => ((2*2^(m+1):ℕ):Ordinal)) n)
  rw [← eq]
  apply HasRankRaw.lim _ _ lim exponent
  intro m
  exact RawCompletionRankShift.roots_rank baseW r a _

private theorem suffix_rank {γ : Ordinal.{0}} (h : HasRankRaw context γ) (n : ℕ) :
    HasRankRaw (closed n++suffix (10+2*n)) ((γ+ω)+1) := by
  let i := 10+2*n
  let W := closed n++[root i]
  have baseC : base<+:closed n := ctx_valid.starts.trans (List.prefix_append ..)
  have baseW : base<+:W := baseC.trans (List.prefix_append ..)
  have rc := rank_closed h n
  have cs : case W=.successor := by
    obtain ⟨c,hc⟩ := baseC
    simpa [W,←hc,nodeRow,root] using case_node c 0 i
  have rw : HasRankRaw W ((γ+((2*n:ℕ):Ordinal))+1) := by
    exact .succ cs (List.dropLast_concat.symm ▸ rc)
  let P := W++[root (i+1),root (i+2),leaf (i+1) (i+3)]
  have aW : i+1=W.length+1 := by simp [W,i,closed_len]; omega
  have vC : Valid (closed n) := completes_valid (closed_normalizes n) (opened_valid n)
  have vW : Valid W := by
    apply valid_app vC
    have owner : (closed n).length+1=i := by rw [closed_len]; dsimp [i]; omega
    rw [owner]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [root,Increasing,fromEnd,StepAllowed,i] <;> omega
  have limitRank := limit_rank_two_roots baseW rw vW (i+1) aW (by dsimp [i]; omega)
  have expr : ((γ+((2*n:ℕ):Ordinal))+1)+ω=γ+ω := by
    simp only [add_assoc]
    have z : (1:Ordinal)+ω=ω := by simpa using natCast_add_omega0 1
    rw [z,natCast_add_omega0]
  have lp : HasRankRaw P (γ+ω) := expr ▸ limitRank
  have sc : case (P++[root (i+4)])=.successor := by
    have bp : base<+:P := baseW.trans (List.prefix_append ..)
    obtain ⟨D,hD⟩ := bp
    simpa [root,nodeRow,←hD] using case_node D 0 (i+4)
  have frame : P++[root (i+4)]=closed n++suffix (10+2*n) := by
    simp [P,W,suffix,i,List.append_assoc]
  rw [← frame]
  exact .succ sc (List.dropLast_concat.symm ▸ lp)

theorem opened_rank {γ : Ordinal.{0}} (h : HasRankRaw context γ) (n : ℕ) :
    HasRankRaw (opened (n+1)) ((γ+ω)+1) := by
  apply HasRankRaw.trans _ (opened_M n) (suffix_rank h n)
  unfold case kind
  rw [suffix_copied,opened_snoc,List.getLast?_concat]
  have sz : (opened n).length≠1 := by rw [opened_len]; omega
  simp [sz,awake]

private theorem copies_awake (n : ℕ) :
    RawTransientClosure.copies 10 [awake 10] n=openStrip 10 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawTransientClosure.copies,ih,openStrip]
    simp [mapRow,sh,awake,Nat.add_assoc]
    omega

theorem limit_seed_opens (m : ℕ) : E limitSeed (m+1)=some (opened (2^(m+1))) := by
  have same : limitSeed=opened 1++[nodeRow 10 ((opened 1).length+1)] := by decide
  have v : Valid limitSeed := valid_iff_syntax.mpr (by decide)
  have lim : case limitSeed=.limit := by decide
  have move := RawTransientClosure.node_step (same ▸ v) (by decide : 3≤10)
    (by decide : 10≤(opened 1).length) m
  have pre : (opened 1).take (10-1)=context := by decide
  have post : (opened 1).drop (10-1)=[awake 10] := by decide
  rw [←same,rawStep,lim,pre,post,copies_awake] at move
  exact move

/-- One genuine limit produces children whose next actual M has no
fixed finite bound on the number of inserted high rows. -/
theorem limit_insertions_unbounded (N : ℕ) :
    ∃ m P C D, E limitSeed (m+1)=some P ∧ copied P=some C ∧ M P=some D ∧
      C.length+N≤D.length := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^(N+1)≠0)
  refine ⟨N,opened (k+1),opened k++suffix (10+k),closed k++suffix (10+2*k),
    ?_,suffix_copied k,opened_M k,?_⟩
  · simpa only [e] using limit_seed_opens N
  · simp [opened_len,closed_len,suffix]
    have pow := (Nat.lt_two_pow_self (n := N)).le
    rw [pow_succ] at e
    have nz : 0<(2:ℕ)^N := by positivity
    omega

theorem limit_seed_ranked :
    ∃ γ : Ordinal.{0}, HasRankRaw context γ ∧ HasRankRaw limitSeed ((γ+ω)+1) := by
  obtain ⟨γ,hγ,_,_⟩ := RawCompletionRankShift.exact_fall
  have rk : HasRankRaw context γ := hγ
  have lim : case limitSeed=.limit := by decide
  have runs (m : ℕ) : HasRankRaw (opened (2^(m+1))) ((γ+ω)+1) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^(m+1)≠0)
    rw [e]
    exact opened_rank rk k
  refine ⟨γ,rk,?_⟩
  have x := HasRankRaw.lim (fun _ => (γ+ω)+1) (fun m => opened (2^(m+1))) lim limit_seed_opens runs
  have e : (⨆ _ : ℕ, (γ+ω)+1) = (γ+ω)+1 :=
    le_antisymm (Ordinal.iSup_le (fun _ => le_rfl)) (Ordinal.le_iSup (fun _ : ℕ => (γ+ω)+1) 0)
  exact e ▸ x

end LogicUnity.CrossRepo.RawCompletionStripLimit

#print axioms LogicUnity.CrossRepo.RawCompletionStripLimit.opened_M

#print axioms LogicUnity.CrossRepo.RawCompletionStripLimit.limit_seed_ranked

#print axioms LogicUnity.CrossRepo.RawCompletionStripLimit.limit_insertions_unbounded
