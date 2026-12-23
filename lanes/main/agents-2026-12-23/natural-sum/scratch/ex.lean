
/-! ## Examples -/

/-- **With finite ranks the strategy does not matter.** -/
theorem play_fin {l : List Pat} (h : List.Forall₂ Cn l us) (fin : ∀ u ∈ us, u.ord < ω) (p : PlayT 0 0 l k n) : n = hardy (nsumL us) k := by
  induction p generalizing us with
  | @done l k z =>
    have : nsumL us = 0 := by
      rw [← parts_inj,parts_zero,List.eq_nil_iff_forall_not_mem]
      intro q m
      obtain ⟨w,m,n⟩ := mem_nsumL.mp m
      obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
      obtain ⟨x,P,y,rfl,-,hP,-⟩ := forall_mid' h
      rw [cn_zero hP (z P (by simp)),parts_zero] at n; cases n
    rw [this,hardy_zero]
  | @step l P l' k n c p ih =>
    obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
    obtain ⟨v,cv,g⟩ := cn_step y c k
    have lv : v ≤ u := by
      rcases g with ⟨e,-⟩|⟨e,-⟩|⟨ku,e,-⟩
      · exact e.le
      · rw [e]; exact le_add_right' _ _
      · rw [e]; exact (fs_lt (limit_iff.mp ku).1 k).le
    have := ih (forall_put x cv z) fun w m => by
      rcases List.mem_append.mp m with m|m
      · exact fin w (List.mem_append_left _ m)
      rcases List.mem_cons.mp m with rfl|m
      · exact (le_ord.mp lv).trans_lt (fin u (by simp))
      · exact fin w (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    rw [this,nsumL_mid,nsumL_mid]
    rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,-⟩
    · rw [f,e]
    · rw [f,e,nsum_succ,hardy_succ]
    · exact absurd (fin u (by simp)) (not_lt.mpr (omega0_le_of_isSuccLimit ((kindC_spec _ _).mp ku)))

theorem cn_tapW : Cn tapW (1:CNam).mulW := by
  refine ⟨⟨0,?_⟩,by rw [ord_mulW,ord_one,one_mul]; exact small_ranks.2.2.1⟩
  have a : rawStep wwT 0 = some ((rawStep wwT 0).getD []) := by decide
  have b : rawStep ((rawStep wwT 0).getD []) 0 = some ((rawStep ((rawStep wwT 0).getD []) 0).getD []) := by decide
  have w := ((wwT_reach 0).trans (.call ⟨0,a⟩)).trans (.call ⟨0,b⟩)
  exact w.trans (reach_pre ((rootAt epsilon_jump 0).1.reached w) (by decide) (by decide))

/-- **Alternating on two tapes of rank ω ends at `k + 2^(k+2)`**, for every `k`; left first ends at `k+2^(k+1)+2^(k+2^(k+1)+1)`, which is the bound `H_(ω·2)(k)`. -/
theorem alt_ww (r : Ranked tapW) (k : ℕ) : duoK 0 0 altS tapW tapW r r k = k+2^(k+2) ∧ duoK 0 0 leftS tapW tapW r r k = k+2^(k+1)+2^(k+2^(k+1)+1) ∧
    hardy (nsum (1:CNam).mulW (1:CNam).mulW) k = k+2^(k+1)+2^(k+2^(k+1)+1) := by
  have c : Raw.case tapW = .limit := by decide
  have c0 : Raw.case tapW ≠ .zero := by rw [c]; decide
  obtain ⟨A,e⟩ := lim_call c r.choose_spec k
  have st : rstep 0 0 (tapW,k) = (A,k) := rstep_lim c e
  obtain ⟨v,cv,g⟩ := cn_step cn_tapW c0 k
  rw [st] at cv g
  have ev : v = 2^(k+1) • 1 := by
    rcases g with ⟨-,-,g|g⟩|⟨-,-,g⟩|⟨-,g,-⟩
    · rw [c] at g; cases g
    · rw [c] at g; cases g
    · rw [c] at g; cases g
    · rw [g]; exact fs_omega k
  have fin : v.ord < ω := by rw [ev,ord_nsmul,ord_one,one_mul]; exact Ordinal.natCast_lt_omega0 _
  have hA : List.Forall₂ Cn [A,A] [v,v] := .cons cv (.cons cv .nil)
  have t0 : duo 0 0 altS 0 2 (tapW,tapW,k) = (A,A,k) := by
    have a : turn 0 0 altS 0 (tapW,tapW,k) = (A,tapW,k) := by rw [turn,if_pos ⟨c0,.inl rfl⟩]; simp only [st]
    have b : turn 0 0 altS 1 (A,tapW,k) = (A,A,k) := by
      rw [turn,if_neg]
      · simp only [st]
      · rintro ⟨-,h|h⟩
        · cases h
        · exact c0 h
    rw [duo,a,duo,b]; rfl
  obtain ⟨N,x,y⟩ := duo_ends (t:=0) (d:=0) altS ⟨_,cv.2⟩ ⟨_,cv.2⟩ 2 k
  have z := play_fin hA (by simp [fin]) y
  have full : duo 0 0 altS 0 (2+N) (tapW,tapW,k) = duo 0 0 altS 2 N (A,A,k) := by rw [duo_add,t0]
  refine ⟨?_,?_,?_⟩
  · rw [duoK_eq altS r r (n:=2+N) (by rw [full]; exact x),full,z,ev]
    have : nsumL [2^(k+1) • (1:CNam),2^(k+1) • 1] = 2^(k+2) • 1 := cnt_ext fun q => by
      rw [nsumL,List.foldr_cons,List.foldr_cons,List.foldr_nil,nsum_zero,cnt_nsum,cnt_nsmul indec_one,cnt_nsmul indec_one]
      split_ifs
      · rw [pow_succ 2 (k+1)]; omega
      · rfl
    rw [this,hardy_nat]
  · rw [duo_left,run_tapW,run_tapW]; simp
  · rw [← ((left_first (1:CNam).mulW (1:CNam).mulW k).1 fun p m => by rw [parts_indec indec_one.mulW,List.mem_singleton] at m; rw [m]; exact headP_le _).2,hardy_omega,hardy_omega]

/-- **Neither of the two strategies is always the longer one**: two tapes of rank ω at `k = 0` (4 and 10); ranks ω² and 2 (134 and 12). -/
theorem alt_or_left : ((BothEnd (duo 0 0 altS 0 400 (tapW2,tTwo,0)) ∧ (duo 0 0 altS 0 400 (tapW2,tTwo,0)).2.2 = 134) ∧
    (BothEnd (duo 0 0 leftS 0 40 (tapW2,tTwo,0)) ∧ (duo 0 0 leftS 0 40 (tapW2,tTwo,0)).2.2 = 12)) ∧
    (BothEnd (duo 0 0 altS 0 6 (tapW,tapW,0)) ∧ (duo 0 0 altS 0 6 (tapW,tapW,0)).2.2 = 4) ∧
    (BothEnd (duo 0 0 leftS 0 12 (tapW,tapW,0)) ∧ (duo 0 0 leftS 0 12 (tapW,tapW,0)).2.2 = 10) := by decide +kernel

/-- **The order matters**: ranks ω and 2 at `k = 0`. Left first (ω, then 2) ends at 4, the run of the natural sum ω+2 at 10. -/
theorem left_two : (BothEnd (duo 0 0 leftS 0 5 (tapW,tTwo,0)) ∧ (duo 0 0 leftS 0 5 (tapW,tTwo,0)).2.2 = 4) ∧
    (BothEnd (duo 0 0 leftS 0 11 (tTwo,tapW,0)) ∧ (duo 0 0 leftS 0 11 (tTwo,tapW,0)).2.2 = 10) := by decide

/-- **By all rules the rank of a tape is not determined by `HasRankRaw`**: `preW` and `wwT` both have rank `ω^ω`; counted by all steps `preW` has one more. -/
theorem all_not_rank : HasRankRaw preW ((ω:O)^(ω:O)) ∧ HasRankRaw wwT ((ω:O)^(ω:O)) ∧ accR (StepR rawStep) preW = accR (StepR rawStep) wwT+1 := by
  obtain ⟨-,-,r,s,-⟩ := full_not_rank
  refine ⟨r,s,le_antisymm ?_ (Order.add_one_le_iff.mpr (accR_lt (raw_calls_accessible r) ⟨0,by decide⟩))⟩
  refine le_of_forall_lt fun z l => ?_
  obtain ⟨Q,⟨i,e⟩,l⟩ := accR_co (raw_calls_accessible r) l
  have c : Raw.case preW = .M := by decide
  have m : M preW = some wwT := by decide
  have : Q = wwT := by
    by_cases i0 : i = 0
    · simpa [rawStep,c,m,i0] using e.symm
    · simp [rawStep,c,i0] at e
  rw [← this]; exact Order.lt_add_one_iff.mpr l

/-- Two tapes of rank ω: the rank of the pair is `ω·2`. -/
theorem pair_ww : ∃ h : Acc (PairR CallS CallS) (tapW,tapW), h.rank = ω*2 := by
  obtain ⟨⟨m,w⟩,r⟩ := cn_tapW
  obtain ⟨h,e,-⟩ := pair_name w w r r
  refine ⟨h,e.trans ?_⟩
  rw [nsum_part indec_one.mulW fun q m => by rw [parts_indec indec_one.mulW,List.mem_singleton] at m; exact m.le,ord_add,ord_mulW,ord_one,one_mul]; exact (Ordinal.mul_two _).symm

/-- **Two tapes, ranks 1 and ω, with replacement by finitely many calls: rank `ω^ω + ω`.** -/
theorem cut_ex : ∃ a : Acc (CutR CallS) {stem,tapW}, a.rank = ω^(ω:O)+ω := by
  obtain ⟨⟨m,w⟩,-⟩ := cn_tapW
  have rw := (rootAt epsilon_jump m).1.reached w
  have rs : Root stem := rw.reached (reach_pre rw (by decide) (by decide))
  obtain ⟨a,e⟩ := cut_call {stem,tapW} fun P i => by
    rcases Multiset.mem_cons.mp i with rfl|i
    · exact rs
    · rw [Multiset.mem_singleton.mp i]; exact rw
  refine ⟨a,e.trans ?_⟩
  have h : hsum (ω:O) (ω^(ω:O)) = ω^(ω:O)+ω := by
    have o : (1:CNam).mulW.ord = ω := by rw [ord_mulW,ord_one,one_mul]
    rw [← ord_omW,← o,← ord_nsum,nsum_comm,nsum_part (indec_pow.mpr ⟨ω,ord_omW⟩),ord_add]
    intro q m
    rw [parts_indec indec_one.mulW,List.mem_singleton] at m
    rw [m,le_ord,o,ord_omW]; exact Ordinal.left_le_opow _ omega0_pos
  rw [Multiset.insert_eq_cons,psum_cons,psum,Multiset.map_singleton,msum_one,rkT_eq small_ranks.1,rkT_eq small_ranks.2.2.1,opow_one,h]
