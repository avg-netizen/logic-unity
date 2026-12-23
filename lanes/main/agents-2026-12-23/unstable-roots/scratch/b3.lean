open OmegaLinedSeeds (rowSyntax)
/-! ## The ranks -/

theorem valid_snoc (v : Valid P) {r : Row × ℕ} (h : RowAt (P.length+1) r) : Valid (P++[r]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),fun i l => ?_⟩
  rw [List.length_append,List.length_singleton] at l
  rcases (show i < P.length ∨ i = P.length by omega) with q|rfl
  · rw [List.getElem_append_left q]; exact v.rows i q
  · rw [List.getElem_append_right le_rfl]; simpa using h
theorem at_sR (h : 3 ≤ n) : RowAt n (sR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd]; omega)
theorem at_kR : RowAt (n+1) (kR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd])
theorem at_rR (h : 3 ≤ n) : RowAt (n+2) (rR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd]; omega)
theorem valid_base : Valid base := valid_iff_syntax.mpr (by decide)
theorem rawT_valid : ∀ k, Valid (rawT k)
  | 0 => valid_base
  | k+1 => by
    have l := rawT_len k
    have a := valid_snoc (rawT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
    have b := valid_snoc a (r:=kR (3*k+3)) (by rw [List.length_append,List.length_singleton,l]; exact at_kR)
    have c := valid_snoc b (r:=rR (3*k+3)) (by rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton,l]; exact at_rR (by omega))
    simpa [rawT] using c
theorem rawT_two (k : ℕ) : Valid (rawT k++[sR (3*k+3),sR (3*k+4)]) := by
  have l := rawT_len k
  have a := valid_snoc (rawT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
  have b := valid_snoc a (r:=sR (3*k+4)) (by rw [List.length_append,List.length_singleton,l]; exact at_sR (by omega))
  simpa using b
/-- A stable tape is its own completed form. -/
theorem completed_id (s : Stable P) : completed P = P := by
  have : ∀ is : List ℕ, (∀ i ∈ is, i < P.length ∧ suitable (P.getD i ([],0)).1 = true) → is.foldl (fun X i => fullcomp X (i+1)) P = P := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons i is ih =>
      intro q
      obtain ⟨l,g⟩ := q i List.mem_cons_self
      rw [List.getD_eq_getElem _ _ l] at g
      have t := s [] P[i] (List.getElem_mem l) g
      rw [List.append_nil] at t
      rw [List.foldl_cons,full_triv (List.getElem?_eq_getElem l) t]
      exact ih fun j m => q j (List.mem_cons_of_mem _ m)
  exact this _ fun i m => by
    have m := List.mem_filter.mp m
    exact ⟨List.mem_range.mp (List.mem_reverse.mp m.1),m.2⟩

theorem rank_two (h : base <+: P) (e : P.length+1 = n) (r : HasRankRaw P a) : HasRankRaw (P++[sR n,sR (n+1)]) (a+1+1) := by
  have e1 : (P++[sR n]).length+1 = n+1 := by rw [List.length_append,List.length_singleton,e]
  have s1 : HasRankRaw (P++[sR n]) (a+1) := .succ (case_sR h e) (by rwa [List.dropLast_concat])
  have := HasRankRaw.succ (case_sR (h.trans (List.prefix_append _ [sR n])) e1) (by rwa [List.dropLast_concat])
  simpa using this
theorem comT_rank : ∀ k, HasRankRaw (comT k) ((2*k : ℕ) : O)
  | 0 => by simpa using HasRankRaw.zero (p:=comT 0) rfl
  | k+1 => by
    have l := comT_len k
    have b := comT_base k
    have two := rank_two (n:=4*k+3) b (by omega) (comT_rank k)
    have st := completed_stable (rawT_two k)
    rw [completed_blocks] at st
    obtain ⟨c,q⟩ := case_kR (P:=comT k) (n:=4*k+3) (by omega) (by omega)
    have m : M (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = some (comT k++[sR (4*k+3),sR (4*k+4)]) := by
      unfold M
      rw [q,Option.map_some]
      rw [show comT k++[sR (4*k+3)]++[sR (4*k+3+1)] = comT k++[sR (4*k+3),sR (4*k+4)] by simp]
      exact congrArg some (completed_id st)
    have r1 := HasRankRaw.trans c m two
    have r2 : HasRankRaw (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) _ :=
      .del (case_aR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)) (by rw [List.dropLast_concat]; exact r1)
    have r3 : HasRankRaw (comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)]) _ :=
      .del (case_bR (by omega) (by omega)) (by rw [List.dropLast_concat]; simpa using r2)
    have e : ((2*(k+1) : ℕ) : O) = ((2*k : ℕ) : O)+1+1 := by push_cast; rw [mul_add,mul_one,add_assoc]; norm_num
    rw [e]
    simpa [comT] using r3
theorem rawT_rank (k : ℕ) : HasRankRaw (rawT (k+1)) ((2*(k+1) : ℕ) : O) := by
  have l := rawT_len k
  have b := rawT_base k
  have two := rank_two (n:=4*k+3) (comT_base k) (by rw [comT_len]) (comT_rank k)
  obtain ⟨c,q⟩ := case_kR (P:=rawT k) (n:=3*k+3) (by omega) (by omega)
  have m : M (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = some (comT k++[sR (4*k+3),sR (4*k+4)]) := by
    unfold M
    rw [q,Option.map_some,← completed_blocks]
    simp only [List.append_assoc]; rfl
  have r1 := HasRankRaw.trans c m two
  have r2 : HasRankRaw (rawT k++[sR (3*k+3)]++[kR (3*k+3)]++[rR (3*k+3)]) _ :=
    .del (case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)) (by rw [List.dropLast_concat]; exact r1)
  have e : ((2*(k+1) : ℕ) : O) = ((2*k : ℕ) : O)+1+1 := by push_cast; rw [mul_add,mul_one,add_assoc]; norm_num
  rw [e]
  simpa [rawT] using r2

/-! ### The limit -/

/-- Entries from 3 on moved by `d`. -/
def sh (d : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map fun x => if x < 3 then x else x+d,r.2)
theorem rawT_add (k : ℕ) : ∀ j, rawT k++((rawT j).drop 2).map (sh (3*k)) = rawT (k+j)
  | 0 => by simp [rawT,base]
  | j+1 => by
    have l := rawT_len j
    rw [rawT,List.drop_append_of_le_length (by omega),List.map_append,← List.append_assoc,rawT_add k j,← Nat.add_assoc,rawT]
    congr 1
    have a0 : ¬ 3*j+3 < 3 := by omega
    have a1 : ¬ 3*j+3+1 < 3 := by omega
    have a2 : ¬ 3*j+3+2 < 3 := by omega
    have a3 : ¬ 3*j+3+3 < 3 := by omega
    simp [sh,a0,a1,a2,a3]; omega
theorem step_rawT (k : ℕ) : Estep 3 (rawT k) = some (rawT (k+k)) := by
  have l := rawT_len k
  unfold Estep
  rw [last_call (i:=3) (j:=(rawT k).length+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) le_rfl]
  rw [List.take_of_length_le (by rw [List.length_drop]; omega),show 3-1 = 2 from rfl,← rawT_add k k]
  rw [optMap_eq_map (g:=sh (3*k))]
  · rfl
  intro r m
  have key : ∀ x ∈ r.1, x ≤ (rawT k).length+1 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rw' := (rawT_valid k).rows i hi
    exact (rw'.entry_le hx).trans (by omega)
  have : ap r.1 [3,(rawT k).length+1,(rawT k).length+2] 1 = some (r.1.map fun x => if x < 3 then x else x+3*k) := by
    unfold ap
    rw [if_neg (by simp [fromEnd])]
    refine optMap_eq_map fun x hx => ?_
    have q := key x hx
    have n1 : ¬ (rawT k).length+1 < x := by omega
    by_cases x3 : x < 3
    · simp [apEntry,fromEnd,n1,x3]
    · simp [apEntry,fromEnd,n1,x3]; omega
  rw [this]; rfl
theorem iter_rawT : ∀ m k, 1 ≤ k → Eiter 3 m (rawT k) = some (rawT (k*2^m))
  | 0,k,_ => by simp [Eiter]
  | m+1,k,h => by
    rw [Eiter,step_rawT k,Option.bind_some,iter_rawT m (k+k) (by omega)]
    congr 2; rw [pow_succ]; ring
/-- **The root**: six rows. -/
def limR : Pat := rawT 1++[([0,1,2,3,6,7],3)]
theorem limR_eq : limR = [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([3,4,5],1),([0,2,4,5,6],2),([0,1,2,3,6,7],3)] := rfl
theorem limR_call (m : ℕ) : rawStep limR m = some (rawT (2^(m+1))) := by
  have c : Raw.case limR = .limit := by decide +kernel
  simp only [rawStep,c]
  have := iter_rawT (m+1) 1 le_rfl
  rw [one_mul] at this
  rw [← this]; rfl
/-- **Its rank is `ω`.** -/
theorem limR_rank : HasRankRaw limR ω := by
  have c : Raw.case limR = .limit := by decide +kernel
  have r := HasRankRaw.lim (p:=limR) (fun m => ((2*2^(m+1) : ℕ) : O)) (fun m => rawT (2^(m+1))) c
    (fun m => by have := limR_call m; simpa only [rawStep,c] using this)
    (fun m => by obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ))); rw [hq]; exact rawT_rank q)
  have e : (⨆ m, ((2*2^(m+1) : ℕ) : O)) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le
    · refine omega0_le.mpr fun n => ?_
      refine le_trans ?_ (Ordinal.le_iSup _ n)
      have : n < 2^n := Nat.lt_two_pow_self
      exact_mod_cast (by rw [pow_succ]; omega : n ≤ 2*2^(n+1))
  rwa [e] at r
theorem limR_valid : Valid limR := valid_iff_syntax.mpr (by decide +kernel)
theorem limR_unstable : ¬ Stable limR := fun s => absurd ((stableOK_iff limR_valid).mpr s) (by decide +kernel)
