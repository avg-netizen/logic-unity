/-! ## The tapes over the root -/

/-- Rows whose chain goes through row `n`: not completed, and the two rows of the completed form. -/
abbrev rR (n : ℕ) : Row × ℕ := ([0,2,n+1,n+2,n+3],2)
abbrev aR (n : ℕ) : Row × ℕ := ([0,2,n,n+1,n+2,n+3],3)
abbrev bR (n : ℕ) : Row × ℕ := ([0,2,n,n+1,n+2,n+3,n+4],3)

theorem suit_s (n : ℕ) : suitable (sR n).1 = true := by simp [suitable]
theorem suit_r (n : ℕ) : suitable (rR n).1 = true := by simp [suitable]
theorem suit_k (n : ℕ) : suitable (kR n).1 = false := by simp [suitable]
theorem case_del (h : P.length ≠ 2) (c : copied P = none) : Raw.case P = .del := by unfold Raw.case; rw [if_neg h,if_pos c]
theorem optMap_none {α β : Type} {f : α → Option β} {z : α} {zs : List α} (h : f z = none) : optMap f (z::zs) = none := by rw [optMap,h]
theorem del_two {t : Row} (h : base <+: P) (l5 : l+2 ≤ t.length) (ea : fromEnd t (l+2) = 2) (eb : fromEnd t (l+1) = j) (lo : 3 ≤ j) (hi : j ≤ P.length+1)
    (h0 : t.headD 0 = 0) (h1 : 1 ∉ t) : Raw.case (P++[(t,l)]) = .del := by
  obtain ⟨D,rfl⟩ := h
  have l2 : (base++D).length = D.length+2 := by simp [base]
  refine case_del (by rw [List.length_append,List.length_singleton]; omega) ?_
  rw [last_call (by omega) l5 ea eb (by omega) hi]
  obtain ⟨q,rfl⟩ : ∃ q, j = q+3 := ⟨j-3,by omega⟩
  have : ((base++D).drop (2-1)).take (q+3-2) = ([0,1,2,3],1)::(D.take q) := by
    rw [show q+3-2 = q+1 by omega]; rfl
  rw [this,optMap_none]
  · rfl
  have n1 : ¬ fromEnd t (l+1) < 1 := by omega
  have h0 : (List.head? t).getD 0 = 0 := by rw [← List.headD_eq_head?_getD]; exact h0
  simp only [ap,optMap,apEntry,ea,h0,h1,n1,List.headD_eq_head?_getD]
  simp
theorem case_rR (h : base <+: P) (e : P.length+1 = n+2) (n3 : 3 ≤ n) : Raw.case (P++[rR n]) = .del :=
  del_two (j:=n+1) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega) (by simp) (by simp; omega)
theorem case_aR (h : base <+: P) (e : P.length+1 = n+2) (n3 : 3 ≤ n) : Raw.case (P++[aR n]) = .del :=
  del_two (j:=n) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega) (by simp) (by simp; omega)
theorem case_bR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[kR n,aR n]++[bR n]) = .del := by
  refine case_del (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) ?_
  rw [last_call (i:=n) (j:=n+1) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)]
  have : ((P++[sR n]++[kR n,aR n]).drop (n-1)).take (n+1-n) = [sR n] := by
    rw [List.append_assoc,List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
  rw [this,optMap_none]
  · rfl
  have a1 : 1 < n := by omega
  have z : n ≠ 0 := by omega
  have z1 : 1 ≠ n := by omega
  simp [ap,optMap,apEntry,fromEnd,a1,z,z1]

/-- `k` blocks of three rows, not completed. -/
def rawT : ℕ → Pat
  | 0 => base
  | k+1 => rawT k++[sR (3*k+3),kR (3*k+3),rR (3*k+3)]
/-- `k` blocks of four rows, completed. -/
def comT : ℕ → Pat
  | 0 => base
  | k+1 => comT k++[sR (4*k+3),kR (4*k+3),aR (4*k+3),bR (4*k+3)]
theorem rawT_len : ∀ k, (rawT k).length = 3*k+2
  | 0 => rfl
  | k+1 => by rw [rawT,List.length_append,rawT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem comT_len : ∀ k, (comT k).length = 4*k+2
  | 0 => rfl
  | k+1 => by rw [comT,List.length_append,comT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem rawT_base : ∀ k, base <+: rawT k
  | 0 => List.prefix_rfl
  | k+1 => (rawT_base k).trans (List.prefix_append ..)
theorem comT_base : ∀ k, base <+: comT k
  | 0 => List.prefix_rfl
  | k+1 => (comT_base k).trans (List.prefix_append ..)

/-! ### Completion -/

theorem comp_nil (X : Pat) (i : ℕ) : comp X i [] = X := by simp [comp]
theorem full_triv {r : Row × ℕ} (e : X[i]? = some r) (t : Triv X r) : fullcomp X (i+1) = X := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  unfold Triv at t
  dsimp only
  rw [t]; exact comp_nil _ _
theorem full_sR (h : base <+: X) (e : X[i]? = some (sR n)) : fullcomp X (i+1) = X := by
  obtain ⟨D,rfl⟩ := h
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  have : (base++D).getD 1 ([],0) = ([0,1,2,3],1) := rfl
  have ch : chainXs (base++D) 1 2 2 = [2,1] := by
    rw [chainXs,if_pos (by omega),show 2-1 = 1 from rfl,this,show fromEnd (([0,1,2,3],1) : Row × ℕ).1 3 = 1 from rfl,chainXs,if_neg (by omega)]
  dsimp only
  rw [show ([0,1,2,n,n+1] : List ℕ).getD (2-1) 0 = 1 from rfl,show ([0,1,2,n,n+1] : List ℕ).getD 2 0 = 2 from rfl,ch]
  exact comp_nil _ _
theorem full_rR (P D : Pat) (e : P.length+1 = n) (n3 : 3 ≤ n) :
    fullcomp (P++[sR n,kR n,rR n]++D) (n+2) = P++[sR n,kR n,aR n,bR n]++D.map fun r => (r.1.map (fun x => if n+2 < x then x+1 else x),r.2) := by
  subst e
  have g0 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D)[P.length+1+2-1]? = some (rR (P.length+1)) := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]; simp
  have g1 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).getD (P.length+1) ([],0) = kR (P.length+1) := by
    rw [List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_right (by omega)]; simp [show P.length+1-P.length = 1 by omega]
  have g2 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).getD (P.length+1-1) ([],0) = sR (P.length+1) := by
    rw [List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_right (by omega)]; simp
  have ch : chainXs (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D) 2 (P.length+1+1) (P.length+1+1) = [P.length+1+1,P.length+1,2] := by
    obtain ⟨q,hq⟩ : ∃ q, P.length = q+1 := ⟨P.length-1,by omega⟩
    rw [chainXs,if_pos (by omega),Nat.add_sub_cancel,g1]
    rw [show fromEnd (kR (P.length+1)).1 3 = P.length+1 by simp [fromEnd],chainXs,if_pos (by omega),g2]
    rw [show fromEnd (sR (P.length+1)).1 3 = 2 by simp [fromEnd],hq,chainXs,if_neg (by omega)]
  unfold fullcomp
  rw [g0]
  dsimp only
  rw [show ([0,2,P.length+1+1,P.length+1+2,P.length+1+3] : List ℕ).getD (2-1) 0 = 2 from rfl,show ([0,2,P.length+1+1,P.length+1+2,P.length+1+3] : List ℕ).getD 2 0 = P.length+1+1 from rfl,ch]
  unfold comp
  have tk : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).take (P.length+1+2-1) = P++[sR (P.length+1),kR (P.length+1)] := by
    rw [show P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D = (P++[sR (P.length+1),kR (P.length+1)])++(rR (P.length+1)::D) by simp,List.take_left' (by simp)]
  have dr : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).drop (P.length+1+2) = D := by
    rw [List.drop_left' (by simp)]
  dsimp only
  rw [g0,tk,dr]
  simp [List.range_succ,List.range']

/-- `m` completed blocks from row `o` on, and two successors. -/
def tailT : ℕ → ℕ → Pat
  | 0,o => [sR o,sR (o+1)]
  | m+1,o => [sR o,kR o,aR o,bR o]++tailT m (o+4)
theorem tailT_shift : ∀ m o, i < o → 2 ≤ i → (tailT m o).map (fun r : Row × ℕ => (r.1.map (fun x => if i < x then x+1 else x),r.2)) = tailT m (o+1)
  | 0,o,h,h2 => by
    have a : ¬ i < 1 := by omega
    have b : ¬ i < 2 := by omega
    have c : i < o+1 := by omega
    have d : i < o+1+1 := by omega
    simp [tailT,h,b,c,d]; omega
  | m+1,o,h,h2 => by
    have b : ¬ i < 2 := by omega
    have c0 : i < o+1 := by omega
    have c1 : i < o+2 := by omega
    have c2 : i < o+3 := by omega
    have c3 : i < o+4 := by omega
    rw [tailT,tailT,List.map_append,tailT_shift m (o+4) (by omega) h2]
    simp [h,b,c0,c1,c2,c3]; omega
theorem comT_tail : ∀ m k, comT k++tailT m (4*k+3) = comT (k+m)++[sR (4*(k+m)+3),sR (4*(k+m)+4)]
  | 0,_ => rfl
  | m+1,k => by
    rw [tailT,← List.append_assoc,show comT k++[sR (4*k+3),kR (4*k+3),aR (4*k+3),bR (4*k+3)] = comT (k+1) from rfl,show 4*k+3+4 = 4*(k+1)+3 by ring,comT_tail m (k+1),
      show k+1+m = k+(m+1) by ring]

theorem sweep_blocks (C : Pat) : ∀ j m, rawT j <+: C → (RawStableSweep.schedule C (3*j+2)).foldl (fun X i => fullcomp X (i+1)) (rawT j++tailT m (3*j+3)) = comT j++tailT m (4*j+3)
  | 0,m,h => by
    obtain ⟨D,rfl⟩ := h
    have : RawStableSweep.schedule (rawT 0++D) (3*0+2) = [] := by
      have a : (rawT 0++D).getD 0 ([],0) = ([0,1,2],1) := rfl
      have b : (rawT 0++D).getD 1 ([],0) = ([0,1,2,3],1) := rfl
      rw [RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,a,b]; rfl
    rw [this]; rfl
  | j+1,m,h => by
    have h' : rawT j <+: C := (List.prefix_append _ _).trans h
    obtain ⟨D,rfl⟩ := h
    have len := rawT_len j
    have g : ∀ q (hq : q < 3), (rawT (j+1)++D).getD (3*j+2+q) ([],0) = [sR (3*j+3),kR (3*j+3),rR (3*j+3)][q] := fun q hq => by
      rw [rawT,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using hq),
        List.getElem?_eq_getElem (by simpa using hq)]; rfl
    rw [show 3*(j+1)+2 = 3*j+2+1+1+1 by ring,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,
      show (rawT (j+1)++D).getD (3*j+2+1+1) ([],0) = rR (3*j+3) from g 2 (by omega),show (rawT (j+1)++D).getD (3*j+2+1) ([],0) = kR (3*j+3) from g 1 (by omega),
      show (rawT (j+1)++D).getD (3*j+2) ([],0) = sR (3*j+3) from g 0 (by omega)]
    rw [suit_r,suit_k,suit_s]
    simp only [if_true,Bool.false_eq_true,if_false,List.nil_append,List.cons_append,List.foldl_cons]
    rw [show 3*j+2+1+1+1 = 3*j+3+2 by ring,rawT,full_rR _ _ (by omega) (by omega),tailT_shift _ _ (by omega) (by omega)]
    rw [full_sR ((rawT_base j).trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (n:=3*j+3)
      (by rw [List.append_assoc,List.getElem?_append_right (by omega),len]; simp)]
    have := sweep_blocks (rawT (j+1)++D) j (m+1) h'
    rw [comT,List.append_assoc (comT j),List.append_assoc (rawT j)]
    exact this
/-- **The completed form** of `k` blocks and two successors. -/
theorem completed_blocks (k : ℕ) : completed (rawT k++[sR (3*k+3),sR (3*k+4)]) = comT k++[sR (4*k+3),sR (4*k+4)] := by
  have len := rawT_len k
  have b := (rawT_base k).trans (List.prefix_append _ [sR (3*k+3),sR (3*k+4)])
  change (RawStableSweep.schedule _ _).foldl _ _ = _
  rw [List.length_append,len,show 3*k+2+[sR (3*k+3),sR (3*k+4)].length = 3*k+2+1+1 from rfl,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ]
  have g1 : (rawT k++[sR (3*k+3),sR (3*k+4)])[3*k+2+1]? = some (sR (3*k+4)) := by rw [List.getElem?_append_right (by omega),len]; simp
  have g0 : (rawT k++[sR (3*k+3),sR (3*k+4)])[3*k+2]? = some (sR (3*k+3)) := by rw [List.getElem?_append_right (by omega),len]; simp
  rw [List.getD_eq_getElem?_getD,g1,List.getD_eq_getElem?_getD,g0]
  rw [Option.getD_some,Option.getD_some,suit_s,suit_s]
  simp only [if_true,List.cons_append,List.nil_append,List.foldl_cons]
  rw [full_sR b g1,full_sR b g0]
  exact sweep_blocks _ k 0 (List.prefix_append ..)
