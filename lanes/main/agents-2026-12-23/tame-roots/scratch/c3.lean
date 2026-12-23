/-- The last row is `(0,1,p,n,n+1)/2` with `p` at least 3. -/
def LowLast (P : Pat) : Prop := ∃ p, 3 ≤ p ∧ P.getLast? = some ([0,1,p,P.length,P.length+1],2)
theorem Estep_low (v : Valid P) (g : AllGrow P) (w : LowLast P) (a3 : 3 ≤ i) (ai : i ≤ P.length) (e : Estep i P = some Q) : Valid Q ∧ AllGrow Q ∧ LowLast Q ∧ i ≤ Q.length := by
  obtain ⟨Q',e',vQ,lQ⟩ := estep_total v (by omega) ai
  obtain rfl := Option.some.inj (e'.symm.trans e)
  have ra : RowAt (P.length+1) (expansionTag i P.length) := expansionTag_at ai
  have v' : Valid (P++[expansionTag i P.length]) := valid_snoc v ra
  have g' : AllGrow (P++[expansionTag i P.length]) := by
    intro r m five
    rcases List.mem_append.mp m with m|m
    · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem m
      obtain ⟨_,_,s2,_,lt,_⟩ := five_entries (v.rows k hk) five
      refine ⟨s2,?_⟩
      have same : (P++[expansionTag i P.length]).getD (P[k].1.getD 2 0-1) ([],0) = P.getD (P[k].1.getD 2 0-1) ([],0) := by
        rw [List.getD_eq_getElem?_getD (l:=P++_),List.getElem?_append_left (by omega),← List.getD_eq_getElem?_getD]
      rw [same]
      exact (g _ m five).2
    · rw [List.mem_singleton.mp m] at five; simp [expansionTag] at five
  have b := v.base_len
  refine ⟨vQ,g'.copied v' (by rw [List.length_append,List.length_singleton]; omega) List.getLast?_concat (.inl rfl) e,?_,by omega⟩
  obtain ⟨p,p3,l⟩ := w
  obtain ⟨t,q,L,l0,rfl,f⟩ := copied_rows e
  rw [List.getLast?_concat] at l0
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj l0)
  rw [show fromEnd [i,P.length+1,P.length+2] (1+2) = i from rfl,show fromEnd [i,P.length+1,P.length+2] (1+1) = P.length+1 from rfl] at f
  have span : ((P++[(([i,P.length+1,P.length+2] : Row),1)]).drop (i-1)).take (P.length+1-i) = P.drop (i-1) := by
    rw [List.drop_append_of_le_length (by omega),List.take_left' (by rw [List.length_drop]; omega)]
  rw [span] at f
  have dn : P.drop (i-1) ≠ [] := by simp; omega
  have Ln : L ≠ [] := by rintro rfl; exact dn (List.forall₂_nil_right_iff.mp f)
  have rel : ap (P.drop (i-1)).getLast?.get!.1 [i,P.length+1,P.length+2] 1 = some (L.getLast Ln).1 ∧ (L.getLast Ln).2 = (P.drop (i-1)).getLast?.get!.2 := by
    have le := f.length_eq
    have h1 : (P.drop (i-1)).length-1 < (P.drop (i-1)).length := by have := List.length_pos_iff.mpr dn; omega
    have := f.get h1 (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem h1,Option.get!_some,List.getLast_eq_getElem]
    simp only [List.get_eq_getElem] at this
    have e2 : L[L.length-1]'(by omega) = L[(P.drop (i-1)).length-1]'(by omega) := by congr 1; omega
    rw [e2]; exact this
  have dl : (P.drop (i-1)).getLast? = P.getLast? := by rw [List.getLast?_drop,if_neg (by omega)]
  rw [dl,l,Option.get!_some] at rel
  obtain ⟨d,hd⟩ : ∃ d, P.length+1 = i+d := ⟨P.length+1-i,by omega⟩
  rw [show P.length+2 = i+d+1 by omega,hd] at rel
  rw [ap_shift (by omega) (by
    have pl : p < P.length := by
      have := v.rows (P.length-1) (by omega)
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l
      rw [Option.some.inj l] at this
      have inc := this.increasing
      simp [RawOrderedCopy.Increasing] at inc
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)] at rel
  have r1 := Option.some.inj rel.1
  have Lq : (L.getLast Ln) = ((L.getLast Ln).1,(L.getLast Ln).2) := rfl
  refine ⟨Raw.sh i d p,by unfold Raw.sh; split <;> omega,?_⟩
  rw [List.getLast?_append_of_ne_nil _ Ln,List.getLast?_eq_getLast_of_ne_nil Ln,Lq,← r1,rel.2,lQ]
  simp only [List.map_cons,List.map_nil,Option.some.injEq,Prod.mk.injEq,and_true,List.cons.injEq]
  refine ⟨by unfold Raw.sh; rw [if_pos (by omega)],by unfold Raw.sh; rw [if_pos (by omega)],trivial,?_,?_⟩
  · unfold Raw.sh; rw [if_neg (by omega)]; omega
  · unfold Raw.sh; rw [if_neg (by omega)]; omega
theorem Eiter_low : ∀ (m : ℕ) {P Q : Pat}, Valid P → AllGrow P → LowLast P → 3 ≤ i → i ≤ P.length → Eiter i m P = some Q → Valid Q ∧ AllGrow Q ∧ LowLast Q
  | 0,P,Q,v,g,w,a3,ai,e => by obtain rfl := Option.some.inj e; exact ⟨v,g,w⟩
  | m+1,P,Q,v,g,w,a3,ai,e => by
    obtain ⟨R,e1,e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨v',g',w',l'⟩ := Estep_low v g w a3 ai e1
    exact Eiter_low m v' g' w' a3 l' e2
/-- Such a tape is transient. -/
theorem LowLast.case (v : Valid P) (w : LowLast P) : Raw.case P = .M := by
  obtain ⟨p,p3,l⟩ := w
  have b := v.base_len
  have ne : P.length ≠ 2 := by
    intro h
    have := v.starts.eq_of_length (by rw [h]; rfl)
    rw [← this] at l
    simp [base] at l
  have tag : RowAt P.length ([0,1,p,P.length,P.length+1],2) := by
    have := v.rows (P.length-1) (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l
    rw [Option.some.inj l,show P.length-1+1 = P.length by omega] at this
    exact this
  have pl : p < P.length := by have inc := tag.increasing; simp [RawOrderedCopy.Increasing] at inc; omega
  have some : Raw.copied P ≠ none := by
    unfold Raw.copied
    rw [if_neg ne,l]
    dsimp only
    unfold copiedWith
    rw [show fromEnd [0,1,p,P.length,P.length+1] (2+2) = 1 from rfl,show fromEnd [0,1,p,P.length,P.length+1] (2+1) = p from rfl,if_neg (by simp)]
    obtain ⟨C,hC⟩ := optMap_total (fun r : Row × ℕ => (ap r.1 [0,1,p,P.length,P.length+1] 2).map (fun s => (s,r.2))) (s:=(P.drop (1-1)).take (p-1)) fun r m => by
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem m
      have hk' := hk
      rw [List.length_take,List.length_drop] at hk'
      rw [List.getElem_take,List.getElem_drop]
      have row := v.rows (1-1+k) (by omega)
      have run : ∀ x ∈ (P[1-1+k]'(by omega)).1, ∃ y, apEntry [0,1,p,P.length,P.length+1] 2 x = some y := by
        intro x mx
        have up := row.entry_le mx
        unfold apEntry
        rw [show fromEnd [0,1,p,P.length,P.length+1] (2+1) = p from rfl,show fromEnd [0,1,p,P.length,P.length+1] (2+2) = 1 from rfl,if_neg (by omega),if_neg (by simp)]
        by_cases x0 : x < 1
        · obtain rfl : x = 0 := by omega
          rw [if_pos (by omega),if_pos (by simp)]; exact ⟨_,rfl⟩
        · rw [if_neg x0]; exact ⟨_,rfl⟩
      obtain ⟨Y,hY⟩ := optMap_total _ run
      refine ⟨(Y,(P[1-1+k]'(by omega)).2),?_⟩
      unfold ap
      rw [if_neg (by simp [fromEnd]),hY]; rfl
    rw [hC]; simp
  unfold Raw.case
  rw [if_neg ne,if_neg some]
  unfold kind
  rw [if_neg ne,l]
  dsimp only
  rw [if_neg (by simp),if_neg (by simp; omega)]

/-! ## Cones without successor tapes -/

theorem NoFive.completed (v : Valid P) (h : NoFive P) : NoFive (completed P) := completed_noFive v fun r m five => absurd five (h r m)
theorem M_eq : M P = (Raw.copied P).map completed := rfl
theorem NoFive.estep (h : NoFive P) (e : Estep i P = some Q) : NoFive Q := by
  refine NoFive.copied (fun r m => ?_) e
  rcases List.mem_append.mp m with m|m
  · exact h r m
  · rw [List.mem_singleton.mp m]; simp
theorem NoFive.eiter : ∀ (m : ℕ) {P Q : Pat}, NoFive P → Eiter i m P = some Q → NoFive Q
  | 0,P,Q,h,e => by obtain rfl := Option.some.inj e; exact h
  | m+1,P,Q,h,e => by
    obtain ⟨R,e1,e2⟩ := Option.bind_eq_some_iff.mp e
    exact NoFive.eiter m (h.estep e1) e2
theorem NoFive.move (v : Valid P) (h : NoFive P) (e : M P = some Q) : NoFive Q := by
  rw [M_eq] at e
  obtain ⟨C,c,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (h.copied c).completed (copied_valid v c)
theorem NoFive.step (v : Valid P) (h : NoFive P) (e : rawStep P i = some Q) : NoFive Q := by
  have dr : NoFive P.dropLast := fun r m => h r (List.dropLast_subset _ m)
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del | successor => simp [rawStep,c] at e; exact e.2 ▸ dr
  | M => simp [rawStep,c] at e; exact h.move v e.2
  | limit =>
    simp [rawStep,c] at e
    unfold E at e
    split at e
    · cases e
    · exact dr.eiter _ e
theorem NoFive.reaches (v : Valid P) (h : NoFive P) (w : Reaches P Q) : NoFive Q := by
  induction w with
  | refl => exact h
  | tail _ e ih => obtain ⟨i,e⟩ := e; exact ih (raw_call_valid v e) (h.step v e)
theorem successor_five (c : Raw.case P = .successor) : ∃ r ∈ P, r.1.length = 5 ∧ r.1.take 3 = [0,1,2] := by
  unfold Raw.case at c
  split at c
  · cases c
  split at c
  · cases c
  unfold kind at c
  split at c
  · cases c
  split at c
  · cases c
  · rename_i t l e
    split at c
    · cases c
    · split at c
      · rename_i h; exact ⟨(t,l),List.mem_of_getLast? e,h.2,h.1⟩
      · cases c
/-- **A valid tape without a row of five entries reaches no successor tape**, ranked or not. -/
theorem noFive_free (v : Valid P) (h : NoFive P) (w : Reaches P Q) : Raw.case Q ≠ .successor := fun c => by
  obtain ⟨r,m,five,_⟩ := successor_five c
  exact h.reaches v w r m five
/-- **The first call of a limit tape.** If each row of five entries above its last row grows and the row before the last is `(0,1,p,n,n+1)/2` with `p ≥ 3`, then no successor tape is reached. -/
theorem limit_free (v : Valid P) (c : Raw.case P = .limit) (g : AllGrow P.dropLast) (l : LowLast P.dropLast) (w : Reaches P Q) : Raw.case Q ≠ .successor := by
  rcases Relation.ReflTransGen.cases_tail w with h|⟨S,w,j,e⟩
  · rw [← h,c]; decide
  have e : E P (j+1) = some S := by simpa [rawStep,c] using e
  obtain ⟨r,l1,_,l3⟩ := limit_terminal v c
  obtain ⟨t,q,l2,l6,l0⟩ := limit_last c
  obtain rfl := Option.some.inj (l1.symm.trans l2)
  have size := case_nonzero_size v (by rw [c]; decide)
  have a3 : 3 ≤ fromEnd t 3 := by
    have row := v.rows (P.length-1) (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l1
    rw [Option.some.inj l1] at row
    have inc := row.increasing
    match t,l6 with
    | [x0,x1,x2,x3,x4,x5],_ =>
      simp [RawOrderedCopy.Increasing,fromEnd] at inc l0 ⊢
      omega
  unfold E at e
  rw [l1] at e
  obtain ⟨vS,gS,lS⟩ := Eiter_low (j+1) (v.dropLast size) g l a3 l3 e
  have cS := lS.case vS
  rcases Relation.ReflTransGen.cases_tail w with h|⟨C,w,k,e'⟩
  · rw [← h,cS]; decide
  have eM : M S = some C := (show k = 0 ∧ M S = some C by simpa [rawStep,cS] using e').2
  have vC := raw_call_valid vS e'
  rw [M_eq] at eM
  obtain ⟨D,d,rfl⟩ := Option.map_eq_some_iff.mp eM
  have sS := case_nonzero_size vS (by rw [cS]; decide)
  obtain ⟨p,p3,lp⟩ := lS
  exact noFive_free vC (completed_noFive (copied_valid vS d) (gS.copied vS sS lp (.inr (by simp [cutLo,fromEnd])) d)) w

