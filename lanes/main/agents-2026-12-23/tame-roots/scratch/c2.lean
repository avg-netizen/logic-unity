theorem five_entries {r : Row × ℕ} (ra : RowAt n r) (h : r.1.length = 5) : fromEnd r.1 4 = r.1.getD 1 0 ∧ fromEnd r.1 3 = r.1.getD 2 0 ∧ r.2 = 2 ∧ r.1.getD 1 0 < r.1.getD 2 0 ∧ r.1.getD 2 0 < n ∧ 2 ≤ r.1.getD 2 0 := by
  have inc := ra.increasing
  have own := ra.own
  have st := ra.step
  obtain ⟨t,q⟩ := r
  dsimp only at h
  match t,h with
  | [t0,t1,t2,t3,t4],_ =>
    simp [RawOrderedCopy.Increasing,fromEnd,StepAllowed] at inc own st ⊢
    omega
/-- **Copying keeps "every row with five entries grows"**, for a last row with three entries and for one that copies from row 1 or 2 on. -/
theorem AllGrow.copied (v : Valid P) (big : 2 < P.length) (g : AllGrow P) {r₀ : Row × ℕ} (last : P.getLast? = some r₀) (cond : r₀.1.length = 3 ∨ cutLo r₀ ≤ 2) (e : copied P = some Q) : AllGrow Q := by
  obtain ⟨t,l,L,g0,rfl,f⟩ := copied_rows e
  obtain rfl := Option.some.inj (last.symm.trans g0)
  have tag : RowAt P.length (t,l) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    have := v.rows (P.length-1) (by omega)
    rw [Option.some.inj last,show P.length-1+1 = P.length by omega] at this
    exact this
  have f : List.Forall₂ (fun (r s : Row × ℕ) => ap r.1 t l = some s.1 ∧ s.2 = r.2) (spanRows P (t,l)) L := f
  have sp := f.length_eq
  have cu := cuts tag
  have dl : P.dropLast.length = P.length-1 := List.length_dropLast
  have old : ∀ x, x < P.length-1 → ∀ D : Pat, (P.dropLast++D).getD x ([],0) = P.getD x ([],0) := fun x hx D => by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_dropLast,if_pos hx,← List.getD_eq_getElem?_getD]
  intro r m five
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    rw [dl] at hi
    have em : P.dropLast[i] = P[i]'(by omega) := List.getElem_dropLast ..
    rw [em] at five ⊢
    obtain ⟨_,_,s2,_,lt,_⟩ := five_entries (v.rows i (by omega)) five
    refine ⟨s2,?_⟩
    rw [old _ (by omega)]
    exact (g _ (List.getElem_mem _) five).2
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  have hs : j < (spanRows P (t,l)).length := sp ▸ hj
  obtain ⟨c1,c2⟩ := f.get hs hj
  obtain ⟨hp,es⟩ := span_get j hs
  change ap (spanRows P (t,l))[j].1 t l = some L[j].1 at c1
  change L[j].2 = (spanRows P (t,l))[j].2 at c2
  rw [es] at c1 c2
  have len := ap_length c1
  have row := v.rows _ hp
  obtain ⟨q4,q3,s2,lt,bound,x2⟩ := five_entries row (len.trans five)
  have g2 := (g _ (List.getElem_mem hp) (len.trans five)).2
  rw [← q3] at lt bound x2 g2
  rw [← q4] at lt g2
  refine ⟨c2.trans s2,?_⟩
  have z4 : L[j].1.getD 1 0 = fromEnd L[j].1 4 := by unfold fromEnd; rw [five]
  have z3 : L[j].1.getD 2 0 = fromEnd L[j].1 3 := by unfold fromEnd; rw [five]
  rw [z3,z4]
  have a4 := ap_fromEnd c1 (j:=4) (by omega) (by omega)
  have a3 := ap_fromEnd c1 (j:=3) (by omega) (by omega)
  have fit := tag.step_fits
  have pos := tag.step_pos
  dsimp only at fit pos
  have own : fromEnd t 2 = P.length := tag.own
  generalize hx : fromEnd (P[cutLo (t,l)-1+j]).1 3 = x at *
  generalize fromEnd (P[cutLo (t,l)-1+j]).1 4 = lo at *
  generalize fromEnd L[j].1 3 = y at *
  generalize fromEnd L[j].1 4 = lo' at *
  by_cases ax : cutLo (t,l) ≤ x
  · -- the row named by the middle entry is copied too
    have pc : 1 ≤ cutLo (t,l) := by
      by_contra h0
      have : (spanRows P (t,l)).length ≤ _ := List.length_take_le ..
      unfold Raw.copied at e
      rw [if_neg (by omega),last] at e
      dsimp only at e
      unfold copiedWith at e
      rw [if_pos (.inr (by unfold cutLo at h0; dsimp only at h0; omega))] at e
      cases e
    have hx' : x < cutHi (t,l) := by
      rw [span_length pc cu.2] at hs
      omega
    have ey := entry_affine tag.increasing fit ax hx'.le
    rw [a3,own] at ey
    have ey : y = P.length+x-cutLo (t,l) := Option.some.inj ey
    have hk : x-cutLo (t,l) < (spanRows P (t,l)).length := by rw [span_length pc cu.2]; omega
    have hk' : x-cutLo (t,l) < L.length := sp ▸ hk
    obtain ⟨d1,_⟩ := f.get hk hk'
    obtain ⟨hp',es'⟩ := span_get _ hk
    change ap (spanRows P (t,l))[x-cutLo (t,l)].1 t l = some L[x-cutLo (t,l)].1 at d1
    rw [es'] at d1
    have d3 := ap_fromEnd d1 (j:=3) (by omega) (v.rows _ hp').nontrivial
    have at1 : (P.dropLast++L).getD (y-1) ([],0) = L[x-cutLo (t,l)] := by
      have : y-1 = P.dropLast.length+(x-cutLo (t,l)) := by rw [dl]; omega
      rw [this,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hk',Option.getD_some]
    rw [at1]
    rw [List.getD_eq_getElem _ _ (show x-1 < P.length by omega)] at g2
    have same : P[cutLo (t,l)-1+(x-cutLo (t,l))] = P[x-1] := by congr 1; omega
    rw [same] at d3
    exact RawOrderedCopy.apEntry_strict tag.increasing pos fit g2 a4 d3
  · -- a last row with three entries, and the entries below the cut stay
    have t3 : t.length = 3 := cond.resolve_right (by omega)
    have l1 : l = 1 := by omega
    subst l1
    have hd : cutLo (t,1) = t.headD 0 := by
      unfold cutLo fromEnd
      rw [RawOrderedCopy.head_getD]; dsimp only; rw [t3]
    rw [hd] at ax
    have keep : ∀ w w', w < t.headD 0 → apEntry t 1 w = some w' → w' = w := fun w w' hw h => by
      unfold apEntry at h
      split at h
      · cases h
      · exact (Option.some.inj h).symm
    rw [keep _ _ (by omega) a3,keep _ _ (by omega) a4,old _ (by unfold cutLo at hd cu; dsimp only at hd cu; omega)]
    exact g2
