/-! ## Rows of five entries -/

/-- No row with five entries. -/
def NoFive (P : Pat) : Prop := ∀ r ∈ P, r.1.length ≠ 5
theorem copied_rows (e : copied P = some Q) : ∃ t l L, P.getLast? = some (t,l) ∧ Q = P.dropLast++L ∧
    List.Forall₂ (fun (r s : Row × ℕ) => ap r.1 t l = some s.1 ∧ s.2 = r.2) ((P.drop (fromEnd t (l+2)-1)).take (fromEnd t (l+1)-fromEnd t (l+2))) L := by
  unfold copied at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i t l g
  unfold copiedWith at e
  split at e
  · cases e
  obtain ⟨L,q,rfl⟩ := Option.map_eq_some_iff.mp e
  refine ⟨t,l,L,g,rfl,(optMap_rel _ q).imp fun r s h => ?_⟩
  obtain ⟨u,h',rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨h',rfl⟩
theorem forall2_right {α β : Type} {p : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ p l l') : ∀ y ∈ l', ∃ x ∈ l, p x y := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨x,m,q⟩ := ih y m; exact ⟨x,List.mem_cons_of_mem _ m,q⟩
theorem NoFive.copied (h : NoFive P) (e : copied P = some Q) : NoFive Q := by
  obtain ⟨t,l,L,_,rfl,f⟩ := copied_rows e
  intro r m
  rcases List.mem_append.mp m with m|m
  · exact h r (List.dropLast_subset _ m)
  · obtain ⟨s,ms,q,_⟩ := forall2_right f r m
    exact ap_length q ▸ h s (List.mem_of_mem_drop (List.mem_of_mem_take ms))
/-- A row with five entries whose completion adds an entry: row `s[2]` has its third entry from the end above `s[1]`. -/
def Grows (P : Pat) (r : Row × ℕ) : Prop := r.2 = 2 ∧ r.1.getD 1 0 < fromEnd (P.getD (r.1.getD 2 0-1) ([],0)).1 3
def AllGrow (P : Pat) : Prop := ∀ r ∈ P, r.1.length = 5 → Grows P r
theorem comp_len {T : List ℕ} (pre : ∃ s l, X[n]? = some (s,l) ∧ l < s.length ∧ 5 ≤ s.length ∧ (s.length = 5 → T ≠ [])) (rest : ∀ r ∈ X.drop (n+1), r.1.length ≠ 5) :
    (comp X (n+1) T).take n = X.take n ∧ ∀ r ∈ (comp X (n+1) T).drop n, r.1.length ≠ 5 := by
  obtain ⟨s,l,e,ls,s5,ne⟩ := pre
  have ln : n < X.length := (List.getElem?_eq_some_iff.mp e).1
  have tl : (X.take n).length = n := by rw [List.length_take]; omega
  unfold comp
  dsimp only
  rw [Nat.add_sub_cancel,e,List.length_insertionSort]
  by_cases z : T.length = 0
  · rw [if_pos z]
    refine ⟨rfl,fun r m => ?_⟩
    rw [List.drop_eq_getElem_cons ln] at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [(List.getElem?_eq_some_iff.mp e).2]
      exact fun h => ne h (List.length_eq_zero_iff.mp z)
    · exact rest r m
  rw [if_neg z]
  dsimp only
  rw [List.append_assoc,List.append_assoc,List.take_left' tl,List.drop_left' tl]
  refine ⟨rfl,fun r m => ?_⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp mq
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,List.length_range',List.length_insertionSort]
    omega
  rcases List.mem_append.mp m with m|m
  · rw [List.mem_singleton.mp m]
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,List.length_range',List.length_insertionSort]
    omega
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    rw [List.length_map]; exact rest q mq
theorem chain_ne {lo x f : ℕ} (h1 : lo < x) (h2 : lo < fromEnd (P.getD (x-1) ([],0)).1 3) (f2 : 2 ≤ f) : ((chainXs P lo f x).drop 1).dropLast ≠ [] := by
  obtain ⟨f,rfl⟩ : ∃ k, f = k+2 := ⟨f-2,by omega⟩
  rw [chainXs,if_pos h1,chainXs,if_pos h2]
  have : chainXs P lo f (fromEnd (P.getD (fromEnd (P.getD (x-1) ([],0)).1 3-1) ([],0)).1 3) ≠ [] := by
    cases f with
    | zero => simp [chainXs]
    | succ f => rw [chainXs]; split <;> simp
  intro e
  have := congrArg List.length e
  simp only [List.drop_succ_cons,List.drop_zero,List.length_dropLast,List.length_cons,List.length_nil] at this
  have := List.length_pos_iff.mpr ‹chainXs P lo f _ ≠ []›
  omega
theorem getD_take {α : Type} {l l' : List α} {d : α} (h : l.take n = l'.take n) (i : ℕ) (g : i < n) : l.getD i d = l'.getD i d := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_take,if_pos g] at this
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,this]
/-- **Completion leaves no row with five entries**, if every such row grows. -/
theorem completed_noFive (v : Valid P) (g : AllGrow P) : NoFive (completed P) := by
  have key : ∀ n, n ≤ P.length → ∀ X : Pat, X.take n = P.take n → (∀ r ∈ X.drop n, r.1.length ≠ 5) →
      NoFive (((List.range n).reverse.filter fun j => suitable (P.getD j ([],0)).1).foldl (fun X j => fullcomp X (j+1)) X) := by
    intro n
    induction n with
    | zero => intro _ X _ h; simpa [NoFive] using h
    | succ n ih =>
      intro l X e h
      have eX : X[n]? = some P[n] := by
        have := congrArg (·[n]?) e
        simp only [List.getElem?_take,if_pos (Nat.lt_succ_self n),List.getElem?_eq_getElem (show n < P.length by omega)] at this
        exact this
      have nX : n < X.length := (List.getElem?_eq_some_iff.mp eX).1
      have e' : X.take n = P.take n := by
        have := congrArg (List.take n) e
        rwa [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at this
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons]
      have row := v.rows n (by omega)
      have gr : P.getD n ([],0) = P[n] := List.getD_eq_getElem _ _ (show n < P.length by omega)
      rw [gr]
      by_cases s : suitable P[n].1 = true
      · rw [if_pos s,List.foldl_cons]
        have s5 : 5 ≤ P[n].1.length := by
          simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at s; omega
        have c := comp_len (X:=X) (n:=n) (T:=((chainXs X (P[n].1.getD (P[n].2-1) 0) (P[n].1.getD P[n].2 0) (P[n].1.getD P[n].2 0)).drop 1).dropLast)
          ⟨P[n].1,P[n].2,eX,by have := row.step_fits; omega,s5,fun five => by
            obtain ⟨g1,g2⟩ := g P[n] (List.getElem_mem _) five
            rw [g1]
            have inc := row.increasing
            have own := row.own
            generalize P[n] = r at five g1 g2 inc own
            obtain ⟨t,q⟩ := r
            dsimp only at five g1 g2 inc own ⊢
            match t,five with
            | [t0,t1,t2,t3,t4],_ =>
              simp [RawOrderedCopy.Increasing,fromEnd] at inc own g2 ⊢
              have := chain_ne (P:=X) (lo:=t1) (x:=t2) (f:=t2) (by omega) (by
                rw [getD_take e' (t2-1) (by omega)]
                simpa [fromEnd] using g2) (by omega)
              simpa using this⟩ h
        have fc : fullcomp X (n+1) = comp X (n+1) ((chainXs X (P[n].1.getD (P[n].2-1) 0) (P[n].1.getD P[n].2 0) (P[n].1.getD P[n].2 0)).drop 1).dropLast := by
          unfold fullcomp
          rw [Nat.add_sub_cancel,eX]
        rw [fc]
        exact ih (by omega) _ (c.1.trans e') c.2
      · rw [if_neg s]
        refine ih (by omega) X e' fun r m => ?_
        rw [List.drop_eq_getElem_cons nX] at m
        rcases List.mem_cons.mp m with rfl|m
        · rw [(List.getElem?_eq_some_iff.mp eX).2]
          intro five
          exact s (by simp [suitable,five])
        · exact h r m
  have := key P.length le_rfl P rfl (by simp)
  exact this
