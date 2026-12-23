/-- **A sufficient condition.** If the longer children get down to the shorter ones by calls, and no unstable limit tape is below a child, then the scan is right for `L`, stable or not. -/
theorem fit_of_drop {K : ℕ → Pat} (v : Valid L) (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (g : ∀ m n, m < n → Gate (K m).length (K n) (K m)) : Fit L := by
  have w : ∀ m, Reaches L (K m) := fun m => .call ⟨m,kid m⟩
  choose x rk using fun m => (w m).ranked r
  have f : ∀ m, Fit (K m) := fun m => (Tried.of (raw_call_valid v (kid m)) ⟨_,rk m⟩ (t m)).fit
  exact (limit_fit c r kid rk g (z:=fun m _ => x m) fun m _ _ => rk m).mpr ⟨f,fun m n _ => ⟨.inl le_rfl,(fit_cross.mp (f m)).2⟩⟩
/-- **How a wrong answer arises.** If the shorter child `K m` and the longer child `K n` both have a rank above that of the tape `V` of the same length below `K n`, the scan is wrong at `L`. -/
theorem limit_unfit {A B : Pat} {z : O} (eA : rawStep L m = some A) (eB : rawStep L n = some B) (g : Gate A.length B V) (rA : HasRankRaw A x) (rB : HasRankRaw B y) (rV : HasRankRaw V z)
    (l1 : z < x) (l2 : z < y) : ¬ Fit L := by
  intro f
  refine not_or.mpr ⟨l1.not_ge,l2.not_ge⟩ ((cross_iff rfl g rA rB rV).mp ?_).1
  intro xs ys a b n1 n2
  have := (fit_cross.mp f).2 (m::xs) (n::ys) a b (n1.cons eA) (n2.cons eB)
  rwa [scan₂_both rfl eA eB,scan₂_both rfl eB eA] at this

theorem child_prefix (c : Raw.case L = .limit) {K : ℕ → Pat} (kid : ∀ m, rawStep L m = some (K m)) (h : m < n) : K m <+: K n := by
  have e : ∀ m, E L (m+1) = some (K m) := fun m => by have := kid m; simpa [rawStep,c] using this
  have one : ∀ m, K m <+: K (m+1) := fun m => by
    have h := e (m+1)
    rw [DotConeDescent.E_add,e m,Option.bind_some,Eiter] at h
    obtain ⟨R,h,h'⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h'
    have := RawPersistentPrefix.copied_preserves h
    rwa [List.dropLast_concat] at this
  induction n, h using Nat.le_induction with
  | base => exact one m
  | succ n _ ih => exact ih.trans (one n)
/-- **The exact condition for an unstable limit tape with no unstable limit tape below its children.** `x m` is the rank of the child `K m`. For `m < n` either the longer child gets down to the shorter one by taking rows away,
or `z`, the rank of `cut (K m)`, is not below both ranks and the scan is right between `K m` and `cut (K m)`, two tapes of the same length. -/
theorem simple_limit {K : ℕ → Pat} {x : ℕ → O} (v : Valid L) (c : Raw.case L = .limit) (u : ¬ Stable L) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (rk : ∀ m, HasRankRaw (K m) (x m)) :
    Fit L ↔ ∀ m n, m < n → Gate (K m).length (K n) (K m) ∨ ∃ z, HasRankRaw (cut (K m)) z ∧ (x m ≤ z ∨ x n ≤ z) ∧ Cross (K m) (cut (K m)) := by
  have w : ∀ m, Reaches L (K m) := fun m => .call ⟨m,kid m⟩
  have vk : ∀ m, Valid (K m) := fun m => raw_call_valid v (kid m)
  have uk : ∀ m, ¬ Stable (K m) := fun m s => dropLast_unstable c u (stable_prefix (vk m) s (RawPersistentPrefix.expansion_preserves (by have := kid m; simpa [rawStep,c] using this : E L (m+1) = some (K m))))
  have f : ∀ m, Fit (K m) := fun m => (Tried.of (vk m) ⟨_,rk m⟩ (t m)).fit
  have two : ∀ m n, m < n → Gate (K m).length (K n) (K m) ∨ Gate (K m).length (K n) (cut (K m)) := fun m n h => gate_two _ le_rfl (vk n) ⟨_,rk n⟩ (t n) (vk m) (uk m) (child_prefix c kid h)
  rw [fit_children c r kid]
  constructor
  · intro h m n l
    refine (two m n l).imp id fun g => ?_
    obtain ⟨z,hz⟩ := (((w n).trans g.reaches)).ranked r
    exact ⟨z,hz,(cross_iff rfl g (rk m) (rk n) hz).mp (h m n)⟩
  · intro h
    have up : ∀ m n, m < n → Cross (K m) (K n) := fun m n l => by
      have drop (g : Gate (K m).length (K n) (K m)) : Cross (K m) (K n) := (cross_iff rfl g (rk m) (rk n) (rk m)).mpr ⟨.inl le_rfl,(fit_cross.mp (f m)).2⟩
      rcases h m n l with g|⟨z,hz,q⟩
      · exact drop g
      · rcases two m n l with g|g
        · exact drop g
        · exact (cross_iff rfl g (rk m) (rk n) hz).mpr q
    intro m n
    rcases lt_trichotomy m n with l|rfl|l
    · exact up m n l
    · exact (fit_cross.mp (f m)).2
    · exact (up n m l).symm

/-! ## A root that fails the test and is harmless -/

abbrev pR (n : ℕ) : Row × ℕ := ([1,n,n+1,n+2],1)
theorem case_pR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[pR n]) = .del := by
  refine case_del (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) ?_
  rw [last_call (i:=n) (j:=n+1) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)]
  have : ((P++[sR n]).drop (n-1)).take (n+1-n) = [sR n] := by
    rw [List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
  rw [this,optMap_none]
  · rfl
  have a1 : 2 < n := by omega
  have z1 : 2 ≠ n := by omega
  have z2 : n ≠ 0 := by omega
  have z3 : n ≠ 1 := by omega
  simp [ap,optMap,apEntry,fromEnd,a1,z1,z2,z3]
/-- `k` blocks of three rows, each of them taken away by calls. -/
def dT : ℕ → Pat
  | 0 => base
  | k+1 => dT k++[sR (3*k+3),pR (3*k+3),rR (3*k+3)]
theorem dT_len : ∀ k, (dT k).length = 3*k+2
  | 0 => rfl
  | k+1 => by rw [dT,List.length_append,dT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem dT_base : ∀ k, base <+: dT k
  | 0 => List.prefix_rfl
  | k+1 => (dT_base k).trans (List.prefix_append ..)
theorem dT_valid : ∀ k, Valid (dT k)
  | 0 => valid_base
  | k+1 => by
    have l := dT_len k
    have a := valid_snoc (dT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
    have b := valid_snoc a (r:=pR (3*k+3)) (by
      rw [List.length_append,List.length_singleton,l]
      refine ⟨by simp [RawOrderedCopy.Increasing],by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩)
    have c := valid_snoc b (r:=rR (3*k+3)) (by rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton,l]; exact at_rR (by omega))
    simpa [dT] using c
theorem dT_split (k : ℕ) : dT (k+1) = dT k++[sR (3*k+3)]++[pR (3*k+3)]++[rR (3*k+3)] := by simp [dT]
/-- The three calls that take a block away. -/
theorem dT_calls (k : ℕ) : Raw.case (dT (k+1)) = .del ∧ Raw.case (dT k++[sR (3*k+3)]++[pR (3*k+3)]) = .del ∧ Raw.case (dT k++[sR (3*k+3)]) = .successor := by
  have l := dT_len k
  have b := dT_base k
  refine ⟨?_,case_pR (by omega) (by omega),case_sR b (by omega)⟩
  rw [dT_split]
  exact case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
theorem dT_rank : ∀ k, HasRankRaw (dT k) ((k : ℕ) : O)
  | 0 => by simpa using HasRankRaw.zero (p:=dT 0) rfl
  | k+1 => by
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    refine .del c1 ?_
    rw [dT_split,List.dropLast_concat]
    refine .del c2 ?_
    rw [List.dropLast_concat]
    have := HasRankRaw.succ c3 (by rw [List.dropLast_concat]; exact dT_rank k)
    push_cast; exact this
theorem gate_drop (c : Raw.case P = .del ∨ Raw.case P = .successor) (l : N < P.length) (g : Gate N P.dropLast V) : Gate N P V := by
  have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
  refine .step l ⟨0,_,e⟩ fun i Q h => ?_
  have : Q = P.dropLast := by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm
  exact this ▸ g
theorem dT_gate (j : ℕ) : ∀ k, j ≤ k → Gate (dT j).length (dT k) (dT j)
  | k,h => by
    rcases h.eq_or_lt with rfl|h
    · exact .here rfl
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    have lj := dT_len j
    have lk := dT_len k
    refine gate_drop (.inl c1) (by rw [dT_len,dT_len]; omega) ?_
    rw [dT_split,List.dropLast_concat]
    refine gate_drop (.inl c2) (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rw [List.dropLast_concat]
    refine gate_drop (.inr c3) (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rw [List.dropLast_concat]
    exact dT_gate j k (by omega)
theorem dT_tame : ∀ k, Tame (dT k)
  | 0 => stable_tame valid_base (case_zero_stable valid_base rfl)
  | k+1 => by
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    have go : ∀ {P : Pat}, (Raw.case P = .del ∨ Raw.case P = .successor) → Tame P.dropLast → Tame P := fun {P} c t => by
      have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      exact (tame_drop e (fun i R h => by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm) (by rcases c with c|c <;> rw [c] <;> decide)).mpr t
    refine go (.inl c1) ?_
    rw [dT_split,List.dropLast_concat]
    refine go (.inl c2) ?_
    rw [List.dropLast_concat]
    refine go (.inr c3) ?_
    rw [List.dropLast_concat]
    exact dT_tame k
theorem dT_add (k : ℕ) : ∀ j, dT k++((dT j).drop 2).map (sh (3*k)) = dT (k+j)
  | 0 => by simp [dT,base]
  | j+1 => by
    have l := dT_len j
    rw [dT,List.drop_append_of_le_length (by omega),List.map_append,← List.append_assoc,dT_add k j,← Nat.add_assoc,dT]
    congr 1
    have a0 : ¬ 3*j+3 < 3 := by omega
    have a1 : ¬ 3*j+3+1 < 3 := by omega
    have a2 : ¬ 3*j+3+2 < 3 := by omega
    have a3 : ¬ 3*j+3+3 < 3 := by omega
    simp [sh,a0,a1,a2,a3]; omega
theorem step_dT (k : ℕ) : Estep 3 (dT k) = some (dT (k+k)) := by
  have l := dT_len k
  unfold Estep
  rw [last_call (i:=3) (j:=(dT k).length+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) le_rfl]
  rw [List.take_of_length_le (by rw [List.length_drop]; omega),show 3-1 = 2 from rfl,← dT_add k k]
  rw [optMap_eq_map (g:=sh (3*k))]
  · rfl
  intro r m
  have key : ∀ x ∈ r.1, x ≤ (dT k).length+1 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rw' := (dT_valid k).rows i hi
    exact (rw'.entry_le hx).trans (by omega)
  have : ap r.1 [3,(dT k).length+1,(dT k).length+2] 1 = some (r.1.map fun x => if x < 3 then x else x+3*k) := by
    unfold ap
    rw [if_neg (by simp [fromEnd])]
    refine optMap_eq_map fun x hx => ?_
    have q := key x hx
    have n1 : ¬ (dT k).length+1 < x := by omega
    by_cases x3 : x < 3
    · simp [apEntry,fromEnd,n1,x3]
    · simp [apEntry,fromEnd,n1,x3]; omega
  rw [this]; rfl
theorem iter_dT : ∀ m k, Eiter 3 m (dT k) = some (dT (k*2^m))
  | 0,k => by simp [Eiter]
  | m+1,k => by
    rw [Eiter,step_dT k,Option.bind_some,iter_dT m (k+k)]
    congr 2; rw [pow_succ]; ring
/-- **The harmless root**: six rows. -/
def harmR : Pat := dT 1++[([0,1,2,3,6,7],3)]
theorem harmR_case : Raw.case harmR = .limit := by decide +kernel
theorem harmR_call (m : ℕ) : rawStep harmR m = some (dT (2^(m+1))) := by
  simp only [rawStep,harmR_case]
  have := iter_dT (m+1) 1
  rw [one_mul] at this
  rw [← this]; rfl
theorem harmR_valid : Valid harmR := valid_iff_syntax.mpr (by decide +kernel)
theorem harmR_rank : HasRankRaw harmR ω := by
  have r := HasRankRaw.lim (p:=harmR) (fun m => ((2^(m+1) : ℕ) : O)) (fun m => dT (2^(m+1))) harmR_case
    (fun m => by have := harmR_call m; simpa only [rawStep,harmR_case] using this) fun m => dT_rank _
  have e : (⨆ m, ((2^(m+1) : ℕ) : O)) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le
    · refine omega0_le.mpr fun n => le_trans ?_ (Ordinal.le_iSup _ n)
      have : n < 2^n := Nat.lt_two_pow_self
      exact_mod_cast (by rw [pow_succ]; omega : n ≤ 2^(n+1))
  rwa [e] at r
/-- **The answer to the first question is no.** This root has six rows and rank `ω`, so it has names for all natural numbers; it is an unstable limit tape and fails the test; and the scan is right for all its names. -/
theorem harmless : Valid harmR ∧ HasRankRaw harmR ω ∧ harmR.length = 6 ∧ tameB harmR.length harmR = false ∧ Fit harmR := by
  refine ⟨harmR_valid,harmR_rank,rfl,by decide +kernel,?_⟩
  exact fit_of_drop harmR_valid harmR_case ⟨_,harmR_rank⟩ harmR_call (fun m => dT_tame _) fun m n l => dT_gate _ _ (Nat.pow_le_pow_right (by omega) (by omega))
/-- **With fewer rows there is no harmless root with names**: a valid ranked root with at most five rows that fails the test and has a name is one of the two roots of `five_not_fit`. -/
theorem least_harmless (v : Valid P) (l : P.length ≤ 5) (t : tameB P.length P = false) (n : Names P xs a) : ¬ Fit P := by
  have m := (eight_iff v l).mp t
  simp only [eightF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at m
  obtain ⟨Q,w,c,_⟩ := n
  rcases m with (rfl|rfl)|⟨q,hq,e⟩
  · exact five_not_fit.1
  · exact five_not_fit.2
  · rcases e with rfl|rfl
    · exact absurd c (six_free q hq 3 (by simp) Q (walk_reaches w))
    · exact absurd c (six_free q hq 4 (by simp) Q (walk_reaches w))
