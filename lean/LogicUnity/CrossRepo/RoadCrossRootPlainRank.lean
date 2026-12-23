import LogicUnity.CrossRepo.RoadCrossRootPlain

/-! # The rank as worded in the exposition is the rank of the library -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawOrderedCopy LogicUnity.CrossRepo.RawCallOrder

variable {P Q : Tape} {i l a x : ℕ} {t : List ℕ}

theorem row_eq (h : i < P.length) : row P (i+1) = P[i] := by
  rw [row,Nat.add_sub_cancel,List.getD_eq_getElem _ _ h]

/-! ## Validity -/

theorem stepFits_iff {n s : ℕ} (h : 3 ≤ n) : StepFits n s ↔ StepAllowed n s := by
  unfold StepFits StepAllowed
  constructor
  · rintro (⟨l,h⟩|h|⟨l,h⟩) <;> omega
  · rintro (h|h|h)
    · exact Or.inl ⟨s,by omega,rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n/2,by omega,by omega,by omega⟩)

theorem ends_iff {n : ℕ} (h : 3 ≤ t.length) : [n,n+1] <:+ t ↔ Raw.fromEnd t 2 = n ∧ Raw.fromEnd t 1 = n+1 := by
  constructor
  · rintro ⟨A,rfl⟩; exact fromEnd_pair A n (n+1)
  · rintro ⟨p,q⟩
    have a : t.length-2 < t.length := by omega
    have b : t.length-1 < t.length := by omega
    unfold Raw.fromEnd at p q
    rw [List.getD_eq_getElem _ _ a] at p
    rw [List.getD_eq_getElem _ _ b] at q
    refine ⟨t.take (t.length-2),?_⟩
    have e := List.take_append_drop (t.length-2) t
    rw [List.drop_eq_getElem_cons a,p] at e
    simp only [show t.length-2+1 = t.length-1 by omega] at e
    rw [List.drop_eq_getElem_cons b,q,show t.length-1+1 = t.length by omega,List.drop_length] at e
    exact e

/-- **The valid tapes of the text are those of the library**, on all tapes. -/
theorem valid_iff : Valid P ↔ RawBLPWellFormed.Valid P := by
  constructor
  · intro v
    refine ⟨v.start,fun i h => ?_⟩
    have g := row_eq h
    have a1 := v.increasing (i+1) (by omega) h
    have a2 := v.three (i+1) (by omega) h
    have a3 := v.ends (i+1) (by omega) h
    have a4 := v.step (i+1) (by omega) h
    rw [g] at a1 a2 a3 a4
    have e := (ends_iff a2).mp a3
    exact ⟨a1,a2,e.1,e.2,(stepFits_iff a2).mp a4⟩
  · intro v
    have key : ∀ i, 1 ≤ i → i ≤ P.length → RowAt i (row P i) := by
      intro i h k
      obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
      rw [row_eq (by omega)]; exact v.rows j (by omega)
    exact ⟨v.starts,fun i h k => (key i h k).increasing,fun i h k => (key i h k).nontrivial,
      fun i h k => (ends_iff (key i h k).nontrivial).mpr ⟨(key i h k).own,(key i h k).next⟩,
      fun i h k => (stepFits_iff (key i h k).nontrivial).mpr (key i h k).step⟩

/-! ## Copying -/

theorem mapM_eq {α β : Type} {f g : α → Option β} : ∀ {s : List α}, (∀ x ∈ s, f x = g x) → s.mapM f = Raw.optMap g s
  | [], _ => rfl
  | x :: s, h => by
    rw [List.mapM_cons,h x (by simp),mapM_eq (fun y m => h y (by simp [m]))]
    cases e : g x <;> cases e' : Raw.optMap g s <;> simp [Raw.optMap,e,e']

theorem rename_eq {n : ℕ} {r : Row} (R : RowAt n r) (hx : x ≤ Raw.fromEnd r.1 (r.2+1)) :
    rename r.1 r.2 (Raw.fromEnd r.1 (r.2+2)) x = Raw.apEntry r.1 r.2 x := by
  have hd := head_le_cut R.increasing R.step_fits
  have d : Raw.fromEnd r.1 (r.2+2) ≤ Raw.fromEnd r.1 2 :=
    fromEnd_antitone R.increasing (by omega) (by omega) R.step_fits
  unfold rename Raw.apEntry
  rw [if_neg (not_lt.mpr hx)]
  change (if x ≥ _ then some (x + (Raw.fromEnd r.1 2 - _)) else _) = _
  by_cases h : x ≥ Raw.fromEnd r.1 (r.2+2)
  · rw [if_pos h,if_neg (by omega),if_neg (by omega)]
    congr 1; omega
  · rw [if_neg h]
    by_cases k : x < r.1.headD 0
    · rw [if_pos k,if_pos k]
    · rw [if_neg k,if_neg k,if_pos (not_le.mp h)]

theorem last_row (v : RawBLPWellFormed.Valid P) : RowAt P.length (row P P.length) ∧ P.getLast? = some (row P P.length) := by
  have := v.base_len
  obtain ⟨n,e⟩ : ∃ n, P.length = n+1 := ⟨P.length-1,by omega⟩
  have h : n < P.length := by omega
  rw [e,row_eq h]
  refine ⟨v.rows n h,?_⟩
  rw [List.getLast?_eq_getElem?,e,Nat.add_sub_cancel,List.getElem?_eq_getElem h]

theorem rows_between (h : 0 < a) {b : ℕ} (hb : b ≤ P.length) :
    (List.range' a (b-a)).map (row P) = (P.drop (a-1)).take (b-a) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map,List.length_range'] at h1
    rw [List.getElem_map,List.getElem_range',List.getElem_take,List.getElem_drop,row,
      List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega

/-- **Copying is the copying of the library** on every valid tape with more than two rows.
(With two rows the library answers `none`; there the rank is decided by rule 1 already.) -/
theorem copy_eq (v : RawBLPWellFormed.Valid P) (h : 2 < P.length) : copy P = Raw.copied P := by
  obtain ⟨R,e⟩ := last_row v
  have d : copy P = if fromEnd (row P P.length).1 ((row P P.length).2+2) = 0 then none else
    (((List.range' (fromEnd (row P P.length).1 ((row P P.length).2+2))
      (fromEnd (row P P.length).1 ((row P P.length).2+1) - fromEnd (row P P.length).1 ((row P P.length).2+2))).map (row P)).mapM
        (copyRow (row P P.length).1 (row P P.length).2 (fromEnd (row P P.length).1 ((row P P.length).2+2)))).map
          fun C => P.dropLast ++ C := rfl
  rw [d,Raw.copied,if_neg (show ¬P.length = 2 by omega),e]
  generalize row P P.length = r at R
  obtain ⟨t,l⟩ := r
  have fit := R.step_fits
  obtain ⟨lt,le⟩ := cuts R
  change Raw.fromEnd t (l+2) < Raw.fromEnd t (l+1) at lt
  change Raw.fromEnd t (l+1) ≤ P.length at le
  change l+2 ≤ t.length at fit
  change (if Raw.fromEnd t (l+2) = 0 then none else
    (((List.range' (Raw.fromEnd t (l+2)) (Raw.fromEnd t (l+1) - Raw.fromEnd t (l+2))).map (row P)).mapM
      (copyRow t l (Raw.fromEnd t (l+2)))).map fun C => P.dropLast ++ C) = Raw.copiedWith P t l
  unfold Raw.copiedWith
  by_cases z : Raw.fromEnd t (l+2) = 0
  · rw [if_pos z,if_pos (Or.inr (by omega))]
  · rw [if_neg z,if_neg (by omega),rows_between (by omega) le]
    congr 1
    apply mapM_eq
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
    have hk' := hk
    rw [List.length_take,List.length_drop] at hk'
    rw [List.getElem_take,List.getElem_drop]
    have S := v.rows (Raw.fromEnd t (l+2) - 1 + k) (by omega)
    unfold copyRow Raw.ap
    rw [if_neg (by omega)]
    congr 1
    apply mapM_eq
    intro x hx
    exact rename_eq R ((S.entry_le hx).trans (by change _ ≤ Raw.fromEnd t (l+1); omega))

/-! ## Completing -/

theorem met_eq (P : Tape) (p x : ℕ) :
    met P p x = if p < Raw.fromEnd (row P x).1 3 ∧ Raw.fromEnd (row P x).1 3 < x
      then met P p (Raw.fromEnd (row P x).1 3) ++ [Raw.fromEnd (row P x).1 3] else [] := by
  rw [met]; rfl

/-- On a valid tape the condition `y < x` in `met` always holds, so it can be left out. -/
theorem met_valid (v : Valid P) (p : ℕ) (h : 1 ≤ x) (hx : x ≤ P.length) :
    met P p x = if p < fromEnd (row P x).1 3 then met P p (fromEnd (row P x).1 3) ++ [fromEnd (row P x).1 3] else [] := by
  have lt : Raw.fromEnd (row P x).1 3 < x := predecessor_lt (valid_iff.mp v) h hx
  rw [met_eq]
  by_cases k : p < Raw.fromEnd (row P x).1 3
  · rw [if_pos ⟨k,lt⟩]; exact (if_pos k).symm
  · rw [if_neg (fun h => k h.1)]; exact (if_neg k).symm

theorem met_chain (v : RawBLPWellFormed.Valid P) (p : ℕ) : ∀ f x, x ≤ f → x ≤ P.length → p < x →
    met P p x = ((Raw.chainXs P p f x).drop 1).dropLast.reverse
  | 0, x, h, _, h' => by omega
  | f+1, x, h, hx, h' => by
    have lt := predecessor_lt v (by omega) hx
    change Raw.fromEnd (row P x).1 3 < x at lt
    have c : Raw.chainXs P p (f+1) x = x :: Raw.chainXs P p f (Raw.fromEnd (row P x).1 3) := by
      change (if p < x then _ else _) = _
      rw [if_pos h']; rfl
    rw [met_eq,c,List.drop_one,List.tail_cons]
    by_cases k : p < Raw.fromEnd (row P x).1 3
    · rw [if_pos ⟨k,lt⟩,met_chain v p f _ (by omega) (by omega) k]
      cases f with
      | zero => omega
      | succ f =>
        have c' : Raw.chainXs P p (f+1) (Raw.fromEnd (row P x).1 3) = Raw.fromEnd (row P x).1 3 ::
            Raw.chainXs P p f (Raw.fromEnd (row P (Raw.fromEnd (row P x).1 3)).1 3) := by
          change (if p < _ then _ else _) = _
          rw [if_pos k]; rfl
        rw [c',List.drop_one,List.tail_cons,List.dropLast_cons_of_ne_nil (chain_nonempty P p f _),List.reverse_cons]
    · rw [if_neg (fun h => k h.1)]
      have : Raw.chainXs P p f (Raw.fromEnd (row P x).1 3) = [Raw.fromEnd (row P x).1 3] := by
        cases f with
        | zero => rfl
        | succ f => change (if p < _ then _ else _) = _; rw [if_neg k]
      rw [this]; rfl

theorem sort_desc {L : List ℕ} (h : L.Pairwise (· > ·)) : L.insertionSort (· ≤ ·) = L.reverse := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h k => le_antisymm h k)
  · exact List.pairwise_insertionSort ..
  · exact List.pairwise_reverse.mpr (h.imp fun h => le_of_lt h)
  · exact (List.perm_insertionSort ..).trans (List.reverse_perm L).symm

/-- **Completing is the completing of the library** at every row of odd length greater than 3 of a valid tape. -/
theorem complete_eq (v : RawBLPWellFormed.Valid P) (h1 : 1 ≤ i) (hi : i ≤ P.length)
    (odd : (row P i).1.length % 2 = 1) (big : (row P i).1.length > 3) : complete P i = Raw.fullcomp P i := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  have hk : k < P.length := by omega
  rw [row_eq hk] at odd big
  have R := v.rows k hk
  have suit : Raw.suitable P[k].1 = true := by simp [Raw.suitable,odd]; omega
  obtain ⟨len,l2⟩ := suitable_size R suit
  obtain ⟨g1,g2,-,-⟩ := gap_bounds R suit
  have desc := inserted_desc v (lo := gapLo P[k]) (hi := gapHi P[k]) (by omega)
  have T : met P (gapLo P[k]) (gapHi P[k]) = (inserted P (gapLo P[k]) (gapHi P[k])).insertionSort (· ≤ ·) := by
    rw [sort_desc desc.1]
    exact met_chain v _ _ _ le_rfl (by omega) g1
  have last : (P[k].1.drop P[k].2).dropLast = (P[k].1.drop P[k].2).take (P[k].2-1) ++ [k+1] := by
    obtain ⟨A,e⟩ := (ends_iff R.nontrivial).mpr ⟨R.own,R.next⟩
    have la : A.length = 2*P[k].2-1 := by have := congrArg List.length e; simp at this; omega
    have e2 : P[k].1.drop P[k].2 = A.drop P[k].2 ++ [k+1,k+1+1] := by
      rw [← e,List.drop_append_of_le_length (by omega)]
    have l3 : (A.drop P[k].2).length = P[k].2-1 := by rw [List.length_drop]; omega
    rw [e2,show A.drop P[k].2 ++ [k+1,k+1+1] = (A.drop P[k].2 ++ [k+1]) ++ [k+1+1] by simp,List.dropLast_concat,
      List.append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  unfold complete Raw.fullcomp
  rw [Nat.add_sub_cancel,List.getElem?_eq_getElem hk,row_eq hk]
  change (if met P (gapLo P[k]) (gapHi P[k]) = [] then P else _) = Raw.comp P (k+1) (inserted P (gapLo P[k]) (gapHi P[k]))
  unfold Raw.comp
  rw [Nat.add_sub_cancel,List.getElem?_eq_getElem hk]
  simp only [← T]
  by_cases z : met P (gapLo P[k]) (gapHi P[k]) = []
  · rw [if_pos z,if_pos (by rw [z]; rfl)]
  · rw [if_neg z,if_neg (fun h => z (List.length_eq_zero_iff.mp h))]
    change _ ++ List.map (fun r => (_ ++ (met P (gapLo P[k]) (gapHi P[k])).take r ++ _ ++ _,_)) _ ++ [(_ ++ met P (gapLo P[k]) (gapHi P[k]) ++ _ ++ _,_ + (met P (gapLo P[k]) (gapHi P[k])).length)] ++ _ = _
    rw [last,List.range'_eq_map_range,List.map_map]
    have r : ∀ n, List.range' (k+1) (n+1) = [k+1] ++ List.range' (k+1+1) n := fun n => List.range'_succ
    simp only [r,Function.comp_def,Nat.add_comm 1,List.append_assoc,Nat.add_assoc]
    rfl

theorem completeAll_list {S : Tape} : ∀ (is : List ℕ) (P : Tape), RawBLPWellFormed.Valid P → is.Pairwise (· > ·) →
    (∀ k ∈ is, ∃ h : k < P.length, ∃ g : k < S.length, P[k] = S[k] ∧ Raw.suitable S[k].1 = true) →
    is.foldl (fun X k => complete X (k+1)) P = is.foldl (fun X k => Raw.fullcomp X (k+1)) P
  | [], _, _, _, _ => rfl
  | k :: K, P, v, order, items => by
    obtain ⟨hk,hq,eq,suit⟩ := items k (List.mem_cons_self ..)
    have good : Raw.suitable P[k].1 = true := by rwa [eq]
    obtain ⟨new,kept,len⟩ := fullcomp_post v hk good
    have g : 3 < P[k].1.length ∧ P[k].1.length % 2 = 1 := by simpa [Raw.suitable] using good
    rw [List.foldl_cons,List.foldl_cons,
      complete_eq v (by omega) hk (by rw [row_eq hk]; exact g.2) (by rw [row_eq hk]; exact g.1)]
    apply completeAll_list K _ new (List.pairwise_cons.mp order).2
    intro j hj
    obtain ⟨jp,jq,same,fit⟩ := items j (List.mem_cons_of_mem _ hj)
    have earlier := (List.pairwise_cons.mp order).1 j hj
    have jl : j < (P.take k).length := by rw [List.length_take]; omega
    have eq' := kept.getElem jl
    rw [List.getElem_take] at eq'
    exact ⟨jp.trans_le len,jq,eq'.symm.trans same,fit⟩

/-- **Copying followed by completing all rows is the step `M` of the library.** -/
theorem completeAll_eq (v : RawBLPWellFormed.Valid P) (h : 2 < P.length) : (copy P).map completeAll = Raw.M P := by
  rw [copy_eq v h]
  unfold Raw.M
  cases e : Raw.copied P with
  | none => rfl
  | some Q =>
    have w := copied_valid v e
    simp only [Option.map_some]
    congr 1
    have l : ((List.range' 1 Q.length).reverse.filter fun i => (row Q i).1.length % 2 = 1 ∧ (row Q i).1.length > 3)
        = ((List.range Q.length).reverse.filter fun k => Raw.suitable (Q.getD k ([],0)).1).map (· + 1) := by
      rw [List.range'_eq_map_range,← List.map_reverse,List.filter_map]
      have f : (fun x => 1 + x) = (fun x : ℕ => x + 1) := by funext x; omega
      rw [f]
      congr 1
      apply List.filter_congr
      intro k _
      rw [Bool.eq_iff_iff]
      simp [row,Raw.suitable,and_comm]
    unfold completeAll
    rw [l,List.foldl_map]
    apply completeAll_list (S := Q) _ _ w
    · exact List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range.reverse)
    · intro k hk
      have m := List.mem_filter.mp hk
      have b := List.mem_range.mp (List.mem_reverse.mp m.1)
      exact ⟨b,b,rfl,by simpa only [List.getD_eq_getElem _ _ b] using m.2⟩

/-! ## The rules and the calls -/

/-- The number of the rule for each case of the library. -/
def number : Raw.Case → ℕ
  | .zero => 1 | .del => 2 | .successor => 3 | .limit => 4 | .M => 5

/-- **The first rule that applies is the case of the library.** -/
theorem rule_eq (v : RawBLPWellFormed.Valid P) : rule P = number (Raw.case P) := by
  unfold rule Raw.case
  by_cases z : P.length = 2
  · simp [z,number]
  have h : 2 < P.length := by have := v.base_len; omega
  obtain ⟨-,e⟩ := last_row v
  simp only [if_neg z,copy_eq v h]
  by_cases c : Raw.copied P = none
  · simp [c,number]
  rw [if_neg c,if_neg c]
  unfold Raw.kind
  rw [if_neg z,e]
  generalize row P P.length = r
  obtain ⟨t,l⟩ := r
  change (if t.take 3 = [0,1,2] ∧ t.length = 5 then 3 else if t.take 3 = [0,1,2] ∧ t.length = 6 ∧ l = 3 then 4 else 5) =
    number (if t.take 3 = [0,1,2] ∧ t.length = 6 ∧ l = 3 then _ else if t.take 3 = [0,1,2] ∧ t.length = 5 then _ else _)
  by_cases a : t.take 3 = [0,1,2] ∧ t.length = 5
  · rw [if_pos a,if_neg (by omega),if_pos a]; rfl
  · rw [if_neg a]
    by_cases b : t.take 3 = [0,1,2] ∧ t.length = 6 ∧ l = 3
    · rw [if_pos b,if_pos b]; rfl
    · rw [if_neg b,if_neg b,if_neg a]; rfl

theorem expand_eq (pos : 0 < a) : ∀ m (P : Tape), RawBLPWellFormed.Valid P → a ≤ P.length → expand a m P = Raw.Eiter a m P
  | 0, _, _, _ => rfl
  | m+1, P, v, h => by
    have w : RawBLPWellFormed.Valid (P ++ [([a,P.length+1,P.length+2],1)]) := valid_snoc v (expansionTag_at h)
    have c := copy_eq w (by have := v.base_len; simp; omega)
    obtain ⟨U,s,hU,lU⟩ := estep_total v pos h
    change (copy _).bind _ = (Raw.Estep a P).bind _
    rw [c]
    change (Raw.Estep a P).bind _ = _
    rw [s]
    exact expand_eq pos m U hU (by omega)

theorem rule4_length (h : rule P = 4) : (row P P.length).1.length = 6 := by
  unfold rule at h
  change (if _ then _ else if _ then _ else if _ then _ else if (row P P.length).1.take 3 = [0,1,2] ∧
    (row P P.length).1.length = 6 ∧ (row P P.length).2 = 3 then 4 else 5) = 4 at h
  split_ifs at h with h1 h2 h3 k
  all_goals first | exact k.2.1 | (exfalso; omega)

/-- The `m` rounds of rule 4 are the expansion `E` of the library. -/
theorem expand_E (v : RawBLPWellFormed.Valid P) (c : Raw.case P = .limit) (m : ℕ) :
    expand ((row P P.length).1.getD 3 0) m P.dropLast = Raw.E P m := by
  obtain ⟨r,e,pos,le⟩ := limit_terminal v c
  obtain ⟨-,e'⟩ := last_row v
  have := Option.some.inj (e.symm.trans e'); subst this
  have h := case_nonzero_size v (by simp [c])
  have six := rule4_length ((rule_eq v).trans (by rw [c]; rfl))
  have a : (row P P.length).1.getD 3 0 = Raw.fromEnd (row P P.length).1 3 := by rw [Raw.fromEnd,six]
  rw [a,expand_eq pos m _ (v.dropLast h) le,Raw.E,e]

/-- **The calls of the text are the calls of the library**, on every valid tape and for every number. -/
theorem call_eq (v : RawBLPWellFormed.Valid P) (i : ℕ) : call P i = rawStep P i := by
  unfold call rawStep
  rw [rule_eq v]
  cases c : Raw.case P with
  | zero => rfl
  | del => rfl
  | successor => rfl
  | limit => exact expand_E v c (i+1)
  | M =>
    change (if i = 0 then (copy P).map completeAll else none) = _
    rw [completeAll_eq v (case_nonzero_size v (by simp [c]))]

theorem rule_case (v : RawBLPWellFormed.Valid P) {c : Raw.Case} (h : rule P = number c) : Raw.case P = c := by
  rw [rule_eq v] at h
  revert h
  cases Raw.case P <;> cases c <;> simp [number]

theorem sup_eq {y : ℕ → Ordinal.{0}} : IsLUB (y '' {m | m ≥ 1}) (⨆ m, y (m+1)) := by
  have : y '' {m | m ≥ 1} = Set.range fun m => y (m+1) := by
    ext z; constructor
    · rintro ⟨m,h,rfl⟩
      exact ⟨m-1,by change y (m-1+1) = _; rw [Nat.sub_add_cancel h]⟩
    · rintro ⟨m,rfl⟩; exact ⟨m+1,by simp,rfl⟩
  rw [this]
  exact isLUB_ciSup (Ordinal.bddAbove_of_small)

theorem to_library {x : Ordinal.{0}} (r : PlainRank P x) (v : RawBLPWellFormed.Valid P) : Raw.HasRankRaw P x := by
  induction r with
  | rule1 h => exact .zero (rule_case v (c := .zero) h)
  | rule2 h _ ih =>
    have c := rule_case v (c := .del) h
    exact .del c (ih (v.dropLast (case_nonzero_size v (by simp [c]))))
  | rule3 h _ ih =>
    have c := rule_case v (c := .successor) h
    exact .succ c (ih (v.dropLast (case_nonzero_size v (by simp [c]))))
  | rule4 Q y h e _ l ih =>
    have c := rule_case v (c := .limit) h
    rw [l.unique sup_eq]
    have e' : ∀ m, Raw.E _ (m+1) = some (Q (m+1)) := fun m => (expand_E v c (m+1)).symm.trans (e (m+1) (by omega))
    refine .lim (fun m => y (m+1)) (fun m => Q (m+1)) c e' fun m => ih (m+1) (by omega) ?_
    obtain ⟨R,k,w⟩ := limit_E_total v c (m+1)
    exact Option.some.inj (k.symm.trans (e' m)) ▸ w
  | rule5 h e _ ih =>
    have c := rule_case v (c := .M) h
    have m := completeAll_eq v (case_nonzero_size v (by simp [c]))
    rw [e] at m
    exact .trans c m.symm (ih (M_valid v m.symm))

theorem from_library {x : Ordinal.{0}} (r : Raw.HasRankRaw P x) (v : RawBLPWellFormed.Valid P) : PlainRank P x := by
  induction r with
  | zero c => exact .rule1 ((rule_eq v).trans (by rw [c]; rfl))
  | del c _ ih => exact .rule2 ((rule_eq v).trans (by rw [c]; rfl)) (ih (v.dropLast (case_nonzero_size v (by simp [c]))))
  | succ c _ ih => exact .rule3 ((rule_eq v).trans (by rw [c]; rfl)) (ih (v.dropLast (case_nonzero_size v (by simp [c]))))
  | lim f q c e _ ih =>
    refine .rule4 (fun m => q (m-1)) (fun m => f (m-1)) ((rule_eq v).trans (by rw [c]; rfl)) ?_ ?_ (sup_eq (y := fun m => f (m-1)))
    · intro m h
      obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
      exact (expand_E v c _).trans (e n)
    · intro m _
      apply ih
      obtain ⟨R,k,w⟩ := limit_E_total v c (m-1+1)
      exact Option.some.inj (k.symm.trans (e _)) ▸ w
  | trans c m _ ih =>
    have h := completeAll_eq v (case_nonzero_size v (by simp [c]))
    rw [m] at h
    obtain ⟨Q,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .rule5 ((rule_eq v).trans (by rw [c]; rfl)) e (ih (M_valid v m))

/-- **The rank of the text is the rank of the library**, on every valid tape. -/
theorem plainRank_iff (v : Valid P) {x : Ordinal.{0}} : PlainRank P x ↔ Raw.HasRankRaw P x :=
  ⟨fun r => to_library r (valid_iff.mp v),fun r => from_library r (valid_iff.mp v)⟩

/-- **Validity is needed**: this tape is not valid (the last row should end in 3,4). By the text it has rank 1,
in the library rank 0: there a row is not copied if one of its entries is greater than b. -/
theorem invalid_differs : let P : Tape := two ++ [([0,1,2,4,5],1)]
    ¬ Valid P ∧ PlainRank P 1 ∧ Raw.HasRankRaw P 0 := by
  refine ⟨fun v => ?_,?_,.del (by decide) (.zero (by decide))⟩
  · obtain ⟨A,h⟩ := v.ends 3 (by decide) (by decide)
    have := congrArg List.getLast? h
    simp [row,two] at this
  · have := PlainRank.rule3 (P := two ++ [([0,1,2,4,5],1)]) (by decide) (PlainRank.rule1 (by decide))
    rwa [zero_add] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms valid_iff
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms copy_eq
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms complete_eq
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms completeAll_eq
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms call_eq
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms plainRank_iff
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms invalid_differs
