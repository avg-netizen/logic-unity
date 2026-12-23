/-! ## A finite certificate for equal ranks -/

/-- A call by rule 1 or rule 3 comes next: it does not change the rank. -/
def quiet (P : Pat) : Bool := decide (Raw.case P = .M ∨ Raw.case P = .del)
def next (P : Pat) : Pat := (rawStep P 0).getD []
theorem quiet_step (h : quiet P = true) : rawStep P 0 = some (next P) := by
  rcases (decide_eq_true_eq.mp h) with c|c
  · obtain ⟨Q,m⟩ := M_exists c
    simp [next,rawStep,c,m]
  · simp [next,rawStep,c]
theorem quiet_only (h : quiet P = true) (e : rawStep P i = some Q) : i = 0 ∧ Q = next P := by
  have s := quiet_step h
  have : i = 0 := by rcases (decide_eq_true_eq.mp h) with c|c <;> · simp [rawStep,c] at e; exact e.1
  subst this
  exact ⟨rfl,(Option.some.inj (s.symm.trans e)).symm⟩
theorem quiet_rank (h : quiet P = true) : HasRankRaw P a ↔ HasRankRaw (next P) a := by
  have s := quiet_step h
  rcases (decide_eq_true_eq.mp h) with c|c
  · have m : M P = some (next P) := by simpa [rawStep,c] using s
    constructor
    · intro r
      cases r with
      | trans _ m' r => exact Option.some.inj (m'.symm.trans m) ▸ r
      | zero c' | del c' _ | succ c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
    · exact .trans c m
  · have m : P.dropLast = next P := by simpa [rawStep,c] using s
    constructor
    · intro r
      cases r with
      | del _ r => exact m ▸ r
      | zero c' | trans c' _ _ | succ c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
    · intro r; exact .del c (m ▸ r)
theorem succ_rank (c : Raw.case P = .successor) (r : HasRankRaw P a) : ∃ b, HasRankRaw P.dropLast b ∧ a = b+1 := by
  cases r with
  | succ _ r => exact ⟨_,r,rfl⟩
  | zero c' | trans c' _ _ | del c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
/-- **The certificate**: equal tapes; calls by rules 1 and 3 on either side; two successor tapes with certified predecessors. -/
def sameB : ℕ → Pat → Pat → Bool
  | 0,P,Q => decide (P = Q)
  | k+1,P,Q => if P = Q then true else if quiet P then sameB k (next P) Q else if quiet Q then sameB k P (next Q)
      else if Raw.case P = .successor ∧ Raw.case Q = .successor then sameB k P.dropLast Q.dropLast else false
theorem sameB_rank : ∀ (k : ℕ) {P Q : Pat} {a : O}, sameB k P Q = true → (HasRankRaw P a ↔ HasRankRaw Q a)
  | 0,P,Q,a,h => by rw [decide_eq_true_eq.mp h]
  | k+1,P,Q,a,h => by
    rw [sameB] at h
    split at h
    · rename_i e; rw [e]
    split at h
    · rename_i q; exact (quiet_rank q).trans (sameB_rank k h)
    split at h
    · rename_i q; exact (sameB_rank k h).trans (quiet_rank q).symm
    split at h
    · rename_i c
      constructor <;> intro r
      · obtain ⟨b,r',rfl⟩ := succ_rank c.1 r; exact .succ c.2 ((sameB_rank k h).mp r')
      · obtain ⟨b,r',rfl⟩ := succ_rank c.2 r; exact .succ c.1 ((sameB_rank k h).mpr r')
    · cases h
/-- The same name on the other side. -/
def carry : ℕ → Pat → Pat → List ℕ → List ℕ
  | 0,_,_,xs => xs
  | k+1,P,Q,xs => if P = Q then xs else if quiet P then carry k (next P) Q xs.tail else if quiet Q then 0::carry k P (next Q) xs
      else match xs with
        | [] => []
        | _::xs => 0::carry k P.dropLast Q.dropLast xs
theorem carry_names : ∀ (k : ℕ) {P Q : Pat} {xs : List ℕ} {a : O}, sameB k P Q = true → Names P xs a → Names Q (carry k P Q xs) a
  | 0,P,Q,xs,a,h,n => by obtain rfl := decide_eq_true_eq.mp h; exact n
  | k+1,P,Q,xs,a,h,n => by
    rw [sameB] at h
    unfold carry
    split
    · rename_i e; exact e ▸ n
    rename_i e
    rw [if_neg e] at h
    split
    · rename_i q
      rw [if_pos q] at h
      cases xs with
      | nil =>
        have c := n.nil.1
        rcases (decide_eq_true_eq.mp q) with d|d <;> · rw [c] at d; cases d
      | cons i xs =>
        obtain ⟨R,st,n⟩ := n.tail
        obtain ⟨_,rfl⟩ := quiet_only q st
        exact carry_names k h n
    rename_i q
    rw [if_neg q] at h
    split
    · rename_i q'
      rw [if_pos q'] at h
      exact (carry_names k h n).cons (quiet_step q')
    rename_i q'
    rw [if_neg q'] at h
    split at h
    · rename_i c
      cases xs with
      | nil =>
        obtain ⟨T,w,c',r⟩ := n
        obtain rfl := Option.some.inj w
        exact ⟨Q,rfl,c.2,(sameB_rank k h).mp r⟩
      | cons i xs =>
        obtain ⟨R,st,n⟩ := n.tail
        have : R = P.dropLast := by simp [rawStep,c.1] at st; exact st.2.symm
        subst this
        exact (carry_names k h n).cons (by simp [rawStep,c.2])
    · cases h

/-! ## The new comparison -/

/-- The number `z` holds the fuel and an address from `B` of a tape with the certified rank of `A`. -/
def hitB (A B : Pat) (z : ℕ) : Bool :=
  match pathOf z with
  | [] => false
  | f::ws => match RawCallOrder.walk rawStep B ws with
    | none => false
    | some W => sameB f A W
def shift (A B : Pat) (z : ℕ) (xs : List ℕ) : List ℕ :=
  match pathOf z with
  | [] => xs
  | f::ws => ws++carry f A ((RawCallOrder.walk rawStep B ws).getD []) xs
theorem shift_names (h : hitB A B z = true) (n : Names A xs a) : Names B (shift A B z xs) a := by
  unfold hitB at h
  unfold shift
  split at h
  · cases h
  rename_i f ws e
  try rw [e]
  try dsimp only
  split at h
  · cases h
  rename_i W w
  rw [w,Option.getD_some]
  obtain ⟨T,w',c,r⟩ := carry_names f h n
  refine ⟨T,?_,c,r⟩
  rw [walk_append,w]; exact w'
/-- **The new comparison** of two addresses from one root, with fuel; `none`: no answer yet. At a stable tape it is the old scan. At other tapes equal calls are made together;
where the addresses part, a tape with the certified rank of one child is looked for below the other child, the address is carried over, and the comparison goes on there. -/
def ncmp : ℕ → Pat → List ℕ → List ℕ → Option Bool
  | 0,_,_,_ => none
  | k+1,P,xs,ys => if stableOK P then some (scan₂ P P xs ys) else
    match xs,ys with
    | [],_ => some false
    | _::_,[] => some true
    | i::xs,j::ys =>
      if i = j then ncmp k ((rawStep P i).getD []) xs ys else
      let A := (rawStep P i).getD []
      let B := (rawStep P j).getD []
      match (List.range k).find? fun z => hitB A B z || hitB B A z with
      | none => none
      | some z => if hitB A B z then ncmp k B (shift A B z xs) ys else ncmp k A xs (shift B A z ys)
/-- **Every answer is right**, at every valid ranked root. -/
theorem ncmp_sound : ∀ (k : ℕ) {P : Pat} {xs ys : List ℕ} {a b : O} {t : Bool}, Valid P → Ranked P → Names P xs a → Names P ys b → ncmp k P xs ys = some t → (t = true ↔ a < b)
  | 0,P,xs,ys,a,b,t,v,r,n,m,h => by cases h
  | k+1,P,xs,ys,a,b,t,v,r,n,m,h => by
    unfold ncmp at h
    split at h
    · rename_i s
      obtain rfl := Option.some.inj h
      have q : Ready P := ⟨v,(stableOK_iff v).mp s,r⟩
      exact BOPath.Successor.earlier_iff q n m
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj h
      exact iff_of_false (by simp) (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    | cons i xs =>
      cases ys with
      | nil => obtain rfl := Option.some.inj h; exact iff_of_true rfl (after_step m n)
      | cons j ys =>
        obtain ⟨A,e,n'⟩ := n.tail
        obtain ⟨B,f,m'⟩ := m.tail
        have vA := raw_call_valid v e
        have vB := raw_call_valid v f
        have rA : Ranked A := (.call ⟨_,e⟩ : Reaches P A).ranked r
        have rB : Ranked B := (.call ⟨_,f⟩ : Reaches P B).ranked r
        dsimp only at h
        rw [e,f,Option.getD_some,Option.getD_some] at h
        split at h
        · rename_i ij
          subst ij
          obtain rfl := Option.some.inj (e.symm.trans f)
          exact ncmp_sound k vA rA n' m' h
        split at h
        · cases h
        rename_i z hz
        have hit := List.find?_some hz
        rw [Bool.or_eq_true] at hit
        split at h
        · rename_i q; exact ncmp_sound k vB rB (shift_names q n') m' h
        · rename_i q; exact ncmp_sound k vA rA n' (shift_names (hit.resolve_left q) m') h

/-! ## Where it always answers -/

/-- For any two children of an unstable limit tape below `P` a certificate exists in one of the two directions. -/
def Law (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, i ≠ j → rawStep Q i = some A → rawStep Q j = some B → ∃ z, hitB A B z = true ∨ hitB B A z = true
theorem Law.step (h : Law P) (w : Reaches P Q) : Law Q := fun _ u => h _ (w.trans u)
theorem ncmp_total (v : Valid P) (r : Ranked P) (h : Law P) : ∀ {xs ys : List ℕ} {a b : O}, Names P xs a → Names P ys b → ∃ N, ∀ k, N ≤ k → ∃ t, ncmp k P xs ys = some t := by
  have ac := (ranked_iff_acc v).mp r
  clear r
  induction ac with
  | intro P _ ih =>
    intro xs ys a b n m
    by_cases s : stableOK P = true
    · refine ⟨1,fun k hk => ?_⟩
      obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact ⟨_,by unfold ncmp; rw [if_pos s]⟩
    cases xs with
    | nil =>
      refine ⟨1,fun k hk => ?_⟩
      obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact ⟨false,by unfold ncmp; rw [if_neg s]⟩
    | cons i xs =>
      cases ys with
      | nil =>
        refine ⟨1,fun k hk => ?_⟩
        obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        exact ⟨true,by unfold ncmp; rw [if_neg s]⟩
      | cons j ys =>
        obtain ⟨A,e,n'⟩ := n.tail
        obtain ⟨B,f,m'⟩ := m.tail
        by_cases ij : i = j
        · subst ij
          obtain rfl := Option.some.inj (e.symm.trans f)
          obtain ⟨N,hN⟩ := ih A ⟨_,e⟩ (raw_call_valid v e) (h.step (.call ⟨_,e⟩)) n' m'
          refine ⟨N+1,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          exact ⟨t,by unfold ncmp; rw [if_neg s]; dsimp only; rw [if_pos rfl,e]; exact ht⟩
        have lim : Raw.case P = .limit := by
          cases c : Raw.case P with
          | limit => rfl
          | zero => simp [rawStep,c] at e
          | del | successor | M => simp [rawStep,c] at e f; omega
        have ex := h P (.refl _) lim (fun q => s ((stableOK_iff v).mpr q)) i j A B ij e f
        classical
        have ex' : ∃ z, (hitB A B z || hitB B A z) = true := by simpa only [Bool.or_eq_true] using ex
        have fnd : ∀ k, Nat.find ex' < k → (List.range k).find? (fun z => hitB A B z || hitB B A z) = some (Nat.find ex') := fun k hk => by
          rw [List.find?_range_eq_some]
          exact ⟨Nat.find_spec ex',List.mem_range.mpr hk,fun j hj => by simpa using Nat.find_min ex' hj⟩
        have sp := Nat.find_spec ex'
        rw [Bool.or_eq_true] at sp
        generalize Nat.find ex' = z at fnd sp
        by_cases q : hitB A B z = true
        · obtain ⟨N,hN⟩ := ih B ⟨_,f⟩ (raw_call_valid v f) (h.step (.call ⟨_,f⟩)) (shift_names q n') m'
          refine ⟨N+z+2,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          refine ⟨t,?_⟩
          unfold ncmp; rw [if_neg s]; dsimp only; rw [if_neg ij,e,f]
          simp only [Option.getD_some]
          rw [fnd k (by omega)]
          simp only [q,if_true]; exact ht
        · obtain ⟨N,hN⟩ := ih A ⟨_,e⟩ (raw_call_valid v e) (h.step (.call ⟨_,e⟩)) n' (shift_names (sp.resolve_left q) m')
          refine ⟨N+z+2,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          refine ⟨t,?_⟩
          unfold ncmp; rw [if_neg s]; dsimp only; rw [if_neg ij,e,f]
          simp only [Option.getD_some]
          rw [fnd k (by omega)]
          simp only [q]; exact ht
