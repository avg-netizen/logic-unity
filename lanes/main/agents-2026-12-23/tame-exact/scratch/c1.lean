/-! ## Canonical names from any comparison that is right -/

/-- `cmp` orders the names of `P` as their ranks. -/
structure Right (P : Pat) (cmp : ℕ → ℕ → Bool) : Prop where
  ranked : Ranked P
  lt : ∀ {m n : ℕ} {a b : O}, names P m a → names P n b → (cmp m n = true ↔ a < b)
def matchBy (P : Pat) (cmp : ℕ → ℕ → Bool) (m n : ℕ) := live P m && !cmp m n && !cmp n m
/-- The least number of an address with the same rank. -/
def canonBy (P : Pat) (cmp : ℕ → ℕ → Bool) (n : ℕ) := (List.range (n+1)).findIdx fun m => matchBy P cmp m n
def goodBy (P : Pat) (cmp : ℕ → ℕ → Bool) (n : ℕ) := live P n && decide (canonBy P cmp n = n)
def CodeBy (P : Pat) (cmp : ℕ → ℕ → Bool) := {n // goodBy P cmp n = true}
def precBy (P : Pat) (cmp : ℕ → ℕ → Bool) (i j : CodeBy P cmp) : Prop := cmp i.val j.val = true
instance (P : Pat) (cmp : ℕ → ℕ → Bool) : DecidableRel (precBy P cmp) := fun i j => inferInstanceAs (Decidable (cmp i.val j.val = true))
/-- The earlier notion is the instance of the scan. -/
theorem fit_right : Fit P ↔ Right P (earlierAt P) := ⟨fun h => ⟨h.ranked,h.lt⟩,fun h => ⟨h.ranked,h.lt⟩⟩
namespace Right
variable {cmp : ℕ → ℕ → Bool}
theorem live_iff (h : Right P cmp) : live P n = true ↔ ∃ a, names P n a := live_of_ranked h.ranked
theorem match_iff (h : Right P cmp) (t : names P n a) : matchBy P cmp m n = true ↔ names P m a := by
  simp only [matchBy,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,l⟩,q⟩
    obtain ⟨b,r⟩ := h.live_iff.mp v
    have eq : b = a := le_antisymm (le_of_not_gt fun d => q ((h.lt t r).mpr d)) (le_of_not_gt fun d => l ((h.lt r t).mpr d))
    exact eq ▸ r
  intro r
  exact ⟨⟨h.live_iff.mpr ⟨_,r⟩,fun e => lt_irrefl a ((h.lt r t).mp e)⟩,fun e => lt_irrefl a ((h.lt t r).mp e)⟩
theorem least_canon (h : Right P cmp) (t : names P n a) : least P (canonBy P cmp n) a := by
  classical
  have e : ∃ m, names P m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canonBy P cmp n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l => Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩
theorem good_iff (h : Right P cmp) : goodBy P cmp n = true ↔ ∃ a, least P n a := by
  rw [goodBy,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩
theorem least_of_good (h : Right P cmp) (v : goodBy P cmp n = true) (t : names P n a) : least P n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact Names.unique u.1 t ▸ u
/-- Every ordinal below the rank has exactly one accepted name, and no other ordinal has one. -/
theorem exact (h : Right P cmp) (r : HasRankRaw P a) : (∃! n, goodBy P cmp n = true ∧ names P n b) ↔ b < a := by
  constructor
  · rintro ⟨n,⟨_,t⟩,_⟩
    exact Names.lt t r
  intro l
  obtain ⟨n,u⟩ := (named r).mpr l
  have t := h.least_canon u
  exact ⟨_,⟨h.good_iff.mpr ⟨_,t⟩,t.1⟩,fun _ v => least_unique (h.least_of_good v.1 v.2) t⟩
noncomputable def val (h : Right P cmp) (i : CodeBy P cmp) : O := (h.good_iff.mp i.property).choose
theorem rep (h : Right P cmp) (i : CodeBy P cmp) : least P i.val (h.val i) := (h.good_iff.mp i.property).choose_spec
/-- **The accepted names with the comparison are the ordinals below the rank.** -/
noncomputable def iso (h : Right P cmp) (r : HasRankRaw P a) : precBy P cmp ≃r ((· < ·) : Set.Iio a → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i => ⟨h.val i,Names.lt (h.rep i).1 r⟩) (by
    constructor
    · intro i j e
      have q : h.val i = h.val j := congrArg Subtype.val e
      exact Subtype.ext (least_unique (h.rep i) (by rw [q]; exact h.rep j))
    rintro ⟨b,l⟩
    obtain ⟨n,⟨g,t⟩,_⟩ := (h.exact r).mpr l
    exact ⟨⟨n,g⟩,Subtype.ext (Names.unique (h.rep _).1 t)⟩)
  map_rel_iff' := (h.lt (h.rep _).1 (h.rep _).1).symm
/-- The accepted names do not depend on the comparison, if it is right. -/
theorem same {cmp' : ℕ → ℕ → Bool} (h : Right P cmp) (h' : Right P cmp') : goodBy P cmp n = goodBy P cmp' n := Bool.eq_iff_iff.mpr (h.good_iff.trans h'.good_iff.symm)
end Right

/-! ## The new comparison as a program that stops -/

/-- The new comparison answers for all names of `P`. -/
def Answers (P : Pat) : Prop := ∀ m n, live P m = true → live P n = true → ∃ k, (ncmp k P (pathOf m) (pathOf n)).isSome = true
theorem Law.answers (h : Law P) (v : Valid P) (r : Ranked P) : Answers P := fun m n l l' => by
  obtain ⟨a,x⟩ := (live_of_ranked r).mp l
  obtain ⟨b,y⟩ := (live_of_ranked r).mp l'
  obtain ⟨N,hN⟩ := ncmp_total v r h x y
  obtain ⟨t,ht⟩ := hN N le_rfl
  exact ⟨N,by rw [ht]; rfl⟩
/-- Raise the fuel until there is an answer. -/
def cmpAt (P : Pat) (h : Answers P) (m n : ℕ) : Bool :=
  if l : live P m = true then if l' : live P n = true then (ncmp (Nat.find (h m n l l')) P (pathOf m) (pathOf n)).getD false else false else false
/-- **The new comparison is right at every valid ranked root where it always answers.** -/
theorem Answers.right (h : Answers P) (v : Valid P) (r : Ranked P) : Right P (cmpAt P h) := by
  refine ⟨r,fun {m n a b} x y => ?_⟩
  have l : live P m = true := (live_of_ranked r).mpr ⟨_,x⟩
  have l' : live P n = true := (live_of_ranked r).mpr ⟨_,y⟩
  rw [cmpAt,dif_pos l,dif_pos l']
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (h m n l l'))
  rw [ht,Option.getD_some]
  exact ncmp_sound _ v r x y ht
/-- **Canonical names under the law**: exactly one accepted name for each ordinal below the rank, and the comparison is the order. -/
theorem Law.exact (h : Law P) (v : Valid P) (r : HasRankRaw P a) : (∃! n, goodBy P (cmpAt P (h.answers v ⟨_,r⟩)) n = true ∧ names P n b) ↔ b < a := ((h.answers v ⟨_,r⟩).right v ⟨_,r⟩).exact r
theorem Law.order (h : Law P) (v : Valid P) (r : HasRankRaw P a) : Nonempty (precBy P (cmpAt P (h.answers v ⟨_,r⟩)) ≃r ((· < ·) : Set.Iio a → _ → Prop)) := ⟨((h.answers v ⟨_,r⟩).right v ⟨_,r⟩).iso r⟩

/-! ## Where the law holds -/

theorem hit_intro (w : Reaches B W) (h : sameB f A W = true) : ∃ z, hitB A B z = true := by
  obtain ⟨ws,hw⟩ := walk_of_reaches w
  refine ⟨Encodable.encode (f::ws),?_⟩
  have e : pathOf (Encodable.encode (f::ws)) = f::ws := path_number _
  unfold hitB
  rw [e]
  dsimp only
  rw [hw]; exact h
theorem hit_elim (h : hitB A B z = true) : ∃ f W, Reaches B W ∧ sameB f A W = true := by
  unfold hitB at h
  split at h
  · cases h
  rename_i f ws _
  split at h
  · cases h
  rename_i W w
  exact ⟨f,W,walk_reaches w,h⟩
theorem sameB_refl : ∀ k, sameB k A A = true
  | 0 => by simp [sameB]
  | k+1 => by simp [sameB]
theorem sameB_quiet (q : quiet A = true) (h : sameB k (next A) W = true) : ∃ f, sameB f A W = true := by
  by_cases e : A = W
  · exact ⟨0,e ▸ sameB_refl 0⟩
  · exact ⟨k+1,by rw [sameB,if_neg e,if_pos q]; exact h⟩
theorem law_tame (t : Tame P) : Law P := fun Q w c u => absurd (t Q w c) u
/-- One unstable limit tape: the law is asked for its children only. -/
theorem law_limit {K : ℕ → Pat} (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (h : ∀ m n, m < n → ∃ z, hitB (K m) (K n) z = true ∨ hitB (K n) (K m) z = true) : Law L := by
  intro Q w c u i j A B ij e f
  rcases Relation.ReflTransGen.cases_tail w with e'|⟨R,w',i',e'⟩
  · subst e'
    obtain rfl := Option.some.inj ((kid i).symm.trans e)
    obtain rfl := Option.some.inj ((kid j).symm.trans f)
    rcases lt_or_gt_of_ne ij with l|l
    · exact h i j l
    · exact (h j i l).imp fun _ => Or.symm
  · obtain rfl := Option.some.inj ((kid i').symm.trans e')
    exact absurd (t i' Q w' c) u
theorem harmR_law : Law harmR := law_limit harmR_call (fun _ => dT_tame _) fun m n l => by
  obtain ⟨z,h⟩ := hit_intro (f:=0) (dT_gate (2^(m+1)) (2^(n+1)) (Nat.pow_le_pow_right (by omega) (by omega))).reaches (sameB_refl 0)
  exact ⟨z,.inl h⟩
/-- The completed tape two successors above `comT k`. -/
def twoT (k : ℕ) : Pat := comT k++[sR (4*k+3),sR (4*k+4)]
theorem twoT_ready (k : ℕ) : Valid (twoT k) ∧ Stable (twoT k) ∧ Ranked (twoT k) := by
  have v := completed_valid (rawT_two k)
  have s := completed_stable (rawT_two k)
  rw [completed_blocks] at v s
  exact ⟨v,s,_,rank_two (comT_base k) (by rw [comT_len]) (comT_rank k)⟩
theorem next_M (c : Raw.case P = .M) (m : M P = some X) : next P = X := by simp [next,rawStep,c,m]
theorem call_M (c : Raw.case P = .M) (m : M P = some X) : rawStep P 0 = some X := by simp [rawStep,c,m]
theorem call_del (c : Raw.case P = .del) : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
theorem quiet_of (c : Raw.case P = .M ∨ Raw.case P = .del) : quiet P = true := decide_eq_true c
theorem rawT_two_steps (k : ℕ) : quiet (rawT (k+1)) = true ∧ quiet (next (rawT (k+1))) = true ∧ next (next (rawT (k+1))) = twoT k := by
  have l := rawT_len k
  have b := rawT_base k
  obtain ⟨c,q⟩ := case_kR (P:=rawT k) (n:=3*k+3) (by omega) (by omega)
  have m : M (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = some (twoT k) := by
    unfold M
    rw [q,Option.map_some,twoT,← completed_blocks]
    simp only [List.append_assoc]; rfl
  have sp : rawT (k+1) = rawT k++[sR (3*k+3)]++[kR (3*k+3)]++[rR (3*k+3)] := by simp [rawT]
  have d : Raw.case (rawT (k+1)) = .del := by
    rw [sp]
    exact case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
  have n1 : next (rawT (k+1)) = rawT k++[sR (3*k+3)]++[kR (3*k+3)] := by
    simp only [next,rawStep,d]; rw [sp,List.dropLast_concat]; rfl
  refine ⟨quiet_of (.inr d),?_,?_⟩
  · rw [n1]; exact quiet_of (.inl c)
  · rw [n1]; exact next_M c m
theorem comT_down (k : ℕ) : Reaches (comT (k+1)) (twoT k) := by
  have l := comT_len k
  have b := comT_base k
  have st := (twoT_ready k).2.1
  obtain ⟨c,q⟩ := case_kR (P:=comT k) (n:=4*k+3) (by omega) (by omega)
  have m : M (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = some (twoT k) := by
    unfold M
    rw [q,Option.map_some]
    rw [show comT k++[sR (4*k+3)]++[sR (4*k+3+1)] = twoT k by simp [twoT]]
    exact congrArg some (completed_id st)
  have a1 : Raw.case (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) = .del :=
    case_aR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
  have b1 : Raw.case (comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)]) = .del := case_bR (by omega) (by omega)
  have sp : comT (k+1) = comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)] := by simp [comT]
  have w1 : Reaches (comT (k+1)) (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) := .call ⟨0,by
    rw [sp,call_del b1,List.dropLast_concat]; simp⟩
  have w2 : Reaches (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) (comT k++[sR (4*k+3)]++[kR (4*k+3)]) := .call ⟨0,by rw [call_del a1,List.dropLast_concat]⟩
  have w3 : Reaches (comT k++[sR (4*k+3)]++[kR (4*k+3)]) (twoT k) := .call ⟨0,call_M c m⟩
  exact (w1.trans w2).trans w3
theorem comT_pre (j : ℕ) : ∀ k, j ≤ k → comT j <+: comT k
  | k,h => by
    rcases h.eq_or_lt with rfl|h
    · exact List.prefix_rfl
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    exact (comT_pre j k (by omega)).trans (List.prefix_append ..)
theorem quiet_reaches (q : quiet P = true) : Reaches P (next P) := .call ⟨0,quiet_step q⟩
theorem rawT_down (k : ℕ) : Reaches (rawT (k+1)) (twoT k) := by
  obtain ⟨q1,q2,e⟩ := rawT_two_steps k
  exact e ▸ (quiet_reaches q1).trans (quiet_reaches q2)
theorem rawT_tame (k : ℕ) : Tame (rawT (k+1)) := by
  obtain ⟨q1,q2,e⟩ := rawT_two_steps k
  have go : ∀ {P : Pat}, quiet P = true → Tame (next P) → Tame P := fun {P} q t => (tame_drop (quiet_step q) (fun i R h => (quiet_only q h).2) (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide)).mpr t
  exact go q1 (go q2 (e ▸ stable_tame (twoT_ready k).1 (twoT_ready k).2.1))
/-- **The law holds at the six-row root of known rank where the scan is wrong.** Two calls take the shorter child to `twoT j`, and that tape is below the longer child. -/
theorem limR_law : Law limR := law_limit limR_call (fun m => by
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ))); rw [hq]; exact rawT_tame q) fun m n l => by
  have lt : 2^(m+1) < 2^(n+1) := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ)))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (n+1) (two_ne_zero (α:=ℕ)))
  rw [hj,hk] at lt ⊢
  obtain ⟨q1,q2,e⟩ := rawT_two_steps j
  obtain ⟨f,h⟩ := sameB_quiet q2 (k:=0) (W:=twoT j) (by rw [e]; exact sameB_refl 0)
  obtain ⟨f,h⟩ := sameB_quiet q1 h
  obtain ⟨v,s,r⟩ := twoT_ready k
  have p : comT (j+1) <+: twoT k := (comT_pre (j+1) k (by omega)).trans (List.prefix_append ..)
  have w := reach_prefix v s r p (by rw [comT_len]; omega)
  obtain ⟨z,h⟩ := hit_intro (((rawT_down k).trans w).trans (comT_down j)) h
  exact ⟨z,.inl h⟩
/-- **Canonical names at that root**, for all ordinals below its rank `ω`, from the new comparison; the scan is not right there (`limR_not_fit`). -/
theorem limR_exact : ∃ cmp : ℕ → ℕ → Bool, Right limR cmp ∧ (∀ b : O, (∃! n, goodBy limR cmp n = true ∧ names limR n b) ↔ b < ω) ∧ ¬ Right limR (earlierAt limR) :=
  ⟨_,(limR_law.answers limR_valid ⟨_,limR_rank⟩).right limR_valid ⟨_,limR_rank⟩,fun _ => limR_law.exact limR_valid limR_rank,fun h => limR_not_fit (fit_right.mpr h)⟩
