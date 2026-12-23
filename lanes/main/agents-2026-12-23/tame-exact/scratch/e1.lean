/-! ## Children without limit tapes: the law always holds -/

/-- No limit tape is reached. Such a tape has one cursor and, if ranked, a finite rank. -/
def NoLim (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q ≠ .limit
theorem NoLim.reach (h : NoLim P) (w : Reaches P Q) : NoLim Q := fun T u => h T (w.trans u)
theorem NoLim.tame (h : NoLim P) : Tame P := fun Q w c => absurd c (h Q w)
theorem zero_base (v : Valid P) (c : Raw.case P = .zero) : P = base := (v.starts.eq_of_length (by rw [zero_two c]; rfl)).symm
theorem zero_rank (c : Raw.case P = .zero) (r : HasRankRaw P a) : a = 0 := hasRankRaw_unique r (.zero c)
/-- **Equal ranks have a certificate** between tapes without limit tapes below them. -/
theorem same_cert (vP : Valid P) (rP : HasRankRaw P a) : ∀ {Q : Pat} {a : O}, NoLim P → HasRankRaw P a → Valid Q → NoLim Q → HasRankRaw Q a → ∃ f, sameB f P Q = true := by
  have h := (ranked_iff_acc vP).mp ⟨_,rP⟩
  clear rP
  induction h with
  | intro P _ ihP =>
    intro Q a nP rP vQ nQ rQ
    have h := (ranked_iff_acc vQ).mp ⟨_,rQ⟩
    induction h with
    | intro Q _ ihQ =>
      by_cases e : P = Q
      · exact ⟨0,e ▸ sameB_refl 0⟩
      by_cases q : quiet P = true
      · have w := quiet_step q
        obtain ⟨f,h⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) ((quiet_rank q).mp rP) vQ nQ rQ
        exact sameB_quiet q h
      by_cases q' : quiet Q = true
      · have w := quiet_step q'
        obtain ⟨f,h⟩ := ihQ _ ⟨0,w⟩ (raw_call_valid vQ w) (nQ.reach (.call ⟨0,w⟩)) ((quiet_rank q').mp rQ)
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_pos q']; exact h⟩
      have two : ∀ {T : Pat}, NoLim T → ¬ quiet T = true → Raw.case T = .zero ∨ Raw.case T = .successor := fun {T} n q => by
        cases c : Raw.case T with
        | zero => exact .inl rfl
        | successor => exact .inr rfl
        | limit => exact absurd c (n T (.refl _))
        | M => exact absurd (quiet_of (.inl c)) q
        | del => exact absurd (quiet_of (.inr c)) q
      rcases two nP q with c|c <;> rcases two nQ q' with c'|c'
      · exact absurd ((zero_base vP c).trans (zero_base vQ c').symm) e
      · obtain ⟨b,_,h⟩ := succ_rank c' rQ
        rw [zero_rank c rP] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,_,h⟩ := succ_rank c rP
        rw [zero_rank c' rQ] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,rb,h⟩ := succ_rank c rP
        obtain ⟨b',rb',h'⟩ := succ_rank c' rQ
        obtain rfl : b = b' := by simpa using h.symm.trans h'
        have w : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
        have w' : rawStep Q 0 = some Q.dropLast := by simp [rawStep,c']
        obtain ⟨f,hf⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) rb (raw_call_valid vQ w') (nQ.reach (.call ⟨0,w'⟩)) rb'
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_neg q',if_pos ⟨c,c'⟩]; exact hf⟩
/-- A ranked tape reaches the base. -/
theorem to_base (v : Valid P) (r : Ranked P) : Reaches P base := by
  have h := (ranked_iff_acc v).mp r
  clear r
  induction h with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [zero_base v c]; exact .refl _
    · obtain ⟨Q,e,_⟩ := required_valid_call v (i:=0) (by cases d : Raw.case P <;> simp_all [CheckedRawCallOrder.needs])
      exact (Reaches.call ⟨0,e⟩).trans (ih Q ⟨0,e⟩ (raw_call_valid v e))
/-- The tape with the smaller rank has a certificate below the other. -/
theorem noLim_hit (vA : Valid A) (vB : Valid B) (nA : NoLim A) (nB : NoLim B) (rA : HasRankRaw A a) (rB : HasRankRaw B b) (le : a ≤ b) : ∃ z, hitB A B z = true := by
  have key : ∃ W, Reaches B W ∧ HasRankRaw W a := by
    rcases le.eq_or_lt with rfl|l
    · exact ⟨B,.refl _,rB⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨c,rfl⟩|lim
    · exact ⟨base,to_base vB ⟨_,rB⟩,.zero rfl⟩
    · obtain ⟨xs,W,w,cW,rW⟩ := exists_name rB ((Order.lt_succ c).trans l)
      exact ⟨W,walk_reaches w,.succ cW rW⟩
    · exfalso
      have fin : ∀ {P : Pat} {a : O}, HasRankRaw P a → NoLim P → a < ω := fun {P a} r => by
        induction r with
        | zero _ => exact fun _ => omega0_pos
        | trans c m _ ih => exact fun n => ih (n.reach (.call ⟨0,call_M c m⟩))
        | del c _ ih => exact fun n => ih (n.reach (.call ⟨0,call_del c⟩))
        | succ c _ ih => exact fun n => isSuccLimit_omega0.succ_lt (ih (n.reach (.call ⟨0,by simp [rawStep,c]⟩)))
        | lim _ _ c _ _ _ => exact fun n => absurd c (n _ (.refl _))
      exact absurd (omega0_le_of_isSuccLimit lim) (fin rA nA).not_ge
  obtain ⟨W,w,rW⟩ := key
  obtain ⟨f,h⟩ := same_cert vA rA nA rA (reaches_valid vB w) (nB.reach w) rW
  exact hit_intro w h
/-- **The law holds at every ranked root in which no unstable limit tape has a further limit tape below it.** -/
theorem law_noLim (v : Valid P) (r : Ranked P) (h : ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i A, rawStep Q i = some A → NoLim A) : Law P := by
  intro Q w c u i j A B _ e f
  have vQ := reaches_valid v w
  have rQ := w.ranked r
  obtain ⟨a,ra⟩ := (Reaches.call ⟨i,e⟩).ranked rQ
  obtain ⟨b,rb⟩ := (Reaches.call ⟨j,f⟩).ranked rQ
  rcases le_total a b with l|l
  · exact (noLim_hit (raw_call_valid vQ e) (raw_call_valid vQ f) (h Q w c u i A e) (h Q w c u j B f) ra rb l).imp fun _ => .inl
  · exact (noLim_hit (raw_call_valid vQ f) (raw_call_valid vQ e) (h Q w c u j B f) (h Q w c u i A e) rb ra l).imp fun _ => .inr
