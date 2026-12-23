/-! ## The test is primitive recursive -/

/-- Completed already: a primitive recursive form of `stableOK`. -/
def full (P : Pat) : Bool := decide (completed P = P)
theorem full_iff (v : Valid P) : full P = true ↔ Stable P := by
  rw [full,decide_eq_true_eq]
  refine ⟨fun e => ?_,completed_id⟩
  have : Stable (completed P) := RawStableSweep.to_stable (completed_valid v) (RawStableSweep.sweep_ready P P.length v le_rfl rfl (fun j ge lt => (Nat.not_lt_of_ge ge lt).elim))
  rwa [e] at this
/-- One step of the test: 0 running, 1 yes, 2 no. -/
def tstep (s : Pat × ℕ) : Pat × ℕ :=
  if s.2 = 0 then
    if completed s.1 = s.1 then (s.1,1)
    else if Primitive.tag (Raw.case s.1) = 3 then (s.1,2)
    else if Primitive.tag (Raw.case s.1) = 0 then (s.1,1)
    else if Primitive.tag (Raw.case s.1) = 4 then (s.1,1)
    else (s.1.dropLast,0)
  else s
/-- The test on all tapes, valid or not. -/
def tameP (P : Pat) : Bool := decide ((tstep^[P.length+1] (P,0)).2 = 1)
theorem completed_pr : Primrec completed := Primitive.complete
theorem tstep_pr : Primrec tstep := by
  have f : Primrec (fun s : Pat × ℕ => s.1) := Primrec.fst
  have c := Primitive.case_pr.comp f
  have ans (n : ℕ) : Primrec (fun s : Pat × ℕ => (s.1,n)) := f.pair (Primrec.const n)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (completed_pr.comp f) f) (ans 1) (Primrec.ite (Primrec.eq.comp c (Primrec.const 3)) (ans 2)
      (Primrec.ite (Primrec.eq.comp c (Primrec.const 0)) (ans 1) (Primrec.ite (Primrec.eq.comp c (Primrec.const 4)) (ans 1) ((Primitive.init.comp f).pair (Primrec.const 0))))))
    Primrec.id
/-- **The test is primitive recursive in the tape.** -/
theorem tameP_pr : Primrec tameP :=
  (Primrec.eq.comp (Primrec.snd.comp (Primrec.nat_iterate (Primrec.succ.comp Primrec.list_length) (Primrec.id.pair (Primrec.const 0)) (tstep_pr.comp Primrec.snd).to₂)) (Primrec.const 1)).decide
theorem tstep_stop (h : l ≠ 0) : ∀ n, tstep^[n] (P,l) = (P,l)
  | 0 => rfl
  | n+1 => by rw [iterate_succ_apply,show tstep (P,l) = (P,l) by simp [tstep,h],tstep_stop h n]
theorem tame_run : ∀ n {P : Pat}, Valid P → P.length ≤ n+2 → ((tstep^[n+1] (P,0)).2 = 1 ↔ tameB n P = true)
  | n,P,v,l => by
    have one := tstep_stop (P:=P) (l:=1) (by omega) n
    have two := tstep_stop (P:=P) (l:=2) (by omega) n
    rw [iterate_succ_apply]
    by_cases s : Stable P
    · have : tameB n P = true := (tameB_spec n v l).mpr (stable_tame v s)
      rw [show tstep (P,0) = (P,1) by simp [tstep,completed_id s],one]
      exact iff_of_true rfl this
    have nc : completed P ≠ P := fun e => s ((full_iff v).mp (by rw [full,decide_eq_true_eq]; exact e))
    have sb : stableOK P = false := Bool.eq_false_iff.mpr fun h => s ((stableOK_iff v).mp h)
    have nz : Raw.case P ≠ .zero := fun c => s (case_zero_stable v c)
    have big := case_nonzero_size v nz
    obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    rw [tameB,sb,Bool.false_or]
    have next (c : Raw.case P = .del ∨ Raw.case P = .successor) : (tstep^[n+1] (tstep (P,0))).2 = 1 ↔ tameB n P.dropLast = true := by
      rw [show tstep (P,0) = (P.dropLast,0) by rcases c with c|c <;> simp [tstep,nc,c,Primitive.tag]]
      exact tame_run n (v.dropLast big) (by rw [List.length_dropLast]; omega)
    cases c : Raw.case P with
    | zero => exact absurd c nz
    | limit => rw [show tstep (P,0) = (P,2) by simp [tstep,nc,c,Primitive.tag],two]; simp
    | M => rw [show tstep (P,0) = (P,1) by simp [tstep,nc,c,Primitive.tag],one]; simp
    | del => exact next (.inl c)
    | successor => exact next (.inr c)
theorem tameP_iff (v : Valid P) : tameP P = true ↔ Tame P := by
  rw [tameP,decide_eq_true_eq,tame_run _ v (by omega),tameB_spec _ v (by omega)]
theorem tameP_eq (v : Valid P) : tameP P = tameB P.length P := by
  rw [Bool.eq_iff_iff,tameP_iff v,tameB_spec _ v (by omega)]
/-- **Everything at once**: the test, the accepted names and the scan are primitive recursive in the tape and the numbers, and for a valid ranked tape that passes, the accepted names are the ordinals below the rank. -/
theorem canonical_uniform : Primrec tameP ∧ Primrec₂ good ∧ Primrec (fun q : Pat × ℕ × ℕ => earlierAt q.1 q.2.1 q.2.2) ∧
    ∀ P a, Valid P → tameP P = true → HasRankRaw P a → Nonempty (BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop)) :=
  ⟨tameP_pr,uniform.1,uniform.2.2,fun _ _ v t r => ⟨(Tried.of v ⟨_,r⟩ ((tameP_iff v).mp t)).iso r⟩⟩
