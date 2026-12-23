/-- The name of `stem ++ U` for a block `U` of the class. -/
def stepNameP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem++P.drop 3 then (blkP T Ss Rs A f P.length (P.drop 3)) else none

/-- One tape, with recursion depth `k`: the new blocks, then `compB`, then the last row, the splits into a
sum, and the child, each with the extended recursion. -/
def compP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,P =>
    if patternSyntax P = true then
      ((((stepNameP T Ss Rs A f P).orElse fun _ => compN T Ss Rs f (k+1) P).orElse
        fun _ => omegaNameB T (compP T Ss Rs A f k) f P).orElse
        fun _ => firstSome (sumAtB T (compP T Ss Rs A f k) f P) P.length).orElse
        fun _ => backNameB T (compP T Ss Rs A f k) f P
    else none

/-- **The extended translator.** -/
def nameP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun k => compP T Ss Rs A f k P) (f+1)

/-! ## Soundness on every tape -/

theorem compP_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (f : ℕ) :
    ∀ k {P i}, compP T Ss Rs A f k P = some i → NamesB T P i
  | 0,_,_,h => by cases h
  | k+1,P,i,h => by
    have ih := @compP_sound g hs hr ok f k
    unfold compP at h
    split at h
    swap; · cases h
    next v =>
    have v := valid_iff_syntax.mpr v
    refine ⟨v,?_⟩
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold stepNameP at h
            split at h
            next e =>
              obtain ⟨p,h',rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨x,bl,_,_,d⟩ := blkP_sound g hs hr ok _ h'
              exact ⟨x,by rw [e]; exact bl.rank,d⟩
            next => cases h
          · exact (compN_sound g hs hr f (k+1) h).2
        · unfold omegaNameB at h
          dsimp only at h
          split at h
          next c =>
            obtain ⟨e,st,d,l⟩ := c
            obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨w,x,r,t⟩ := ih p
            refine ⟨x*ω,?_,timesOmegaR_sound g t h⟩
            rw [e]
            exact omega_pointer_rank l w ((stableOK_iff w).mp st) (isolatedOK_iff.mp d) r
          next => cases h
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumAtB at h
        dsimp only at h
        split at h
        next c =>
          obtain ⟨_,e,st,d⟩ := c
          obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨w,x,r,t⟩ := ih p
          obtain ⟨w',y,r',t'⟩ := ih q
          refine ⟨x+y,?_,addR_sound g t t' h⟩
          rw [e]
          exact add_isolated w ((stableOK_iff w).mp st) w' (isolatedOK_iff.mp d) r r'
        next => cases h
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,x,r,t⟩ := ih p
      exact backR_sound g (childOf_iff.mp c) r t h

/-- **Soundness, for every tape and every budget.** -/
theorem nameP_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : nameP T Ss Rs A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨k,h⟩ := firstSome_some h
  exact compP_sound g hs hr ok f k h

/-- **Any two tapes that it names are compared by their names.** -/
theorem nameP_cmp (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (hr' : RulesOk T Rs') (ok : AtomsOk T A)
    (h : nameP T Ss Rs A f P = some i) (h' : nameP T Ss Rs' A f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE T i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameP_sound g hs hr ok h
  obtain ⟨_,_,s',e⟩ := nameP_sound g hs hr ok' h'
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec g d e

/-! ## Settling -/

theorem compP_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k P, Ev fun f => compP T Ss Rs A f k P
  | 0,_ => .const none
  | k+1,P => by
    have ih := compP_ev g hs hr ok k
    unfold compP
    refine .cond (.or (.or (.or (.or (.cond (.map (blkP_ev g hs hr ok _ _) _)) (compN_ev g hs hr ok _ _)) ?_) ?_) ?_)
    · refine .cond (.bind (ih _) fun f i e => ?_)
      obtain ⟨_,x,_,d⟩ := compP_sound g hs hr ok f k e
      exact .of (timesOmegaR_settles g d).choose_spec.1
    · refine .first (fun c => .cond (.bind (ih _) fun f i e => .bind (ih _) fun f' j e' => ?_)) _
      obtain ⟨_,x,_,d⟩ := compP_sound g hs hr ok f k e
      obtain ⟨_,y,_,d'⟩ := compP_sound g hs hr ok f' k e'
      exact .of (addR_settles g d d').choose_spec.1
    · refine .bind (.const _) fun _ Q _ => .bind (ih _) fun f i e => ?_
      obtain ⟨_,x,_,d⟩ := compP_sound g hs hr ok f k e
      exact .of (backR_settles g P d).choose_spec

/-- The program returns at every large depth. -/
def DoneP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (P : Pat) : Prop :=
  ∃ K, ∀ k, K ≤ k → Some' fun f => compP T Ss Rs A f k P

theorem DoneP.alt (v : Valid P) {K : ℕ} (h : ∀ k, K ≤ k → Some' fun f =>
    ((((stepNameP T Ss Rs A f P).orElse fun _ => compN T Ss Rs f (k+1) P).orElse
        fun _ => omegaNameB T (compP T Ss Rs A f k) f P).orElse
        fun _ => firstSome (sumAtB T (compP T Ss Rs A f k) f P) P.length).orElse
        fun _ => backNameB T (compP T Ss Rs A f k) f P) : DoneP T Ss Rs A P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨N,h⟩ := h k (by omega)
  refine ⟨N,fun f hf => ?_⟩
  show (compP T Ss Rs A f (k+1) P).isSome = true
  unfold compP
  rw [if_pos (valid_iff_syntax.mp v)]
  exact h f hf

theorem DoneP.settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (h : DoneP T Ss Rs A P) :
    ∃ K, ∀ k, K ≤ k → ∃ i x, Settles (fun f => compP T Ss Rs A f k P) i ∧ denotesE T i x := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun k l => ?_⟩
  obtain ⟨i,s⟩ := (compP_ev g hs hr ok k P).settle (h k l)
  obtain ⟨_,x,_,d⟩ := compP_sound g hs hr ok _ k (s.choose_spec _ le_rfl)
  exact ⟨i,x,s,d⟩

theorem DoneP.old (v : Valid P) (h : DoneN T Ss Rs P) : DoneP T Ss Rs A P := by
  obtain ⟨K,h⟩ := h
  refine .alt v (K:=K) fun k l => ?_
  obtain ⟨N,h⟩ := h (k+1) (by omega)
  exact ⟨N,fun f hf => orElse_left (orElse_left (orElse_left (orElse_right (h f hf))))⟩

theorem DoneP.block (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (p : BlkP T Ss Rs A U x) :
    DoneP T Ss Rs A (stem++U) := by
  obtain ⟨N,h⟩ := p.hit g hs hr ok (stem++U).length (by rw [List.length_append]; omega)
  refine .alt (p.ok g hs).1.root.valid (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left ?_)))⟩
  obtain ⟨q,e,_⟩ := h f hf
  dsimp only at e
  unfold stepNameP
  rw [show (stem++U).drop 3 = U from rfl,if_pos rfl,e]; rfl

theorem DoneP.sum (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (u : DoneP T Ss Rs A U)
    (v : DoneP T Ss Rs A (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : DoneP T Ss Rs A (inflate U D) := by
  rcases eq_or_ne D [] with rfl|dn
  · simpa [inflate,Lift] using u
  have two := vu.base_len
  rcases two.lt_or_eq with two|two
  swap
  · obtain ⟨E,e⟩ := vu.starts
    have : E = [] := by
      have := congrArg List.length e
      rw [List.length_append,show base.length = 2 from rfl] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [List.append_nil] at e
    subst e
    have e : inflate base D = base++D := by
      show base++Lift 0 D = base++D
      rw [Walk.lift_zero]
    rwa [e]
  have dp := List.length_pos_iff.mpr dn
  obtain ⟨K,u⟩ := u.settle g hs hr ok
  obtain ⟨M,v⟩ := v.settle g hs hr ok
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k l => ?_
  obtain ⟨i,x,su,du⟩ := u k (by omega)
  obtain ⟨j,y,sv,dv⟩ := v k (by omega)
  obtain ⟨m,sm,_⟩ := addR_settles g du dv
  obtain ⟨N,h⟩ := su.bind (q:=fun f i => (compP T Ss Rs A f k (base++D)).bind fun j => addR T f i j)
    (sv.bind (q:=fun f j => addR T f i j) sm)
  refine ⟨N,fun f hf => orElse_left (orElse_right ?_)⟩
  have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length = U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
    rw [inflate,List.drop_left]; exact unLift_lift _ _
  unfold sumAtB
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  have w := h f hf
  dsimp only at w
  rw [w]; rfl

theorem DoneP.times (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (v : DoneP T Ss Rs A (base++D)) (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0 < D.length) : DoneP T Ss Rs A (omegaPointer D) := by
  obtain ⟨M,v⟩ := v.settle g hs hr ok
  refine .alt (omega_valid vd l) (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := v k hk
  obtain ⟨m,sm,_⟩ := timesOmegaR_settles g dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => timesOmegaR T f j) sm
  refine ⟨N,fun f hf => orElse_left (orElse_left (orElse_right ?_))⟩
  have e : (omegaPointer D).dropLast.drop 2 = D := by
    unfold omegaPointer
    rw [List.dropLast_concat]
    rfl
  unfold omegaNameB
  dsimp only
  rw [e,if_pos ⟨rfl,(stableOK_iff vd).mpr s,isolatedOK_iff.mpr d,l⟩]
  have w := h f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

theorem DoneP.back (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (q : DoneP T Ss Rs A Q)
    (v : Valid P) (w : Unary P Q) : DoneP T Ss Rs A P := by
  obtain ⟨M,q⟩ := q.settle g hs hr ok
  refine .alt v (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := q k hk
  obtain ⟨m,sm⟩ := backR_settles g P dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => backR T f P j) sm
  refine ⟨N,fun f hf => orElse_right ?_⟩
  unfold backNameB
  rw [childOf_iff.mpr w,Option.bind_some]
  have w := h f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

/-! ## The class -/

/-- **The extended composite inputs over `T`**: the old class, the tapes `stem ++ U` for blocks of `BlkP`,
closed under sums, ω-pointers and unary calls backwards. -/
inductive CompositeP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) : Pat → Prop
  | old {P : Pat} (c : CompositeN T Ss Rs P) : CompositeP T Ss Rs A P
  | block {b : Bool} {U : Pat} {x : O} (p : BlkP T Ss Rs A U x) : CompositeP T Ss Rs A (stem++U)
  | add {U D : Pat} (u : CompositeP T Ss Rs A U) (v : CompositeP T Ss Rs A (base++D))
      (s : Stable U) (h : Isolated D) : CompositeP T Ss Rs A (inflate U D)
  | times {D : Pat} (u : CompositeP T Ss Rs A (base++D)) (s : Stable (base++D))
      (h : Isolated D) (l : 0 < D.length) : CompositeP T Ss Rs A (omegaPointer D)
  | back {P Q : Pat} (q : CompositeP T Ss Rs A Q) (v : Valid P) (w : Unary P Q) : CompositeP T Ss Rs A P

theorem CompositeP.valid (g : Jumps T F) (hs : Supported Ss) (h : CompositeP T Ss Rs A P) : Valid P := by
  induction h with
  | old c => exact c.valid g hs
  | block p => exact (p.ok g hs).1.root.valid
  | add _ _ _ _ p q => exact inflate_valid p q
  | times _ _ _ l p => exact omega_valid p l
  | back _ v _ _ => exact v

theorem CompositeP.done (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : CompositeP T Ss Rs A P) : DoneP T Ss Rs A P := by
  induction h with
  | old c => exact .old (c.valid g hs) (c.done g hs hr ok)
  | block p => exact .block g hs hr ok p
  | add u v s h p q => exact p.sum g hs hr ok q (u.valid g hs) (v.valid g hs) s h
  | times u s h l p => exact p.times g hs hr ok (u.valid g hs) s h l
  | back _ v w p => exact p.back g hs hr ok v w

/-- **All large budgets give the same name on the whole class.** -/
theorem nameP_settles (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : CompositeP T Ss Rs A P) :
    ∃ i x, Settles (fun f => nameP T Ss Rs A f P) i ∧ HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨K,d⟩ := h.done g hs hr ok
  obtain ⟨i,s⟩ := (Ev.first (fun k => compP_ev g hs hr ok k P) (K+1)).settle (by
    obtain ⟨N,d⟩ := d K le_rfl
    exact ⟨N,fun f hf => firstSome_hits (c:=K) (d f hf) (Nat.lt_succ_self K)⟩)
  obtain ⟨N,s⟩ := s
  have t : ∀ f, max N K ≤ f → nameP T Ss Rs A f P = some i := fun f hf =>
    firstSome_stable (by omega) (s f (by omega))
  obtain ⟨_,x,r,q⟩ := nameP_sound g hs hr ok (t _ le_rfl)
  exact ⟨i,x,⟨_,t⟩,r,q⟩

