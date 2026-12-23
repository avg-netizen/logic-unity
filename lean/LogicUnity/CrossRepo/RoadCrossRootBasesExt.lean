import LogicUnity.CrossRepo.RoadCrossRootBasesStep
/-!
# The composite translator with the block rule for `U ++ S (slot U)`

`nameN` extends `nameB` by the blocks of `BlkN`, under sums, ω-pointers and unary calls backwards. The three
theorems of `nameB` hold for it: soundness on every tape, one settled name on the class, comparison.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {S T : ℕ → Pat} {F G : O → O} {Ss : List (ℕ → Pat)} {Rs Rs' : List Rule}
variable {U D P Q : Pat} {x y : O} {i j : CutAddr} {n f f' k : ℕ} {b : Bool}

/-- The name of `stem ++ U` for a block `U` of the class. -/
def stepNameB (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (f : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem++P.drop 3 then (blkN T Ss Rs f P.length (P.drop 3)).map (·.2) else none

/-- One tape, with recursion depth `k`: the new blocks, then `compB`, then the last row, the splits into a
sum, and the child, each with the extended recursion. -/
def compN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,P =>
    if patternSyntax P = true then
      ((((stepNameB T Ss Rs f P).orElse fun _ => compB T Ss f (k+1) P).orElse
        fun _ => omegaNameB T (compN T Ss Rs f k) f P).orElse
        fun _ => firstSome (sumAtB T (compN T Ss Rs f k) f P) P.length).orElse
        fun _ => backNameB T (compN T Ss Rs f k) f P
    else none

/-- **The extended translator.** -/
def nameN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (f : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun k => compN T Ss Rs f k P) (f+1)

/-! ## Soundness on every tape -/

theorem compN_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (f : ℕ) :
    ∀ k {P i}, compN T Ss Rs f k P = some i → NamesB T P i
  | 0,_,_,h => by cases h
  | k+1,P,i,h => by
    have ih := @compN_sound g hs hr f k
    unfold compN at h
    split at h
    swap; · cases h
    next v =>
    have v := valid_iff_syntax.mpr v
    refine ⟨v,?_⟩
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold stepNameB at h
            split at h
            next e =>
              obtain ⟨p,h',rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨x,bl,_,_,d⟩ := blkN_sound g hs hr _ h'
              exact ⟨x,by rw [e]; exact bl.rank,d⟩
            next => cases h
          · exact (compB_sound g hs f (k+1) h).2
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
theorem nameN_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs)
    (h : nameN T Ss Rs f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨k,h⟩ := firstSome_some h
  exact compN_sound g hs hr f k h

/-- **Any two tapes that it names are compared by their names.** -/
theorem nameN_cmp (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (hr' : RulesOk T Rs')
    (h : nameN T Ss Rs f P = some i) (h' : nameN T Ss Rs' f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE T i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameN_sound g hs hr h
  obtain ⟨_,_,s',e⟩ := nameN_sound g hs hr' h'
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec g d e

/-! ## Settling -/

theorem compN_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) :
    ∀ k P, Ev fun f => compN T Ss Rs f k P
  | 0,_ => .const none
  | k+1,P => by
    have ih := compN_ev g hs hr k
    unfold compN
    refine .cond (.or (.or (.or (.or (.cond (.map (blkN_ev g hs hr _ _) _)) (compB_ev g hs _ _)) ?_) ?_) ?_)
    · refine .cond (.bind (ih _) fun f i e => ?_)
      obtain ⟨_,x,_,d⟩ := compN_sound g hs hr f k e
      exact .of (timesOmegaR_settles g d).choose_spec.1
    · refine .first (fun c => .cond (.bind (ih _) fun f i e => .bind (ih _) fun f' j e' => ?_)) _
      obtain ⟨_,x,_,d⟩ := compN_sound g hs hr f k e
      obtain ⟨_,y,_,d'⟩ := compN_sound g hs hr f' k e'
      exact .of (addR_settles g d d').choose_spec.1
    · refine .bind (.const _) fun _ Q _ => .bind (ih _) fun f i e => ?_
      obtain ⟨_,x,_,d⟩ := compN_sound g hs hr f k e
      exact .of (backR_settles g P d).choose_spec

/-- The program returns at every large depth. -/
def DoneN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (P : Pat) : Prop :=
  ∃ K, ∀ k, K ≤ k → Some' fun f => compN T Ss Rs f k P

theorem DoneN.alt (v : Valid P) {K : ℕ} (h : ∀ k, K ≤ k → Some' fun f =>
    ((((stepNameB T Ss Rs f P).orElse fun _ => compB T Ss f (k+1) P).orElse
        fun _ => omegaNameB T (compN T Ss Rs f k) f P).orElse
        fun _ => firstSome (sumAtB T (compN T Ss Rs f k) f P) P.length).orElse
        fun _ => backNameB T (compN T Ss Rs f k) f P) : DoneN T Ss Rs P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨N,h⟩ := h k (by omega)
  refine ⟨N,fun f hf => ?_⟩
  show (compN T Ss Rs f (k+1) P).isSome = true
  unfold compN
  rw [if_pos (valid_iff_syntax.mp v)]
  exact h f hf

theorem DoneN.settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (h : DoneN T Ss Rs P) :
    ∃ K, ∀ k, K ≤ k → ∃ i x, Settles (fun f => compN T Ss Rs f k P) i ∧ denotesE T i x := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun k l => ?_⟩
  obtain ⟨i,s⟩ := (compN_ev g hs hr k P).settle (h k l)
  obtain ⟨_,x,_,d⟩ := compN_sound g hs hr _ k (s.choose_spec _ le_rfl)
  exact ⟨i,x,s,d⟩

theorem DoneN.old (v : Valid P) (h : DoneB T Ss P) : DoneN T Ss Rs P := by
  obtain ⟨K,h⟩ := h
  refine .alt v (K:=K) fun k l => ?_
  obtain ⟨N,h⟩ := h (k+1) (by omega)
  exact ⟨N,fun f hf => orElse_left (orElse_left (orElse_left (orElse_right (h f hf))))⟩

theorem DoneN.block (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (p : BlkN T Ss Rs b U x) :
    DoneN T Ss Rs (stem++U) := by
  obtain ⟨N,h⟩ := p.hit g hs hr (stem++U).length (by rw [List.length_append]; omega)
  refine .alt (p.ok g hs).1.root.valid (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left ?_)))⟩
  obtain ⟨q,e,_⟩ := h f hf
  dsimp only at e
  unfold stepNameB
  rw [show (stem++U).drop 3 = U from rfl,if_pos rfl,e]; rfl

theorem DoneN.sum (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (u : DoneN T Ss Rs U)
    (v : DoneN T Ss Rs (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : DoneN T Ss Rs (inflate U D) := by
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
  obtain ⟨K,u⟩ := u.settle g hs hr
  obtain ⟨M,v⟩ := v.settle g hs hr
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k l => ?_
  obtain ⟨i,x,su,du⟩ := u k (by omega)
  obtain ⟨j,y,sv,dv⟩ := v k (by omega)
  obtain ⟨m,sm,_⟩ := addR_settles g du dv
  obtain ⟨N,h⟩ := su.bind (q:=fun f i => (compN T Ss Rs f k (base++D)).bind fun j => addR T f i j)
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

theorem DoneN.times (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs)
    (v : DoneN T Ss Rs (base++D)) (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0 < D.length) : DoneN T Ss Rs (omegaPointer D) := by
  obtain ⟨M,v⟩ := v.settle g hs hr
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

theorem DoneN.back (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (q : DoneN T Ss Rs Q)
    (v : Valid P) (w : Unary P Q) : DoneN T Ss Rs P := by
  obtain ⟨M,q⟩ := q.settle g hs hr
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

/-- **The extended composite inputs over `T`**: the old class, the tapes `stem ++ U` for blocks of `BlkN`,
closed under sums, ω-pointers and unary calls backwards. -/
inductive CompositeN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) : Pat → Prop
  | old {P : Pat} (c : CompositeAt T Ss P) : CompositeN T Ss Rs P
  | block {b : Bool} {U : Pat} {x : O} (p : BlkN T Ss Rs b U x) : CompositeN T Ss Rs (stem++U)
  | add {U D : Pat} (u : CompositeN T Ss Rs U) (v : CompositeN T Ss Rs (base++D))
      (s : Stable U) (h : Isolated D) : CompositeN T Ss Rs (inflate U D)
  | times {D : Pat} (u : CompositeN T Ss Rs (base++D)) (s : Stable (base++D))
      (h : Isolated D) (l : 0 < D.length) : CompositeN T Ss Rs (omegaPointer D)
  | back {P Q : Pat} (q : CompositeN T Ss Rs Q) (v : Valid P) (w : Unary P Q) : CompositeN T Ss Rs P

theorem CompositeN.valid (g : Jumps T F) (hs : Supported Ss) (h : CompositeN T Ss Rs P) : Valid P := by
  induction h with
  | old c => exact c.valid g hs
  | block p => exact (p.ok g hs).1.root.valid
  | add _ _ _ _ p q => exact inflate_valid p q
  | times _ _ _ l p => exact omega_valid p l
  | back _ v _ _ => exact v

theorem CompositeN.done (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs)
    (h : CompositeN T Ss Rs P) : DoneN T Ss Rs P := by
  induction h with
  | old c => exact .old (c.valid g hs) (c.done g hs)
  | block p => exact .block g hs hr p
  | add u v s h p q => exact p.sum g hs hr q (u.valid g hs) (v.valid g hs) s h
  | times u s h l p => exact p.times g hs hr (u.valid g hs) s h l
  | back _ v w p => exact p.back g hs hr v w

/-- **All large budgets give the same name on the whole class.** -/
theorem nameN_settles (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs)
    (h : CompositeN T Ss Rs P) :
    ∃ i x, Settles (fun f => nameN T Ss Rs f P) i ∧ HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨K,d⟩ := h.done g hs hr
  obtain ⟨i,s⟩ := (Ev.first (fun k => compN_ev g hs hr k P) (K+1)).settle (by
    obtain ⟨N,d⟩ := d K le_rfl
    exact ⟨N,fun f hf => firstSome_hits (c:=K) (d f hf) (Nat.lt_succ_self K)⟩)
  obtain ⟨N,s⟩ := s
  have t : ∀ f, max N K ≤ f → nameN T Ss Rs f P = some i := fun f hf =>
    firstSome_stable (by omega) (s f (by omega))
  obtain ⟨_,x,r,q⟩ := nameN_sound g hs hr (t _ le_rfl)
  exact ⟨i,x,⟨_,t⟩,r,q⟩

/-- **The block rule.** A settled name of `nextOf G x` for `stem ++ U ++ S (slot U)`, for every marked
block `U` of the class whose rank `x` the table of the rule covers. -/
theorem step_settles (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) {r : Rule} (m : r ∈ Rs)
    (s : Jumps r.1 G) (t : TableOk T G r.2) (p : BlkN T Ss Rs true U x) (c : Covers T G r.2 x) :
    ∃ i, Settles (fun f => nameN T Ss Rs f (stem++(U++r.1 (slot U)))) i ∧
      HasRankRaw (stem++(U++r.1 (slot U))) (nextOf G x) ∧ denotesE T i (nextOf G x) := by
  have q : BlkN T Ss Rs true (U++r.1 (slot U)) (nextOf G x) := .step m s t p c
  obtain ⟨i,y,w,h,d⟩ := nameN_settles g hs hr (.block q)
  have e := hasRankRaw_unique h (q.ok g hs).1.rank
  exact ⟨i,w,e ▸ h,e ▸ d⟩

/-! ## The rules that need no data

`(T, stdTab T T)` for every base, and `(S, stdTab S T)` for a base with `Feeds S T`, for example
`T = upgrade S`. Below the first value one fixed name is the data. -/

/-- The rules of `T` itself: one name `a` for `F 0`, then the standard table. -/
def ownRule (T : ℕ → Pat) (a : CutAddr) : Rule := (T,bothTab (firstTab T fun _ => some a) (stdTab T T))

theorem ownRule_ok (g : Jumps T F) {a : CutAddr} (d : denotesE T a (F 0)) :
    TableOk T F (ownRule T a).2 :=
  bothTab_ok (firstTab_ok g g (fun h => Option.some.inj h ▸ d) fun {_ _ _} _ h => h) (stdTab_ok g g)

theorem ownRules_ok (g : Jumps T F) {a : CutAddr} (d : denotesE T a (F 0)) :
    RulesOk T [ownRule T a] := fun r m => by
  rw [List.mem_singleton.mp m]; exact ⟨F,g,ownRule_ok g d⟩

theorem ownRule_covers (g : Jumps T F) {a : CutAddr} (h : x < F 0 ∨ Band F F x) :
    Covers T F (ownRule T a).2 x := by
  rcases h with h|h
  · exact (firstTab_covers g g (a:=fun _ => some a) ⟨0,a,rfl⟩ (fun _ h => h) h).left _
  · exact (h.covers g g (feeds_self T)).right _

/-- **At every supported base**: a fixed name `a` of `F 0` exists, and with it every tape
`stem ++ U ++ T (slot U)` gets a settled name of `nextOf F x`, for the marked blocks `U` of rank `x` below
`F 0` or in a band. -/
theorem own_step (g : Jumps T F) (hs : Supported Ss) : ∃ a, denotesE T a (F 0) ∧
    RulesOk T [ownRule T a] ∧ ∀ {U x}, BlkN T Ss [ownRule T a] true U x → (x < F 0 ∨ Band F F x) →
    ∃ i, Settles (fun f => nameN T Ss [ownRule T a] f (stem++(U++T (slot U)))) i ∧
      HasRankRaw (stem++(U++T (slot U))) (nextOf F x) ∧ denotesE T i (nextOf F x) := by
  have h0 : F 0 < height F := by
    have h := height_fixes g 0
    change F (height F) = height F at h
    have p : 0 < height F := (g.eps.pos _).trans_eq h
    exact (g.normal.strictMono p).trans_eq h
  obtain ⟨a,d⟩ := (named_iff g).mpr h0
  refine ⟨a,d,ownRules_ok g d,fun {U x} p c => ?_⟩
  exact step_settles g hs (ownRules_ok g d) (r:=ownRule T a) List.mem_cons_self g (ownRule_ok g d) p
    (ownRule_covers g c)

/-- **At a derived base** the first interval holds for every assembled block with an epsilon rank: the
value is always `deriv F 0`, one fixed name. -/
theorem derived_step (g : Jumps T F) (hs : Supported Ss) : ∃ a, denotesE (upgrade T) a (deriv F 0) ∧
    ∀ {U x}, Blk Ss U x → 0 < U.length → (ω:O)^x = x →
    ∃ i, Settles (fun f => nameN (upgrade T) Ss [ownRule (upgrade T) a] f
        (stem++(U++upgrade T (slot U)))) i ∧
      HasRankRaw (stem++(U++upgrade T (slot U))) (deriv F 0) ∧
      denotesE (upgrade T) i (deriv F 0) := by
  obtain ⟨a,d,_,h⟩ := own_step g.derivative hs
  refine ⟨a,d,fun {U x} p l e => ?_⟩
  have lt : x < deriv F 0 := (p.ok hs).2.trans (deriv_beyond g 0)
  have := h (.eps p l e) (.inl lt)
  rwa [next_first g.derivative.normal lt] at this

/-- **At the epsilon base**, for every base list: over an assembled block of epsilon rank (then
`x < ε_(ω^ω)`) the step is already an assembled block, and `nameB` names it. -/
theorem eps_step (g : Jumps T F) (hs : Supported Ss) (p : Blk Ss U x) (l : 0 < U.length)
    (e : (ω:O)^x = x) : ∃ i, Settles (fun f => nameB T Ss f (stem++(U++epsStep (slot U)))) i ∧
      HasRankRaw (stem++(U++epsStep (slot U))) (nextOf (fun a => ε_ a) x) ∧
      denotesE T i (nextOf (fun a => ε_ a) x) := by
  have t : Product.advance U = U++epsStep (slot U) := by
    simp [Product.advance,closeAt,epsStep,slot_add,List.append_assoc]
  have q := p.next l
  rw [t] at q
  obtain ⟨i,y,s,h,d⟩ := nameB_settles g hs (.block q)
  have r := hasRankRaw_unique h (epsilon_jump.step (p.ok hs).1 e l).rank
  exact ⟨i,s,r ▸ h,r ▸ d⟩

/-! ## The other products and powers: existence only -/

theorem height_eps (g : Jumps T F) : (ω:O)^(height F) = height F := by
  have h := height_fixes g 0
  change F (height F) = height F at h
  have := g.eps (height F)
  rwa [h] at this

/-- The product and the power of any two blocks of the class have a name. For a new block on the left there
is no program here: it would need the name of `ω^x` from the name of `x`. -/
theorem products_named (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) {V : Pat} {c : Bool}
    (p : BlkN T Ss Rs b U x) (q : BlkN T Ss Rs c V y) :
    (HasRankRaw (stem++product U V) (x*y) ∧ ∃ i, denotesE T i (x*y)) ∧
      HasRankRaw (stem++layer 1 U V) (x^y) ∧ ∃ i, denotesE T i (x^y) := by
  have e := height_eps g
  have named {b : Bool} {U : Pat} {x : O} (p : BlkN T Ss Rs b U x) : x < height F := by
    obtain ⟨i,y,_,h,d⟩ := nameN_settles g hs hr (.block p)
    exact hasRankRaw_unique h (p.ok g hs).1.rank ▸ (named_iff g).mp ⟨i,d⟩
  have m := isPrincipal_mul_omega0_opow_opow (height F)
  rw [e,e] at m
  have k := m (named p) (named q)
  refine ⟨⟨((p.ok g hs).1.mul (q.ok g hs).1).rank,(named_iff g).mpr k⟩,
    ((p.ok g hs).1.opow (q.ok g hs).1 (p.ok g hs).2.1).rank,(named_iff g).mpr ?_⟩
  calc
    x^y ≤ ((ω:O)^x)^y := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = ω^(x*y) := (opow_mul _ _ _).symm
    _ < ω^(height F) := (opow_lt_opow_iff_right one_lt_omega0).mpr k
    _ = height F := e

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.step_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.own_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.derived_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.eps_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.products_named
