import LogicUnity.CrossRepo.RoadCrossRootBasesTable
/-!
# The translator with products and powers of any two named blocks

`BlkP` contains the blocks of `BlkN`, and is closed under all products and powers U·V and U^V of parts whose
ranks lie in the closure `Cl A` of a table of epsilon numbers. The names come from `opR`. `nameP` extends `nameN`.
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
variable {S T : ℕ → Pat} {F G : O → O} {Ss : List (ℕ → Pat)} {Rs Rs' : List Rule} {A : ℕ → Pat}
variable {U V D P Q : Pat} {x y : O} {i j : CutAddr} {n f f' k : ℕ} {b : Bool}

/-! ## The blocks -/

inductive BlkP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) : Pat → O → Prop
  | old {b : Bool} {U : Pat} {x : O} (p : BlkN T Ss Rs b U x) : BlkP T Ss Rs A U x
  | mul {U V : Pat} {x y : O} (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
      BlkP T Ss Rs A (product U V) (x*y)
  | pow {U V : Pat} {x y : O} (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
      BlkP T Ss Rs A (layer 1 U V) (x^y)

theorem BlkP.ok (g : Jumps T F) (hs : Supported Ss) (h : BlkP T Ss Rs A U x) : Block U x ∧ 0 < U.length := by
  induction h with
  | old p => exact ⟨(p.ok g hs).1,(p.ok g hs).2.1⟩
  | mul _ _ _ _ p q =>
    exact ⟨p.1.mul q.1,by rw [←layer_mul,Calc.layer_len]; omega⟩
  | pow _ _ _ _ p q => exact ⟨p.1.opow q.1 p.2,by rw [Calc.layer_len]; omega⟩

/-- The closure of a table contains products and powers. -/
theorem cl_op (ok : AtomsOk T A) (o : Op) (hx : Cl A x) (hy : Cl A y) : Cl A (o.ord x y) := by
  obtain ⟨S,p⟩ := cl_finite ok hx
  obtain ⟨S',q⟩ := cl_finite ok hy
  obtain ⟨L,r,s⟩ := list_exists ok (S++S')
  haveI : Fact (StrictMono (indAt ok L)) := ⟨indAt_mono ok r⟩
  obtain ⟨t,nt,vt⟩ := p L fun k m => s k (List.mem_append_left _ m)
  obtain ⟨u,nu,vu⟩ := q L fun k m => s k (List.mem_append_right _ m)
  have w := (o.on_spec nt nu).2
  rw [vt,vu] at w
  exact w ▸ val_cl ok L _

/-- The split of `U` at `c` into a product (`p = 0`) or a power (`p = 1`). -/
def opAt (T : ℕ → Pat) (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f p : ℕ) (o : Op) (U : Pat) (c : ℕ) :
    Option CutAddr :=
  if (0 < c ∧ c < U.length) ∧ U = layer p (U.take c) (unlayer p c (U.drop c)) then
    (rec (U.take c)).bind fun i => (rec (unlayer p c (U.drop c))).bind fun j => opR T A o f i j
  else none

/-- **The name of a block of the class.** -/
def blkP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,U =>
    (((blkN T Ss Rs f (k+1) U).map (·.2)).orElse
      fun _ => firstSome (opAt T A (blkP T Ss Rs A f k) f 0 .mul U) U.length).orElse
      fun _ => firstSome (opAt T A (blkP T Ss Rs A f k) f 1 .pow U) U.length

theorem opAt_sound (g : Jumps T F) (ok : AtomsOk T A) {rec : Pat → Option CutAddr}
    (ih : ∀ {V i}, rec V = some i → ∃ x, Block V x ∧ 0 < V.length ∧ denotesE T i x) {p : ℕ} {o : Op}
    (hp : ∀ {V W : Pat} {x y : O}, Block V x → 0 < V.length → Block W y → Block (layer p V W) (o.ord x y))
    (h : opAt T A rec f p o U n = some i) : ∃ x, Block U x ∧ 0 < U.length ∧ denotesE T i x := by
  unfold opAt at h
  split at h
  swap; · cases h
  next c =>
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,bu,lu,d⟩ := ih ha
  obtain ⟨y,bv,_,e⟩ := ih hb
  exact ⟨_,by rw [c.2]; exact hp bu lu bv,by omega,opR_sound ok g d e h⟩

theorem mul_rule {V W : Pat} {x y : O} (p : Block V x) (_ : 0 < V.length) (q : Block W y) :
    Block (layer 0 V W) (Op.mul.ord x y) := by rw [layer_mul]; exact p.mul q

theorem pow_rule {V W : Pat} {x y : O} (p : Block V x) (l : 0 < V.length) (q : Block W y) :
    Block (layer 1 V W) (Op.pow.ord x y) := p.opow q l

theorem blkP_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k {U i}, blkP T Ss Rs A f k U = some i → ∃ x, Block U x ∧ 0 < U.length ∧ denotesE T i x
  | 0,_,_,h => by cases h
  | k+1,U,i,h => by
    have ih := @blkP_sound g hs hr ok k
    unfold blkP at h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · obtain ⟨p,h',rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨x,a,b,_,d⟩ := blkN_sound g hs hr _ h'
        exact ⟨x,a,b,d⟩
      · obtain ⟨n,h⟩ := firstSome_some h
        exact opAt_sound g ok ih mul_rule h
    · obtain ⟨n,h⟩ := firstSome_some h
      exact opAt_sound g ok ih pow_rule h

theorem opR_ev (g : Jumps T F) (ok : AtomsOk T A) (o : Op) {i j : CutAddr} (d : denotesE T i x)
    (e : denotesE T j y) : Ev fun f => opR T A o f i j := by
  by_cases h : ∃ f k, opR T A o f i j = some k
  · obtain ⟨f,k,h⟩ := h
    obtain ⟨a,b⟩ := opR_only ok g d e h
    exact .of (opR_settles ok g o d e a b).choose_spec.1
  · refine ⟨0,none,fun f _ => ?_⟩
    exact Option.eq_none_iff_forall_ne_some.mpr fun k q => h ⟨f,k,q⟩

theorem blkP_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k U, Ev fun f => blkP T Ss Rs A f k U
  | 0,_ => .const none
  | k+1,U => by
    have ih := blkP_ev g hs hr ok k
    have ab (p : ℕ) (o : Op) (c : ℕ) : Ev fun f => opAt T A (blkP T Ss Rs A f k) f p o U c := by
      refine .cond (.bind (ih _) fun f i a => .bind (ih _) fun f' j b => ?_)
      obtain ⟨_,_,_,d⟩ := blkP_sound g hs hr ok k a
      obtain ⟨_,_,_,e⟩ := blkP_sound g hs hr ok k b
      exact opR_ev g ok o d e
    unfold blkP
    exact .or (.or (.map (blkN_ev g hs hr _ _) _) (.first (ab 0 _) _)) (.first (ab 1 _) _)

theorem some_settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (bl : Block U x) (h : Some' fun f => blkP T Ss Rs A f k U) :
    ∃ i, Settles (fun f => blkP T Ss Rs A f k U) i ∧ denotesE T i x := by
  obtain ⟨i,s⟩ := (blkP_ev g hs hr ok k U).settle h
  obtain ⟨_,b,_,d⟩ := blkP_sound g hs hr ok k (s.choose_spec _ le_rfl)
  exact ⟨i,s,hasRankRaw_unique b.rank bl.rank ▸ d⟩

theorem opAt_hit (g : Jumps T F) (ok : AtomsOk T A) (o : Op) {p : ℕ} {rec : ℕ → Pat → Option CutAddr}
    (lu : 0 < U.length) (lv : 0 < V.length)
    (a : ∃ i, Settles (fun f => rec f U) i ∧ denotesE T i x) (b : ∃ i, Settles (fun f => rec f V) i ∧ denotesE T i y)
    (hx : Cl A x) (hy : Cl A y) :
    Some' fun f => firstSome (opAt T A (rec f) f p o (layer p U V)) (layer p U V).length := by
  obtain ⟨i,⟨N,a⟩,d⟩ := a
  obtain ⟨j,⟨M,b⟩,e⟩ := b
  obtain ⟨k,⟨K,c⟩,_⟩ := opR_settles ok g o d e hx hy
  have len := Tm.lay_len p U V
  obtain ⟨tk,dr⟩ := lay_parts p U V
  refine ⟨max N (max M K),fun f hf => firstSome_hits (c:=U.length) ?_ (by omega)⟩
  have a := a f (by omega)
  have b := b f (by omega)
  have c := c f (by omega)
  dsimp only at a b c
  unfold opAt
  rw [tk,dr,if_pos ⟨⟨lu,by omega⟩,rfl⟩,a,Option.bind_some,b,Option.bind_some,c]; rfl

theorem BlkP.hit (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : BlkP T Ss Rs A U x) : ∀ k, U.length ≤ k → Some' fun f => blkP T Ss Rs A f k U := by
  induction h with
  | @old b U x p =>
    have l := (p.ok g hs).2.1
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := p.hit g hs hr (k+1) hk
    refine ⟨N,fun f hf => orElse_left (orElse_left ?_)⟩
    obtain ⟨q,e,_⟩ := h f hf
    dsimp only at e
    rw [e]; rfl
  | @mul U V x y p q hx hy ih jh =>
    obtain ⟨bu,lu⟩ := p.ok g hs
    obtain ⟨bv,lv⟩ := q.ok g hs
    rw [←layer_mul]
    have len := Tm.lay_len 0 U V
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := opAt_hit g ok .mul (p:=0) lu lv (some_settle g hs hr ok bu (ih k (by omega)))
      (some_settle g hs hr ok bv (jh k (by omega))) hx hy
    exact ⟨N,fun f hf => orElse_left (orElse_right (h f hf))⟩
  | @pow U V x y p q hx hy ih jh =>
    obtain ⟨bu,lu⟩ := p.ok g hs
    obtain ⟨bv,lv⟩ := q.ok g hs
    have len := Tm.lay_len 1 U V
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := opAt_hit g ok .pow (p:=1) lu lv (some_settle g hs hr ok bu (ih k (by omega)))
      (some_settle g hs hr ok bv (jh k (by omega))) hx hy
    exact ⟨N,fun f hf => orElse_right (h f hf)⟩

/-! ## The translator -/

/-- The name of `stem ++ U` for a block `U` of the class. -/
def stepNameP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem++P.drop 3 then (blkP T Ss Rs A f P.length (P.drop 3)) else none

/-- One tape, with recursion depth `k`: the new blocks, then `compN`, then the last row, the splits into a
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
              obtain ⟨x,bl,_,d⟩ := blkP_sound g hs hr ok _ h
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
    {A' : ℕ → Pat} (ok' : AtomsOk T A')
    (h : nameP T Ss Rs A f P = some i) (h' : nameP T Ss Rs' A' f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE T i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameP_sound g hs hr ok h
  obtain ⟨_,_,s',e⟩ := nameP_sound g hs hr' ok' h'
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec g d e

/-! ## Settling -/

theorem compP_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k P, Ev fun f => compP T Ss Rs A f k P
  | 0,_ => .const none
  | k+1,P => by
    have ih := compP_ev g hs hr ok k
    unfold compP
    refine .cond (.or (.or (.or (.or (.cond (blkP_ev g hs hr ok _ _)) (compN_ev g hs hr _ _)) ?_) ?_) ?_)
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
  unfold stepNameP
  rw [show (stem++U).drop 3 = U from rfl,if_pos rfl]; exact h f hf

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
  | block {U : Pat} {x : O} (p : BlkP T Ss Rs A U x) : CompositeP T Ss Rs A (stem++U)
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
  | old c => exact .old (c.valid g hs) (c.done g hs hr)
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


/-- **Products and powers of any two blocks of the class** with ranks in the closure: settled names of x·y and
x^y, computed from the tapes. -/
theorem products_settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
    (∃ i, Settles (fun f => nameP T Ss Rs A f (stem++product U V)) i ∧
      HasRankRaw (stem++product U V) (x*y) ∧ denotesE T i (x*y)) ∧
    ∃ i, Settles (fun f => nameP T Ss Rs A f (stem++layer 1 U V)) i ∧
      HasRankRaw (stem++layer 1 U V) (x^y) ∧ denotesE T i (x^y) := by
  have go : ∀ {W : Pat} {z : O}, BlkP T Ss Rs A W z → ∃ i, Settles (fun f => nameP T Ss Rs A f (stem++W)) i ∧
      HasRankRaw (stem++W) z ∧ denotesE T i z := fun {W z} r => by
    obtain ⟨i,w,s,h,d⟩ := nameP_settles g hs hr ok (.block r)
    have e := hasRankRaw_unique h (r.ok g hs).1.rank
    exact ⟨i,s,e ▸ h,e ▸ d⟩
  exact ⟨go (.mul p q hx hy),go (.pow p q hx hy)⟩

/-! ## Which ranks of `BlkN` lie in the closure -/

/-- If the values of the rules do, at the covered points, all ranks of the class do. -/
theorem BlkN.cl (g : Jumps T F) (hs : Supported Ss) {L : List Pat} (ok : AtomsOk T (atomTab L S T))
    (st : ∀ {r G x}, r ∈ Rs → Jumps r.1 G → TableOk T G r.2 → Covers T G r.2 x →
      Cl (atomTab L S T) (nextOf G x)) (h : BlkN T Ss Rs b U x) : Cl (atomTab L S T) x := by
  have low : ∀ {U x}, Blk Ss U x → Cl (atomTab L S T) x := fun p =>
    cl_low L ((p.ok hs).2.trans (base_step.normal.strictMono (by
      exact ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)).trans_eq (eps_fix 0))))
  induction h with
  | low p _ => exact low p
  | eps p _ _ => exact low p
  | @pos n x h => exact hasRankRaw_unique (posBase_block g n).rank h.rank ▸ cl_pos g L n
  | step m s t _ c _ => exact st m s t c
  | mul _ _ _ _ q => exact q
  | pow _ _ _ _ q => exact q
  | omega _ p =>
    have w : Cl (atomTab L S T) ω := by
      have := Cl.exp (A:=atomTab L S T) (.exp .zero)
      rwa [opow_zero,opow_one] at this
    exact cl_op ok .mul p w

/-- The next value in a band is in the closure. -/
theorem cl_next (g : Jumps T F) (k : Jumps S G) (fs : Feeds S T) (L : List Pat) (h : Band F G x) :
    Cl (atomTab L S T) (nextOf G x) := by
  have c := (h.next g k.normal).covers g k fs
  obtain ⟨a,e⟩ := (next_spec k.normal x).1.2
  rw [←e] at c ⊢
  exact cl_run g k L c

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_op
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.blkP_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.products_settle
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN.cl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_next
