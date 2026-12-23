import LogicUnity.CrossRepo.RoadCrossRootBasesBlock
/-!
# The composite translator at every supported base
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {T : ℕ → Pat} {F : O → O} {Ss Rs : List (ℕ → Pat)}
variable {P Q U D : Pat} {x y : O} {i j : CutAddr}

theorem endpoint_evB (P : Pat) : Ev fun f => endpointE T f P := .mono fun l h => by
  obtain ⟨ms,m,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [endpointE,navT_mono l m]; rfl

theorem digits_evB (g : Jumps T F) (d : denotesE T i x) : Ev fun f => digitsOf T (i.1+1) f i := by
  obtain ⟨N,r,h⟩ := digitsOf_halts g d (below_root g d (Nat.lt_succ_self _))
  exact ⟨N,some r,h⟩

theorem pathLeaf_evB (g : Jumps T F) (U : Pat) : Ev fun f => pathLeaf T f U := by
  unfold pathLeaf
  refine .cond (.bind (endpoint_evB _) fun f i e => ?_)
  obtain ⟨_,_,x,_,d⟩ := endpointE_sound g e
  exact .bind (digits_evB g d) fun _ _ _ => .const _

theorem leafB_ev : ∀ {Ss : List (ℕ → Pat)}, Supported Ss → ∀ U, Ev fun f => leafB Ss f U
  | [],_,_ => .const none
  | S::_,s,U => by
    obtain ⟨_,g⟩ := s S List.mem_cons_self
    exact .or (pathLeaf_evB g U) (leafB_ev (fun R m => s R (List.mem_cons_of_mem _ m)) U)

theorem expo_evB {L : ℕ → Pat → Option Tm} (h : ∀ U, Ev fun f => L f U) :
    ∀ k U, Ev fun f => expo (L f) k U
  | 0,_ => .const none
  | k+1,U => by
    have ih := expo_evB h k
    unfold expo
    split; · exact .const _
    split; · exact .const _
    refine .or (.or (.or (.or (.const _) ?_) ?_) ?_) (h U)
    · exact .cond (.map (ih _) _)
    · exact .cond (.map (ih _) _)
    · exact .first (fun c => cutAt_ev ih U c) _

def pureNameB (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if RawNodeProjection.skeleton P = P then
    termName T fuel (ofNote (PointerCover.Stack.score P).1) else none

def blockNameB (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem++P.drop 3 then
    (expo (leafB Ss fuel) ((P.drop 3).length+1) (P.drop 3)).bind fun A =>
      if lowT A then termName T fuel (Tm.pow A) else none
  else none

def omegaNameB (T : ℕ → Pat) (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).bind (timesOmegaR T fuel) else none

def sumAtB (T : ℕ → Pat) (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun i => (rec (base++D)).bind fun j => addR T fuel i j else none

def backNameB (T : ℕ → Pat) (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (childOf P).bind fun Q => (rec Q).bind (backR T fuel P)

def leafNameB (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (endpointE T fuel P).orElse fun _ => (transMixedQ T fuel P).map toE

/-- One tape, with recursion depth `k`: closed forms first, then the last row, then the splits
into a sum, then the child, then the searches for a path or a Mixed term. -/
def compB (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (fuel : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,P =>
    if patternSyntax P = true then
      (((((pureNameB T fuel P).orElse fun _ => blockNameB T Ss fuel P).orElse
        fun _ => omegaNameB T (compB T Ss fuel k) fuel P).orElse
        fun _ => firstSome (sumAtB T (compB T Ss fuel k) fuel P) P.length).orElse
        fun _ => backNameB T (compB T Ss fuel k) fuel P).orElse fun _ => leafNameB T fuel P
    else none

/-- **The composite translator.** The recursion depth grows from 0 to the budget. -/
def nameB (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun k => compB T Ss fuel k P) (fuel+1)

/-! ## Soundness on every tape -/

def NamesB (T : ℕ → Pat) (P : Pat) (i : CutAddr) : Prop := Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x

theorem compB_sound (g : Jumps T F) (s : Supported Ss) (fuel : ℕ) :
    ∀ k {P i}, compB T Ss fuel k P = some i → NamesB T P i
  | 0,_,_,h => by cases h
  | k+1,P,i,h => by
    have ih := @compB_sound g s fuel k
    unfold compB at h
    split at h
    swap; · cases h
    next v =>
    have v := valid_iff_syntax.mpr v
    refine ⟨v,?_⟩
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · rcases orElse_cases h with h|h
            · unfold pureNameB at h
              split at h
              next p =>
                obtain ⟨a,b⟩ := ofNote_spec (PointerCover.Stack.score P).2
                have l := small_limit (note_small (PointerCover.Stack.score P).1)
                have := termName_sound g a (b ▸ l) h
                rw [b] at this
                exact ⟨_,PointerCover.Stack.score_exact v p,this⟩
              next => cases h
            · unfold blockNameB at h
              split at h
              next e =>
                obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
                split at h
                next l =>
                  have r := expo_reads (fun h => leafB_sound s fuel h) _ p
                  obtain ⟨a,b⟩ := pow_spec r.1
                  have rk := r.2.rank
                  rw [←e] at rk
                  refine ⟨_,rk,?_⟩
                  rw [←b]
                  exact termName_sound g a
                    (b ▸ powerLimit_omega (lowT_iff.mp l)) h
                next => cases h
              next => cases h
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
    · rcases orElse_cases h with h|h
      · obtain ⟨_,_,x,r,d⟩ := endpointE_sound g h
        exact ⟨x,r,d⟩
      · obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_,_,x,r,d,_⟩ := transMixedQ_sound g e
        exact ⟨x,r,denotesE_of d⟩

/-- **Soundness, for every tape and every budget.** -/
theorem nameB_sound (g : Jumps T F) (s : Supported Ss) {fuel : ℕ} (h : nameB T Ss fuel P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨k,h⟩ := firstSome_some h
  exact compB_sound g s fuel k h

/-- **Any two tapes that it names are compared by their names.** -/
theorem nameB_cmp (g : Jumps T F) (hs : Supported Ss) (hr : Supported Rs)
    {f f' : ℕ} (h : nameB T Ss f P = some i) (k : nameB T Rs f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE T i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameB_sound g hs h
  obtain ⟨_,_,s',e⟩ := nameB_sound g hr k
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec g d e

/-! ## Halting -/

theorem leafName_evB (T : ℕ → Pat) (P : Pat) : Ev fun f => leafNameB T f P :=
  .or (endpoint_evB P) (.map (.mono fun l h => transMixedQ_mono l h) _)

theorem termName_evB (t : Tm) : Ev fun f => termName T f t := endpoint_evB _

/-- At a fixed depth the result is constant from some budget on, for every tape. -/
theorem compB_ev (g : Jumps T F) (s : Supported Ss) : ∀ k P, Ev fun f => compB T Ss f k P
  | 0,_ => .const none
  | k+1,P => by
    have ih := compB_ev g s k
    unfold compB
    refine .cond (.or (.or (.or (.or (.or ?_ ?_) ?_) ?_) ?_) (leafName_evB T P))
    · exact .cond (termName_evB _)
    · exact .cond (.bind (expo_evB (leafB_ev s) _ _) fun _ _ _ => .cond (termName_evB _))
    · refine .cond (.bind (ih _) fun f i e => ?_)
      obtain ⟨_,x,_,d⟩ := compB_sound g s f k e
      exact .of (timesOmegaR_settles g d).choose_spec.1
    · refine .first (fun c => .cond (.bind (ih _) fun f i e => .bind (ih _) fun f' j e' => ?_)) _
      obtain ⟨_,x,_,d⟩ := compB_sound g s f k e
      obtain ⟨_,y,_,d'⟩ := compB_sound g s f' k e'
      exact .of (addR_settles g d d').choose_spec.1
    · refine .bind (.const _) fun _ Q _ => .bind (ih _) fun f i e => ?_
      obtain ⟨_,x,_,d⟩ := compB_sound g s f k e
      exact .of (backR_settles g P d).choose_spec

/-- The program returns at every large depth. -/
def DoneB (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (P : Pat) : Prop := ∃ K, ∀ k, K ≤ k → Some' fun f => compB T Ss f k P

theorem DoneB.alt (v : Valid P) {K : ℕ} (h : ∀ k, K ≤ k → Some' fun f =>
    (((((pureNameB T f P).orElse fun _ => blockNameB T Ss f P).orElse
        fun _ => omegaNameB T (compB T Ss f k) f P).orElse
        fun _ => firstSome (sumAtB T (compB T Ss f k) f P) P.length).orElse
        fun _ => backNameB T (compB T Ss f k) f P).orElse fun _ => leafNameB T f P) : DoneB T Ss P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨N,h⟩ := h k (by omega)
  refine ⟨N,fun f hf => ?_⟩
  show (compB T Ss f (k+1) P).isSome = true
  unfold compB
  rw [if_pos (valid_iff_syntax.mp v)]
  exact h f hf

theorem DoneB.leaf (v : Valid P) (h : Some' fun f => leafNameB T f P) : DoneB T Ss P :=
  .alt v (K:=0) fun _ _ => ⟨h.choose,fun f l => orElse_right (h.choose_spec f l)⟩

/-- At large depth a tape that is done settles on a name. -/
theorem DoneB.settle (g : Jumps T F) (hs : Supported Ss) (h : DoneB T Ss P) :
    ∃ K, ∀ k, K ≤ k → ∃ i x, Settles (fun f => compB T Ss f k P) i ∧ denotesE T i x := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun k l => ?_⟩
  obtain ⟨i,s⟩ := (compB_ev g hs k P).settle (h k l)
  obtain ⟨_,x,_,d⟩ := compB_sound g hs _ k (s.choose_spec _ le_rfl)
  exact ⟨i,x,s,d⟩

theorem DoneB.sum (g : Jumps T F) (hs : Supported Ss) (u : DoneB T Ss U)
    (v : DoneB T Ss (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : DoneB T Ss (inflate U D) := by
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
  obtain ⟨K,u⟩ := u.settle g hs
  obtain ⟨M,v⟩ := v.settle g hs
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k l => ?_
  obtain ⟨i,x,su,du⟩ := u k (by omega)
  obtain ⟨j,y,sv,dv⟩ := v k (by omega)
  obtain ⟨m,sm,_⟩ := addR_settles g du dv
  obtain ⟨N,h⟩ := su.bind (q:=fun f i => (compB T Ss f k (base++D)).bind fun j => addR T f i j)
    (sv.bind (q:=fun f j => addR T f i j) sm)
  refine ⟨N,fun f hf => orElse_left (orElse_left (orElse_right ?_))⟩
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

theorem DoneB.times (g : Jumps T F) (hs : Supported Ss) (v : DoneB T Ss (base++D))
    (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0 < D.length) : DoneB T Ss (omegaPointer D) := by
  obtain ⟨M,v⟩ := v.settle g hs
  refine .alt (omega_valid vd l) (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := v k hk
  obtain ⟨m,sm,_⟩ := timesOmegaR_settles g dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => timesOmegaR T f j) sm
  refine ⟨N,fun f hf => orElse_left (orElse_left (orElse_left (orElse_right ?_)))⟩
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

theorem DoneB.back (g : Jumps T F) (hs : Supported Ss) (q : DoneB T Ss Q)
    (v : Valid P) (w : Unary P Q) : DoneB T Ss P := by
  obtain ⟨M,q⟩ := q.settle g hs
  refine .alt v (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := q k hk
  obtain ⟨m,sm⟩ := backR_settles g P dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => backR T f P j) sm
  refine ⟨N,fun f hf => orElse_left (orElse_right ?_)⟩
  unfold backNameB
  rw [childOf_iff.mpr w,Option.bind_some]
  have w := h f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

theorem DoneB.pure (g : Jumps T F) (v : Valid P) (q : RawNodeProjection.Pure P) : DoneB T Ss P := by
  obtain ⟨a,b⟩ := ofNote_spec (PointerCover.Stack.score P).2
  obtain ⟨N,h⟩ := termName_halts g a
    (b ▸ small_limit (note_small (PointerCover.Stack.score P).1))
  refine .alt v (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left (orElse_left ?_))))⟩
  unfold RawNodeProjection.Pure at q
  rw [pureNameB,if_pos q]
  exact h f hf

theorem DoneB.block (g : Jumps T F) (hs : Supported Ss) (p : Blk Ss U x) : DoneB T Ss (stem++U) := by
  obtain ⟨b,l⟩ := p.ok hs
  obtain ⟨N,ex⟩ := p.ex hs
  have dr : (stem++U).drop 3 = U := rfl
  have big : Some' fun f => blockNameB T Ss f (stem++U) := by
    refine Some'.of (Ev.settle (.cond (.bind (expo_evB (leafB_ev hs) _ _) fun _ _ _ => .cond (termName_evB _)))
      ?_).choose_spec
    obtain ⟨A,s⟩ := (expo_evB (leafB_ev hs) (U.length+1) U).settle ⟨N,fun f hf => ex f hf _ (Nat.lt_succ_self _)⟩
    have r := expo_reads (fun h => leafB_sound hs _ h) _
      (s.choose_spec _ le_rfl)
    have e := hasRankRaw_unique r.2.rank b.rank
    obtain ⟨a,c⟩ := pow_spec r.1
    have low : val A < powerLimit := (right_le_opow _ one_lt_omega0).trans_lt (e ▸ l)
    obtain ⟨M,t⟩ := termName_halts g a (c ▸ e ▸ l)
    refine ⟨max s.choose M,fun f hf => ?_⟩
    dsimp only
    rw [if_pos (show stem++U = stem++(stem++U).drop 3 from rfl)]
    have w := s.choose_spec f (by omega)
    dsimp only at w
    rw [show expo (leafB Ss f) ((List.drop 3 (stem++U)).length+1) (List.drop 3 (stem++U)) = some A
      from w,Option.bind_some,if_pos (lowT_iff.mpr low)]
    exact t f (by omega)
  obtain ⟨M,h⟩ := big
  exact .alt b.root.valid (K:=0) fun _ _ => ⟨M,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left (orElse_right (h f hf)))))⟩

theorem DoneB.old (g : Jumps T F) (hs : Supported Ss) (c : Covered T P) : DoneB T Ss P := by
  obtain ⟨a,l⟩ := c
  induction a generalizing P with
  | mixed Q =>
    unfold Recipe.replay at l
    split at l
    next r =>
      obtain rfl := Option.some.inj l
      have v := (Covered.mixed (T:=T) r).valid g
      obtain ⟨f,i,e⟩ := (transMixedQ_domain g).mpr r
      exact .leaf v ⟨f,fun f' hf => orElse_right (by rw [transMixedQ_mono hf e]; rfl)⟩
    next => cases l
  | path n ys =>
    have r := walk_reach l
    have v := (Covered.path (T:=T) r).valid g
    obtain ⟨f,e⟩ := endpointE_halts g r
    exact .leaf v ⟨f,fun f' hf => orElse_left (e f' hf)⟩
  | add u v ih jh =>
    unfold Recipe.replay at l
    obtain ⟨U,a,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      have vu := Covered.valid (T:=T) g ⟨u,a⟩
      have vv := Covered.valid (T:=T) g ⟨v,b⟩
      exact DoneB.sum g hs (ih a) (by rw [peel vv]; exact jh b) vu (by rwa [peel vv])
        ((stableOK_iff vu).mp s) (isolatedOK_iff.mp t)
    next => cases l
  | times v ih =>
    unfold Recipe.replay at l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨c,k⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      have vv := Covered.valid (T:=T) g ⟨v,b⟩
      exact DoneB.times g hs (by rw [peel vv]; exact ih b) (by rwa [peel vv])
        (by rw [peel vv]; exact (stableOK_iff vv).mp s) (isolatedOK_iff.mp t) (of_decide_eq_true k)
    next => cases l
  | back Q v ih =>
    unfold Recipe.replay at l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      exact DoneB.back g hs (ih b) (valid_iff_syntax.mpr s) (of_decide_eq_true t)
    next => cases l

/-! ## The class -/

/-- **The composite inputs over the base `T`**: the tapes covered at `T` (Mixed over `T`, ends of walks
on the chain of `T`), valid pure tapes, assembled blocks over the bases in `Ss`, closed under sums, ω-pointers and
unary calls backwards. -/
inductive CompositeAt (T : ℕ → Pat) (Ss : List (ℕ → Pat)) : Pat → Prop
  | old {P : Pat} (c : Covered T P) : CompositeAt T Ss P
  | pure {P : Pat} (v : Valid P) (q : RawNodeProjection.Pure P) : CompositeAt T Ss P
  | block {U : Pat} {x : O} (p : Blk Ss U x) : CompositeAt T Ss (stem++U)
  | add {U D : Pat} (u : CompositeAt T Ss U) (v : CompositeAt T Ss (base++D))
      (s : Stable U) (h : Isolated D) : CompositeAt T Ss (inflate U D)
  | times {D : Pat} (u : CompositeAt T Ss (base++D)) (s : Stable (base++D))
      (h : Isolated D) (l : 0 < D.length) : CompositeAt T Ss (omegaPointer D)
  | back {P Q : Pat} (q : CompositeAt T Ss Q) (v : Valid P) (w : Unary P Q) : CompositeAt T Ss P

theorem CompositeAt.valid (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) : Valid P := by
  induction h with
  | old c => exact c.valid g
  | pure v _ => exact v
  | block p => exact (p.ok hs).1.root.valid
  | add _ _ _ _ p q => exact inflate_valid p q
  | times _ _ _ l p => exact omega_valid p l
  | back _ v _ _ => exact v

theorem CompositeAt.mono (l : Ss ⊆ Rs) (h : CompositeAt T Ss P) : CompositeAt T Rs P := by
  induction h with
  | old c => exact .old c
  | pure v q => exact .pure v q
  | block p => exact .block (p.mono l)
  | add _ _ s h p q => exact .add p q s h
  | times _ s h l p => exact .times p s h l
  | back _ v w p => exact .back p v w

/-- At the epsilon base this is the class of `nameC`. -/
theorem compositeAt_eps : CompositeAt epsStep [epsStep] P ↔ CompositeInput P := by
  constructor <;> intro h <;> induction h with
  | old c => exact .old c
  | pure v q => exact .pure v q
  | block p => first | exact .block p.assembled | exact .block (Assembled.blk p)
  | add _ _ s h p q => exact .add p q s h
  | times _ s h l p => exact .times p s h l
  | back _ v w p => exact .back p v w

theorem CompositeAt.done (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) :
    DoneB T Ss P := by
  induction h with
  | old c => exact .old g hs c
  | pure v q => exact .pure g v q
  | block p => exact .block g hs p
  | add u v s h p q => exact p.sum g hs q (u.valid g hs) (v.valid g hs) s h
  | times u s h l p => exact p.times g hs (u.valid g hs) s h l
  | back _ v w p => exact p.back g hs v w

/-- **Halting on the whole class, at every supported base.** -/
theorem nameB_halts (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) :
    ∃ N, ∀ fuel, N ≤ fuel → (nameB T Ss fuel P).isSome = true := by
  obtain ⟨K,d⟩ := h.done g hs
  obtain ⟨N,d⟩ := d K le_rfl
  exact ⟨max N K,fun f hf => firstSome_hits (c:=K) (d f (by omega)) (by omega)⟩

theorem firstSome_stable {α : Type} {p : ℕ → Option α} {n m : ℕ} {a : α} (l : n ≤ m)
    (h : firstSome p n = some a) : firstSome p m = some a := by
  induction l with
  | refl => exact h
  | step _ ih => rw [firstSome,ih]; rfl

/-- **All large budgets give the same name.** -/
theorem nameB_settles (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) :
    ∃ i x, Settles (fun f => nameB T Ss f P) i ∧ HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨K,d⟩ := h.done g hs
  obtain ⟨i,s⟩ := (Ev.first (fun k => compB_ev g hs k P) (K+1)).settle (by
    obtain ⟨N,d⟩ := d K le_rfl
    exact ⟨N,fun f hf => firstSome_hits (c:=K) (d f hf) (Nat.lt_succ_self K)⟩)
  obtain ⟨N,s⟩ := s
  have t : ∀ f, max N K ≤ f → nameB T Ss f P = some i := fun f hf =>
    firstSome_stable (by omega) (s f (by omega))
  obtain ⟨_,x,r,q⟩ := nameB_sound g hs (t _ le_rfl)
  exact ⟨i,x,⟨_,t⟩,r,q⟩

/-- Every composite input over `T` has a rank below the height, and a name of it is computed. -/
theorem CompositeAt.ranked (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) :
    ∃ x, HasRankRaw P x ∧ x < PointerCover.Stack.height F := by
  obtain ⟨N,k⟩ := nameB_halts g hs h
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (k N le_rfl)
  obtain ⟨_,x,r,d⟩ := nameB_sound g hs e
  exact ⟨x,r,(below_root g d (Nat.lt_succ_self _)).trans
    (PointerCover.Stack.under_height g _)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.compositeAt_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeAt.ranked
