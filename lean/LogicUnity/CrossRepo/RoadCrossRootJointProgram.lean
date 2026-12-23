import LogicUnity.CrossRepo.RoadCrossRootJointParts
/-!
# The composite translator over an arbitrary clause

`nameJ g` is the recursion of `nameC` with a clause `g` tried at every tape it meets: inside
sums, under ω-pointers and below unary calls. `g` need only be sound on a set `S` of tapes that
contains the parts of its members (`Closed`): all tapes, or the tapes ranked below the height.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {S K : Pat → Prop}

/-- A clause: a budget and a tape to a name, or no answer. -/
abbrev Clause := ℕ → Pat → Option CutAddr

/-- A set of tapes that contains the parts of its members. -/
structure Closed (S : Pat → Prop) : Prop where
  sum : ∀ {U D}, Valid U → Stable U → Valid (base++D) → Isolated D → S (inflate U D) →
    S U ∧ S (base++D)
  body : ∀ {D}, Valid (base++D) → Stable (base++D) → Isolated D → 0 < D.length →
    S (omegaPointer D) → S (base++D)
  unary : ∀ {P Q}, Valid P → Unary P Q → S P → S Q

def SoundOn (S : Pat → Prop) (g : Clause) : Prop :=
  ∀ {P f i}, S P → g f P = some i → ∃ x, HasRankRaw P x ∧ denotesE epsStep i x

variable {g : Clause}

/-- Ranked with rank below the height of the chain. -/
def Low (P : Pat) : Prop := ∃ x, HasRankRaw P x ∧ x < PointerCover.Stack.height (fun a => ε_ a)

theorem all_closed : Closed fun _ => True :=
  ⟨fun _ _ _ _ _ => ⟨trivial,trivial⟩,fun _ _ _ _ _ => trivial,fun _ _ _ => trivial⟩

theorem low_closed : Closed Low := by
  refine ⟨fun u s v d => ?_,fun v s d l => ?_,fun _ w => ?_⟩
  · rintro ⟨x,r,h⟩
    obtain ⟨a,b,ra,rb,rfl⟩ := sum_parts u s v d r
    exact ⟨⟨a,ra,lt_of_le_of_lt le_self_add h⟩,⟨b,rb,lt_of_le_of_lt le_add_self h⟩⟩
  · rintro ⟨x,r,h⟩
    obtain ⟨a,ra,rfl⟩ := omega_part v s d l r
    exact ⟨a,ra,(Ordinal.le_mul_left a omega0_pos).trans_lt h⟩
  · rintro ⟨x,r,h⟩
    obtain ⟨a,ra,l⟩ := unary_part w r
    exact ⟨a,ra,l.trans_lt h⟩

/-! ## The program -/

/-- The clause frozen at its first answer. -/
def leafJ (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (leafName fuel P).orElse fun _ => firstSome (fun c => g c P) (fuel+1)

def compJ (g : Clause) (fuel : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,P =>
    if patternSyntax P = true then
      (((((Compose.pureName fuel P).orElse fun _ => blockName fuel P).orElse
        fun _ => omegaName (compJ g fuel k) fuel P).orElse
        fun _ => firstSome (sumAt (compJ g fuel k) fuel P) P.length).orElse
        fun _ => backName (compJ g fuel k) fuel P).orElse fun _ => leafJ g fuel P
    else none

/-- **The translator over a clause.** -/
def nameJ (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun k => compJ g fuel k P) (fuel+1)

/-! ## Soundness -/

theorem take_valid {c : ℕ} (v : Valid P) (l : 2 < c) : Valid (P.take c) := by
  refine v.prefix (List.prefix_of_prefix_length_le v.starts (List.take_prefix _ _) ?_)
    (List.take_prefix _ _)
  have := v.starts.length_le
  rw [show base.length = 2 from rfl] at this ⊢
  rw [List.length_take]; omega

theorem split_valid (u : Valid U) (v : Valid (inflate U D)) : Valid (base++D) := deflate_valid u v

theorem compJ_sound (cl : Closed S) (sd : SoundOn S g) (fuel : ℕ) :
    ∀ k {P i}, S P → compJ g fuel k P = some i → Names P i
  | 0,_,_,_,h => by cases h
  | k+1,P,i,hS,h => by
    have ih := @compJ_sound cl sd fuel k
    unfold compJ at h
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
            · unfold Compose.pureName at h
              split at h
              next p =>
                obtain ⟨a,b⟩ := ofNote_spec (PointerCover.Stack.score P).2
                have l := small_limit (note_small (PointerCover.Stack.score P).1)
                have := termName_sound epsilon_jump a (b ▸ l) h
                rw [b] at this
                exact ⟨_,PointerCover.Stack.score_exact v p,this⟩
              next => cases h
            · unfold blockName at h
              split at h
              next e =>
                obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
                split at h
                next l =>
                  have r := expo_reads (fun h => pathLeaf_sound epsilon_jump fuel h) _ p
                  obtain ⟨a,b⟩ := pow_spec r.1
                  have rk := r.2.rank
                  rw [←e] at rk
                  refine ⟨_,rk,?_⟩
                  rw [←b]
                  exact termName_sound epsilon_jump a
                    (b ▸ powerLimit_omega (lowT_iff.mp l)) h
                next => cases h
              next => cases h
          · unfold omegaName at h
            dsimp only at h
            split at h
            next c =>
              obtain ⟨e,s,d,l⟩ := c
              obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
              have vb : Valid (base++P.dropLast.drop 2) := by
                rw [e] at v; exact (omega_body v).1
              have sb := cl.body vb ((stableOK_iff vb).mp s) (isolatedOK_iff.mp d) l (e ▸ hS)
              obtain ⟨w,x,r,t⟩ := ih sb p
              refine ⟨x*ω,?_,timesOmegaR_sound epsilon_jump t h⟩
              rw [e]
              exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
            next => cases h
        · obtain ⟨c,h⟩ := firstSome_some h
          unfold sumAt at h
          dsimp only at h
          split at h
          next c' =>
            obtain ⟨lo,e,s,d⟩ := c'
            obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
            have vu := take_valid v lo.1
            have vd := split_valid vu (e ▸ v)
            obtain ⟨sU,sD⟩ := cl.sum vu ((stableOK_iff vu).mp s) vd (isolatedOK_iff.mp d) (e ▸ hS)
            obtain ⟨w,x,r,t⟩ := ih sU p
            obtain ⟨w',y,r',t'⟩ := ih sD q
            refine ⟨x+y,?_,addR_sound epsilon_jump t t' h⟩
            rw [e]
            exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
          next => cases h
      · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,x,r,t⟩ := ih (cl.unary v (childOf_iff.mp c) hS) p
        exact backR_sound epsilon_jump (childOf_iff.mp c) r t h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · obtain ⟨_,_,x,r,d⟩ := endpointE_sound epsilon_jump h
          exact ⟨x,r,d⟩
        · obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,_,x,r,d,_⟩ := transMixedQ_sound epsilon_jump e
          exact ⟨x,r,denotesE_of d⟩
      · obtain ⟨c,h⟩ := firstSome_some h
        exact sd hS h

/-- **Soundness on every closed set where the clause is sound.** -/
theorem nameJ_sound (cl : Closed S) (sd : SoundOn S g) {fuel : ℕ} (hS : S P)
    (h : nameJ g fuel P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨k,h⟩ := firstSome_some h
  exact compJ_sound cl sd fuel k hS h

/-! ## Halting -/

theorem first_freeze {α : Type} (p : ℕ → Option α) : Ev fun f => firstSome p (f+1) := by
  refine .mono fun {f f' r} l h => ?_
  have go : ∀ m, firstSome p (f+1+m) = some r := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      show (firstSome p (f+1+m)).orElse _ = _
      rw [ih]; rfl
  have := go (f'-f)
  rwa [show f+1+(f'-f) = f'+1 by omega] at this

theorem leafJ_ev (P : Pat) : Ev fun f => leafJ g f P := .or (leafName_ev P) (first_freeze _)

theorem compJ_ev (cl : Closed S) (sd : SoundOn S g) : ∀ k P, S P → Ev fun f => compJ g f k P
  | 0,_,_ => .const none
  | k+1,P,hS => by
    have ih := compJ_ev cl sd k
    by_cases v : patternSyntax P = true
    swap
    · simp only [compJ,if_neg v]; exact .const none
    have v' := valid_iff_syntax.mpr v
    unfold compJ
    refine .cond (.or (.or (.or (.or (.or ?_ ?_) ?_) ?_) ?_) (leafJ_ev P))
    · exact .cond (termName_ev _)
    · exact .cond (.bind (expo_ev _ _) fun _ _ _ => .cond (termName_ev _))
    · unfold omegaName
      dsimp only
      split_ifs with c
      · obtain ⟨e,s,d,l⟩ := c
        have vb : Valid (base++P.dropLast.drop 2) := by
          rw [e] at v'; exact (omega_body v').1
        have sb := cl.body vb ((stableOK_iff vb).mp s) (isolatedOK_iff.mp d) l (e ▸ hS)
        refine .bind (ih _ sb) fun f i e => ?_
        obtain ⟨_,x,_,d⟩ := compJ_sound cl sd f k sb e
        exact .of (timesOmegaR_settles epsilon_jump d).choose_spec.1
      · exact .const none
    · refine .first (fun c => ?_) _
      unfold sumAt
      dsimp only
      split_ifs with q
      · obtain ⟨lo,e,s,d⟩ := q
        have vu := take_valid v' lo.1
        have vd := split_valid vu (e ▸ v')
        obtain ⟨sU,sD⟩ := cl.sum vu ((stableOK_iff vu).mp s) vd (isolatedOK_iff.mp d) (e ▸ hS)
        refine .bind (ih _ sU) fun f i e => .bind (ih _ sD) fun f' j e' => ?_
        obtain ⟨_,x,_,d⟩ := compJ_sound cl sd f k sU e
        obtain ⟨_,y,_,d'⟩ := compJ_sound cl sd f' k sD e'
        exact .of (addR_settles epsilon_jump d d').choose_spec.1
      · exact .const none
    · refine .bind (.const _) fun _ Q c => .bind (ih _ ?_) fun f i e => ?_
      · exact cl.unary v' (childOf_iff.mp c) hS
      · obtain ⟨_,x,_,d⟩ := compJ_sound cl sd f k (cl.unary v' (childOf_iff.mp c) hS) e
        exact .of (backR_settles epsilon_jump P d).choose_spec

/-- The program returns at every large depth. -/
def Done (g : Clause) (P : Pat) : Prop := ∃ K, ∀ k, K ≤ k → Some' fun f => compJ g f k P

theorem Done.alt (v : Valid P) {K : ℕ} (h : ∀ k, K ≤ k → Some' fun f =>
    (((((Compose.pureName f P).orElse fun _ => blockName f P).orElse
        fun _ => omegaName (compJ g f k) f P).orElse
        fun _ => firstSome (sumAt (compJ g f k) f P) P.length).orElse
        fun _ => backName (compJ g f k) f P).orElse fun _ => leafJ g f P) : Done g P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨N,h⟩ := h k (by omega)
  refine ⟨N,fun f hf => ?_⟩
  show (compJ g f (k+1) P).isSome = true
  unfold compJ
  rw [if_pos (valid_iff_syntax.mp v)]
  exact h f hf

theorem Done.leaf (v : Valid P) (h : Some' fun f => leafJ g f P) : Done g P :=
  .alt v (K:=0) fun _ _ => ⟨h.choose,fun f l => orElse_right (h.choose_spec f l)⟩

/-- At large depth a tape that is done settles on a name. -/
theorem Done.settle (cl : Closed S) (sd : SoundOn S g) (hS : S P) (h : Done g P) : ∃ K, ∀ k, K ≤ k → ∃ i x, Settles (fun f => compJ g f k P) i ∧
    denotesE epsStep i x := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun k l => ?_⟩
  obtain ⟨i,s⟩ := (compJ_ev cl sd k P hS).settle (h k l)
  obtain ⟨_,x,_,d⟩ := compJ_sound cl sd _ k hS (s.choose_spec _ le_rfl)
  exact ⟨i,x,s,d⟩

theorem Done.sum (cl : Closed S) (sd : SoundOn S g) (hS : S (inflate U D)) (u : Done g U) (v : Done g (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : Done g (inflate U D) := by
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
  obtain ⟨sU,sD⟩ := cl.sum vu s vd d hS
  obtain ⟨K,u⟩ := u.settle cl sd sU
  obtain ⟨M,v⟩ := v.settle cl sd sD
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k l => ?_
  obtain ⟨i,x,su,du⟩ := u k (by omega)
  obtain ⟨j,y,sv,dv⟩ := v k (by omega)
  obtain ⟨m,sm,_⟩ := addR_settles epsilon_jump du dv
  obtain ⟨N,h⟩ := su.bind (q:=fun f i => (compJ g f k (base++D)).bind fun j => addR epsStep f i j)
    (sv.bind (q:=fun f j => addR epsStep f i j) sm)
  refine ⟨N,fun f hf => orElse_left (orElse_left (orElse_right ?_))⟩
  have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length = U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
    rw [inflate,List.drop_left]; exact unLift_lift _ _
  unfold sumAt
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  have w := h f hf
  dsimp only at w
  rw [w]; rfl

theorem Done.times (cl : Closed S) (sd : SoundOn S g) (hS : S (omegaPointer D)) (v : Done g (base++D)) (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0 < D.length) : Done g (omegaPointer D) := by
  obtain ⟨M,v⟩ := v.settle cl sd (cl.body vd s d l hS)
  refine .alt (omega_valid vd l) (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := v k hk
  obtain ⟨m,sm,_⟩ := timesOmegaR_settles epsilon_jump dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => timesOmegaR epsStep f j) sm
  refine ⟨N,fun f hf => orElse_left (orElse_left (orElse_left (orElse_right ?_)))⟩
  have e : (omegaPointer D).dropLast.drop 2 = D := by
    unfold omegaPointer
    rw [List.dropLast_concat]
    rfl
  unfold omegaName
  dsimp only
  rw [e,if_pos ⟨rfl,(stableOK_iff vd).mpr s,isolatedOK_iff.mpr d,l⟩]
  have w := h f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

theorem Done.back (cl : Closed S) (sd : SoundOn S g) (hS : S P) (q : Done g Q) (v : Valid P) (w : Unary P Q) : Done g P := by
  obtain ⟨M,q⟩ := q.settle cl sd (cl.unary v w hS)
  refine .alt v (K:=M) fun k hk => ?_
  obtain ⟨j,y,sv,dv⟩ := q k hk
  obtain ⟨m,sm⟩ := backR_settles epsilon_jump P dv
  obtain ⟨N,h⟩ := sv.bind (q:=fun f j => backR epsStep f P j) sm
  refine ⟨N,fun f hf => orElse_left (orElse_right ?_)⟩
  unfold backName
  rw [childOf_iff.mpr w,Option.bind_some]
  have w := h f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

theorem Done.pure (v : Valid P) (q : RawNodeProjection.Pure P) : Done g P := by
  obtain ⟨a,b⟩ := ofNote_spec (PointerCover.Stack.score P).2
  obtain ⟨N,h⟩ := termName_halts epsilon_jump a
    (b ▸ small_limit (note_small (PointerCover.Stack.score P).1))
  refine .alt v (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left (orElse_left ?_))))⟩
  unfold RawNodeProjection.Pure at q
  rw [Compose.pureName,if_pos q]
  exact h f hf

theorem Done.block (p : Assembled U x) : Done g (stem++U) := by
  have b := p.block
  have l := p.bound
  obtain ⟨_,h,_⟩ := p
  obtain ⟨N,ex⟩ := builds_ex h
  have dr : (stem++U).drop 3 = U := rfl
  have big : Some' fun f => blockName f (stem++U) := by
    refine Some'.of (Ev.settle (.cond (.bind (expo_ev _ _) fun _ _ _ => .cond (termName_ev _)))
      ?_).choose_spec
    obtain ⟨A,s⟩ := (expo_ev (U.length+1) U).settle ⟨N,fun f hf => ex f hf _ (Nat.lt_succ_self _)⟩
    have r := expo_reads (fun h => pathLeaf_sound epsilon_jump _ h) _
      (s.choose_spec _ le_rfl)
    have e := hasRankRaw_unique r.2.rank b.rank
    obtain ⟨a,c⟩ := pow_spec r.1
    have low : val A < powerLimit := (right_le_opow _ one_lt_omega0).trans_lt (e ▸ l)
    obtain ⟨M,t⟩ := termName_halts epsilon_jump a (c ▸ e ▸ l)
    refine ⟨max s.choose M,fun f hf => ?_⟩
    dsimp only
    rw [if_pos (show stem++U = stem++(stem++U).drop 3 from rfl)]
    have w := s.choose_spec f (by omega)
    dsimp only at w
    rw [show expo (pathLeaf epsStep f) ((List.drop 3 (stem++U)).length+1) (List.drop 3 (stem++U)) = some A
      from w,Option.bind_some,if_pos (lowT_iff.mpr low)]
    exact t f (by omega)
  obtain ⟨M,h⟩ := big
  exact .alt b.root.valid (K:=0) fun _ _ => ⟨M,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left (orElse_right (h f hf)))))⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameJ_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.low_closed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.Done.sum
