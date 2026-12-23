import LogicUnity.CrossRepo.RoadCrossRootComposeRComplete
/-!
# A composite translator that recurses on the tape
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
variable {P Q U D : Pat} {x y : O} {i j : CutAddr}

/-! ## Programs that are constant from some budget on -/

def Ev {α : Type} (p : ℕ → Option α) : Prop := ∃ N r, ∀ f, N ≤ f → p f = r

theorem Ev.const {α : Type} (r : Option α) : Ev fun _ => r := ⟨0,r,fun _ _ => rfl⟩
theorem Ev.of {α : Type} {p : ℕ → Option α} {r : α} (h : Settles p r) : Ev p :=
  ⟨h.choose,some r,h.choose_spec⟩

theorem Ev.mono {α : Type} {p : ℕ → Option α}
    (h : ∀ {f f' r}, f ≤ f' → p f = some r → p f' = some r) : Ev p := by
  by_cases e : ∃ f r, p f = some r
  · obtain ⟨f,r,e⟩ := e
    exact ⟨f,some r,fun f' l => h l e⟩
  · refine ⟨0,none,fun f _ => ?_⟩
    cases q : p f with
    | none => rfl
    | some r => exact absurd ⟨f,r,q⟩ e

theorem Ev.or {α : Type} {p q : ℕ → Option α} (h : Ev p) (k : Ev q) :
    Ev fun f => (p f).orElse fun _ => q f := by
  obtain ⟨N,r,h⟩ := h
  obtain ⟨M,s,k⟩ := k
  exact ⟨max N M,r.orElse fun _ => s,fun f l => by dsimp only; rw [h f (by omega),k f (by omega)]⟩

theorem Ev.bind {α β : Type} {p : ℕ → Option α} {q : ℕ → α → Option β} (h : Ev p)
    (k : ∀ f a, p f = some a → Ev fun f => q f a) : Ev fun f => (p f).bind (q f) := by
  obtain ⟨N,r,h⟩ := h
  cases r with
  | none => exact ⟨N,none,fun f l => by dsimp only; rw [h f l]; rfl⟩
  | some a =>
    obtain ⟨M,s,k⟩ := k N a (h N le_rfl)
    exact ⟨max N M,s,fun f l => by dsimp only; rw [h f (by omega)]; exact k f (by omega)⟩

theorem Ev.map {α β : Type} {p : ℕ → Option α} (h : Ev p) (q : α → β) :
    Ev fun f => (p f).map q := by
  obtain ⟨N,r,h⟩ := h
  exact ⟨N,r.map q,fun f l => by dsimp only; rw [h f l]⟩

theorem Ev.cond {α : Type} {c : Prop} [Decidable c] {p : ℕ → Option α} (h : Ev p) :
    Ev fun f => if c then p f else none := by
  by_cases e : c
  · simpa only [if_pos e] using h
  · simpa only [if_neg e] using Ev.const none

theorem Ev.first {α : Type} {p : ℕ → ℕ → Option α} (h : ∀ c, Ev fun f => p f c) :
    ∀ n, Ev fun f => firstSome (p f) n
  | 0 => .const none
  | n+1 => (Ev.first h n).or (h n)

/-- Returns with every large budget. -/
def Some' {α : Type} (p : ℕ → Option α) : Prop := ∃ N, ∀ f, N ≤ f → (p f).isSome = true

theorem Ev.settle {α : Type} {p : ℕ → Option α} (h : Ev p) (k : Some' p) :
    ∃ r, Settles p r := by
  obtain ⟨N,r,h⟩ := h
  obtain ⟨M,k⟩ := k
  have := k (max N M) (by omega)
  rw [h _ (by omega)] at this
  obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp this
  exact ⟨a,N,h⟩

theorem Some'.of {α : Type} {p : ℕ → Option α} {r : α} (h : Settles p r) : Some' p := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun f l => by rw [h f l]; rfl⟩

/-! ## The parser with path leaves is eventually constant -/

theorem endpoint_ev (P : Pat) : Ev fun f => endpointE epsStep f P := .mono fun l h => by
  obtain ⟨ms,m,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [endpointE,navT_mono l m]; rfl

theorem digits_ev (d : denotesE epsStep i x) : Ev fun f => digitsOf epsStep (i.1+1) f i := by
  obtain ⟨N,r,h⟩ := digitsOf_halts epsilon_jump d (below_root epsilon_jump d (Nat.lt_succ_self _))
  exact ⟨N,some r,h⟩

theorem pathLeaf_ev (U : Pat) : Ev fun f => pathLeaf epsStep f U := by
  unfold pathLeaf
  refine .cond (.bind (endpoint_ev _) fun f i e => ?_)
  obtain ⟨_,_,x,_,d⟩ := endpointE_sound epsilon_jump e
  exact .bind (digits_ev d) fun _ _ _ => .const _

theorem cutAt_ev {rec : ℕ → Pat → Option Tm} (h : ∀ U, Ev fun f => rec f U) (U : Pat) (i : ℕ) :
    Ev fun f => cutAt (rec f) U i := by
  unfold cutAt
  dsimp only
  refine .cond (.or (.or (.cond ?_) (.cond ?_)) (.cond ?_))
  · exact .bind (h _) fun _ _ _ => .map (h _) _
  · exact .bind (h _) fun _ _ _ => .map (h _) _
  · exact .bind (h _) fun _ _ _ => .bind (h _) fun _ _ _ => .const _

theorem expo_ev : ∀ k U, Ev fun f => expo (pathLeaf epsStep f) k U
  | 0,_ => .const none
  | k+1,U => by
    have ih := expo_ev k
    unfold expo
    split; · exact .const _
    split; · exact .const _
    refine .or (.or (.or (.or (.const _) ?_) ?_) ?_) (pathLeaf_ev U)
    · exact .cond (.map (ih _) _)
    · exact .cond (.map (ih _) _)
    · exact .first (fun c => cutAt_ev ih U c) _

/-! ## Terms below the limit -/

/-- All indices of a term lie below ω^ω. -/
def lowT : Tm → Bool
  | z => true
  | pw e r => lowT e && lowT r
  | ep f r => decide (f < indexBound) && lowT r

theorem low_index {f : NONote} : f < indexBound ↔ f.repr < (ω:O)^ω := by
  rw [←indexBound_repr]; rfl

theorem lowT_iff : ∀ {t : Tm}, lowT t = true ↔ val t < powerLimit
  | z => ⟨fun _ => epsilon_pos _,fun _ => rfl⟩
  | pw e r => by
    rw [lowT,Bool.and_eq_true,lowT_iff,lowT_iff]
    exact ⟨fun h => powerLimit_add (powerLimit_omega h.1) h.2,fun h =>
      ⟨lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans le_self_add) h,
        lt_of_le_of_lt le_add_self h⟩⟩
  | ep f r => by
    rw [lowT,Bool.and_eq_true,decide_eq_true_eq,low_index,lowT_iff]
    exact ⟨fun h => powerLimit_add (base_step.normal.strictMono h.1) h.2,fun h =>
      ⟨base_step.normal.strictMono.lt_iff_lt.mp (lt_of_le_of_lt le_self_add h),
        lt_of_le_of_lt le_add_self h⟩⟩

/-! ## The program -/

def unLift (d : ℕ) (R : Pat) : Pat := R.map (mapRow fun x => if x < 3 then x else x-d)

theorem unLift_lift (d : ℕ) (D : Pat) : unLift d (Lift d D) = D := by
  have e : (fun x => if x < 3 then x else x-d) ∘ sh 3 d = id := by
    funext i; simp only [Function.comp_apply,sh,id]; split_ifs <;> omega
  unfold unLift Lift
  rw [List.map_map]
  refine (List.map_congr_left fun r _ => ?_).trans (List.map_id D)
  simp [mapRow,List.map_map,e]

/-- The child of a deletion, transient or successor call. -/
def childOf (P : Pat) : Option Pat :=
  match Raw.case P with
  | .del => some P.dropLast
  | .successor => some P.dropLast
  | .M => M P
  | _ => none

theorem childOf_iff : childOf P = some Q ↔ Unary P Q := by
  unfold childOf Unary
  split <;> simp_all

def pureName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if RawNodeProjection.skeleton P = P then
    termName epsStep fuel (ofNote (PointerCover.Stack.score P).1) else none

def blockName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem++P.drop 3 then
    (expo (pathLeaf epsStep fuel) ((P.drop 3).length+1) (P.drop 3)).bind fun A =>
      if lowT A then termName epsStep fuel (Tm.pow A) else none
  else none

def omegaName (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).bind (timesOmegaR epsStep fuel) else none

def sumAt (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun i => (rec (base++D)).bind fun j => addR epsStep fuel i j else none

def backName (rec : Pat → Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (childOf P).bind fun Q => (rec Q).bind (backR epsStep fuel P)

def leafName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (endpointE epsStep fuel P).orElse fun _ => (transMixedQ epsStep fuel P).map toE

/-- One tape, with recursion depth `k`: closed forms first, then the last row, then the splits
into a sum, then the child, then the searches for a path or a Mixed term. -/
def comp (fuel : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,P =>
    if patternSyntax P = true then
      (((((pureName fuel P).orElse fun _ => blockName fuel P).orElse
        fun _ => omegaName (comp fuel k) fuel P).orElse
        fun _ => firstSome (sumAt (comp fuel k) fuel P) P.length).orElse
        fun _ => backName (comp fuel k) fuel P).orElse fun _ => leafName fuel P
    else none

/-- **The composite translator.** The recursion depth grows from 0 to the budget. -/
def nameC (fuel : ℕ) (P : Pat) : Option CutAddr := firstSome (fun k => comp fuel k P) (fuel+1)

/-! ## Soundness on every tape -/

def Names (P : Pat) (i : CutAddr) : Prop := Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x

theorem small_limit {x : O} (h : x < ε₀) : x < powerLimit :=
  h.trans (base_step.normal.strictMono indexLimit.pos)

theorem comp_sound (fuel : ℕ) : ∀ k {P i}, comp fuel k P = some i → Names P i
  | 0,_,_,h => by cases h
  | k+1,P,i,h => by
    have ih := @comp_sound fuel k
    unfold comp at h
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
            · unfold pureName at h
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
              obtain ⟨w,x,r,t⟩ := ih p
              refine ⟨x*ω,?_,timesOmegaR_sound epsilon_jump t h⟩
              rw [e]
              exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
            next => cases h
        · obtain ⟨c,h⟩ := firstSome_some h
          unfold sumAt at h
          dsimp only at h
          split at h
          next c =>
            obtain ⟨_,e,s,d⟩ := c
            obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨w,x,r,t⟩ := ih p
            obtain ⟨w',y,r',t'⟩ := ih q
            refine ⟨x+y,?_,addR_sound epsilon_jump t t' h⟩
            rw [e]
            exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
          next => cases h
      · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,x,r,t⟩ := ih p
        exact backR_sound epsilon_jump (childOf_iff.mp c) r t h
    · rcases orElse_cases h with h|h
      · obtain ⟨_,_,x,r,d⟩ := endpointE_sound epsilon_jump h
        exact ⟨x,r,d⟩
      · obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_,_,x,r,d,_⟩ := transMixedQ_sound epsilon_jump e
        exact ⟨x,r,denotesE_of d⟩

/-- **Soundness, for every tape and every budget.** -/
theorem nameC_sound {fuel : ℕ} (h : nameC fuel P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨k,h⟩ := firstSome_some h
  exact comp_sound fuel k h

/-- **Any two tapes that it names are compared by their names.** -/
theorem nameC_cmp {f f' : ℕ} (h : nameC f P = some i) (k : nameC f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameC_sound h
  obtain ⟨_,_,s',e⟩ := nameC_sound k
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec epsilon_jump d e

/-! ## Halting -/

theorem leafName_ev (P : Pat) : Ev fun f => leafName f P :=
  .or (endpoint_ev P) (.map (.mono fun l h => transMixedQ_mono l h) _)

theorem termName_ev (t : Tm) : Ev fun f => termName epsStep f t := endpoint_ev _

/-- At a fixed depth the result is constant from some budget on, for every tape. -/
theorem comp_ev : ∀ k P, Ev fun f => comp f k P
  | 0,_ => .const none
  | k+1,P => by
    have ih := comp_ev k
    unfold comp
    refine .cond (.or (.or (.or (.or (.or ?_ ?_) ?_) ?_) ?_) (leafName_ev P))
    · exact .cond (termName_ev _)
    · exact .cond (.bind (expo_ev _ _) fun _ _ _ => .cond (termName_ev _))
    · refine .cond (.bind (ih _) fun f i e => ?_)
      obtain ⟨_,x,_,d⟩ := comp_sound f k e
      exact .of (timesOmegaR_settles epsilon_jump d).choose_spec.1
    · refine .first (fun c => .cond (.bind (ih _) fun f i e => .bind (ih _) fun f' j e' => ?_)) _
      obtain ⟨_,x,_,d⟩ := comp_sound f k e
      obtain ⟨_,y,_,d'⟩ := comp_sound f' k e'
      exact .of (addR_settles epsilon_jump d d').choose_spec.1
    · refine .bind (.const _) fun _ Q _ => .bind (ih _) fun f i e => ?_
      obtain ⟨_,x,_,d⟩ := comp_sound f k e
      exact .of (backR_settles epsilon_jump P d).choose_spec

/-- The program returns at every large depth. -/
def Done (P : Pat) : Prop := ∃ K, ∀ k, K ≤ k → Some' fun f => comp f k P

theorem Done.alt (v : Valid P) {K : ℕ} (h : ∀ k, K ≤ k → Some' fun f =>
    (((((pureName f P).orElse fun _ => blockName f P).orElse
        fun _ => omegaName (comp f k) f P).orElse
        fun _ => firstSome (sumAt (comp f k) f P) P.length).orElse
        fun _ => backName (comp f k) f P).orElse fun _ => leafName f P) : Done P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨N,h⟩ := h k (by omega)
  refine ⟨N,fun f hf => ?_⟩
  show (comp f (k+1) P).isSome = true
  unfold comp
  rw [if_pos (valid_iff_syntax.mp v)]
  exact h f hf

theorem Done.leaf (v : Valid P) (h : Some' fun f => leafName f P) : Done P :=
  .alt v (K:=0) fun _ _ => ⟨h.choose,fun f l => orElse_right (h.choose_spec f l)⟩

/-- At large depth a tape that is done settles on a name. -/
theorem Done.settle (h : Done P) : ∃ K, ∀ k, K ≤ k → ∃ i x, Settles (fun f => comp f k P) i ∧
    denotesE epsStep i x := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun k l => ?_⟩
  obtain ⟨i,s⟩ := (comp_ev k P).settle (h k l)
  obtain ⟨_,x,_,d⟩ := comp_sound _ k (s.choose_spec _ le_rfl)
  exact ⟨i,x,s,d⟩

theorem Done.sum (u : Done U) (v : Done (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : Done (inflate U D) := by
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
  obtain ⟨K,u⟩ := u.settle
  obtain ⟨M,v⟩ := v.settle
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k l => ?_
  obtain ⟨i,x,su,du⟩ := u k (by omega)
  obtain ⟨j,y,sv,dv⟩ := v k (by omega)
  obtain ⟨m,sm,_⟩ := addR_settles epsilon_jump du dv
  obtain ⟨N,h⟩ := su.bind (q:=fun f i => (comp f k (base++D)).bind fun j => addR epsStep f i j)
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

theorem Done.times (v : Done (base++D)) (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0 < D.length) : Done (omegaPointer D) := by
  obtain ⟨M,v⟩ := v.settle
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

theorem Done.back (q : Done Q) (v : Valid P) (w : Unary P Q) : Done P := by
  obtain ⟨M,q⟩ := q.settle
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

theorem Done.pure (v : Valid P) (q : RawNodeProjection.Pure P) : Done P := by
  obtain ⟨a,b⟩ := ofNote_spec (PointerCover.Stack.score P).2
  obtain ⟨N,h⟩ := termName_halts epsilon_jump a
    (b ▸ small_limit (note_small (PointerCover.Stack.score P).1))
  refine .alt v (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left (orElse_left ?_))))⟩
  unfold RawNodeProjection.Pure at q
  rw [pureName,if_pos q]
  exact h f hf

theorem Done.block (p : Assembled U x) : Done (stem++U) := by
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

theorem Done.old (c : Covered epsStep P) : Done P := by
  obtain ⟨a,l⟩ := c
  induction a generalizing P with
  | mixed Q =>
    unfold Recipe.replay at l
    split at l
    next r =>
      obtain rfl := Option.some.inj l
      have v := (Covered.mixed (T:=epsStep) r).valid epsilon_jump
      obtain ⟨f,i,e⟩ := (transMixedQ_domain epsilon_jump).mpr r
      exact .leaf v ⟨f,fun f' hf => orElse_right (by rw [transMixedQ_mono hf e]; rfl)⟩
    next => cases l
  | path n ys =>
    have r := walk_reach l
    have v := (Covered.path (T:=epsStep) r).valid epsilon_jump
    obtain ⟨f,e⟩ := endpointE_halts epsilon_jump r
    exact .leaf v ⟨f,fun f' hf => orElse_left (e f' hf)⟩
  | add u v ih jh =>
    unfold Recipe.replay at l
    obtain ⟨U,a,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      have vu := Covered.valid (T:=epsStep) epsilon_jump ⟨u,a⟩
      have vv := Covered.valid (T:=epsStep) epsilon_jump ⟨v,b⟩
      exact (ih a).sum (by rw [peel vv]; exact jh b) vu (by rwa [peel vv])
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
      have vv := Covered.valid (T:=epsStep) epsilon_jump ⟨v,b⟩
      exact Done.times (by rw [peel vv]; exact ih b) (by rwa [peel vv])
        (by rw [peel vv]; exact (stableOK_iff vv).mp s) (isolatedOK_iff.mp t) (of_decide_eq_true k)
    next => cases l
  | back Q v ih =>
    unfold Recipe.replay at l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      exact (ih b).back (valid_iff_syntax.mpr s) (of_decide_eq_true t)
    next => cases l

theorem input_valid (h : CompositeInput P) : Valid P := by
  obtain ⟨_,b⟩ := h.complete
  exact (composite_ok b).valid

theorem CompositeInput.done (h : CompositeInput P) : Done P := by
  induction h with
  | old c => exact .old c
  | pure v q => exact .pure v q
  | block p => exact .block p
  | add u v s h p q => exact p.sum q (input_valid u) (input_valid v) s h
  | times u s h l p => exact p.times (input_valid u) s h l
  | back _ v w p => exact p.back v w

/-- **Halting on the whole class.** On every composite input the program returns with every
large budget. -/
theorem nameC_halts (h : CompositeInput P) :
    ∃ N, ∀ fuel, N ≤ fuel → (nameC fuel P).isSome = true := by
  obtain ⟨K,d⟩ := CompositeInput.done h
  obtain ⟨N,d⟩ := d K le_rfl
  exact ⟨max N K,fun f hf => firstSome_hits (c:=K) (d f (by omega)) (by omega)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC_halts
