import LogicUnity.CrossRepo.RoadCrossRootWqoXar
/-!
# CROSS-ROOT: the joint class over the wider blocks

* `OrdW`: as `OrdP`, with all tapes over a block of `WideT` as leaves. **`ordP_ordW`**: it contains `OrdP`.
* **`decOrdW`**: decided on valid ranked tapes, by the search `askB leafWB` (`ordW_ends`: it ends there). `rdX` is a finite search, not a usable program.
* `valW k P`: the term of the rank, by search to depth `k`; `valW_sound`: right on every tape; `OrdW.found`: every large depth is enough on the class.
* `termW`, `termW_spec`, `termW_all`: the normal term of the rank of a tape of the class; all its epsilon numbers are attained.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te unLift unLift_lift childOf childOf_iff)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound noteFor_complete noteFor_domain Clear)
namespace Wide
variable {U V W P Q : Pat} {x y a b : O} {n k i : ℕ} {A B t s e r : Te NA}

/-! ## The class -/

/-- **The joint class over the wider blocks.** -/
inductive OrdW : Pat → Prop
  | block {U : Pat} (h : WideT U) : OrdW (stem ++ U)
  | clear {P : Pat} (v : Valid P) (c : Clear P) : OrdW P
  | add {U D : Pat} (u : OrdW U) (v : OrdW (base++D)) (s : Stable U) (h : Isolated D) : OrdW (inflate U D)
  | times {D : Pat} (u : OrdW (base++D)) (s : Stable (base++D)) (h : Isolated D) (l : 0 < D.length) :
      OrdW (omegaPointer D)
  | back {P Q : Pat} (q : OrdW Q) (v : Valid P) (w : Unary P Q) : OrdW P

/-- **Every block of `BlkM` is a wide block.** -/
theorem blkM_wide (h : BlkM U) : WideT U := by
  obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr h)
  exact ⟨.leaf U,by rw [Bl.rows],by rw [Bl.ex,e]; rfl⟩

/-- **`OrdW` contains `OrdP`.** -/
theorem ordP_ordW (h : OrdP P) : OrdW P := by
  induction h with
  | block h => exact .block (blkM_wide h)
  | clear v c => exact .clear v c
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-! ## Leaves -/

/-- The term of the exponent of a wide block. -/
def rdW (U : Pat) : Option (Te NA) := match h : rdX U with
  | none => none
  | some e => some (toW e (rdX_reads h).1.1)

theorem rdW_reads (h : rdW U = some t) : Nw t ∧ AllW t ∧ Block U ((ω:O)^vw t) := by
  unfold rdW at h
  split at h
  · cases h
  next e q =>
  obtain ⟨⟨a,b⟩,c⟩ := rdX_reads q
  obtain rfl := Option.some.inj h
  obtain ⟨u,v⟩ := toW_spec e a
  exact ⟨u,(all_toW a).mpr b,by rw [v]; exact c⟩

theorem rdW_iff : (rdW U).isSome = true ↔ WideT U := by
  rw [← wideT_iff]
  unfold rdW
  split
  next q => rw [q]; exact iff_of_false (by simp) (by simp)
  next e q => exact iff_of_true rfl (Option.isSome_iff_exists.mpr ⟨e,q⟩)

theorem wide_block (h : WideT U) : ∃ t, (Nw t ∧ AllW t) ∧ Block U ((ω:O)^vw t) := by
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (rdW_iff.mpr h)
  obtain ⟨a,b,c⟩ := rdW_reads e
  exact ⟨t,⟨a,b⟩,c⟩

/-- The term of a clear tape or of a tape over a block. -/
def leafW (P : Pat) : Option (Te NA) :=
  ((noteFor P).map fun m => toW (noteT m) (noteT_spec m).1).orElse fun _ =>
    if P = stem ++ P.drop 3 then (rdW (P.drop 3)).map Te.pow else none

/-- The term `t` is the rank of the valid tape `P`. -/
structure RanksW (P : Pat) (t : Te NA) : Prop where
  valid : Valid P
  nf : Nw t
  rank : HasRankRaw P (vw t)

theorem RanksW.unique (h : RanksW P s) (k : RanksW P t) : s = t :=
  Te.val_inj h.nf k.nf (hasRankRaw_unique h.rank k.rank)

theorem leafW_sound (h : leafW P = some t) : RanksW P t := by
  rcases orElse_split h with h|h
  · obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,_,r⟩ := noteFor_sound e
    obtain ⟨p,q⟩ := noteT_spec m
    obtain ⟨p',q'⟩ := toW_spec _ p
    exact ⟨v,p',by rw [q',q]; exact r⟩
  · split at h
    swap; · cases h
    next c =>
    obtain ⟨A,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,_,b⟩ := rdW_reads e
    obtain ⟨p,q⟩ := Te.pow_spec n
    rw [c]
    exact ⟨b.root.valid,p,by rw [vw,q]; exact b.rank⟩

theorem leafW_iff : (leafW P).isSome = true ↔ (Valid P ∧ Clear P) ∨ ∃ U, P = stem ++ U ∧ WideT U := by
  constructor
  · intro h
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    rcases orElse_split h with h|h
    · obtain ⟨m,e,_⟩ := Option.map_eq_some_iff.mp h
      exact .inl ((noteFor_domain P).mp (by rw [e]; rfl))
    · split at h
      swap; · cases h
      next c =>
      obtain ⟨A,e,_⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨_,c,rdW_iff.mp (by rw [e]; rfl)⟩
  · rintro (⟨v,c⟩|⟨U,rfl,h⟩)
    · exact orElse_some' (by rw [Option.isSome_map,noteFor_complete v c]; rfl)
    · have d : (stem ++ U).drop 3 = U := rfl
      refine orElse_some ?_
      rw [d,if_pos rfl,Option.isSome_map]
      exact rdW_iff.mpr h

/-! ## The decision -/

def leafWB (P : Pat) : Bool := (leafW P).isSome

theorem clsW_iff : Cls leafWB P ↔ OrdW P := by
  constructor
  · intro h
    induction h with
    | leaf v h =>
      rcases leafW_iff.mp h with ⟨v,c⟩|⟨U,rfl,b⟩
      · exact .clear v c
      · exact .block b
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w
  · intro h
    induction h with
    | @block U h =>
      obtain ⟨A,_,b⟩ := wide_block h
      exact .leaf b.root.valid (leafW_iff.mpr (.inr ⟨U,rfl,h⟩))
    | clear v c => exact .leaf v (leafW_iff.mpr (.inl ⟨v,c⟩))
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w

theorem OrdW.valid (h : OrdW P) : Valid P := (clsW_iff.mpr h).valid

/-- **The search ends on every valid ranked tape**, and a finished answer is right. -/
theorem ordW_ends (v : Valid P) (r : Ranked P) : ∃ k b, askB leafWB k P = some b ∧ (b = true ↔ OrdW P) := by
  obtain ⟨k,h⟩ := askB_halts (lf:=leafWB) v r
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp h
  refine ⟨k,b,h,?_⟩
  cases b with
  | true => exact iff_of_true rfl (clsW_iff.mp (askB_in _ h))
  | false => exact iff_of_false (by simp) fun c => askB_cls (clsW_iff.mpr c) _ h

/-- **`OrdW` is decidable on valid ranked tapes.** -/
def decOrdW (v : Valid P) (r : Ranked P) : Decidable (OrdW P) :=
  @decidable_of_iff _ _ clsW_iff (decCls leafWB v r)

/-! ## Reading the term -/

def omegaW (rec : Pat → Option (Te NA)) (P : Pat) : Option (Te NA) :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).map fun t => Te.mulT t (Te.pow Te.one) else none

def sumW (rec : Pat → Option (Te NA)) (P : Pat) (c : ℕ) : Option (Te NA) :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun s => (rec (base++D)).map fun t => Te.add s t else none

def backW (rec : Pat → Option (Te NA)) (P : Pat) : Option (Te NA) :=
  (childOf P).bind fun Q => (rec Q).map fun t => if Raw.case P = .successor then Te.add t Te.one else t

/-- **The term of the rank**, by search to a given depth. -/
def valW : ℕ → Pat → Option (Te NA)
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafW P).orElse fun _ => omegaW (valW k) P).orElse fun _ => firstSome (sumW (valW k) P) P.length).orElse
        fun _ => backW (valW k) P
    else none

theorem omegaW_spec : Nw (Te.pow Te.one) ∧ vw (Te.pow Te.one) = ω := by
  obtain ⟨a,b⟩ := Te.one_spec (κ:=NA.pos)
  obtain ⟨c,d⟩ := Te.pow_spec a
  exact ⟨c,by rw [vw,d,b,opow_one]⟩

/-- **An answer is the rank**, on every tape. -/
theorem valW_sound : ∀ (k : ℕ) {P : Pat} {t : Te NA}, valW k P = some t → RanksW P t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have sound := @valW_sound k
    unfold valW at h
    split at h
    swap; · cases h
    next V =>
    have V := valid_iff_syntax.mpr V
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · exact leafW_sound h
        · unfold omegaW at h
          dsimp only at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨e,s,d,l⟩ := c
          obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨w,f,r⟩ := sound p
          obtain ⟨g,q⟩ := Te.mulT_spec f omegaW_spec.1
          have q' := omegaW_spec.2
          rw [vw] at q'
          refine ⟨V,g,?_⟩
          rw [vw,q,q',e]
          exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumW at h
        dsimp only at h
        split at h
        swap; · cases h
        next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨w,f,r⟩ := sound p
        obtain ⟨w',f',r'⟩ := sound q
        obtain ⟨g,q⟩ := Te.add_spec f f'
        refine ⟨V,g,?_⟩
        rw [vw,q,e]
        exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_,f,r⟩ := sound p
      have ur := unary_rank (childOf_iff.mp c) r
      split
      next h =>
        obtain ⟨g,q⟩ := Te.add_spec f (Te.one_spec (κ:=NA.pos)).1
        refine ⟨V,g,?_⟩
        rw [if_pos h] at ur
        rw [vw,q,(Te.one_spec (κ:=NA.pos)).2]
        exact ur
      next h =>
        rw [if_neg h] at ur
        exact ⟨V,f,ur⟩

def FoundW (P : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (valW k P).isSome = true

theorem FoundW.alt (v : Valid P) {N : ℕ} (h : ∀ k, N ≤ k →
    (((((leafW P).orElse fun _ => omegaW (valW k) P).orElse fun _ => firstSome (sumW (valW k) P) P.length).orElse
        fun _ => backW (valW k) P).isSome = true)) : FoundW P := by
  refine ⟨N+1,fun k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  rw [valW,if_pos (valid_iff_syntax.mp v)]
  exact h k (by omega)

theorem FoundW.leaf (v : Valid P) (h : (leafW P).isSome = true) : FoundW P :=
  .alt v (N:=0) fun _ _ => orElse_some' (orElse_some' (orElse_some' h))

theorem FoundW.sum {U D : Pat} (eu : FoundW U) (ed : FoundW (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : FoundW (inflate U D) := by
  rcases eq_or_ne D [] with rfl|dn
  · simpa [inflate,Lift] using eu
  rcases vu.base_len.lt_or_eq with two|two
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
      change base++Lift 0 D = base++D
      rw [Walk.lift_zero]
    rwa [e]
  have dp := List.length_pos_iff.mpr dn
  obtain ⟨N,eu⟩ := eu
  obtain ⟨M,ed⟩ := ed
  refine .alt (inflate_valid vu vd) (N:=max N M) fun k hk => orElse_some' (orElse_some ?_)
  have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length = U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
    rw [inflate,List.drop_left]; exact unLift_lift _ _
  unfold sumW
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (eu k (by omega))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ed k (by omega))
  rw [ha,hb]; rfl

/-- **On the class every large depth gives the term.** -/
theorem OrdW.found (h : OrdW P) : FoundW P := by
  induction h with
  | @block U h =>
    obtain ⟨A,_,b⟩ := wide_block h
    exact .leaf b.root.valid (leafW_iff.mpr (.inr ⟨U,rfl,h⟩))
  | clear v c => exact .leaf v (leafW_iff.mpr (.inl ⟨v,c⟩))
  | add u v s h iu iv => exact iu.sum iv u.valid v.valid s h
  | @times D u s h l iu =>
    obtain ⟨N,f⟩ := iu
    refine .alt (omega_valid u.valid l) (N:=N) fun k hk => orElse_some' (orElse_some' (orElse_some ?_))
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaW
    dsimp only
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr h,l⟩,Option.isSome_map]
    exact f k hk
  | back q v w iq =>
    obtain ⟨N,f⟩ := iq
    refine .alt v (N:=N) fun k hk => orElse_some ?_
    unfold backW
    rw [childOf_iff.mpr w,Option.bind_some,Option.isSome_map]
    exact f k hk

theorem OrdW.some (h : OrdW P) : ∃ k, (valW k P).isSome = true := by
  obtain ⟨N,h⟩ := h.found; exact ⟨N,h N le_rfl⟩

/-- **The normal term of the rank of a tape of the class.** The proof is not used in the run. -/
def termW (P : Pat) (p : OrdW P) : Te NA := (valW (Nat.find p.some) P).get (Nat.find_spec p.some)

theorem termW_spec (p : OrdW P) : RanksW P (termW P p) := valW_sound _ (Option.some_get _).symm

/-! ## The ranks -/

/-! ## All epsilon numbers of a rank are attained -/

theorem OrdW.all (h : OrdW P) : ∃ t, RanksW P t ∧ AllW t := by
  induction h with
  | block h =>
    obtain ⟨A,⟨a,c⟩,b⟩ := wide_block h
    obtain ⟨p,q⟩ := Te.pow_spec a
    exact ⟨_,⟨b.root.valid,p,by rw [vw,q]; exact b.rank⟩,allq_pow c⟩
  | clear v c =>
    obtain ⟨_,_,r⟩ := noteFor_sound (noteFor_complete v c)
    obtain ⟨p,q⟩ := noteT_spec _
    obtain ⟨p',q'⟩ := toW_spec _ p
    have e := q'.trans q
    exact ⟨_,⟨v,p',by rw [e]; exact r⟩,allW_small p' (e.trans_lt (note_e0 _))⟩
  | add u v s d iu iv =>
    obtain ⟨t,a,b⟩ := iu
    obtain ⟨t',a',b'⟩ := iv
    obtain ⟨p,q⟩ := Te.add_spec a.nf a'.nf
    exact ⟨_,⟨inflate_valid a.valid a'.valid,p,by rw [vw,q]; exact add_isolated a.valid s a'.valid d a.rank a'.rank⟩,allq_add b b'⟩
  | times u s d l iu =>
    obtain ⟨t,a,b⟩ := iu
    obtain ⟨p,q⟩ := Te.mulT_spec a.nf omegaW_spec.1
    have q' := omegaW_spec.2
    rw [vw] at q'
    exact ⟨_,⟨omega_valid a.valid l,p,by rw [vw,q,q']; exact omega_pointer_rank l a.valid s d a.rank⟩,
      allq_mulT b (allq_pow allq_one)⟩
  | back q v w iq =>
    obtain ⟨t,a,b⟩ := iq
    have ur := unary_rank w a.rank
    split_ifs at ur
    · obtain ⟨p,q⟩ := Te.add_spec a.nf (Te.one_spec (κ:=NA.pos)).1
      exact ⟨_,⟨v,p,by rw [vw,q,(Te.one_spec (κ:=NA.pos)).2]; exact ur⟩,allq_add b allq_one⟩
    · exact ⟨t,⟨v,a.nf,ur⟩,b⟩

theorem termW_all (p : OrdW P) : AllW (termW P p) := by
  obtain ⟨t,a,b⟩ := p.all
  rwa [(termW_spec p).unique a]


end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
