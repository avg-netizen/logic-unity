import LogicUnity.CrossRepo.RoadCrossRootOpsBlock
import LogicUnity.CrossRepo.RoadCrossRootLeafRest

/-!
# CROSS-ROOT: the joint class closed under products and powers

* `OrdP`: as `OrdZ`, with all tapes over a block of `BlkM` as leaves. `OrdZ.toP`: it contains `OrdZ`.
* **`decOrdP`**: decided on valid ranked tapes, by the search `askB leafPB` (`ordP_ends`: it ends there).
* `valP k P`: the term of the rank, by search to depth `k`; `valP_sound`: right on every tape; `OrdP.found`: every large depth is enough on the class.
* **`ordP_ranks`**: the ranks of the class are the values of the normal terms all of whose descriptions are attained (`AllAtt`);
  `otP_ranks`: the same for `Ot`. `rankP_least`: every set that contains 0, ω and the attained epsilon numbers and is
  closed under sum and power contains them. That they are such a set, so the least one: `rankP_is_least` in `RoadCrossRootOpsFacts`.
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
variable {U V W P Q : Pat} {D E : Desc} {x y a b : O} {n k i : ℕ} {A B t s e r : Te Ix}

/-! ## The class -/

/-- **The joint class with products and powers of blocks.** -/
inductive OrdP : Pat → Prop
  | block {U : Pat} (h : BlkM U) : OrdP (stem ++ U)
  | clear {P : Pat} (v : Valid P) (c : Clear P) : OrdP P
  | add {U D : Pat} (u : OrdP U) (v : OrdP (base++D)) (s : Stable U) (h : Isolated D) : OrdP (inflate U D)
  | times {D : Pat} (u : OrdP (base++D)) (s : Stable (base++D)) (h : Isolated D) (l : 0 < D.length) :
      OrdP (omegaPointer D)
  | back {P Q : Pat} (q : OrdP Q) (v : Valid P) (w : Unary P Q) : OrdP P

theorem OrdZ.toP (h : OrdZ P) : OrdP P := by
  induction h with
  | base h => exact .block (.tree h)
  | block h => exact .block (.asm h)
  | clear v c => exact .clear v c
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-! ## Leaves -/

/-- The term of a clear tape or of a tape over a block. -/
def leafP (P : Pat) : Option (Te Ix) :=
  ((noteFor P).map fun m => ofTmZ (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then (expQ (P.drop 3)).map Te.pow else none

/-- The term `t` is the rank of the valid tape `P`. -/
structure RanksT (P : Pat) (t : Te Ix) : Prop where
  valid : Valid P
  nf : Nz t
  rank : HasRankRaw P (vl t)

theorem RanksT.unique (h : RanksT P s) (k : RanksT P t) : s = t :=
  Te.val_inj h.nf k.nf (hasRankRaw_unique h.rank k.rank)

theorem leafP_sound (h : leafP P = some t) : RanksT P t := by
  rcases orElse_split h with h|h
  · obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,_,r⟩ := noteFor_sound e
    obtain ⟨p,q⟩ := Compose.Tm.ofNote_spec m.2
    obtain ⟨p',q'⟩ := ofTmZ_spec p
    exact ⟨v,p',by rw [q',q]; exact r⟩
  · split at h
    swap; · cases h
    next c =>
    obtain ⟨A,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,b⟩ := expQ_reads e
    obtain ⟨p,q⟩ := Te.pow_spec n
    rw [c]
    exact ⟨b.root.valid,p,by rw [vl,q]; exact b.rank⟩

theorem leafP_iff : (leafP P).isSome = true ↔ (Valid P ∧ Clear P) ∨ ∃ U, P = stem ++ U ∧ BlkM U := by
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
      exact .inr ⟨_,c,expQ_iff.mp (by rw [e]; rfl)⟩
  · rintro (⟨v,c⟩|⟨U,rfl,h⟩)
    · exact orElse_some' (by rw [Option.isSome_map,noteFor_complete v c]; rfl)
    · have d : (stem ++ U).drop 3 = U := rfl
      refine orElse_some ?_
      rw [d,if_pos rfl,Option.isSome_map]
      exact expQ_iff.mpr h

/-! ## The decision -/

def leafPB (P : Pat) : Bool := (leafP P).isSome

theorem clsP_iff : Cls leafPB P ↔ OrdP P := by
  constructor
  · intro h
    induction h with
    | leaf v h =>
      rcases leafP_iff.mp h with ⟨v,c⟩|⟨U,rfl,b⟩
      · exact .clear v c
      · exact .block b
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w
  · intro h
    induction h with
    | @block U h =>
      obtain ⟨A,_,b⟩ := h.reads
      exact .leaf b.root.valid (leafP_iff.mpr (.inr ⟨U,rfl,h⟩))
    | clear v c => exact .leaf v (leafP_iff.mpr (.inl ⟨v,c⟩))
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w

theorem OrdP.valid (h : OrdP P) : Valid P := (clsP_iff.mpr h).valid

/-- **The search ends on every valid ranked tape**, and a finished answer is right. -/
theorem ordP_ends (v : Valid P) (r : Ranked P) : ∃ k b, askB leafPB k P = some b ∧ (b = true ↔ OrdP P) := by
  obtain ⟨k,h⟩ := askB_halts (lf:=leafPB) v r
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp h
  refine ⟨k,b,h,?_⟩
  cases b with
  | true => exact iff_of_true rfl (clsP_iff.mp (askB_in _ h))
  | false => exact iff_of_false (by simp) fun c => askB_cls (clsP_iff.mpr c) _ h

/-- **`OrdP` is decidable on valid ranked tapes.** -/
def decOrdP (v : Valid P) (r : Ranked P) : Decidable (OrdP P) :=
  @decidable_of_iff _ _ clsP_iff (decCls leafPB v r)

/-! ## Reading the term -/

def omegaV (rec : Pat → Option (Te Ix)) (P : Pat) : Option (Te Ix) :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).map fun t => Te.mulT t (Te.pow Te.one) else none

def sumV (rec : Pat → Option (Te Ix)) (P : Pat) (c : ℕ) : Option (Te Ix) :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun s => (rec (base++D)).map fun t => Te.add s t else none

def backV (rec : Pat → Option (Te Ix)) (P : Pat) : Option (Te Ix) :=
  (childOf P).bind fun Q => (rec Q).map fun t => if Raw.case P = .successor then Te.add t Te.one else t

/-- **The term of the rank**, by search to a given depth. -/
def valP : ℕ → Pat → Option (Te Ix)
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafP P).orElse fun _ => omegaV (valP k) P).orElse fun _ => firstSome (sumV (valP k) P) P.length).orElse
        fun _ => backV (valP k) P
    else none

theorem omega_spec : Nz (Te.pow Te.one) ∧ vl (Te.pow Te.one) = ω := by
  obtain ⟨a,b⟩ := Te.one_spec (κ:=Ix.pos)
  obtain ⟨c,d⟩ := Te.pow_spec a
  exact ⟨c,by rw [vl,d,b,opow_one]⟩

/-- **An answer is the rank**, on every tape. -/
theorem valP_sound : ∀ (k : ℕ) {P : Pat} {t : Te Ix}, valP k P = some t → RanksT P t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have sound := @valP_sound k
    unfold valP at h
    split at h
    swap; · cases h
    next V =>
    have V := valid_iff_syntax.mpr V
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · exact leafP_sound h
        · unfold omegaV at h
          dsimp only at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨e,s,d,l⟩ := c
          obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨w,f,r⟩ := sound p
          obtain ⟨g,q⟩ := Te.mulT_spec f omega_spec.1
          have q' := omega_spec.2
          rw [vl] at q'
          refine ⟨V,g,?_⟩
          rw [vl,q,q',e]
          exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumV at h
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
        rw [vl,q,e]
        exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_,f,r⟩ := sound p
      have ur := unary_rank (childOf_iff.mp c) r
      split
      next h =>
        obtain ⟨g,q⟩ := Te.add_spec f (Te.one_spec (κ:=Ix.pos)).1
        refine ⟨V,g,?_⟩
        rw [if_pos h] at ur
        rw [vl,q,(Te.one_spec (κ:=Ix.pos)).2]
        exact ur
      next h =>
        rw [if_neg h] at ur
        exact ⟨V,f,ur⟩

def FoundP (P : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (valP k P).isSome = true

theorem FoundP.alt (v : Valid P) {N : ℕ} (h : ∀ k, N ≤ k →
    (((((leafP P).orElse fun _ => omegaV (valP k) P).orElse fun _ => firstSome (sumV (valP k) P) P.length).orElse
        fun _ => backV (valP k) P).isSome = true)) : FoundP P := by
  refine ⟨N+1,fun k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  rw [valP,if_pos (valid_iff_syntax.mp v)]
  exact h k (by omega)

theorem FoundP.leaf (v : Valid P) (h : (leafP P).isSome = true) : FoundP P :=
  .alt v (N:=0) fun _ _ => orElse_some' (orElse_some' (orElse_some' h))

theorem FoundP.sum {U D : Pat} (eu : FoundP U) (ed : FoundP (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : FoundP (inflate U D) := by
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
  unfold sumV
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (eu k (by omega))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ed k (by omega))
  rw [ha,hb]; rfl

/-- **On the class every large depth gives the term.** -/
theorem OrdP.found (h : OrdP P) : FoundP P := by
  induction h with
  | @block U h =>
    obtain ⟨A,_,b⟩ := h.reads
    exact .leaf b.root.valid (leafP_iff.mpr (.inr ⟨U,rfl,h⟩))
  | clear v c => exact .leaf v (leafP_iff.mpr (.inl ⟨v,c⟩))
  | add u v s h iu iv => exact iu.sum iv u.valid v.valid s h
  | @times D u s h l iu =>
    obtain ⟨N,f⟩ := iu
    refine .alt (omega_valid u.valid l) (N:=N) fun k hk => orElse_some' (orElse_some' (orElse_some ?_))
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaV
    dsimp only
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr h,l⟩,Option.isSome_map]
    exact f k hk
  | back q v w iq =>
    obtain ⟨N,f⟩ := iq
    refine .alt v (N:=N) fun k hk => orElse_some ?_
    unfold backV
    rw [childOf_iff.mpr w,Option.bind_some,Option.isSome_map]
    exact f k hk

theorem OrdP.some (h : OrdP P) : ∃ k, (valP k P).isSome = true := by
  obtain ⟨N,h⟩ := h.found; exact ⟨N,h N le_rfl⟩

/-- **The normal term of the rank of a tape of the class.** The proof is not used in the run. -/
def termP (P : Pat) (p : OrdP P) : Te Ix := (valP (Nat.find p.some) P).get (Nat.find_spec p.some)

theorem termP_spec (p : OrdP P) : RanksT P (termP P p) := valP_sound _ (Option.some_get _).symm

/-! ## The ranks -/

/-- Every description in the term is attained. -/
def AllAtt : Te Ix → Prop
  | .z => True
  | .pw e r => AllAtt e ∧ AllAtt r
  | .ep D r => Att D.d ∧ AllAtt r

theorem all_cons : AllAtt (Te.cons e r) ↔ AllAtt e ∧ AllAtt r := by
  unfold Te.cons
  split
  · simp only [AllAtt,and_true]
  · rfl

theorem all_split (h : AllAtt t) (q : Te.split t = Option.some (e,r)) : AllAtt e ∧ AllAtt r := by
  cases t with
  | z => cases q
  | pw a b => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q); exact h
  | ep D b => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q); exact ⟨⟨h.1,trivial⟩,h.2⟩

theorem all_place (h : AllAtt e) (k : AllAtt s) : AllAtt (Te.place e s) := by
  unfold Te.place
  split
  · exact all_cons.mpr ⟨h,trivial⟩
  · split_ifs
    · exact k
    · exact all_cons.mpr ⟨h,k⟩

theorem all_add : ∀ {s t : Te Ix}, AllAtt s → AllAtt t → AllAtt (Te.add s t)
  | .z, _, _, k => k
  | .pw _ _, _, h, k => all_place h.1 (all_add h.2 k)
  | .ep _ _, _, h, k => all_place ⟨h.1,trivial⟩ (all_add h.2 k)

theorem all_pow (h : AllAtt e) : AllAtt (Te.pow e) := all_cons.mpr ⟨h,trivial⟩

theorem all_one : AllAtt Te.one := all_pow (e:=.z) trivial

theorem all_lead (h : AllAtt t) : AllAtt (Te.lead t) := by
  unfold Te.lead
  split
  · trivial
  next e r q => exact (all_split h q).1

theorem all_mulPow (h : AllAtt s) (k : AllAtt t) : AllAtt (Te.mulPow s t) := by
  unfold Te.mulPow
  split_ifs
  · exact h
  · exact all_pow (all_add (all_lead h) k)

theorem all_mulGo (h : AllAtt t) : ∀ {s : Te Ix}, AllAtt s → AllAtt (Te.mulGo t s)
  | .z, _ => trivial
  | .pw _ _, k => all_add (all_mulPow h k.1) (all_mulGo h k.2)
  | .ep _ _, k => all_add (all_mulPow h ⟨k.1,trivial⟩) (all_mulGo h k.2)

theorem all_mulT (h : AllAtt t) (k : AllAtt s) : AllAtt (Te.mulT t s) := by
  unfold Te.mulT
  split_ifs
  · trivial
  · exact all_mulGo h k

theorem all_sub : ∀ {a : Te Ix} (d : Te Ix), AllAtt a → AllAtt (Te.sub a d)
  | .z, _, _ => trivial
  | .pw e r, d, h => by
    unfold Te.sub
    split
    · exact h
    · split_ifs
      · exact all_sub _ h.2
      · exact h
  | .ep D r, d, h => by
    unfold Te.sub
    split
    · exact h
    · split_ifs
      · exact all_sub _ h.2
      · exact h

theorem all_powStep (h : AllAtt t) (k : AllAtt e) : AllAtt (Te.powStep t e) := by
  unfold Te.powStep
  split_ifs
  · exact h
  · exact all_pow (all_pow (all_sub _ k))
  · exact all_pow (all_mulPow (all_lead h) k)

theorem all_powGo (h : AllAtt t) : ∀ {s : Te Ix}, AllAtt s → AllAtt (Te.powGo t s)
  | .z, _ => all_one
  | .pw _ _, k => all_mulT (all_powStep h k.1) (all_powGo h k.2)
  | .ep _ _, k => all_mulT (all_powStep h ⟨k.1,trivial⟩) (all_powGo h k.2)

theorem all_opowT (h : AllAtt t) (k : AllAtt s) : AllAtt (Te.opowT t s) := by
  unfold Te.opowT
  split_ifs
  · exact all_one
  · trivial
  · exact all_one
  · exact all_powGo h k

theorem all_low : ∀ {t : Te Ix}, vl t < powerLimit → AllAtt t
  | .z, _ => trivial
  | .pw e r, h => ⟨all_low (lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans le_self_add) h),
      all_low (lt_of_le_of_lt le_add_self h)⟩
  | .ep D r, h => by
    rw [vl_ep] at h
    exact ⟨(dig_rank D.ok).mp (.inl (lt_of_le_of_lt le_self_add h)),all_low (lt_of_le_of_lt le_add_self h)⟩

theorem BlkM.all (h : BlkM U) : ∃ A, ReadsP U A ∧ AllAtt A := by
  induction h with
  | @tree U h =>
    obtain ⟨s,rfl,h⟩ := h
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    have r := s.reads h
    refine ⟨.ep ⟨D,r.ok⟩ .z,⟨atom_nz _,?_⟩,Tr.att s (D:=D) h,trivial⟩
    rw [vl_atom,D.rank_eps]; exact r.block
  | @asm U x h =>
    obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (asmI_iff.mpr ⟨x,h⟩)
    have r := asmI_reads e
    refine ⟨A,r,all_low ((right_le_opow _ one_lt_omega0).trans_lt ?_)⟩
    rw [hasRankRaw_unique r.2.rank h.block.rank]; exact h.bound
  | mul _ _ u v =>
    obtain ⟨A,a,b⟩ := u
    obtain ⟨B,c,d⟩ := v
    exact ⟨_,a.mul c,all_add b d⟩
  | pow _ _ l u v =>
    obtain ⟨A,a,b⟩ := u
    obtain ⟨B,c,d⟩ := v
    exact ⟨_,a.power c l,all_mulPow b d⟩
  | self _ l u =>
    obtain ⟨A,a,b⟩ := u
    exact ⟨_,a.self l,all_mulPow b b⟩

theorem OrdP.all (h : OrdP P) : ∃ t, RanksT P t ∧ AllAtt t := by
  induction h with
  | block h =>
    obtain ⟨A,⟨a,b⟩,c⟩ := h.all
    obtain ⟨p,q⟩ := Te.pow_spec a
    exact ⟨_,⟨b.root.valid,p,by rw [vl,q]; exact b.rank⟩,all_pow c⟩
  | clear v c =>
    obtain ⟨_,_,r⟩ := noteFor_sound (noteFor_complete v c)
    obtain ⟨t,a,_,e⟩ := low_term (Compose.small_limit (note_lt _))
    exact ⟨t,⟨v,a,e ▸ r⟩,all_low (e.trans_lt (Compose.small_limit (note_lt _)))⟩
  | add u v s d iu iv =>
    obtain ⟨t,a,b⟩ := iu
    obtain ⟨t',a',b'⟩ := iv
    obtain ⟨p,q⟩ := Te.add_spec a.nf a'.nf
    exact ⟨_,⟨inflate_valid a.valid a'.valid,p,by rw [vl,q]; exact add_isolated a.valid s a'.valid d a.rank a'.rank⟩,all_add b b'⟩
  | times u s d l iu =>
    obtain ⟨t,a,b⟩ := iu
    obtain ⟨p,q⟩ := Te.mulT_spec a.nf omega_spec.1
    have q' := omega_spec.2
    rw [vl] at q'
    exact ⟨_,⟨omega_valid a.valid l,p,by rw [vl,q,q']; exact omega_pointer_rank l a.valid s d a.rank⟩,
      all_mulT b (all_pow all_one)⟩
  | back q v w iq =>
    obtain ⟨t,a,b⟩ := iq
    have ur := unary_rank w a.rank
    split_ifs at ur
    · obtain ⟨p,q⟩ := Te.add_spec a.nf (Te.one_spec (κ:=Ix.pos)).1
      exact ⟨_,⟨v,p,by rw [vl,q,(Te.one_spec (κ:=Ix.pos)).2]; exact ur⟩,all_add b all_one⟩
    · exact ⟨t,⟨v,a.nf,ur⟩,b⟩

theorem termP_all (p : OrdP P) : AllAtt (termP P p) := by
  obtain ⟨t,a,b⟩ := p.all
  rwa [(termP_spec p).unique a]

/-! ## Every such term is written -/

theorem powB_blk : ∀ {t : Te Ix}, AllAtt t → BlkM (powB t)
  | .z, _ => .asm unit_asm
  | .pw e r, h => .mul (.pow (.asm atom_asm) (powB_blk h.1) (by decide)) (powB_blk h.2)
  | .ep D r, h => .mul (.tree ⟨treeW D.d,treeW_rows D.d,by rw [treeW_desc D.ok h.1]; rfl⟩) (powB_blk h.2)

theorem piece_inP (h : BlkM U) (b : Block U x) (k : OrdP (tapeZ r)) : OrdP (base ++ stack (Above.leaf ++ U) (partsZ r)) := by
  have p : Solid (Above.leaf ++ U) x := b.powered
  have e : base ++ (Above.leaf ++ U) = stem ++ U := (List.append_assoc ..).symm
  rcases partsZ_solid r with rfl|q
  · rw [partsZ,stack_opsNil,e]; exact .block h
  · rw [stack_eq]
    exact .add (e ▸ .block h) k p.st q.iso

/-- **The tape of a term with attained descriptions lies in the class.** No normality is needed. -/
theorem tapeZ_inP : ∀ {t : Te Ix}, AllAtt t → OrdP (tapeZ t)
  | .z, _ => by rw [tapeZ,partsZ,List.append_nil]; exact start_in.toP
  | .pw e r, h => piece_inP (powB_blk h.1) (powB_block e) (tapeZ_inP h.2)
  | .ep D r, h => piece_inP (.tree ⟨treeW D.d,treeW_rows D.d,by rw [treeW_desc D.ok h.1]; rfl⟩)
      (tapeW_reads D.ok).block (tapeZ_inP h.2)

/-- `x` is the rank of a tape of `OrdP`. -/
def RankP (x : O) : Prop := ∃ P, OrdP P ∧ HasRankRaw P x

theorem all_iff (n : Nz t) : AllAtt t ↔ RankP (vl t) := by
  constructor
  · exact fun h => ⟨_,tapeZ_inP h,(tapeZ_rank t).2⟩
  · rintro ⟨P,h,r⟩
    obtain ⟨s,a,b⟩ := h.all
    rwa [a.unique ⟨a.valid,n,r⟩] at b

theorem tapeZ_iffP (n : Nz t) : OrdP (tapeZ t) ↔ AllAtt t :=
  ⟨fun h => (all_iff n).mpr ⟨_,h,(tapeZ_rank t).2⟩,tapeZ_inP⟩

/-- **The ranks of the class.** -/
theorem ordP_ranks : RankP x ↔ ∃ t : Te Ix, Nz t ∧ AllAtt t ∧ vl t = x := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨t,a,b⟩ := h.all
    exact ⟨t,a.nf,b,hasRankRaw_unique a.rank r⟩
  · rintro ⟨t,a,b,rfl⟩
    exact (all_iff a).mp b

/-- Every description in a term of `Ot` is attained. -/
def AttO : Ot → Prop
  | .z => True
  | .ep D r => Att D ∧ AttO r
  | .pw e r => AttO e ∧ AttO r

theorem toTe_all : ∀ (t : Ot) (h : t.Nf), AllAtt (toTe t h) ↔ AttO t
  | .z, _ => Iff.rfl
  | .ep _ r, h => and_congr_right fun _ => toTe_all r h.2.1
  | .pw e r, h => by rw [toTe,all_cons,toTe_all e,toTe_all r]; rfl

/-- **For `Ot`**: the value of a normal term is a rank of the class exactly if all its descriptions are attained. -/
theorem otP_ranks {t : Ot} (h : t.Nf) : RankP t.val ↔ AttO t := by
  obtain ⟨a,b⟩ := toTe_spec t h
  rw [← toTe_all t h,all_iff a,b]

/-- The condition is decided by reading the term. -/
def allB : Te Ix → Bool
  | .z => true
  | .pw e r => allB e && allB r
  | .ep D r => attB D.d && allB r

theorem allB_iff : ∀ t : Te Ix, allB t = true ↔ AllAtt t
  | .z => iff_of_true rfl trivial
  | .pw e r => by rw [allB,Bool.and_eq_true,allB_iff e,allB_iff r]; rfl
  | .ep D r => by rw [allB,Bool.and_eq_true,attB_iff,allB_iff r]; rfl

/-! ## Closure -/

theorem RankP.add (h : RankP x) (k : RankP y) : RankP (x+y) := by
  obtain ⟨s,a,b,rfl⟩ := ordP_ranks.mp h
  obtain ⟨t,c,d,rfl⟩ := ordP_ranks.mp k
  obtain ⟨p,q⟩ := Te.add_spec a c
  exact ordP_ranks.mpr ⟨_,p,all_add b d,q⟩

theorem RankP.mul (h : RankP x) (k : RankP y) : RankP (x*y) := by
  obtain ⟨s,a,b,rfl⟩ := ordP_ranks.mp h
  obtain ⟨t,c,d,rfl⟩ := ordP_ranks.mp k
  obtain ⟨p,q⟩ := Te.mulT_spec a c
  exact ordP_ranks.mpr ⟨_,p,all_mulT b d,q⟩

theorem RankP.pow (h : RankP x) (k : RankP y) : RankP (x^y) := by
  obtain ⟨s,a,b,rfl⟩ := ordP_ranks.mp h
  obtain ⟨t,c,d,rfl⟩ := ordP_ranks.mp k
  obtain ⟨p,q⟩ := Te.opowT_spec a c
  exact ordP_ranks.mpr ⟨_,p,all_opowT b d,q⟩

theorem rankP_eps (ok : D.Ok) (h : Att D) : RankP D.rank :=
  ⟨_,(tapeW_ordZ ok h).toP,(tapeW_reads ok).block.rank⟩

/-- **The least set**: every set of ordinals that contains 0, ω and the attained epsilon numbers and is closed under sum and power contains
all ranks of the class. (The ranks themselves form such a set: `RankP.add`, `RankP.pow`, `rankP_eps`.) -/
theorem rankP_least (S : O → Prop) (z : S 0) (w : S ω) (e : ∀ D : Desc, D.Ok → Att D → S D.rank)
    (add : ∀ x y, S x → S y → S (x+y)) (pow : ∀ x y, S x → S y → S (x^y)) (h : RankP x) : S x := by
  obtain ⟨t,n,b,rfl⟩ := ordP_ranks.mp h
  clear h n
  induction t with
  | z => exact z
  | pw a r ia ir => exact add _ _ (pow _ _ w (ia b.1)) (ir b.2)
  | ep D r ir => rw [vl_ep]; exact add _ _ (e _ D.ok b.1) (ir b.2)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordP_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rankP_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdP
