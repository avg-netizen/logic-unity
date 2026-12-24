import LogicUnity.CrossRepo.RoadCrossRootTreeOrd
import LogicUnity.CrossRepo.RoadCrossRootLeafRun
import LogicUnity.CrossRepo.RoadCrossRootJointParts

/-!
# CROSS-ROOT: reading the closure without a budget

`ordZ n k` takes a budget `n` for the leaves and a depth `k`. Here the leaf budget is gone and the
depth is searched for.

* `leafF P`: the reader of a leaf, no budget. `leafF_sound`: what it returns is the rank. `leafF_base`,
  `leafF_block`, `leafF_clear`: three kinds of tapes on which it returns.
* `askF k P`: three answers. `some (some t)`: `t` is read; `some none`: every way was followed to
  its end and none reads `P`; `none`: the depth `k` was not enough.
* `OrdL`: the closure of the tapes read by `leafF`; `OrdZ.toL`: it contains `OrdZ`.
* `askF_sound`, `askF_mono`, `askF_in`, `askF_ordL` (yes only in the class, no only outside),
  **`askF_halts`**: on a valid ranked tape some depth is enough, for both answers.

The depth is found by search. No bound computed from the tape is proved.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift unLift_lift childOf childOf_iff)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound noteFor_complete Clear)
variable {U V P Q : Pat} {D E : Desc} {x y X Y a b : O} {n k : ℕ}

/-! ## Leaves -/

def leafF (P : Pat) : Option Ot :=
  ((noteFor P).map fun m => .ofTm (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then
      ((descT (P.drop 3)).map fun D => .ep D .z).orElse fun _ =>
        (Compose.Tm.expo (pathQ (rowsFuel (P.drop 3).length)) ((P.drop 3).length+1) (P.drop 3)).map
          fun A => .pw (.ofTm A) .z
    else none

theorem leafF_sound {t : Ot} (h : leafF P = some t) : Ranks P t := by
  unfold leafF at h
  rcases orElse_split h with h|h
  · obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,_,r⟩ := noteFor_sound e
    obtain ⟨p,q⟩ := Compose.Tm.ofNote_spec m.2
    obtain ⟨p',q'⟩ := Ot.ofTm_spec p
    refine ⟨v,p',?_⟩
    rw [q',q]
    exact r
  · split at h
    next c =>
      rcases orElse_split h with h|h
      · obtain ⟨D,e,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := descT_sound e
        rw [c]
        refine ⟨r.block.root.valid,Ot.ep_nf r.ok,?_⟩
        rw [Ot.ep_val]
        exact r.block.rank
      · obtain ⟨A,e,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [pathQ_eq] at e
        have r := Compose.Tm.expo_reads
          (fun h => Compose.Tm.pathLeaf_sound epsilon_jump _ h) _ e
        obtain ⟨p,q⟩ := Ot.ofTm_spec r.1
        have b := r.2
        rw [c]
        refine ⟨b.root.valid,⟨p,trivial,opow_pos _ omega0_pos⟩,?_⟩
        rw [Ot.val,Ot.val,add_zero,q]
        exact b.rank
    next => cases h

/-- The leaf reader returns on every tape with rows of the recursive class. -/
theorem leafF_base (h : TreeBase U) : (leafF (stem ++ U)).isSome = true := by
  have d : (stem ++ U).drop 3 = U := rfl
  refine orElse_some ?_
  rw [d,if_pos rfl]
  exact orElse_some' (by rw [Option.isSome_map]; exact (descT_class U).mpr h)

/-- It returns on every assembled block. -/
theorem leafF_block (h : Assembled U x) : (leafF (stem ++ U)).isSome = true := by
  obtain ⟨_,hb,_⟩ := h
  obtain ⟨N,f⟩ := Compose.Tm.builds_ex hb
  obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (f N le_rfl _ (Nat.lt_succ_self _))
  have d : (stem ++ U).drop 3 = U := rfl
  refine orElse_some ?_
  rw [d,if_pos rfl]
  refine orElse_some ?_
  rw [Option.isSome_map,pathQ_eq]
  rw [expo_enough N U.length _ _ _ le_rfl e]
  rfl

theorem leafF_clear (v : Valid P) (c : Clear P) : (leafF P).isSome = true :=
  orElse_some' (by rw [Option.isSome_map,noteFor_complete v c]; rfl)

/-! ## Three answers -/

/-- An answer: `none` is "not finished", `some none` is "no". -/
abbrev Ans := Option (Option Ot)

/-- Take the first yes; a no passes on; an unfinished search stops everything. -/
def Ans.or (r : Ans) (s : Unit → Ans) : Ans :=
  r.bind fun | some t => some (some t) | none => s ()

theorem Ans.or_yes {r : Ans} {s : Unit → Ans} {t : Ot} (h : r.or s = some (some t)) :
    r = some (some t) ∨ s () = some (some t) := by
  rcases r with _|_|r
  · cases h
  · exact .inr h
  · exact .inl h

theorem Ans.or_no {r : Ans} {s : Unit → Ans} (h : r.or s = some none) :
    r = some none ∧ s () = some none := by
  rcases r with _|_|r
  · cases h
  · exact ⟨rfl,h⟩
  · cases h

theorem Ans.or_done {r : Ans} {s : Unit → Ans} (h : r.isSome = true) (k : (s ()).isSome = true) :
    (r.or s).isSome = true := by
  rcases r with _|_|r
  · cases h
  · exact k
  · rfl

/-- `r'` agrees with `r` wherever `r` is finished. -/
def AnsExt (r r' : Ans) : Prop := ∀ q, r = some q → r' = some q

theorem AnsExt.or {r r' : Ans} {s s' : Unit → Ans} (h : AnsExt r r') (k : AnsExt (s ()) (s' ())) :
    AnsExt (r.or s) (r'.or s') := by
  intro q e
  rcases r with _|_|r
  · cases e
  · rw [h _ rfl]; exact k _ e
  · rw [h _ rfl]; exact e

theorem AnsExt.map {r r' : Ans} (f : Option Ot → Option Ot) (h : AnsExt r r') :
    AnsExt (r.map f) (r'.map f) := by
  intro q e
  obtain ⟨p,e',rfl⟩ := Option.map_eq_some_iff.mp e
  rw [h _ e']; rfl

def firstA (f : ℕ → Ans) : ℕ → Ans
  | 0 => some none
  | k+1 => (firstA f k).or fun _ => f k

theorem firstA_yes {f : ℕ → Ans} {t : Ot} : ∀ {n : ℕ}, firstA f n = some (some t) →
    ∃ c, f c = some (some t)
  | 0, h => by cases h
  | n+1, h => by
    rcases Ans.or_yes h with h|h
    · exact firstA_yes h
    · exact ⟨n,h⟩

theorem firstA_no {f : ℕ → Ans} : ∀ {n : ℕ}, firstA f n = some none → ∀ c < n, f c = some none
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | n+1, h, c, l => by
    obtain ⟨h,k⟩ := Ans.or_no h
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact firstA_no h c l
    · exact k

theorem firstA_done {f : ℕ → Ans} : ∀ {n : ℕ}, (∀ c < n, (f c).isSome = true) →
    (firstA f n).isSome = true
  | 0, _ => rfl
  | n+1, h => Ans.or_done (firstA_done fun c l => h c (by omega)) (h n (Nat.lt_succ_self n))

theorem firstA_ext {f g : ℕ → Ans} (h : ∀ c, AnsExt (f c) (g c)) : ∀ n, AnsExt (firstA f n) (firstA g n)
  | 0 => fun _ e => e
  | n+1 => (firstA_ext h n).or (h n)

/-! ## The search -/

def omegaA (rec : Pat → Ans) (P : Pat) : Ans :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).map (Option.map .times) else some none

def sumA (rec : Pat → Ans) (P : Pat) (c : ℕ) : Ans :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun
      | none => some none
      | some s => (rec (base++D)).map (Option.map fun t => .add s t)
  else some none

def backA (rec : Pat → Ans) (P : Pat) : Ans :=
  match childOf P with
  | none => some none
  | some Q => (rec Q).map
      (Option.map fun t => if Raw.case P = .successor then .add t .one else t)

def askF : ℕ → Pat → Ans
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      match leafF P with
      | some t => some (some t)
      | none => (omegaA (askF k) P).or fun _ => (firstA (sumA (askF k) P) P.length).or
          fun _ => backA (askF k) P
    else some none

/-- **A term that is read is the rank of the tape.** No hypothesis on the tape. -/
theorem askF_sound : ∀ (k : ℕ) {P : Pat} {t : Ot}, askF k P = some (some t) → Ranks P t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have sound := @askF_sound k
    unfold askF at h
    split at h
    next V =>
      have V := valid_iff_syntax.mpr V
      split at h
      next u e =>
        obtain rfl : u = t := by injection h with h; injection h
        exact leafF_sound e
      next =>
      rcases Ans.or_yes h with h|h
      · unfold omegaA at h
        dsimp only at h
        split at h
        next c =>
          obtain ⟨e,s,d,l⟩ := c
          obtain ⟨u',p,h⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨w,f,r⟩ := sound p
          obtain ⟨g,q⟩ := Ot.times_spec f
          refine ⟨V,g,?_⟩
          rw [q,e]
          exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
        next => cases h
      rcases Ans.or_yes h with h|h
      · obtain ⟨c,h⟩ := firstA_yes h
        unfold sumA at h
        dsimp only at h
        split at h
        next c =>
          obtain ⟨_,e,s,d⟩ := c
          obtain ⟨u',p,h⟩ := Option.bind_eq_some_iff.mp h
          rcases u' with _|u
          · cases h
          obtain ⟨v',q,h⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨v,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨w,f,r⟩ := sound p
          obtain ⟨w',f',r'⟩ := sound q
          obtain ⟨g,q⟩ := Ot.add_spec f f'
          refine ⟨V,g,?_⟩
          rw [q,e]
          exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
        next => cases h
      · unfold backA at h
        split at h
        next => cases h
        next Q c =>
        obtain ⟨u',p,h⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_,f,r⟩ := sound p
        have ur := unary_rank (childOf_iff.mp c) r
        split
        next h =>
          obtain ⟨g,q⟩ := Ot.add_spec f Ot.one_nf
          refine ⟨V,g,?_⟩
          rw [if_pos h] at ur
          rw [q,Ot.one_val]
          exact ur
        next h =>
          rw [if_neg h] at ur
          exact ⟨V,f,ur⟩
    next => cases h

/-- **A finished answer stays the same at greater depth.** -/
theorem askF_succ : ∀ (k : ℕ) (P : Pat), AnsExt (askF k P) (askF (k+1) P)
  | 0, _ => fun _ h => by cases h
  | k+1, P => by
    have ih := askF_succ k
    rw [askF,askF.eq_2 P (k+1)]
    split
    · split
      · exact fun _ h => h
      · refine .or ?_ (.or (firstA_ext (fun c => ?_) _) ?_)
        · unfold omegaA
          dsimp only
          split
          · exact (ih _).map _
          · exact fun _ h => h
        · unfold sumA
          dsimp only
          split
          · intro q e
            obtain ⟨u,p,e⟩ := Option.bind_eq_some_iff.mp e
            rw [ih _ _ p]
            rcases u with _|u
            · exact e
            · exact (ih _).map _ _ e
          · exact fun _ h => h
        · unfold backA
          split
          · exact fun _ h => h
          · exact (ih _).map _
    · exact fun _ h => h

theorem askF_mono {j k : ℕ} (l : j ≤ k) (P : Pat) : AnsExt (askF j P) (askF k P) := by
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => askF_succ _ _ _ (ih _ h)

theorem askF_unique {j k : ℕ} {r s : Option Ot} (h : askF j P = some r) (h' : askF k P = some s) :
    r = s := by
  have a := askF_mono (le_max_left j k) P _ h
  have b := askF_mono (le_max_right j k) P _ h'
  exact Option.some.inj (a.symm.trans b)

/-! ## A no is a no -/

theorem askF_no (v : Valid P) (h : askF (k+1) P = some none) :
    leafF P = none ∧ omegaA (askF k) P = some none ∧
      (∀ c < P.length, sumA (askF k) P c = some none) ∧ backA (askF k) P = some none := by
  rw [askF,if_pos (valid_iff_syntax.mp v)] at h
  split at h
  · cases h
  next e =>
  obtain ⟨a,h⟩ := Ans.or_no h
  obtain ⟨b,h⟩ := Ans.or_no h
  exact ⟨e,a,fun c l => firstA_no b c l,h⟩

theorem map_no {r : Ans} {f : Ot → Ot} (h : r.map (Option.map f) = some none) : r = some none := by
  rcases r with _|_|r
  · cases h
  · rfl
  · cases h

/-- The closure of the tapes read by `leafF` under isolated sums, ω-pointers and unary calls. -/
inductive OrdL : Pat → Prop
  | leaf {P : Pat} (h : (leafF P).isSome = true) : OrdL P
  | add {U D : Pat} (u : OrdL U) (v : OrdL (base++D)) (s : Stable U) (h : Isolated D) :
      OrdL (inflate U D)
  | times {D : Pat} (u : OrdL (base++D)) (s : Stable (base++D)) (h : Isolated D)
      (l : 0 < D.length) : OrdL (omegaPointer D)
  | back {P Q : Pat} (q : OrdL Q) (v : Valid P) (w : Unary P Q) : OrdL P

theorem OrdL.valid (h : OrdL P) : Valid P := by
  induction h with
  | leaf h => obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp h; exact (leafF_sound e).valid
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact omega_valid u l
  | back _ v _ _ => exact v

theorem OrdL.ranked (h : OrdL P) : Ranked P := by
  induction h with
  | leaf h => obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp h; exact ⟨_,(leafF_sound e).rank⟩
  | add u v s d iu iv =>
    obtain ⟨_,a⟩ := iu
    obtain ⟨_,b⟩ := iv
    exact ⟨_,add_isolated u.valid s v.valid d a b⟩
  | times u s d l iu => obtain ⟨_,a⟩ := iu; exact ⟨_,omega_pointer_rank l u.valid s d a⟩
  | back _ _ w iq => obtain ⟨_,a⟩ := iq; exact ⟨_,unary_rank w a⟩

/-- **The class contains the whole closure `OrdZ`.** -/
theorem OrdZ.toL (h : OrdZ P) : OrdL P := by
  induction h with
  | base h => exact .leaf (leafF_base h)
  | block h => exact .leaf (leafF_block h)
  | clear v c => exact .leaf (leafF_clear v c)
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-- **No tape of the class gets the answer no.** -/
theorem askF_ordL (h : OrdL P) : ∀ k, askF k P ≠ some none := by
  induction h with
  | @leaf P h =>
    intro k e
    rcases k with _|k
    · cases e
    rw [(askF_no (OrdL.leaf h).valid e).1] at h
    cases h
  | @add U D u v s d iu iv =>
    have vu := u.valid
    have vd := v.valid
    rcases eq_or_ne D [] with rfl|dn
    · simpa [inflate,Lift] using iu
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
    intro k e
    rcases k with _|k
    · cases e
    have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
    have h := (askF_no (inflate_valid vu vd) e).2.2.1 U.length (by omega)
    have t : (inflate U D).take U.length = U := by simp [inflate]
    have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
      rw [inflate,List.drop_left]; exact unLift_lift _ _
    unfold sumA at h
    dsimp only at h
    rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩] at h
    obtain ⟨u',p,h⟩ := Option.bind_eq_some_iff.mp h
    rcases u' with _|u'
    · exact iu k p
    · exact iv k (map_no h)
  | @times D u s d l iu =>
    intro k e
    rcases k with _|k
    · cases e
    have h := (askF_no (omega_valid u.valid l) e).2.1
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaA at h
    dsimp only at h
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr d,l⟩] at h
    exact iu k (map_no h)
  | back q v w iq =>
    intro k e
    rcases k with _|k
    · cases e
    have h := (askF_no v e).2.2.2
    unfold backA at h
    rw [childOf_iff.mpr w] at h
    exact iq k (map_no h)

/-- Every tape that is read lies in the class. -/
theorem askF_in : ∀ (k : ℕ) {P : Pat} {t : Ot}, askF k P = some (some t) → OrdL P
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have ih := @askF_in k
    have V := (askF_sound _ h).valid
    unfold askF at h
    rw [if_pos (valid_iff_syntax.mp V)] at h
    split at h
    next u e => exact .leaf (by rw [e]; rfl)
    next =>
    rcases Ans.or_yes h with h|h
    · unfold omegaA at h
      dsimp only at h
      split at h
      next c =>
        obtain ⟨e,s,d,l⟩ := c
        obtain ⟨u',p,h⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have i := ih p
        rw [e]
        exact .times i ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d) l
      next => cases h
    rcases Ans.or_yes h with h|h
    · obtain ⟨c,h⟩ := firstA_yes h
      unfold sumA at h
      dsimp only at h
      split at h
      next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u',p,h⟩ := Option.bind_eq_some_iff.mp h
        rcases u' with _|u
        · cases h
        obtain ⟨v',q,h⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have i := ih p
        rw [e]
        exact .add i (ih q) ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d)
      next => cases h
    · unfold backA at h
      split at h
      next => cases h
      next Q c =>
      obtain ⟨u',p,h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .back (ih p) V (childOf_iff.mp c)

/-! ## The search ends on ranked tapes -/

def Ends (P : Pat) : Prop := ∃ k, (askF k P).isSome = true

theorem Ends.up {P : Pat} (h : Ends P) : ∃ N, ∀ k, N ≤ k → (askF k P).isSome = true := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [askF_mono l P _ e]; rfl⟩

/-- An invalid tape is refused at once. -/
theorem ends_invalid (v : ¬ Valid P) : askF 1 P = some none := by
  rw [askF,if_neg (fun h => v (valid_iff_syntax.mpr h))]

theorem all_up {C : ℕ → ℕ → Prop} : ∀ m : ℕ, (∀ c < m, ∃ N, ∀ k, N ≤ k → C c k) →
    ∃ N, ∀ k, N ≤ k → ∀ c < m, C c k
  | 0, _ => ⟨0,fun _ _ _ l => absurd l (Nat.not_lt_zero _)⟩
  | m+1, h => by
    obtain ⟨N,a⟩ := all_up m fun c l => h c (by omega)
    obtain ⟨M,b⟩ := h m (Nat.lt_succ_self m)
    refine ⟨max N M,fun k l c hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc|rfl
    · exact a k (by omega) c hc
    · exact b k (by omega)

/-- **On every valid ranked tape some depth is enough**, whether the answer is yes or no. -/
theorem askF_halts (v : Valid P) (r : Ranked P) : Ends P := by
  refine Joint.parts_induction (C:=Ends) ?_ v r
  intro P v _ back sum times
  have one : ∃ N, ∀ k, N ≤ k → (omegaA (askF k) P).isSome = true := by
    by_cases c : P = omegaPointer (P.dropLast.drop 2) ∧
        stableOK (base++P.dropLast.drop 2) = true ∧ isolatedOK (P.dropLast.drop 2) = true ∧
          0 < (P.dropLast.drop 2).length
    · have q : Ends (base++P.dropLast.drop 2) := by
        by_cases w : Valid (base++P.dropLast.drop 2)
        · exact times _ c.1 w ((stableOK_iff w).mp c.2.1) (isolatedOK_iff.mp c.2.2.1) c.2.2.2
        · exact ⟨1,by rw [ends_invalid w]; rfl⟩
      obtain ⟨N,q⟩ := q.up
      refine ⟨N,fun k l => ?_⟩
      unfold omegaA
      dsimp only
      rw [if_pos c,Option.isSome_map]
      exact q k l
    · exact ⟨0,fun k _ => by unfold omegaA; dsimp only; rw [if_neg c]; rfl⟩
  have two : ∃ N, ∀ k, N ≤ k → ∀ c < P.length, (sumA (askF k) P c).isSome = true := by
    refine all_up _ fun c _ => ?_
    by_cases h : (2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c-2) (P.drop c)) ∧
        stableOK (P.take c) = true ∧ isolatedOK (unLift (c-2) (P.drop c)) = true
    · have len : (P.take c).length = c := by rw [List.length_take]; omega
      have dn : unLift (c-2) (P.drop c) ≠ [] := by
        intro e
        have := congrArg List.length e
        simp only [unLift,List.length_map,List.length_drop,List.length_nil] at this
        omega
      have vu : Valid (P.take c) := by
        refine v.prefix ?_ (List.take_prefix ..)
        have := v.starts.take c
        rwa [List.take_of_length_le (by change 2 ≤ c; omega)] at this
      have vd : Valid (base++unLift (c-2) (P.drop c)) := deflate_valid vu (h.2.1 ▸ v)
      obtain ⟨p,q⟩ := sum _ _ h.2.1 dn (by omega) vu ((stableOK_iff vu).mp h.2.2.1) vd
        (isolatedOK_iff.mp h.2.2.2)
      obtain ⟨N,p⟩ := p.up
      obtain ⟨M,q⟩ := q.up
      refine ⟨max N M,fun k l => ?_⟩
      unfold sumA
      dsimp only
      rw [if_pos h]
      obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp (p k (by omega))
      rw [e]
      rcases u with _|u
      · rfl
      · change (Option.map _ _).isSome = true
        rw [Option.isSome_map]
        exact q k (by omega)
    · exact ⟨0,fun k _ => by unfold sumA; dsimp only; rw [if_neg h]; rfl⟩
  have three : ∃ N, ∀ k, N ≤ k → (backA (askF k) P).isSome = true := by
    unfold backA
    cases e : childOf P with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some Q =>
      obtain ⟨N,q⟩ := (back Q (childOf_iff.mp e)).up
      exact ⟨N,fun k l => by dsimp only; rw [Option.isSome_map]; exact q k l⟩
  obtain ⟨N,a⟩ := one
  obtain ⟨M,b⟩ := two
  obtain ⟨K,c⟩ := three
  refine ⟨max N (max M K)+1,?_⟩
  rw [askF,if_pos (valid_iff_syntax.mp v)]
  split
  · rfl
  · exact Ans.or_done (a _ (by omega)) (Ans.or_done (firstA_done (b _ (by omega))) (c _ (by omega)))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_ordL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.toL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_halts
