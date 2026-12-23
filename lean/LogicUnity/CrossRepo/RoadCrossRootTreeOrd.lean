import LogicUnity.CrossRepo.RoadCrossRootTreeAll
import LogicUnity.CrossRepo.RoadCrossRootGenOrd

/-!
# CROSS-ROOT: comparison without names on the closure of the recursive class

As in `RoadCrossRootGenOrd`, with the reader `treeG`: terms are read from described trees with
mixed words at every depth, assembled blocks, tapes without transient calls, and isolated sums,
ω-pointers and unary calls of these.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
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

/-! ## Reading a term from a tape -/

def leafZ (n : ℕ) (P : Pat) : Option Ot :=
  ((noteFor P).map fun m => .ofTm (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then
      ((treeG n (P.drop 3)).map fun D => .ep D .z).orElse fun _ =>
        (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) ((P.drop 3).length+1) (P.drop 3)).map
          fun A => .pw (.ofTm A) .z
    else none

theorem leafZ_sound {t : Ot} (h : leafZ n P = some t) : Ranks P t := by
  unfold leafZ at h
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
        have r := treeG_sound e
        rw [c]
        refine ⟨r.block.root.valid,Ot.ep_nf r.ok,?_⟩
        rw [Ot.ep_val]
        exact r.block.rank
      · obtain ⟨A,e,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := Compose.Tm.expo_reads
          (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) _ e
        obtain ⟨p,q⟩ := Ot.ofTm_spec r.1
        have b := r.2
        rw [c]
        refine ⟨b.root.valid,⟨p,trivial,opow_pos _ omega0_pos⟩,?_⟩
        rw [Ot.val,Ot.val,add_zero,q]
        exact b.rank
    next => cases h

def ordZ (n : ℕ) : ℕ → Pat → Option Ot
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafZ n P).orElse fun _ => omegaO (ordZ n k) P).orElse
        fun _ => firstSome (sumO (ordZ n k) P) P.length).orElse fun _ => backO (ordZ n k) P
    else none

/-- **Sound on every tape.** -/
theorem ordZ_sound : ∀ (k : ℕ) {P : Pat} {t : Ot}, ordZ n k P = some t → Ranks P t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have sound := @ordZ_sound k
    unfold ordZ at h
    split at h
    next V =>
      have V := valid_iff_syntax.mpr V
      rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · rcases orElse_split h with h|h
          · exact leafZ_sound h
          · unfold omegaO at h
            dsimp only at h
            split at h
            next c =>
              obtain ⟨e,s,d,l⟩ := c
              obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨w,f,r⟩ := sound p
              obtain ⟨g,q⟩ := Ot.times_spec f
              refine ⟨V,g,?_⟩
              rw [q,e]
              exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
            next => cases h
        · obtain ⟨c,h⟩ := firstSome_some h
          unfold sumO at h
          dsimp only at h
          split at h
          next c =>
            obtain ⟨_,e,s,d⟩ := c
            obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨w,f,r⟩ := sound p
            obtain ⟨w',f',r'⟩ := sound q
            obtain ⟨g,q⟩ := Ot.add_spec f f'
            refine ⟨V,g,?_⟩
            rw [q,e]
            exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
          next => cases h
      · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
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

/-! ## The closure -/

inductive OrdZ : Pat → Prop
  | base {U : Pat} (h : TreeBase U) : OrdZ (stem ++ U)
  | block {U : Pat} {x : O} (h : Assembled U x) : OrdZ (stem ++ U)
  | clear {P : Pat} (v : Valid P) (c : Clear P) : OrdZ P
  | add {U D : Pat} (u : OrdZ U) (v : OrdZ (base++D)) (s : Stable U) (h : Isolated D) :
      OrdZ (inflate U D)
  | times {D : Pat} (u : OrdZ (base++D)) (s : Stable (base++D)) (h : Isolated D)
      (l : 0 < D.length) : OrdZ (omegaPointer D)
  | back {P Q : Pat} (q : OrdZ Q) (v : Valid P) (w : Unary P Q) : OrdZ P

def ReadyZ (P : Pat) : Prop := ∃ N, ∀ n, N ≤ n → ∀ k, N ≤ k → (ordZ n k P).isSome = true

theorem ReadyZ.alt (v : Valid P) {N : ℕ} (h : ∀ n, N ≤ n → ∀ k, N ≤ k →
    ((((leafZ n P).orElse fun _ => omegaO (ordZ n k) P).orElse
        fun _ => firstSome (sumO (ordZ n k) P) P.length).orElse
          fun _ => backO (ordZ n k) P).isSome = true) : ReadyZ P := by
  refine ⟨N+1,fun n hn k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  rw [ordZ,if_pos (valid_iff_syntax.mp v)]
  exact h n (by omega) k (by omega)

theorem ReadyZ.leaf (v : Valid P) {N : ℕ} (h : ∀ n, N ≤ n → (leafZ n P).isSome = true) :
    ReadyZ P := .alt v (N:=N) fun n hn _ _ => orElse_some' (orElse_some' (orElse_some' (h n hn)))

theorem OrdZ.valid (h : OrdZ P) : Valid P := by
  induction h with
  | base h => obtain ⟨D,r,_⟩ := h.found; exact r.block.root.valid
  | block h => exact h.block.root.valid
  | clear v _ => exact v
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact omega_valid u l
  | back _ v _ _ => exact v

theorem ReadyZ.sum {U D : Pat} (eu : ReadyZ U) (ed : ReadyZ (base++D)) (vu : Valid U)
    (vd : Valid (base++D)) (s : Stable U) (d : Isolated D) : ReadyZ (inflate U D) := by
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
  refine .alt (inflate_valid vu vd) (N:=max N M) fun n hn k hk => orElse_some' (orElse_some ?_)
  have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length = U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
    rw [inflate,List.drop_left]; exact unLift_lift _ _
  unfold sumO
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (eu n (by omega) k (by omega))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ed n (by omega) k (by omega))
  rw [ha,hb]; rfl

/-- **The reader returns on the whole closure.** -/
theorem OrdZ.ready (h : OrdZ P) : ReadyZ P := by
  induction h with
  | @base U h =>
    obtain ⟨D,r,N,f⟩ := h.found
    refine .leaf r.block.root.valid (N:=N) fun n hn => orElse_some ?_
    have d : (stem ++ U).drop 3 = U := rfl
    rw [d,if_pos rfl]
    exact orElse_some' (by rw [Option.isSome_map,f n hn]; rfl)
  | @block U x h =>
    have v := h.block.root.valid
    obtain ⟨_,hb,_⟩ := h
    obtain ⟨N,f⟩ := Compose.Tm.builds_ex hb
    refine .leaf v (N:=N) fun n hn => orElse_some ?_
    have d : (stem ++ U).drop 3 = U := rfl
    rw [d,if_pos rfl]
    exact orElse_some (by rw [Option.isSome_map]; exact f n hn _ (Nat.lt_succ_self _))
  | clear v c =>
    exact .leaf v (N:=0) fun n _ => orElse_some'
      (by rw [Option.isSome_map,noteFor_complete v c]; rfl)
  | add u v s h iu iv => exact iu.sum iv u.valid v.valid s h
  | @times D u s h l iu =>
    obtain ⟨N,f⟩ := iu
    refine .alt (omega_valid u.valid l) (N:=N) fun n hn k hk =>
      orElse_some' (orElse_some' (orElse_some ?_))
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaO
    dsimp only
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr h,l⟩,Option.isSome_map]
    exact f n hn k hk
  | back q v w iq =>
    obtain ⟨N,f⟩ := iq
    refine .alt v (N:=N) fun n hn k hk => orElse_some ?_
    unfold backO
    rw [childOf_iff.mpr w,Option.bind_some,Option.isSome_map]
    exact f n hn k hk

/-- Compare two tapes of the closure. -/
def cmpZ (n : ℕ) (P Q : Pat) : Option Ordering :=
  (ordZ n n P).bind fun s => (ordZ n n Q).map fun t => s.cmp t

/-- **Correct whenever it answers.** -/
theorem cmpZ_sound {o : Ordering} (h : cmpZ n P Q = some o) (r : HasRankRaw P x)
    (s : HasRankRaw Q y) : o.Compares x y := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  have p := ordZ_sound _ ha
  have q := ordZ_sound _ hb
  rw [hasRankRaw_unique r p.rank,hasRankRaw_unique s q.rank]
  exact Ot.cmp_spec p.nf q.nf

/-- **It answers on every pair of the closure.** -/
theorem cmpZ_total (h : OrdZ P) (k : OrdZ Q) :
    ∃ N, ∀ n, N ≤ n → (cmpZ n P Q).isSome = true := by
  obtain ⟨N,a⟩ := h.ready
  obtain ⟨M,b⟩ := k.ready
  refine ⟨max N M,fun n hn => ?_⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (a n (by omega) n (by omega))
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (b n (by omega) n (by omega))
  rw [cmpZ,hs,ht]; rfl

theorem OrdZ.ranked (h : OrdZ P) : ∃ t, Ranks P t := by
  obtain ⟨N,a⟩ := h.ready
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (a N le_rfl N le_rfl)
  exact ⟨t,ordZ_sound _ ht⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

