import LogicUnity.CrossRepo.DotCrossRootLowBridgeMoves
import LogicUnity.CrossRepo.DotCrossRootLowCutRank
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LogicUnity.CrossRepo.DotCrossRootLowBridge
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCompletionPrefix RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootUnstableOmegaMoves DotCrossRootWideSeam
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Arbitrary physical growth of a nonempty final interval. Every
read of the donor uses the simultaneous affine shift. -/
theorem copied_grow_block {H B : Pat} (v : Valid (H++B)) (lo : 2 ≤ H.length) :
    copied ((H++B)++[grow (H.length+1) ((H++B).length+1)]) =
      some (H++B++B.map (mapRow (sh (H.length+1) B.length))) := by
  have len : (H++B).length=H.length+B.length := List.length_append
  have a : (H++B).length+1=H.length+1+B.length := by omega
  have b : (H++B).length+1+1=H.length+1+B.length+1 := by omega
  unfold grow
  apply copied_snoc (pre:=H) (blk:=B) rfl len (by omega)
  apply optMap_eq_map
  intro r hr
  have bd := valid_suffix_bounds v rfl (rfl : H.length+1=H.length+1)
  rw [a,b,ap_shift (by omega) (bd r hr)]
  rfl

theorem stable_grow_block {H B : Pat} (v : Valid (H++B)) (s : Stable (H++B)) :
    Stable (H++B++B.map (mapRow (sh (H.length+1) B.length))) :=
  stable_concat v s s

theorem M_grow_block {H B : Pat} (v : Valid (H++B)) (s : Stable (H++B)) (lo : 2 ≤ H.length) :
    M ((H++B)++[grow (H.length+1) ((H++B).length+1)]) =
      some (H++B++B.map (mapRow (sh (H.length+1) B.length))) :=
  M_of_stable_copy (copied_grow_block v lo) (stable_grow_block v s)

theorem M_grow3 {D : Pat} (v : Valid (base++D)) (s : Stable (base++D)) :
    M (grow3 (base++D))=some (inflate (base++D) D) := by
  have h := M_grow_block v s (show 2 ≤ base.length by decide)
  simpa only [grow3,inflate,Lift,show base.length+1=3 by decide,
    List.length_append,show base.length=2 by decide,Nat.add_sub_cancel_left] using h

theorem grow_lift (a i d : ℕ) (ha : 3 ≤ a) (hi : 3 ≤ i) :
    mapRow (sh 3 d) (grow a i)=grow (a+d) (i+d) := by
  simp [grow,mapRow,sh,show ¬a < 3 by omega,show ¬i < 3 by omega,show ¬i+1 < 3 by omega]
  omega

theorem lift_twice (D : Pat) (a b : ℕ) :
    (Lift a D).map (mapRow (sh (3+a) b))=Lift (a+b) D := by
  simp only [Lift,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change sh (3+a) b (sh 3 a x)=sh 3 (a+b) x
  unfold sh
  split_ifs <;> omega

theorem growth_case {H B : Pat} (v : Valid (H++B)) (lo : 2 ≤ H.length) :
    Raw.case ((H++B)++[grow (H.length+1) ((H++B).length+1)])=.M := by
  apply copied_nonNative_M v.base_len _ (copied_grow_block v lo)
  intro h
  have e := congrArg (fun xs : Row=>xs.headD 0) h
  simp [grow] at e

theorem growAt_inflate {H D : Pat} (v : Valid (inflate H D)) (h : Valid H) :
    copied (growAt (H.length+1) (inflate H D))=some (inflate (inflate H D) D) := by
  let d := H.length-2
  have a : H.length+1=3+d := by have := h.base_len;dsimp [d];omega
  have e := copied_grow_block (H:=H) (B:=Lift d D) v h.base_len
  change copied ((H++Lift d D)++[grow (H.length+1) ((H++Lift d D).length+1)])=_
  rw [e]
  congr 1
  unfold inflate
  rw [a,show (Lift d D).length=D.length by simp [Lift],lift_twice]
  congr 2
  simp [Lift,d]
  omega

theorem growAt_inflate_target_stable {H D : Pat} (v : Valid (base++D)) (s : Stable (base++D))
    (h : Valid H) (sh : Stable H) : Stable (inflate (inflate H D) D) := by
  have hi := inflate_valid h v
  have si : Stable (inflate H D) := stable_after_copy v s h.starts sh
  exact stable_after_copy v s hi.starts si

theorem M_growAt_inflate {H D : Pat} (v : Valid (base++D)) (s : Stable (base++D))
    (h : Valid H) (sh : Stable H) :
    M (growAt (H.length+1) (inflate H D))=some (inflate (inflate H D) D) :=
  M_of_stable_copy (growAt_inflate (inflate_valid h v) h) (growAt_inflate_target_stable v s h sh)

theorem growAt_inflate_case {H D : Pat} (v : Valid (base++D)) (h : Valid H) :
    Raw.case (growAt (H.length+1) (inflate H D))=.M := by
  apply copied_nonNative_M (inflate_valid h v).base_len _ (growAt_inflate (inflate_valid h v) h)
  intro e
  have hz := congrArg (fun xs : Row=>xs.headD 0) e
  simp [grow] at hz

theorem growAt_body {H D : Pat} (h : Valid H) :
    growAt (H.length+1) (inflate H D)=inflate H (D++[grow 3 ((base++D).length+1)]) := by
  have len := h.base_len
  have a : 3+(H.length-2)=H.length+1 := by omega
  have j : (base++D).length+1+(H.length-2)=(inflate H D).length+1 := by simp [base,inflate,Lift];omega
  rw [growAt,inflate_snoc,grow_lift 3 ((base++D).length+1) (H.length-2) (by decide) (by simp [base]),a,j]

theorem bridgeAt_fourth {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length) :
    M (thirdAt (H.length+1) (inflate H D))=
      some (inflate (growAt (H.length+1) (inflate H D)) (D++[grow 3 ((base++D).length+1)])) := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  let E := D++[grow 3 ((base++D).length+1)]
  have hv := grow_valid v (by simp [base];omega)
  have sv := stable_grow s
  have e : V=inflate H E := growAt_body h
  change M (growAt a V)=some (inflate V E)
  rw [e]
  exact M_growAt_inflate hv sv h sh

theorem bridgeAt_fifth {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length) :
    M (inflate (growAt (H.length+1) (inflate H D)) (D++[grow 3 ((base++D).length+1)]))=
      some (inflate (inflate (growAt (H.length+1) (inflate H D)) D) D) := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  have vu := inflate_valid h v
  have su : Stable U := stable_after_copy v s h.starts sh
  have fit : a ≤ U.length := by simp [a,U,inflate,Lift];omega
  have vv := growAt_valid vu fit
  have ss := stable_growAt su a
  change M (inflate V (D++[grow 3 ((base++D).length+1)]))=_
  rw [←growAt_body vv]
  exact M_growAt_inflate v s vv ss

#print axioms copied_grow_block
#print axioms M_growAt_inflate
#print axioms bridgeAt_fourth
#print axioms bridgeAt_fifth
/-- Five actual M transitions, over arbitrary valid stable prefix
and suffix, no rank premise or row grammar required. -/
theorem bridgeAt_reaches_final {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length) :
    Reaches (bridgeAt (H.length+1) (inflate H D))
      (inflate (inflate (growAt (H.length+1) (inflate H D)) D) D) := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  let E := D++[grow 3 ((base++D).length+1)]
  have vu := inflate_valid h v
  have su : Stable U := stable_after_copy v s h.starts sh
  have vv := growAt_valid vu (show a ≤ U.length by simp [a,U,inflate,Lift];omega)
  have lo : 3 ≤ a := by have := h.base_len;dsimp [a];omega
  have fit : a ≤ U.length := by simp [a,U,inflate,Lift];omega
  have a1 : rawStep (bridgeAt a U) 0=some (firstAt a U) := by
    rw [rawStep,show Raw.case (bridgeAt a U)=.M from bridgeAt_case vu lo fit]
    exact firstAt_move vu su lo fit
  have a2 : rawStep (firstAt a U) 0=some (secondAt a U) := by
    rw [rawStep,show Raw.case (firstAt a U)=.M from firstAt_case vu lo fit]
    exact secondAt_move vu su lo fit
  have a3 : rawStep (secondAt a U) 0=some (thirdAt a U) := by
    rw [rawStep,show Raw.case (secondAt a U)=.M from secondAt_case vu lo fit]
    exact thirdAt_move vu su lo fit
  have eq : V=inflate H E := growAt_body h
  have ev : Valid (base++E) := grow_valid v (by simp [base];omega)
  have c4 : Raw.case (thirdAt a U)=.M := by change Raw.case (growAt a V)=.M;rw [eq];exact growAt_inflate_case ev h
  have a4 : rawStep (thirdAt a U) 0=some (inflate V E) := by
    rw [rawStep,c4]
    exact bridgeAt_fourth h sh v s pos
  have c5 : Raw.case (inflate V E)=.M := by rw [←growAt_body vv];exact growAt_inflate_case v vv
  have a5 : rawStep (inflate V E) 0=some (inflate (inflate V D) D) := by
    rw [rawStep,c5]
    exact bridgeAt_fifth h sh v s pos
  exact (Reaches.call ⟨0,a1⟩).trans ((Reaches.call ⟨0,a2⟩).trans
    ((Reaches.call ⟨0,a3⟩).trans ((Reaches.call ⟨0,a4⟩).trans (Reaches.call ⟨0,a5⟩))))

theorem bridgeAt_rank_eq_final {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length) {x : O} :
    HasRankRaw (bridgeAt (H.length+1) (inflate H D)) x ↔
      HasRankRaw (inflate (inflate (growAt (H.length+1) (inflate H D)) D) D) x := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  let E := D++[grow 3 ((base++D).length+1)]
  have vu := inflate_valid h v
  have su : Stable U := stable_after_copy v s h.starts sh
  have lo : 3 ≤ a := by have := h.base_len;dsimp [a];omega
  have fit : a ≤ U.length := by simp [a,U,inflate,Lift];omega
  have vv := growAt_valid vu fit
  have eq : V=inflate H E := growAt_body h
  have ev : Valid (base++E) := grow_valid v (by simp [base];omega)
  have c4 : Raw.case (thirdAt a U)=.M := by change Raw.case (growAt a V)=.M;rw [eq];exact growAt_inflate_case ev h
  have c5 : Raw.case (inflate V E)=.M := by rw [←growAt_body vv];exact growAt_inflate_case v vv
  have M1 := firstAt_move vu su lo fit
  have M2 := secondAt_move vu su lo fit
  have M3 := thirdAt_move vu su lo fit
  have M4 := bridgeAt_fourth h sh v s pos
  have M5 := bridgeAt_fifth h sh v s pos
  have trans_iff {P Q : Pat} (c : Raw.case P=.M) (m : M P=some Q) :
      HasRankRaw P x↔HasRankRaw Q x := by
    constructor
    · intro r
      cases r with
      | zero z => rw [c] at z;contradiction
      | del cl _ => rw [c] at cl;contradiction
      | succ cl _ => rw [c] at cl;contradiction
      | trans cl step r =>
        rw [m] at step
        exact Option.some.inj step ▸ r
      | lim _ _ cl _ _ => rw [c] at cl;contradiction
    · exact fun r=>.trans c m r
  change HasRankRaw (bridgeAt a U) x↔HasRankRaw (inflate (inflate V D) D) x
  exact (trans_iff (bridgeAt_case vu lo fit) M1).trans ((trans_iff (firstAt_case vu lo fit) M2).trans
    ((trans_iff (secondAt_case vu lo fit) M3).trans ((trans_iff c4 M4).trans (trans_iff c5 M5))))

theorem stable_context_rank {H D : Pat} {r b : O} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (w : InternalTree (base++D))
    (rh : HasRankRaw H b) (rd : HasRankRaw (base++D) r) :
    HasRankRaw (inflate H D) (b+r) :=
  rank_context_internal rd rfl v w h ((prefixFor_stable sh D).symm ▸ rh)

/-- The low-cut bridge is an exact rank multiplier of the donor
suffix, in arbitrary stable valid affine context. -/
theorem bridgeAt_rank {H D : Pat} {b r : O} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length)
    (w : InternalTree (base++D)) (rh : HasRankRaw H b) (rd : HasRankRaw (base++D) r) :
    HasRankRaw (bridgeAt (H.length+1) (inflate H D)) (b+r*4) := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  have vu := inflate_valid h v
  have su : Stable U := stable_after_copy v s h.starts sh
  have lo : 3 ≤ a := by have := h.base_len;dsimp [a];omega
  have fit : a ≤ U.length := by simp [a,U,inflate,Lift];omega
  have vv := growAt_valid vu fit
  have sv := stable_growAt su a
  have ru := stable_context_rank h sh v w rh rd
  have rV : HasRankRaw V (b+r+r) :=
    .trans (growAt_inflate_case v h) (M_growAt_inflate v s h sh) (stable_context_rank vu su v w ru rd)
  have vW := inflate_valid vv v
  have sW : Stable (inflate V D) := stable_after_copy v s vv.starts sv
  have rW := stable_context_rank vv sv v w rV rd
  have rF := stable_context_rank vW sW v w rW rd
  apply (bridgeAt_rank_eq_final h sh v s pos).mpr
  have e : b+r*4=b+r+r+r+r := by
    change b+r*(4:ℕ)=_
    rw [show (4:ℕ)=3+1 by decide,Nat.cast_succ,mul_add_one,←add_assoc,
      show (3:ℕ)=2+1 by decide,Nat.cast_succ,mul_add_one,←add_assoc,
      show (2:ℕ)=1+1 by decide,Nat.cast_succ,mul_add_one,←add_assoc,Nat.cast_one,mul_one]
  exact e.symm ▸ rF

#print axioms bridgeAt_reaches_final
#print axioms bridgeAt_rank_eq_final
#print axioms bridgeAt_rank
/-- The two base-row images are relays, not suitable rows. Every
completion of the old prefix leaves the first row address 3 fixed
and shifts their owned coordinates by the exact insertion length. -/
theorem fullcomp_first3 {U : Pat} (u : Valid U) {j : ℕ} (fit : j < U.length)
    (ready : suitable U[j].1=true) :
    fullcomp (firstAt 3 U) (j+1)=firstAt 3 (fullcomp U (j+1)) := by
  let t := inserted U (gapLo U[j]) (gapHi U[j])
  have lo := suitable_after_base u fit ready
  have len : (fullcomp U (j+1)).length=U.length+t.length := full_length fit
  have e : firstAt 3 U=U++[grow 3 (U.length+1),relayAt 3 (U.length+1)] := by simp [firstAt,growAt,List.append_assoc]
  rw [e,fullcomp_append u fit ready]
  change fullcomp U (j+1)++([grow 3 (U.length+1),relayAt 3 (U.length+1)] : Pat).map (laterRow (j+1) t.length)=_
  simp only [firstAt,growAt,List.append_assoc,len,List.map_cons,List.map_nil]
  congr 1
  simp [grow,relayAt,laterRow,bump,show ¬(j+1 < 3) by omega,
    show j+1 < U.length+1 by omega,show j+1 < U.length+1+1 by omega,
    show j+1 < U.length+1+2 by omega]
  omega

theorem normalize_first3 {U V : Pat} (u : Valid U) (h : Normalizes U V) :
    Normalizes (firstAt 3 U) (firstAt 3 V) := by
  induction h with
  | refl => exact .refl
  | @tail P Q pre step ih =>
    have v := completes_valid pre u
    cases step with
    | atRow j fit ready =>
      have p : j < (firstAt 3 P).length := by simp [firstAt,growAt];omega
      have q : suitable (firstAt 3 P)[j].1=true := by
        rw [show (firstAt 3 P)[j]=P[j] by
          unfold firstAt growAt
          rw [List.getElem_append_left (by simp;omega),List.getElem_append_left fit]]
        exact ready
      exact ih.tail (fullcomp_first3 v fit ready ▸ CompleteStep.atRow j p q)

theorem canonical_first3 {U : Pat} (u : Valid U) (p : 2 < U.length) :
    canonical (firstAt 3 U)=firstAt 3 (canonical U) := by
  have v := copied_valid (bridgeAt_valid u (by decide) (by omega : 3 ≤ U.length)) (copied_bridgeAt u (by decide) (by omega : 3 ≤ U.length))
  exact unique_complete v (canonical_path _) (normalize_first3 u (canonical_path U))
    (canonical_stable v) (stable_firstAt (canonical_stable u) 3)

theorem relay_lift (a i d : ℕ) (ha : 3 ≤ a) (hi : 3 ≤ i) :
    mapRow (sh 3 d) (relayAt a i)=relayAt (a+d) (i+d) := by
  simp [relayAt,mapRow,sh,show ¬a < 3 by omega,show ¬i < 3 by omega,show ¬i+1 < 3 by omega,
        show ¬i+2 < 3 by omega]
  omega

theorem firstAt_inflate {H D : Pat} (h : Valid H) :
    firstAt (H.length+1) (inflate H D)=inflate H (D++[grow 3 ((base++D).length+1),relayAt 3 ((base++D).length+1)]) := by
  have lo := h.base_len
  have j : (base++D).length+1+(H.length-2)=(inflate H D).length+1 := by simp [base,inflate,Lift];omega
  have a : 3+(H.length-2)=H.length+1 := by omega
  rw [show D++[grow 3 ((base++D).length+1),relayAt 3 ((base++D).length+1)]=
      (D++[grow 3 ((base++D).length+1)])++[relayAt 3 ((base++D).length+1)] by simp [List.append_assoc],
    inflate_snoc,inflate_snoc,grow_lift _ _ _ (by decide) (by simp [base]),
    relay_lift _ _ _ (by decide) (by simp [base]),a,j]
  rfl

theorem canonical_firstAt_inflate {H D X : Pat} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (eq : canonical (base++D)=base++X) :
    canonical (firstAt (H.length+1) (inflate H D))=
      firstAt ((canonical H).length+1) (inflate (canonical H) X) := by
  let E := D++[grow 3 ((base++D).length+1),relayAt 3 ((base++D).length+1)]
  have e : firstAt 3 (base++D)=base++E := by simp [firstAt,growAt,E,List.append_assoc]
  have vE : Valid (base++E) := e ▸ copied_valid (bridgeAt_valid v (by decide) (by simp [base];omega))
    (copied_bridgeAt v (by decide) (by simp [base];omega))
  obtain ⟨Y,y,z⟩ := canonical_inflate_any h vE
  rw [firstAt_inflate h,z,firstAt_inflate (completes_valid (canonical_path _) h)]
  have ey : base++Y=base++(X++[grow 3 ((base++X).length+1),relayAt 3 ((base++X).length+1)]) := by
    rw [←y,←e,canonical_first3 v (by simp [base];omega),eq]
    simp [firstAt,growAt,List.append_assoc]
  rw [List.append_cancel_left ey]

/-- The first low-cut M has the same relay form on the independently
completed prefix and body, so the stable macro applies afterwards. -/
theorem firstAt_move_unstable {H D X : Pat} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (eq : canonical (base++D)=base++X) :
    M (bridgeAt (H.length+1) (inflate H D))=
      some (firstAt ((canonical H).length+1) (inflate (canonical H) X)) := by
  have u := inflate_valid h v
  have lo : 3 ≤ H.length+1 := by have := h.base_len;omega
  have fit : H.length+1 ≤ (inflate H D).length := by simp [inflate,Lift];omega
  rw [M_as_canonical,copied_bridgeAt u lo fit,Option.map_some,canonical_firstAt_inflate h v pos eq]

theorem normalizes_length {P Q : Pat} (h : Normalizes P Q) : P.length ≤ Q.length := by
  induction h with
  | refl => exact le_rfl
  | @tail U V pre step ih =>
    cases step with
    | atRow j fit ready =>
      have e := full_length fit
      dsimp only at e
      omega

theorem canonical_suffix_nonempty {D X : Pat} (pos : 0 < D.length)
    (eq : canonical (base++D)=base++X) : 0 < X.length := by
  have e := normalizes_length (canonical_path (base++D))
  rw [eq] at e
  simp only [List.length_append] at e
  omega

theorem raw_rank_M_iff {P Q : Pat} {x : O} (cl : Raw.case P=.M) (m : M P=some Q) :
    HasRankRaw P x↔HasRankRaw Q x := by
  constructor
  · intro r
    cases r with
    | zero z => rw [cl] at z;contradiction
    | del c _ => rw [cl] at c;contradiction
    | succ c _ => rw [cl] at c;contradiction
    | trans c step r =>
      rw [m] at step
      exact Option.some.inj step ▸ r
    | lim _ _ c _ _ => rw [cl] at c;contradiction
  · exact fun r=>.trans cl m r

theorem bridgeAt_unstable_rank_iff {H D X : Pat} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (eq : canonical (base++D)=base++X) {x : O} :
    HasRankRaw (bridgeAt (H.length+1) (inflate H D)) x ↔
      HasRankRaw (bridgeAt ((canonical H).length+1) (inflate (canonical H) X)) x := by
  have u := inflate_valid h v
  have lo : 3 ≤ H.length+1 := by have := h.base_len;omega
  have fit : H.length+1 ≤ (inflate H D).length := by simp [inflate,Lift];omega
  have hc := completes_valid (canonical_path H) h
  have vc : Valid (base++X) := eq ▸ completes_valid (canonical_path _) v
  have sc : Stable (base++X) := eq ▸ canonical_stable v
  have uc := inflate_valid hc vc
  have suc := stable_after_copy vc sc hc.starts (canonical_stable h)
  have loc : 3 ≤ (canonical H).length+1 := by have := hc.base_len;omega
  have fitc : (canonical H).length+1 ≤ (inflate (canonical H) X).length := by
    have := canonical_suffix_nonempty pos eq
    simp [inflate,Lift];omega
  exact (raw_rank_M_iff (bridgeAt_case u lo fit) (firstAt_move_unstable h v pos eq)).trans
    (raw_rank_M_iff (bridgeAt_case uc loc fitc) (firstAt_move uc suc loc fitc)).symm

/-- This computes the actual bridge over unstable input. Its only
rank inputs are the independently completed prefix and body. -/
theorem bridgeAt_unstable_rank {H D X : Pat} {b r : O} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (eq : canonical (base++D)=base++X)
    (w : InternalTree (base++X)) (rh : HasRankRaw (canonical H) b)
    (rd : HasRankRaw (base++X) r) :
    HasRankRaw (bridgeAt (H.length+1) (inflate H D)) (b+r*4) :=
  (bridgeAt_unstable_rank_iff h v pos eq).mpr
    (bridgeAt_rank (completes_valid (canonical_path H) h) (canonical_stable h)
      (eq ▸ completes_valid (canonical_path _) v) (eq ▸ canonical_stable v)
      (canonical_suffix_nonempty pos eq) w rh rd)

theorem stable_sum_ranked_iff {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (w : InternalTree (base++D)) :
    Ranked (inflate H D) ↔ Ranked H ∧ Ranked (base++D) := by
  rw [sum_ranked_internal_iff h v w,prefixFor_stable sh]

theorem bridgeAt_ranked_iff {H D : Pat} (h : Valid H) (sh : Stable H)
    (v : Valid (base++D)) (s : Stable (base++D)) (pos : 0 < D.length)
    (w : InternalTree (base++D)) :
    Ranked (bridgeAt (H.length+1) (inflate H D)) ↔ Ranked H ∧ Ranked (base++D) := by
  let U := inflate H D
  let a := H.length+1
  let V := growAt a U
  have vu := inflate_valid h v
  have su : Stable U := stable_after_copy v s h.starts sh
  have fit : a ≤ U.length := by simp [a,U,inflate,Lift];omega
  have vv := growAt_valid vu fit
  have sv := stable_growAt su a
  have vW := inflate_valid vv v
  have sW : Stable (inflate V D) := stable_after_copy v s vv.starts sv
  constructor
  · rintro ⟨x,r⟩
    have f : Ranked (inflate (inflate V D) D) := ⟨x,(bridgeAt_rank_eq_final h sh v s pos).mp r⟩
    have wR := ((stable_sum_ranked_iff vW sW v w).mp f).1
    obtain ⟨z,zr⟩ := ((stable_sum_ranked_iff vv sv v w).mp wR).1
    have u2 : Ranked (inflate U D) :=
      ⟨z,(raw_rank_M_iff (growAt_inflate_case v h) (M_growAt_inflate v s h sh)).mp zr⟩
    have u1 := ((stable_sum_ranked_iff vu su v w).mp u2).1
    exact (stable_sum_ranked_iff h sh v w).mp u1
  · rintro ⟨⟨b,rh⟩,⟨r,rd⟩⟩
    exact ⟨_,bridgeAt_rank h sh v s pos w rh rd⟩

theorem bridgeAt_unstable_ranked_iff {H D X : Pat} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (eq : canonical (base++D)=base++X)
    (w : InternalTree (base++X)) :
    Ranked (bridgeAt (H.length+1) (inflate H D)) ↔
      Ranked (canonical H) ∧ Ranked (base++X) := by
  have e : Ranked (bridgeAt (H.length+1) (inflate H D)) ↔
      Ranked (bridgeAt ((canonical H).length+1) (inflate (canonical H) X)) := by
    constructor <;> rintro ⟨x,r⟩
    · exact ⟨x,(bridgeAt_unstable_rank_iff h v pos eq).mp r⟩
    · exact ⟨x,(bridgeAt_unstable_rank_iff h v pos eq).mpr r⟩
  exact e.trans (bridgeAt_ranked_iff (completes_valid (canonical_path H) h) (canonical_stable h)
    (eq ▸ completes_valid (canonical_path _) v) (eq ▸ canonical_stable v)
    (canonical_suffix_nonempty pos eq) w)

#print axioms bridgeAt_ranked_iff
#print axioms bridgeAt_unstable_ranked_iff
#print axioms bridgeAt_unstable_rank_iff
#print axioms bridgeAt_unstable_rank
#print axioms canonical_first3
#print axioms canonical_firstAt_inflate
#print axioms firstAt_move_unstable
end LogicUnity.CrossRepo.DotCrossRootLowBridge
