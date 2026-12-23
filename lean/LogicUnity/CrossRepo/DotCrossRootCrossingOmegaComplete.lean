import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCopy
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

/-- The chain only reads rows strictly above its lower gap anchor.
In a suitable row that lower anchor is at least 1, so translation
does not need to reproduce the first base row's predecessor. -/
theorem chain_transport_above {P Q : Pat} (v : Valid P) (f : ℕ→ℕ) (inc : StrictMono f)
    (l : ℕ) (commute : ∀ x,l<x→x≤P.length→predecessor Q (f x)=f (predecessor P x)) :
    ∀ x,x≤P.length→∀ n m,x≤n→f x≤m→
      (chainXs P l n x).map f=chainXs Q (f l) m (f x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x use =>
    intro fit n m a b
    by_cases active : l<x
    · have tActive : f l<f x := inc active
      have p := predecessor_lt v (by omega : 0<x) fit
      have e := commute x active fit
      obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      simp only [chainXs,if_pos active,if_pos tActive,List.map_cons]
      change f x::(chainXs P l N (predecessor P x)).map f=
        f x::chainXs Q (f l) M (predecessor Q (f x))
      rw [e,use _ p (p.le.trans fit) N M (by omega) (by have z := inc p;omega)]
    · have stop : ¬f l<f x := not_lt.mpr (inc.monotone (not_lt.mp active))
      cases n <;> cases m <;> simp [chainXs,active,stop]

theorem suitable_gapLo_ge_one {i : ℕ} {r : Row×ℕ} (u : RowAt i r)
    (suit : suitable r.1=true) : 1≤gapLo r := by
  obtain ⟨sz,step⟩ := suitable_size u suit
  have x := List.pairwise_iff_getElem.mp u.increasing 0 (r.2-1) (by omega) (by omega) (by omega)
  rw [gapLo,List.getD_eq_getElem _ _ (by omega)]
  omega

theorem shadow_inserted {H P : Pat} (v : Valid P) {l u : ℕ} (lo : 1≤l) (fit : u≤P.length) :
    (inserted P l u).map (off H+·)=inserted (shadow H P) (off H+l) (off H+u) := by
  unfold inserted
  rw [List.map_dropLast,List.map_drop,
      chain_transport_above v (off H+·) (by intro x y h;change off H+x<off H+y;omega) l
        (fun x low hi=>shadow_predecessor v (by omega) hi) u fit u (off H+u) le_rfl le_rfl]

theorem tr_compBlock (a j : ℕ) (r : Row×ℕ) (S : Row) :
    (compBlock r j S).map (tr a)=compBlock (tr a r) (a+j) (S.map (a+·)) := by
  have ranges (k : ℕ) :
      (List.range' (j+1) k).map (a+·)=List.range' (a+j+1) k := by
    apply WideCompletionRibbon.ranges_map
    intro i _
    omega
  simp only [compBlock,List.map_append,List.map_map,List.length_map,List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,tr,mapRow,List.map_append,map_core,List.map_take,ranges]
  · simp only [tr,mapRow,List.map_append,map_core,ranges]

theorem tr_later (a j n : ℕ) (r : Row×ℕ) :
    tr a (laterRow j n r)=laterRow (a+j) n (tr a r) := by
  unfold tr laterRow mapRow
  simp only [List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,bump]
  split_ifs <;> omega

theorem shadow_index {H P : Pat} (v : Valid P) {i : ℕ} (fit : i<P.length) (lo : 1 ≤ i) :
    (shadow H P)[off H+i]'(by rw [shadow_len v];omega)=tr (off H) P[i] := by
  have hl := host_len H
  have len := shadow_len (H:=H) v
  have dst : (host H).length≤off H+i := by unfold off;omega
  change (host H++(P.drop 1).map (tr (off H)))[off H+i]'(by change off H+i<(shadow H P).length;omega)=_
  rw [List.getElem_append_right dst,List.getElem_map,List.getElem_drop]
  congr 2
  unfold off
  omega

theorem shadow_take {H P : Pat} {i : ℕ} (lo : 1 ≤ i) :
    (shadow H P).take (off H+i)=host H++((P.take i).drop 1).map (tr (off H)) := by
  have hl := host_len H
  unfold shadow
  rw [List.take_append,List.take_of_length_le (by unfold off;omega)]
  rw [←List.map_take,List.take_drop]
  rw [show 1+(off H+i-(host H).length)=i by unfold off;omega]

theorem shadow_drop {H P : Pat} {i : ℕ} (lo : 1 ≤ i) :
    (shadow H P).drop (off H+i)=(P.drop i).map (tr (off H)) := by
  have hl := host_len H
  unfold shadow
  rw [List.drop_append,List.drop_of_length_le (by unfold off;omega),List.nil_append,←List.map_drop,List.drop_drop]
  congr 2
  unfold off;omega

theorem shadow_splice {H P : Pat} {i : ℕ} {r : Row×ℕ} {S : Row} (v : Valid P) (fit : i<P.length) (lo : 1 ≤ i) :
    shadow H (splice P i r S)=
      splice (shadow H P) (off H+i) (tr (off H) r) (S.map (off H+·)) := by
  have hlen : (P.take i).length=i := by simp [List.length_take,fit.le]
  unfold splice
  rw [shadow_take lo,show off H+i+1=off H+(i+1) by omega,shadow_drop (by omega)]
  unfold shadow
  rw [List.append_assoc,List.drop_append_of_le_length (by omega : 1≤(P.take i).length)]
  simp only [List.map_append,List.append_assoc,tr_compBlock,List.map_map,List.length_map]
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,tr_later]

/-- Exact transport of actual full completion across non-affine
base replacement. No stability premise on the copied source. -/
theorem shadow_fullcomp {H P : Pat} (v : Valid P) {i : ℕ} (fit : i<P.length) (awake : suitable P[i].1=true) :
    fullcomp (shadow H P) (off H+i+1)=shadow H (fullcomp P (i+1)) := by
  have lo : 1 ≤ i := by
    by_contra! e
    have e' : i=0 := by omega
    subst i
    have b : P[0]=base[0] := (v.starts.getElem (by decide)).symm
    rw [b] at awake;simp [base,suitable] at awake
  have idx : off H+i<(shadow H P).length := by rw [shadow_len v];omega
  have e := shadow_index (H:=H) v fit lo
  have rv := v.rows i fit
  let r := P[i]
  let T := inserted P (gapLo r) (gapHi r)
  let T' := inserted (shadow H P) (gapLo (tr (off H) r)) (gapHi (tr (off H) r))
  have low := suitable_gapLo_ge_one rv awake
  have high := (gap_bounds rv awake).2.1
  have f := rv.step_fits
  have p := rv.step_pos
  have el : gapLo (tr (off H) r)=off H+gapLo r := by
    unfold tr mapRow gapLo
    rw [map_getD _ _ (by dsimp [r] at *;omega)]
  have eh : gapHi (tr (off H) r)=off H+gapHi r := by
    unfold tr mapRow gapHi
    rw [map_getD _ _ (by dsimp [r] at *;omega)]
  have tt : T.map (off H+·)=T' := by
    unfold T T';rw [el,eh];exact shadow_inserted v low (by dsimp [r] at *;omega)
  have cp : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
    rfl
  have cq : fullcomp (shadow H P) (off H+i+1)=comp (shadow H P) (off H+i+1) T' := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx,e]
    rfl
  rw [cp,cq,←tt]
  by_cases z : T=[]
  · simp [comp,z]
  · have zz : T.map (off H+·)≠[] := by simp [z]
    rw [splice_relation i (List.getElem?_eq_getElem fit) z,
      splice_relation (off H+i) ((List.getElem?_eq_getElem idx).trans (congrArg some e)) zz,
      ←sort_map (off H+·) (by intro x y h;change off H+x<off H+y;omega)]
    exact (shadow_splice v fit lo).symm

theorem shadow_normalizes {H P Q : Pat} (v : Valid P) (h : Normalizes P Q) :
    Normalizes (shadow H P) (shadow H Q) := by
  induction h with
  | refl => exact .refl
  | @tail X Y _ step ih =>
    cases step with
    | atRow i fit awake =>
      have vx := completes_valid (by assumption : Normalizes P X) v
      have lo : 1 ≤ i := by
        by_contra! e
        have e' : i=0 := by omega
        subst i
        have b : X[0]=base[0] := (vx.starts.getElem (by decide)).symm
        rw [b] at awake;simp [base,suitable] at awake
      apply ih.trans
      rw [←shadow_fullcomp vx fit awake]
      apply ReflTransGen.single
      have idx : off H+i<(shadow H X).length := by rw [shadow_len vx];omega
      apply CompleteStep.atRow (off H+i) idx
      rw [shadow_index vx fit lo]
      simpa [tr,mapRow,suitable] using awake

theorem shadow_canonical {H P : Pat} (h : Valid H) (sh : Stable H) (v : Valid P) :
    canonical (shadow H P)=shadow H (canonical P) := by
  apply unique_complete (shadow_valid h v) (canonical_path _)
    (shadow_normalizes v (canonical_path P)) (canonical_stable (shadow_valid h v))
  exact shadow_stable h sh (completes_valid (canonical_path P) v) (canonical_stable v)

theorem shadow_M {H P : Pat} {r : Row×ℕ} (h : Valid H) (sh : Stable H) (vp : Valid P)
    (v : Valid (P++[r])) (lo : 2≤cutLo r) :
    M (shadow H (P++[r]))=(M (P++[r])).map (shadow H) := by
  change (copied (shadow H (P++[r]))).map canonical=((copied (P++[r])).map canonical).map (shadow H)
  rw [shadow_copied h vp v lo]
  cases e : copied (P++[r]) with
  | none => rfl
  | some Q => simp only [Option.map_some,shadow_canonical h sh (copied_valid v e)]

#print axioms shadow_fullcomp
#print axioms shadow_canonical
#print axioms shadow_M
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
