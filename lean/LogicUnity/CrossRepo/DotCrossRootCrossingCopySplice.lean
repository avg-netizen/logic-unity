import LogicUnity.CrossRepo.DotCrossRootCrossingCopyEntry
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingCopy
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal

def baseDonor (r : Row×ℕ) : Pat := base.drop (cutLo r-1)
def tailDonor (D : Pat) (r : Row×ℕ) : Pat := D.take (cutHi r-3)

theorem low_span {D : Pat} {r : Row×ℕ} (pos : 0 < cutLo r)
    (lo : cutLo r < 3) (hi : 3 ≤ cutHi r) :
    spanRows (base++D) r=baseDonor r++tailDonor D r := by
  unfold spanRows baseDonor tailDonor
  rw [List.drop_append_of_le_length (by simp [base];omega),List.take_append]
  have e : (base.drop (cutLo r-1)).length=3-cutLo r := by simp [base];omega
  rw [List.take_of_length_le (by omega),e,show cutHi r-cutLo r-(3-cutLo r)=cutHi r-3 by omega]

theorem low_span_lift {A D : Pat} {r : Row×ℕ} {i : ℕ} (v : RowAt i r)
    (pos : 0 < cutLo r) (lo : cutLo r < 3) (hi : 3 ≤ cutHi r) :
    spanRows (inflate (base++A) D) (mapRow (sh 3 A.length) r)=
      baseDonor r++A++Lift A.length (tailDonor D r) := by
  have c : cutLo (mapRow (sh 3 A.length) r)=cutLo r := by rw [cutLo_lift v,sh,if_pos lo]
  have b : cutHi (mapRow (sh 3 A.length) r)=cutHi r+A.length := by rw [cutHi_lift v,sh,if_neg (by omega)]
  unfold spanRows inflate baseDonor tailDonor
  rw [c,b,show (base++A).length-2=A.length by simp [base],List.append_assoc,
    List.drop_append_of_le_length (by simp [base];omega)]
  have e : (base.drop (cutLo r-1)).length=3-cutLo r := by simp [base];omega
  rw [←List.append_assoc,List.take_append,
    List.take_of_length_le (by simp only [List.length_append,e];omega)]
  simp only [List.length_append,e]
  rw [show cutHi r+A.length-cutLo r-(3-cutLo r+A.length)=cutHi r-3 by omega]
  simp only [Lift,List.map_take,List.append_assoc]

theorem baseDonor_bound {r s : Row×ℕ} (m : s∈baseDonor r) :
    ∀ x∈s.1,x ≤ 3 := by
  have a := List.mem_of_mem_drop m
  simp [base] at a
  rcases a with rfl|rfl <;> intro x hx <;> simp at hx <;> omega

theorem copy_span {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (pos : 0 < cutLo r) (len : 2 ≤ Z.length) :
    copied (Z++[r])=(optMap (remap r) (spanRows Z r)).map (Z++·) := by
  have a := rowAt_last v
  have b := cuts a
  obtain ⟨t,l⟩ := r
  rw [copied_concat (by omega)]
  unfold copiedWith remap
  rw [if_neg (by have := a.step_fits;change l+2 ≤ t.length at this;change ¬(t.length < l+2 ∨ cutLo (t,l) < 1);omega),List.dropLast_concat]
  have e : ((Z++[(t,l)]).drop (fromEnd t (l+2)-1)).take (fromEnd t (l+1)-fromEnd t (l+2))=
    spanRows Z (t,l) := span_snoc (r:=(t,l)) (by omega) b.1 b.2
  rw [e]

theorem optMap_cat {α β : Type} (f : α → Option β) (A B : List α) :
    optMap f (A++B)=(optMap f A).bind (fun U=>(optMap f B).map (U++·)) := by
  induction A with
  | nil => simp [optMap]
  | cons x A ih =>
    simp only [List.cons_append,optMap,ih]
    cases f x <;> cases optMap f A <;> cases optMap f B <;> rfl

private theorem optMap_lift {α β α' β' : Type} (f : α → α') (g : β → β')
    (p : α → Option β) (q : α' → Option β') (s : List α)
    (h : ∀ x∈s,q (f x)=(p x).map g) :
    optMap q (s.map f)=(optMap p s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have e := h x (by simp)
    have t := ih (fun y m=>h y (by simp [m]))
    simp only [List.map_cons,optMap,e,t]
    cases p x <;> cases optMap p s <;> rfl

theorem base_remaps_cross {i d : ℕ} {r : Row×ℕ} (v : RowAt i r)
    (own : 3 ≤ i) (pos : 0 < cutLo r) (lo : cutLo r < 3) (hi : 3 ≤ cutHi r) :
    optMap (remap (mapRow (sh 3 d) r)) (baseDonor r)=
      (optMap (remap r) (baseDonor r)).map (Lift d) := by
  have e := optMap_lift id (mapRow (sh 3 d)) (remap r) (remap (mapRow (sh 3 d) r))
    (baseDonor r) (fun s m=>remap_base_cross v own pos lo hi (baseDonor_bound m))
  change _=(optMap (remap r) (baseDonor r)).map (List.map (mapRow (sh 3 d)))
  simpa only [List.map_id,id_eq] using e

theorem suffix_remaps_cross {i d : ℕ} {D : Pat} {r : Row×ℕ} (v : RowAt i r)
    (own : 3 ≤ i) (pos : 0 < cutLo r) (lo : cutLo r < 3) :
    optMap (remap (mapRow (sh 3 d) r)) (Lift d (tailDonor D r))=
      (optMap (remap r) (tailDonor D r)).map (List.map (mapRow (imageShift i (cutLo r) d))) :=
  optMap_lift (mapRow (sh 3 d)) (mapRow (imageShift i (cutLo r) d)) (remap r)
    (remap (mapRow (sh 3 d) r)) (tailDonor D r) (fun s _=>remap_suffix_cross v own pos lo s)

theorem crossing_copy_factor {A D : Pat} {r : Row×ℕ} {Q : Pat}
    (u : Valid (base++A)) (v : Valid (base++D++[r]))
    (pos : 0 < cutLo r) (lo : cutLo r < 3) (hi : 3 ≤ cutHi r)
    (run : copied (base++D++[r])=some Q) :
    ∃ J B S, optMap (remap r) (baseDonor r)=some J ∧
      optMap (remap r) (tailDonor D r)=some B ∧
      optMap (remap (mapRow (sh 3 A.length) r)) A=some S ∧
      Q=base++D++J++B ∧
      copied (inflate (base++A) (D++[r]))=
        some (inflate (base++A) D++Lift A.length J++S++
          B.map (mapRow (imageShift ((base++D).length+1) (cutLo r) A.length))) ∧
      S.length=A.length := by
  let i := (base++D).length+1
  let d := A.length
  let t := mapRow (sh 3 d) r
  have rv := rowAt_last v
  have own : 3 ≤ i := by simp [i,base]
  have v' := inflate_valid u (by simpa only [List.append_assoc] using v)
  have de : (base++A).length-2=d := by simp [base,d]
  rw [inflate_snoc,de] at v'
  have cp := copy_span v pos (by simp [base])
  rw [low_span pos lo hi,optMap_cat] at cp
  cases j : optMap (remap r) (baseDonor r) with
  | none => rw [j] at cp;have e : copied (base++D++[r])=none := cp;rw [run] at e;contradiction
  | some J =>
    rw [j] at cp
    cases b : optMap (remap r) (tailDonor D r) with
    | none => rw [b] at cp;have e : copied (base++D++[r])=none := cp;rw [run] at e;contradiction
    | some B =>
      rw [b] at cp
      have q : Q=base++D++J++B := by
        have e := cp.symm.trans run
        simp only [Option.bind_some,Option.map_some,Option.some.injEq,List.append_assoc] at e
        simpa only [List.append_assoc] using e.symm
      have pos' : 0 < cutLo t := by rw [cutLo_lift rv,sh,if_pos lo];exact pos
      have c' := copy_span v' pos' (by simp [inflate,Lift,base])
      rw [low_span_lift rv pos lo hi,optMap_cat,optMap_cat,
        base_remaps_cross rv own pos lo hi,j,suffix_remaps_cross rv own pos lo,b] at c'
      cases s : optMap (remap t) A with
      | none =>
        rw [s] at c'
        have e : copied (inflate (base++A) (D++[r]))=none := by
          rw [inflate_snoc,de];exact c'
        have bad := (low_copy_none_iff u v lo).mp e
        rw [run] at bad
        contradiction
      | some S =>
        refine ⟨J,B,S,rfl,rfl,rfl,q,?_,(optMap_rel _ s).length_eq.symm⟩
        rw [inflate_snoc,de,c',s]
        simp [List.append_assoc,d]

#print axioms low_span
#print axioms low_span_lift
#print axioms crossing_copy_factor
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
