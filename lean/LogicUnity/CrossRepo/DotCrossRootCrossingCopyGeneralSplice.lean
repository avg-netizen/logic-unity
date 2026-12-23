import LogicUnity.CrossRepo.DotCrossRootCrossingCopyGeneralEntry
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

def insertAt (H A D : Pat) : Pat :=
  H++A++D.map (mapRow (sh (H.length+1) A.length))

def leftDonor (H : Pat) (r : Row×ℕ) : Pat := H.drop (cutLo r-1)
def rightDonor (H D : Pat) (r : Row×ℕ) : Pat := D.take (cutHi r-(H.length+1))

theorem insertAt_snoc (H A D : Pat) (r : Row×ℕ) :
    insertAt H A (D++[r])=insertAt H A D++[mapRow (sh (H.length+1) A.length) r] := by
  simp [insertAt,List.append_assoc]

theorem insertAt_valid {H A D : Pat} (vA : Valid (H++A)) (vD : Valid (H++D)) :
    Valid (insertAt H A D) := valid_concat vA vD

theorem insertAt_stable {H A D : Pat} (vD : Valid (H++D)) (sA : Stable (H++A)) (sD : Stable (H++D)) :
    Stable (insertAt H A D) := stable_concat vD sD sA

theorem crossing_span_at {H D : Pat} {r : Row×ℕ} (pos : 0 < cutLo r)
    (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r) :
    spanRows (H++D) r=leftDonor H r++rightDonor H D r := by
  unfold spanRows leftDonor rightDonor
  rw [List.drop_append_of_le_length (by omega),List.take_append]
  have e : (H.drop (cutLo r-1)).length=H.length+1-cutLo r := by simp;omega
  rw [List.take_of_length_le (by omega),e,
    show cutHi r-cutLo r-(H.length+1-cutLo r)=cutHi r-(H.length+1) by omega]

theorem crossing_span_insertAt {H A D : Pat} {r : Row×ℕ} {i : ℕ} (v : RowAt i r)
    (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r) :
    spanRows (insertAt H A D) (mapRow (sh (H.length+1) A.length) r)=
      leftDonor H r++A++(rightDonor H D r).map (mapRow (sh (H.length+1) A.length)) := by
  have c : cutLo (mapRow (sh (H.length+1) A.length) r)=cutLo r := by rw [cutLo_lift_at v,sh,if_pos lo]
  have b : cutHi (mapRow (sh (H.length+1) A.length) r)=cutHi r+A.length := by rw [cutHi_lift_at v,sh,if_neg (by omega)]
  unfold spanRows insertAt leftDonor rightDonor
  rw [c,b,List.append_assoc,List.drop_append_of_le_length (by omega)]
  have e : (H.drop (cutLo r-1)).length=H.length+1-cutLo r := by simp;omega
  rw [←List.append_assoc,List.take_append,List.take_of_length_le (by simp only [List.length_append,e];omega)]
  simp only [List.length_append,e]
  rw [show cutHi r+A.length-cutLo r-(H.length+1-cutLo r+A.length)=cutHi r-(H.length+1) by omega]
  simp only [List.map_take,List.append_assoc]

theorem leftDonor_bound {H : Pat} {r s : Row×ℕ} (v : Valid H) (m : s∈leftDonor H r) :
    ∀ x∈s.1,x ≤ H.length+1 := by
  have e := List.mem_of_mem_drop m
  obtain ⟨j,jf,h⟩ := List.getElem_of_mem e
  have row : RowAt (j+1) s := h ▸ v.rows j jf
  intro x mx
  have := row.entry_le mx
  omega

private theorem optMap_lift {α β α' β' : Type} (f : α   →   α') (g : β   →   β')
    (p : α   →   Option β) (q : α'   →   Option β') (s : List α)
    (h : ∀ x∈s,q (f x)=(p x).map g) :
    optMap q (s.map f)=(optMap p s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have e := h x (by simp)
    have t := ih (fun y m=>h y (by simp [m]))
    simp only [List.map_cons,optMap,e,t]
    cases p x <;> cases optMap p s <;> rfl

theorem left_remaps_insertAt {H : Pat} {i d : ℕ} {r : Row×ℕ} (v : RowAt i r)
    (h : Valid H) (own : H.length+1 ≤ i) (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r) :
    optMap (remap (mapRow (sh (H.length+1) d) r)) (leftDonor H r)=
      (optMap (remap r) (leftDonor H r)).map (List.map (mapRow (sh (H.length+1) d))) := by
  have e := optMap_lift id (mapRow (sh (H.length+1) d)) (remap r) (remap (mapRow (sh (H.length+1) d) r))
    (leftDonor H r) (fun s m=>remap_left_cross_at v own pos lo hi (leftDonor_bound h m))
  simpa only [List.map_id,id_eq] using e

theorem right_remaps_insertAt {H D : Pat} {i d : ℕ} {r : Row×ℕ} (v : RowAt i r)
    (own : H.length+1 ≤ i) (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) :
    optMap (remap (mapRow (sh (H.length+1) d) r)) ((rightDonor H D r).map (mapRow (sh (H.length+1) d)))=
      (optMap (remap r) (rightDonor H D r)).map (List.map (mapRow (imageShiftAt (H.length+1) i (cutLo r) d))) :=
  optMap_lift (mapRow (sh (H.length+1) d)) (mapRow (imageShiftAt (H.length+1) i (cutLo r) d)) (remap r)
    (remap (mapRow (sh (H.length+1) d) r)) (rightDonor H D r) (fun s _=>remap_suffix_cross_at v own pos lo s)

/-- Completely explicit physical crossing formula, including partial
failure. Each of the two original donor parts is remapped in the
small tape, and the only additional computation is the shadow of A.
This is valid for any seam, even above a wide/unstable prefix. -/
theorem crossing_copy_insertAt {H A D : Pat} {r : Row×ℕ} (vh : Valid H)
    (ha : Valid (H++A)) (v : Valid (H++D++[r]))
    (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r) :
    copied (insertAt H A (D++[r]))=
      (optMap (remap r) (leftDonor H r)).bind (fun J=>
        (optMap (remap (mapRow (sh (H.length+1) A.length) r)) A).bind (fun S=>
          (optMap (remap r) (rightDonor H D r)).map (fun B=>
            insertAt H A D++J.map (mapRow (sh (H.length+1) A.length))++S++
              B.map (mapRow (imageShiftAt (H.length+1) ((H++D).length+1) (cutLo r) A.length))))) := by
  let a := H.length+1
  let i := (H++D).length+1
  let d := A.length
  let t := mapRow (sh a d) r
  have rv := rowAt_last v
  have own : a ≤ i := by simp [a,i]
  have v' := insertAt_valid ha (by simpa only [List.append_assoc] using v)
  rw [insertAt_snoc] at v' ⊢
  have pos' : 0 < cutLo t := by rw [cutLo_lift_at rv,sh,if_pos lo];exact pos
  rw [copy_span v' pos' (by simp [insertAt];have :=vh.base_len;omega),
    crossing_span_insertAt rv pos lo hi,optMap_cat,optMap_cat,
    left_remaps_insertAt rv vh own pos lo hi,right_remaps_insertAt rv own pos lo]
  cases optMap (remap r) (leftDonor H r) <;> cases optMap (remap t) A <;>
    cases optMap (remap r) (rightDonor H D r) <;> simp [List.append_assoc,t,a,d]

/-- The only external addresses an inserted block may read
are those already present in the preceding anchor row. Its
internal addresses remain unrestricted. -/
def anchor (H : Pat) : Row×ℕ := H.getD (H.length-1) ([],0)
def Anchored (H A : Pat) : Prop :=
  ∀ s∈A,∀ x∈s.1,x < H.length+1   →   x∈(anchor H).1

theorem anchor_in_left {H : Pat} {r : Row×ℕ} (vh : Valid H) (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) :
    anchor H∈leftDonor H r := by
  let k := H.length-cutLo r
  have len := vh.base_len
  have fk : k < (leftDonor H r).length := by simp [k,leftDonor];omega
  have h : cutLo r-1+k=H.length-1 := by dsimp [k];omega
  have e : (leftDonor H r)[k]=anchor H := by
    unfold leftDonor anchor
    simp only [List.getElem_drop,h]
    exact (List.getD_eq_getElem _ _ (by omega)).symm
  exact e ▸ List.getElem_mem fk

theorem anchored_shadow_some {H A D : Pat} {r : Row×ℕ} {Q : Pat}
    (vh : Valid H) (ha : Valid (H++A)) (v : Valid (H++D++[r]))
    (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r)
    (supp : Anchored H A) (run : copied (H++D++[r])=some Q) :
    ∃ S,optMap (remap (mapRow (sh (H.length+1) A.length) r)) A=some S := by
  let a := H.length+1
  let d := A.length
  let t := mapRow (sh a d) r
  have rv := rowAt_last v
  have own : a ≤ (H++D).length+1 := by simp [a]
  have v' := insertAt_valid ha (by simpa only [List.append_assoc] using v)
  rw [insertAt_snoc] at v'
  have pos' : 0 < cutLo t := by rw [cutLo_lift_at rv,sh,if_pos lo];exact pos
  have trow : RowAt (insertAt H A D++[t]).length t := by simpa only [List.length_append,List.length_singleton] using rowAt_last v'
  have span : spanRows (insertAt H A D++[t]) t=
      leftDonor H r++A++(rightDonor H D r).map (mapRow (sh a d)) := by
    rw [span_snoc (by omega : 1 ≤ cutLo t) (cuts trow).1 (by simpa only [List.length_append,List.length_singleton] using (cuts trow).2)]
    exact crossing_span_insertAt rv pos lo hi
  cases s : optMap (remap t) A with
  | some S=>exact ⟨S,rfl⟩
  | none =>
    obtain ⟨z,m,b⟩ := (optMap_none_iff _ _).mp s
    have mem : z∈spanRows (insertAt H A D++[t]) t := by rw [span];simp [m]
    obtain ⟨x,mx,bad⟩ := (remap_none trow pos' (source_bound v' trow pos' mem)).mp b
    change BadPin t x at bad
    have c : cutLo t=cutLo r := by rw [cutLo_lift_at rv,sh,if_pos lo]
    have xl : x < a := by have := bad.2.1;omega
    have ap := ap_entry_left_cross_at (d:=d) rv own pos lo hi xl.le
    have apNone := (apEntry_none (source_bound v' trow pos' mem x mx)).mpr bad
    change apEntry t.1 t.2 x=(apEntry r.1 r.2 x).map (sh a d) at ap
    rw [apNone] at ap
    have oldNone : apEntry r.1 r.2 x=none := by cases ep : apEntry r.1 r.2 x <;> simp [ep] at ap ⊢
    have bad' := (apEntry_none (by omega : x ≤ cutHi r)).mp oldNone
    have ma : x∈(anchor H).1 := supp z m x mx xl
    have mh : anchor H∈spanRows (H++D++[r]) r := by
      rw [span_snoc (by omega) (cuts rv).1 (cuts rv).2,crossing_span_at pos lo hi]
      exact List.mem_append_left _ (anchor_in_left vh pos lo)
    obtain ⟨j,l,b,e⟩ := (span_member (P:=H++D++[r]) pos (by simpa only [List.length_append,List.length_singleton] using (cuts rv).2)).mp mh
    have block : Blocked (H++D++[r]) r := .inr ⟨j,anchor H,x,l,b,e,ma,bad'⟩
    have ll : 2 < (H++D++[r]).length := by have :=vh.base_len;simp;omega
    have n := (blocked_iff v ll).mpr block
    rw [run] at n
    contradiction

private theorem rel_target_mem {α β : Type} {R : α → β → Prop}
    {X : List α} {Y : List β} (h : List.Forall₂ R X Y) {y : β} (m : y∈Y) :
    ∃ x∈X,R x y := by
  induction h with
  | nil => contradiction
  | @cons x z X Y hz tail ih =>
    rcases List.mem_cons.mp m with rfl|mt
    · exact ⟨x,by simp,hz⟩
    · obtain ⟨x,mx,r⟩ := ih mt
      exact ⟨x,List.mem_cons_of_mem _ mx,r⟩

private theorem rel_source_mem {α β : Type} {R : α → β → Prop}
    {X : List α} {Y : List β} (h : List.Forall₂ R X Y) {x : α} (m : x∈X) :
    ∃ y∈Y,R x y := by
  induction h with
  | nil => contradiction
  | @cons z y X Y hz tail ih =>
    rcases List.mem_cons.mp m with rfl|mt
    · exact ⟨y,by simp,hz⟩
    · obtain ⟨y,my,r⟩ := ih mt
      exact ⟨y,List.mem_cons_of_mem _ my,r⟩

theorem anchor_append {H A : Pat} (ne : A≠[]) :
    anchor (H++A)=anchor A := by
  have ae : 0 < A.length := List.length_pos_iff.mpr ne
  unfold anchor
  rw [List.length_append,List.getD_append_right _ _ _ _ (by omega),
    show H.length+A.length-1-H.length=A.length-1 by omega]

theorem anchor_leftDonor {H : Pat} {r : Row×ℕ} (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) :
    anchor (leftDonor H r)=anchor H := by
  have len : (leftDonor H r).length=H.length+1-cutLo r := by simp [leftDonor];omega
  have ne : 0 < (leftDonor H r).length := by rw [len];omega
  have e : H.take (cutLo r-1)++leftDonor H r=H := List.take_append_drop ..
  have h := anchor_append (H:=H.take (cutLo r-1)) (List.length_pos_iff.mp ne)
  rw [e] at h
  exact h.symm

theorem remap_anchor {J K : Pat} {r : Row×ℕ} (ne : J≠[]) (run : optMap (remap r) J=some K) :
    remap r (anchor J)=some (anchor K) := by
  have rel := optMap_rel _ run
  have len := rel.length_eq
  have pJ : J.length-1 < J.length := by have:=List.length_pos_iff.mpr ne;omega
  have pK : J.length-1 < K.length := by omega
  have x := rel.get pJ pK
  change remap r J[J.length-1]=some K[J.length-1] at x
  unfold anchor
  rw [List.getD_eq_getElem _ _ pJ,List.getD_eq_getElem _ _ (by omega : K.length-1 < K.length)]
  simpa only [len] using x

/-- The shadow of a supported insertion remains supported at
the second (image) seam of the actual crossing copy. -/
theorem anchored_shadow_supported {H A D J S : Pat} {r : Row×ℕ}
    (vh : Valid H) (v : Valid (H++D++[r]))
    (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r)
    (supp : Anchored H A)
    (jrun : optMap (remap (mapRow (sh (H.length+1) A.length) r)) (leftDonor H r)=some J)
    (srun : optMap (remap (mapRow (sh (H.length+1) A.length) r)) A=some S) :
    Anchored (insertAt H A D++J) S := by
  let a := H.length+1
  let d := A.length
  let i := (H++D).length+1
  let t := mapRow (sh a d) r
  have rv := rowAt_last v
  have own : a ≤ i := by simp [a,i]
  have vt := row_shift_at (a:=a) (d:=d) rv own
  have c : cutLo t=cutLo r := by rw [cutLo_lift_at rv,sh,if_pos lo]
  have lenJ : J.length=a-cutLo r := by
    rw [←(optMap_rel _ jrun).length_eq]
    simp [leftDonor,a]
    omega
  have jpos : 0 < J.length := by rw [lenJ];omega
  have leftpos : 0 < (leftDonor H r).length := by simp [leftDonor];omega
  have janchor : remap t (anchor H)=some (anchor (insertAt H A D++J)) := by
    have h := remap_anchor (List.length_pos_iff.mp leftpos) jrun
    rw [anchor_leftDonor pos lo] at h
    rw [anchor_append (List.length_pos_iff.mp jpos)]
    exact h
  have bound : (insertAt H A D++J).length+1=i+d+a-cutLo r := by
    simp only [insertAt,List.length_append,List.length_map,lenJ,a,i,d]
    omega
  intro y hy z hz low
  obtain ⟨x,mx,hx⟩ := rel_target_mem (optMap_rel _ srun) hy
  obtain ⟨Y,e,ty⟩ := Option.map_eq_some_iff.mp hx
  have mz : z∈Y := by rw [←ty] at hz;exact hz
  obtain ⟨w,mw,hw⟩ := rel_target_mem (ap_rel e) mz
  change apEntry t.1 t.2 w=some z at hw
  have wLow : w < a := by
    by_contra! ge
    have l : cutLo t ≤ w := by rw [c];omega
    have h : w ≤ cutHi t := by
      by_contra! b
      unfold apEntry at hw
      change fromEnd t.1 (t.2+1) < w at b
      rw [if_pos b] at hw
      contradiction
    have e := entry_affine vt.increasing vt.step_fits l h
    rw [vt.own] at e
    change apEntry t.1 t.2 w=some (i+d+w-cutLo t) at e
    rw [hw,c] at e
    have q := Option.some.inj e
    rw [bound] at low
    omega
  have m := supp x mx w mw wLow
  obtain ⟨T,rt,ty'⟩ := Option.map_eq_some_iff.mp janchor
  obtain ⟨z',mz',h'⟩ := rel_source_mem (ap_rel rt) m
  rw [hw] at h'
  have e' := Option.some.inj h'
  rw [←ty',e']
  exact mz'

/-- One supported crossing insertion is transported by a successful
copy as exactly two supported insertions, with no rank hypothesis.
This is the structural simulation law behind the earlier base-seam
and low-bridge computations. -/
theorem crossing_anchored_copy {H A D : Pat} {r : Row×ℕ} {Q : Pat}
    (vh : Valid H) (ha : Valid (H++A)) (v : Valid (H++D++[r]))
    (pos : 0 < cutLo r) (lo : cutLo r < H.length+1) (hi : H.length+1 ≤ cutHi r)
    (supp : Anchored H A) (run : copied (H++D++[r])=some Q) :
    ∃ J B S, Q=H++D++J++B ∧ S.length=A.length ∧
      Anchored (insertAt H A (D++J)) S ∧
      copied (insertAt H A (D++[r]))=
        some (insertAt (insertAt H A (D++J)) S
          (B.map (mapRow (sh (H.length+1) A.length)))) := by
  let a := H.length+1
  let i := (H++D).length+1
  let d := A.length
  let f := sh a d
  let t := mapRow f r
  have rv := rowAt_last v
  have own : a ≤ i := by simp [a,i]
  have cp := copy_span v pos (by simp;have :=vh.base_len;omega)
  rw [crossing_span_at pos lo hi,optMap_cat] at cp
  cases j : optMap (remap r) (leftDonor H r) with
  | none => rw [j] at cp;have e : copied (H++D++[r])=none := cp;rw [run] at e;contradiction
  | some J =>
    rw [j] at cp
    cases b : optMap (remap r) (rightDonor H D r) with
    | none => rw [b] at cp;have e : copied (H++D++[r])=none := cp;rw [run] at e;contradiction
    | some B =>
      rw [b] at cp
      have q : Q=H++D++J++B := by
        have e := cp.symm.trans run
        simp only [Option.bind_some,Option.map_some,Option.some.injEq,List.append_assoc] at e
        simpa only [List.append_assoc] using e.symm
      obtain ⟨S,ss⟩ := anchored_shadow_some vh ha v pos lo hi supp run
      have lenS := (optMap_rel _ ss).length_eq.symm
      have lenJ : J.length=a-cutLo r := by rw [←(optMap_rel _ j).length_eq];simp [leftDonor,a];omega
      have js := left_remaps_insertAt rv vh own pos lo hi (d:=d)
      rw [j,Option.map_some] at js
      have support := anchored_shadow_supported vh v pos lo hi supp js ss
      have Ueq : insertAt H A (D++J)=insertAt H A D++J.map (mapRow f) := by simp [insertAt,f,a,d,List.append_assoc]
      have l : (insertAt H A (D++J)).length+1=i+d+a-cutLo r := by
        simp only [Ueq,insertAt,List.length_append,List.length_map,lenJ,a,i,d]
        omega
      refine ⟨J,B,S,q,lenS,?_,?_⟩
      · rw [Ueq];exact support
      · rw [crossing_copy_insertAt vh ha v pos lo hi,j,b,ss]
        simp only [Option.bind_some,Option.map_some]
        congr 1
        change insertAt H A D++J.map (mapRow f)++S++B.map (mapRow (imageShiftAt a i (cutLo r) d)) =
          insertAt H A (D++J)++S++(B.map (mapRow f)).map (mapRow (sh ((insertAt H A (D++J)).length+1) S.length))
        rw [l,lenS,Ueq,List.map_map]
        congr 1
        -- The two address shifts are exactly the image-shift composition.
        apply List.map_congr_left
        intro z _
        simp only [mapRow,Function.comp_apply,List.map_map]
        congr 1

#print axioms crossing_anchored_copy
#print axioms anchored_shadow_supported
#print axioms crossing_copy_insertAt
#print axioms anchored_shadow_some
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
