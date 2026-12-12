import LogicUnity.CrossRepo.WideLateProducerRead
import LogicUnity.CrossRepo.RawExactRoute

/-! When an unshifted late body returns without launching
a new warm word, removal of its native caller exposes
the old producer's final even request. This row reads
the original odd seam, so it is deleted (not copied).
The residual leaves the earlier even band intact. -/
namespace LogicUnity.CrossRepo.WideLateResidual

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideLateCanonicalBand WideLateProducerRead
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmPair WideWarmRibbon
open LogicUnity.CrossRepo.WideWarmBareLate WidePackedBottom WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmPop WideWarmArchive RawExactRoute
open LogicUnity.CrossRepo.WideWarmEven WideWarmSourceCopies
open LogicUnity.CrossRepo.WideHeadCompletion (evens_unsuitable)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideCompletionRibbon (ranges_map)

theorem mapped_last {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ok : AnchorOK S e J.anchor) (a c : ℕ) :
    mapRow (bottomMap J.anchor J.start a c) (lastEven S J)=
      evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c (selectedSpine S false).length := by
  let f := bottomMap J.anchor J.start a c
  let H := [S.u,S.v,S.v+1]
  let W := selectedSpine S false
  have wn : W.length=S.spine.length+3 := by simp [W,selectedSpine]
  have h := selected_below S e J ok
  have mapH : H.map f=H := by
    calc H.map f = H.map id := List.map_congr_left fun x hx=>if_pos (h.1 x hx)
         _ = H := List.map_id H
  have mapW : W.map f=W := by
    calc W.map f = W.map id := List.map_congr_left fun x hx=>if_pos (h.2 x hx)
         _ = W := List.map_id W
  have ju : f J.anchor=a := by simp [f,bottomMap]
  have jv (i : ℕ) : f (J.start+i)=c+i := by
    have h := J.before
    simp [f,bottomMap,show ¬J.start+i<J.anchor by omega,show J.start+i≠J.anchor by omega]
    omega
  change mapRow f (evenHead H W J.anchor J.start (S.spine.length+3))=evenHead H W a c W.length
  rw [←wn]
  simp only [evenHead,List.take_length,mapRow,List.map_append]
  change (H.map f ++ W.map f ++ [f J.anchor] ++ (List.range' J.start (W.length+2)).map f,_) = _
  rw [mapH,mapW,ju,ranges_map _ _ _ _ (fun i _=>jv i)]

theorem late_residual_delete {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) (P : Pat) (a c : ℕ)
    (past : (lateSite S e J R ok).start≤a) (ac : a<c)
    (old : (lateSite S e J R ok).preRows<+:P) :
    let T := lateSite S e J R ok
    let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    Replay 1 (Q++[mapRow (bottomMap T.u T.v a c) (lastEven S J)]) Q := by
  intro T Q
  change T.start≤a at past
  have after : S.middleSeam<S.next.start := S.next.parent_before.trans S.next.seam_before
  have behind : S.next.start≤J.anchor := by
    cases e
    · exact (ok.1 rfl).ge
    · exact (ok.2 rfl).le
  have later : J.anchor<T.start := by
    have order := J.before
    have g := T.head_increases
    have p := T.parent_large
    have pc : T.parent<T.start := T.parent_before.trans T.seam_before
    change J.start+1<T.parent at p
    omega
  have former : currentRows S J.preRows J.anchor J.start<+:T.preRows := by
    rw [(late_prefix_fields S e J R ok).1]
    exact List.prefix_append ..
  have carry : (oddSlice S).Present Q :=
    R.odd.extend (J.retained.trans
      ((List.prefix_append ..).trans (former.trans (old.trans (List.prefix_append ..)))))
  rw [show T.u=J.anchor from rfl,show T.v=J.start from rfl,mapped_last S e J ok,
    even_last_request]
  exact .remove (tall_reads_odd_delete S Q a c (by omega) ac carry) (by simpa only [List.dropLast_concat] using Replay.done Q)

theorem late_residual_exact {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) (P : Pat) (a c : ℕ)
    (past : (lateSite S e J R ok).start≤a) (ac : a<c)
    (old : (lateSite S e J R ok).preRows<+:P) :
    let T := lateSite S e J R ok
    let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    Exact (Q++[mapRow (bottomMap T.u T.v a c) (lastEven S J)]) Q :=
  of_replay (late_residual_delete S e J R ok P a c past ac old)

/-- The saved even band is not a new starting chart. Its
last row reads the preceding even slot of the same actual
producer. This composes with the original odd deletion. -/
theorem late_residual_preceding {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) (P : Pat) (a c : ℕ)
    (past : (lateSite S e J R ok).start≤a) (ac : a<c)
    (old : (lateSite S e J R ok).preRows<+:P) (st : Stable P) :
    let T := lateSite S e J R ok
    let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    let Z := P++evens [T.u,T.v,T.v+1] T.spine a c
    Replay 2 (Q++[mapRow (bottomMap T.u T.v a c) (lastEven S J)])
      (Z++[evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c (S.spine.length+2)]) := by
  intro T Q Z
  let i := T.spine.length+1
  have pack : Packed T := late_packed S e J R ok
  have width : T.spine.length=S.spine.length+1 := by
    change (S.middleSpine.map (rename S e J)).length=_
    simp [HeadSite.middleSpine]
  have ii : i=S.spine.length+2 := by dsimp [i]; omega
  have full : bottomSpine T false=List.range' (T.v+2) i := by
    simp only [bottomSpine,Bool.false_eq_true,if_false,List.append_nil]
    conv_lhs => rw [pack.1]
    have one : [T.parent]=List.range' (T.v+2+1*T.spine.length) 1 1 := by
      simp [pack.2,Nat.add_assoc]
    rw [one,List.range'_append]
  have qEq : Q=Z++[WidePackedEvenRead.form T.u T.v a c i] := by
    unfold Q Z
    rw [show bottomSpine T false=T.spine++[T.parent] by simp [bottomSpine],
      evens_extend_public,←List.append_assoc]
    change _++[evenHead _ (T.spine++[T.parent]) _ _ i]=_
    rw [←show bottomSpine T false=T.spine++[T.parent] by simp [bottomSpine],full]
    rfl
  have former : currentRows S J.preRows J.anchor J.start<+:T.preRows := by
    rw [(late_prefix_fields S e J R ok).1]
    exact List.prefix_append ..
  have pre : currentRows S J.preRows J.anchor J.start<+:Z :=
    former.trans (old.trans (List.prefix_append ..))
  have slot := (even_slice J.preRows [S.u,S.v,S.v+1] (selectedSpine S false)
    J.anchor J.start i J.start_at (by simp [selectedSpine,ii])).extend pre
  have fit : T.v+i+1<a := by
    change T.start≤a at past
    have earlier : T.parent<T.start := T.parent_before.trans T.seam_before
    have eq := pack.2
    dsimp only [i]
    omega
  have zStable : Stable Z := stable_even_suffix st (evens_unsuitable _ _ _ _ rfl)
  have zSize : Z.length≠1 := by
    have h := (J.retained.trans (List.prefix_append _ _ : J.preRows<+:currentRows S J.preRows J.anchor J.start)).length_le
    have low := J.anchor_large
    have span := J.start_at
    have order := J.before
    have many := (show J.preRows<+:Z from (List.prefix_append ..).trans pre).length_le
    omega
  have low := selected_below S e J ok
  have iz : 0 < i := Nat.succ_pos _
  have stp := WidePackedEvenRead.earlier_even [S.u,S.v,S.v+1] (selectedSpine S false)
    iz T.head_increases fit ac zSize zStable
    low.1 (fun x hx=>low.2 x (List.mem_of_mem_take hx)) slot rfl (by simp [selectedSpine,ii])
  rw [←qEq,ii] at stp
  exact (late_residual_delete S e J R ok P a c past ac old).append stp

end LogicUnity.CrossRepo.WideLateResidual
