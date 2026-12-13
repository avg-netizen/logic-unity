import LogicUnity.Lanes.AstraA8.HistoryRoleShadow

/-! A padded shadow aligns literal owners, not lengths.
Any number of inserted bands may lie between aligned rows.
A high matched M updates the shadow by reading its donor
with the old placement and laying the result at new owners. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {g : ℕ→ℕ} {r : R}

structure RoleShadow (g : ℕ→ℕ) (P Q : Pat) : Prop where
  mono : StrictMono g
  fix : ∀ x≤2,g x=x
  atRow : ∀ j (h : j<P.length),
    g (j+1)≤Q.length ∧ Q.getD (g (j+1)-1) ([],0)=roleRow g P[j]

private theorem span_len_valid {Z : Pat} {t : R} (v : Valid (Z++[t])) (pos : 0<cutLo t) :
    (spanRows Z t).length=cutHi t-cutLo t := by
  have up := (cuts (rowAt_last v)).2
  simp only [spanRows,List.length_take,List.length_drop]
  rw [Nat.min_eq_left (by omega)]

private theorem donor_at {Z : Pat} {t : R} {a : ℕ} (ha : a < (spanRows Z t).length) :
    ∃ az : cutLo t-1+a<Z.length,
      (spanRows Z t)[a]=Z[cutLo t-1+a] := span_get a ha

private theorem donor_row_at {Z : Pat} {t : R} {a : ℕ} (valid : Valid Z)
    (pos : 0<cutLo t) (ha : a < (spanRows Z t).length) :
    RowAt (cutLo t+a) (spanRows Z t)[a] := by
  obtain ⟨hz,e⟩ := donor_at ha
  rw [e,show cutLo t+a=cutLo t-1+a+1 by omega]
  exact valid.rows _ hz

theorem shadow_read_lookup (sh : RoleShadow g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r]))
    (pos : 0<cutLo r) {a : ℕ} (ha : a < (spanRows P r).length) :
    let b := g (cutLo r+a)-g (cutLo r)
    b<(spanRows Q (roleRow g r)).length ∧
      (spanRows Q (roleRow g r)).getD b ([],0)=roleRow g (spanRows P r)[a] := by
  intro b
  have row := rowAt_last v
  obtain ⟨lo,hi⟩ := role_cuts (g:=g) row
  have pc : 0<g (cutLo r) := by
    have h := sh.mono pos
    rw [sh.fix 0 (by decide)] at h
    exact h
  have qPos : 0<cutLo (roleRow g r) := lo.symm ▸ pc
  have haLt : cutLo r+a<cutHi r := by rw [span_len_valid v pos] at ha;omega
  have low := sh.mono.monotone (show cutLo r≤cutLo r+a from Nat.le_add_right ..)
  have high := sh.mono haLt
  have hb : b<(spanRows Q (roleRow g r)).length := by
    unfold b
    rw [span_len_valid w qPos,lo,hi]
    omega
  obtain ⟨hp,ep⟩ := donor_at ha
  obtain ⟨hq,eq⟩ := donor_at hb
  have atQ := (sh.atRow (cutLo r-1+a) hp).2
  have e : cutLo r-1+a+1=cutLo r+a := by omega
  rw [e,←ep] at atQ
  refine ⟨hb,?_⟩
  have got : (spanRows Q (roleRow g r)).getD b ([],0)=
      Q.getD (cutLo (roleRow g r)-1+b) ([],0) := by
    rw [List.getD_eq_getElem _ _ hb,List.getD_eq_getElem _ _ hq,eq]
  rw [got,lo,show g (cutLo r)-1+b=g (cutLo r+a)-1 by unfold b;omega]
  exact atQ

private theorem below_owner_in_core {t : R} {n x : ℕ} (row : RowAt n t) (entry : x∈t.1)
    (lo : x≤n) : x∈t.1.dropLast := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem entry
  have last : t.1.length-1<t.1.length := by have := row.nontrivial;omega
  have before : j<t.1.length-1 := by
    by_contra! le
    have eq : j=t.1.length-1 := by omega
    have atLast := row.next
    unfold fromEnd at atLast
    rw [List.getD_eq_getElem _ _ last] at atLast
    have same : t.1[j]=n+1 := by simpa only [eq] using atLast
    omega
  have drop : j<t.1.dropLast.length := by rwa [List.length_dropLast]
  have m := List.getElem_mem (h:=drop)
  rw [List.getElem_dropLast,e] at m
  exact m

/-- Fittedness of the receiving row implies fittedness of
the projected native read, even though many intervening
donor rows may belong only to the receiver. -/
theorem shadow_read_fits (sh : RoleShadow g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r]))
    (big : 3≤hd r) (target : Fits (roleRow g r) (spanRows Q (roleRow g r))) :
    Fits r (spanRows P r) := by
  have row := rowAt_last v
  have low : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have pos : 0<cutLo r := by omega
  have len : 2≤P.length := by
    obtain ⟨a,b⟩ := cuts row
    omega
  have nativeValid := v.dropLast (by rw [List.length_append,List.length_singleton];omega)
  rw [List.dropLast_concat] at nativeValid
  intro t mt x mx
  obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem mt
  have donor := donor_row_at nativeValid pos ha
  by_cases inside : x<cutLo r
  · have read := shadow_read_lookup sh v w pos ha
    dsimp only at read
    have visit : roleRow g (spanRows P r)[a]∈spanRows Q (roleRow g r) := by
      rw [←read.2,List.getD_eq_getElem _ _ read.1]
      exact List.getElem_mem _
    have core := below_owner_in_core donor mx (by omega)
    have on : g x∈(roleRow g (spanRows P r)[a]).1 :=
      List.mem_append_left _ (List.mem_map_of_mem core)
    exact ((role_dom_iff row sh.mono).mp (target.dom _ visit _ on)) inside
  have high : x≤cutHi r := by
    have ownerBound : x≤cutLo r+a+1 := by
      obtain ⟨j,hj,e⟩ := List.getElem_of_mem mx
      have last : (spanRows P r)[a].1.length-1 < (spanRows P r)[a].1.length := by
        have := donor.nontrivial
        omega
      rw [←donor.next,fromEnd,List.getD_eq_getElem _ _ last,←e]
      rcases eq_or_lt_of_le (show j≤(spanRows P r)[a].1.length-1 by omega) with eq|lt
      · subst j;exact le_rfl
      exact (List.pairwise_iff_getElem.mp donor.increasing _ _ _ _ lt).le
    rw [span_len_valid v pos] at ha
    omega
  exact ⟨_,entry_affine row.increasing row.step_fits (by change cutLo r≤x;omega) high⟩

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {g : ℕ→ℕ} {r t : R}

private theorem row_last_exact {z : R} {n : ℕ} (row : RowAt n z) :
    z.1=z.1.dropLast++[n+1] := by
  have e := row_split_last row
  conv_lhs => rw [e]
  conv_rhs =>
    enter [1,1]
    rw [e]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp [List.append_assoc]

private theorem copied_role_row {i a b : ℕ} (row : RowAt i r) (mono : StrictMono g)
    (srcFit : ∀ x∈t.1,Dom r x)
    (native : RowAt a (mapRow (act r) t))
    (receiving : RowAt b (mapRow (act (roleRow g r)) (roleRow g t)))
    (owner : continueRole g (cutLo r) i a=b) :
    roleRow (continueRole g (cutLo r) i) (mapRow (act r) t)=
      mapRow (act (roleRow g r)) (roleRow g t) := by
  let f := continueRole g (cutLo r) i
  apply Prod.ext
  · have tail := row_last_exact receiving
    change (mapRow (act r) t).1.dropLast.map f++[f (fromEnd (mapRow (act r) t).1 2)+1]=_
    have f_a : f a=b := owner
    rw [native.own,f_a,tail]
    change ((t.1.map (act r)).dropLast.map f)++[b+1]=
      (((roleRow g t).1.map (act (roleRow g r))).dropLast)++[b+1]
    rw [←List.map_dropLast,←List.map_dropLast,role_core,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro z m
    exact (role_copy_action row mono (srcFit z (List.mem_of_mem_dropLast m))).symm
  · rfl

/-- An aligned Clean high M preserves the owner shadow
even if its donor crosses arbitrarily many inserted bands.
The actual output may still end in padding; alignment of
the next terminal is not assumed or concluded. -/
theorem shadow_clean_M_step (sh : RoleShadow g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r]))
    (cv : Clean P) (cw : Clean Q)
    (owner : g (P.length+1)=Q.length+1) (big : 3≤hd r)
    (target : Fits (roleRow g r) (spanRows Q (roleRow g r))) :
    let W := P++(spanRows P r).map (mapRow (act r))
    let Y := Q++(spanRows Q (roleRow g r)).map (mapRow (act (roleRow g r)))
    let f := continueRole g (cutLo r) (P.length+1)
    M (P++[r])=some W ∧ M (Q++[roleRow g r])=some Y ∧
      RoleShadow f W Y ∧ Valid W ∧ Clean W ∧ Valid Y ∧ Clean Y := by
  intro W Y f
  have row := rowAt_last v
  have qRow := rowAt_last w
  have H : 3≤hd (roleRow g r) := by
    rw [role_head row]
    exact big.trans (sh.mono.id_le _)
  have pos : 0<cutLo r := by
    have h : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
    omega
  have c : 3≤cutLo r := big.trans (head_le_cut row.increasing row.step_fits)
  have len : 2≤P.length := by obtain ⟨a,b⟩ := cuts row;omega
  have vP := v.dropLast (by rw [List.length_append,List.length_singleton];omega)
  rw [List.dropLast_concat] at vP
  have fit := shadow_read_fits sh v w big target
  have cp := copied_of_fits v big fit
  have cq := copied_of_fits w H target
  have vW : Valid W := copied_valid v cp
  have vY : Valid Y := copied_valid w cq
  have hfix : ∀ x<P.length+1,f x=g x := fun _ h=>if_pos h
  refine ⟨m_run v cv big fit,m_run w cw H target,⟨continueRole_mono sh.mono,?_,?_⟩,vW,
    clean_copied v cv big fit,vY,clean_copied w cw H target⟩
  · intro x h
    rw [hfix _ (by omega)]
    exact sh.fix _ h
  intro j hj
  by_cases before : j<P.length
  · obtain ⟨bounded,atQ⟩ := sh.atRow j before
    have e : f (j+1)=g (j+1) := hfix _ (by omega)
    have small : g (j+1)-1<Q.length := by
      have lo := sh.mono (show 0<j+1 by omega)
      rw [sh.fix 0 (by decide)] at lo
      omega
    have same : Y.getD (g (j+1)-1) ([],0)=Q.getD (g (j+1)-1) ([],0) := by
      unfold Y
      rw [List.getD_append _ _ _ _ small]
    rw [e,same,atQ]
    refine ⟨bounded.trans (List.prefix_append Q _).length_le,?_⟩
    have back : W[j]=P[j] := List.getElem_append_left before
    rw [back]
    exact (role_eq_of_core (vP.rows j before) (fun x le=>hfix x (by omega))).symm
  let a := j-P.length
  have aOk : a<(spanRows P r).length := by
    unfold W at hj
    simp only [List.length_append,List.length_map] at hj
    unfold a
    omega
  let b := g (cutLo r+a)-g (cutLo r)
  have lookup := shadow_read_lookup sh v w pos aOk
  change b<(spanRows Q (roleRow g r)).length ∧ _ at lookup
  have right : Q.length+b<Y.length := by unfold Y;rw [List.length_append,List.length_map];exact Nat.add_lt_add_left lookup.1 _
  have eq : f (j+1)=Q.length+b+1 := by
    unfold f continueRole
    rw [if_neg (by omega),owner]
    have n : j+1-(P.length+1)=a := by unfold a;omega
    rw [n]
    unfold b
    omega
  have gDone : Y.getD (f (j+1)-1) ([],0)=
      mapRow (act (roleRow g r)) (roleRow g (spanRows P r)[a]) := by
    rw [eq,Nat.add_sub_cancel,List.getD_eq_getElem _ _ right]
    unfold Y
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left,List.getElem_map]
    have e := lookup.2
    rw [List.getD_eq_getElem _ _ lookup.1] at e
    rw [e]
  have left : W[j]=mapRow (act r) (spanRows P r)[a] := by
    unfold W
    rw [List.getElem_append_right (by omega),List.getElem_map]
  have nr := vW.rows j hj
  rw [left] at nr
  have rr := vY.rows (Q.length+b) right
  rw [eq,Nat.add_sub_cancel] at gDone
  rw [List.getD_eq_getElem _ _ right] at gDone
  rw [gDone] at rr
  refine ⟨by rw [eq];omega,?_⟩
  -- Recover the lookup in getD form for the new owner.
  rw [eq,Nat.add_sub_cancel,List.getD_eq_getElem _ _ right,gDone,left]
  exact (copied_role_row row sh.mono (fit.dom _ (List.getElem_mem aOk)) nr rr eq).symm

#print axioms shadow_clean_M_step
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {g : ℕ→ℕ} {r s : R}

/-- Last-row projection preserves the shadow whenever the
actual receiving terminal is an aligned owner. -/
theorem RoleShadow.drop_terminal (h : RoleShadow g (P++[r]) (Q++[s]))
    (endAt : g (P.length+1)=Q.length+1) :
    s=roleRow g r ∧ RoleShadow g P Q := by
  have gp := (h.atRow P.length (by simp)).2
  rw [endAt,Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by simp),
    List.getElem_append_right le_rfl,List.getElem_append_right le_rfl] at gp
  simp only [Nat.sub_self,List.getElem_singleton] at gp
  refine ⟨gp,⟨h.mono,h.fix,?_⟩⟩
  intro j hj
  have m := h.mono (show j+1<P.length+1 by omega)
  rw [endAt] at m
  have lo := h.mono (show 0<j+1 by omega)
  rw [h.fix _ (by decide : (0:ℕ)≤2)] at lo
  have before : g (j+1)-1<Q.length := by omega
  have e := (h.atRow j (by rw [List.length_append];omega)).2
  rw [List.getD_append _ _ _ _ before,List.getElem_append_left hj] at e
  exact ⟨by omega,e⟩

theorem RoleShadow.padding_terminal (h : RoleShadow g P Q) (len : 0<P.length)
    (notEnd : g P.length≠Q.length) :
    ∀ i≤P.length,g i<Q.length := by
  have m := (h.atRow (P.length-1) (by omega)).1
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt len)] at m
  exact fun i hi=>(h.mono.monotone hi).trans_lt (lt_of_le_of_ne m notEnd)

/-- An actual high M whose terminal is aligned always has
a literal native M counterpart. The new shadow may have
arbitrary gaps produced by the actual copy. -/
theorem shadow_aligned_high_M {Y : Pat}
    (h : RoleShadow g (P++[r]) (Q++[s]))
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    (big : 3≤hd s) (kind : Raw.case (Q++[s])=.M)
    (edge : StepR rawStep Y (Q++[s])) :
    ∃ W, StepR rawStep W (P++[r]) ∧ Unbounded.Tape W ∧ Unbounded.Tape Y ∧
      RoleShadow (continueRole g (cutLo r) (P.length+1)) W Y := by
  obtain ⟨rfl,sh⟩ := h.drop_terminal endAt
  have nativeBig : 3≤hd r := by
    by_contra! small
    rw [role_head (rowAt_last v.1),h.fix _ (by omega)] at big
    omega
  have no : copied (Q++[roleRow g r])≠none := by
    intro malformed
    unfold Raw.case at kind
    split at kind
    · contradiction
    simp at kind
  have fitK := fits_of_copy w.1 big no
  have fit := shadow_read_fits sh v.1 w.1 nativeBig fitK
  obtain ⟨run,runK,shadow,vW,cW,vY,cY⟩ := shadow_clean_M_step sh v.1 w.1
    (clean_pre v.2 (List.prefix_append ..)) (clean_pre w.2 (List.prefix_append ..)) endAt nativeBig fitK
  have which := step_M kind runK edge.choose_spec
  refine ⟨_,⟨0,by rw [rawStep,high_case v.1 nativeBig fit];simpa using run⟩,⟨vW,cW⟩,
    which.symm ▸ ⟨vY,cY⟩,which.symm ▸ shadow⟩

/-- A state carries tapes and the current owner placement,
not a fixed number of padding pieces. -/
structure PaddedState where
  native : Pat
  receiving : Pat
  owners : ℕ→ℕ
  placement : RoleShadow owners native receiving
  validNative : Unbounded.Tape native
  validReceiving : Unbounded.Tape receiving

def AlignedHighM (y x : PaddedState) : Prop :=
  StepR rawStep y.native x.native ∧ StepR rawStep y.receiving x.receiving ∧
    x.owners x.native.length=x.receiving.length ∧ Raw.case x.receiving=.M ∧
    3≤hd (x.receiving.getLastD ([],0))

theorem aligned_high_M_accessible (x : PaddedState) (a : A x.native) : Acc AlignedHighM x := by
  have all : ∀ P,Acc (StepR rawStep) P → ∀ x : PaddedState,x.native=P → Acc AlignedHighM x := by
    intro P ap
    induction ap with
    | intro P _ ih =>
      intro x eq
      refine .intro _ (fun y go=>?_ )
      have native := go.1
      rw [eq] at native
      exact ih _ native y rfl
  exact all _ a x rfl

theorem aligned_high_M_can_follow (x : PaddedState) {Y : Pat}
    (endAt : x.owners x.native.length=x.receiving.length)
    (kind : Raw.case x.receiving=.M) (high : 3≤hd (x.receiving.getLastD ([],0)))
    (edge : StepR rawStep Y x.receiving) :
    ∃ y : PaddedState,y.receiving=Y ∧ AlignedHighM y x := by
  rcases nil_or_last x.native with empty|⟨P,r,eP⟩
  · have len := x.validNative.1.base_len
    rw [empty] at len
    contradiction
  rcases nil_or_last x.receiving with empty|⟨Q,s,eQ⟩
  · have len := x.validReceiving.1.base_len
    rw [empty] at len
    contradiction
  have e : x.owners (P.length+1)=Q.length+1 := by simpa [eP,eQ] using endAt
  have v := x.validNative
  have w := x.validReceiving
  have same := x.placement
  rw [eQ] at high kind edge
  rw [eP,eQ] at same
  rw [eP] at v
  rw [eQ] at w
  simp [List.getLastD_eq_getLast?,List.getLast?_append] at high
  obtain ⟨W,step,vW,vY,shadow⟩ := shadow_aligned_high_M same e v w high kind edge
  let y : PaddedState := ⟨W,Y,_,shadow,vW,vY⟩
  exact ⟨y,rfl,by rw [eP];exact step,by rw [eQ];exact edge,endAt,by rwa [eQ],by
    rw [eQ];simpa [List.getLastD_eq_getLast?,List.getLast?_append] using high⟩

#print axioms aligned_high_M_accessible
#print axioms aligned_high_M_can_follow
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

/-- An ordinary insertion is an initial owner shadow.
Even the last row of its literal old prefix is aligned:
its successor is repaired instead of mapped across the gap. -/
theorem roleShadow_insert {H I U : Pat} (hlen : 2≤H.length) (valid : Valid (H++U)) :
    let K := H++I
    let f := insertShift H K
    RoleShadow f (H++U) (K++U.map (mapRow f)) := by
  intro K f
  have hf : ∀ x≤H.length,f x=x := fun _ h=>if_pos (by omega)
  have hafter : ∀ x,H.length < x → f x=x+I.length := by
    intro x h
    unfold f insertShift sh K
    rw [if_neg (by omega),List.length_append,Nat.add_sub_cancel_left]
  refine ⟨RawStableCopy.shift_mono ..,?_,?_⟩
  · intro x h;exact hf x (h.trans hlen)
  intro j hj
  by_cases old : j<H.length
  · have e := hf (j+1) (by omega)
    have row := valid.rows j hj
    rw [List.getElem_append_left old] at row
    have ident : roleRow f H[j]=H[j] := by
      have a := role_eq_of_core (f:=id) row (fun x m=>hf x (by omega))
      rw [a,role_eq_map row (by rfl)]
      simp [mapRow]
    rw [e,Nat.add_sub_cancel,List.getElem_append_left old,ident]
    have len : j<(K++U.map (mapRow f)).length := by
      unfold K
      simp only [List.length_append]
      omega
    refine ⟨by omega,?_⟩
    rw [List.getD_eq_getElem _ _ len,List.getElem_append_left (by unfold K;rw [List.length_append];omega)]
    unfold K
    rw [List.getElem_append_left old]
  have n1 := hafter (j+1) (by omega)
  have n2 := hafter (j+1+1) (by omega)
  have adj : f (j+1+1)=f (j+1)+1 := by rw [n1,n2];omega
  have len : j+I.length<(K++U.map (mapRow f)).length := by
    unfold K
    simp only [List.length_append,List.length_map] at hj ⊢
    omega
  refine ⟨by omega,?_⟩
  rw [role_eq_map (valid.rows j hj) adj,n1,show j+1+I.length-1=j+I.length by omega,
    List.getD_eq_getElem _ _ len,List.getElem_append_right (by unfold K;rw [List.length_append];omega),
    List.getElem_map,List.getElem_append_right (by omega)]
  congr 1
  simp only [K,List.length_append,Nat.add_sub_add_right]

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
