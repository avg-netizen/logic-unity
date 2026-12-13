import LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt

/-! A moving call may read the old context while writing strictly
above the frame. It can still be paired when the actual finite donor
slices and demanded completion routes agree. No old archive or global
affine action is required. -/
namespace LogicUnity.Lanes.AstraA8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {n m : ℕ} {S : ℕ→Prop} {f : ℕ→ℕ} {r : R}

theorem Ren.entry_for_matched_slice (F : Ren n m S f) {i : ℕ} (t : RowAt i r)
    (s : ∀ y∈r.1,S y) (newOwner : n < i)
    (affine : ∀ z,cutLo r≤z → z≤cutHi r → f z=f (cutLo r)+(z-cutLo r)) {x : ℕ} (a : S x) :
    apEntry (r.1.map f) r.2 (f x)=(apEntry r.1 r.2 x).map f := by
  have fit := t.step_fits
  have o := t.own
  have b := cuts t
  have l := F.le
  have h : (r.1.map f).headD 0=f (r.1.headD 0) := F.head r
  have mem : f x ∈ r.1.map f ↔ x∈r.1 := by
    refine ⟨fun e=>?_,List.mem_map_of_mem⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp e
    rcases lt_trichotomy y x with u|u|u
    · exact absurd e (F.lt (s _ hy) a u).ne
    · rwa [←u]
    · exact absurd e (F.lt a (s _ hy) u).ne'
  have ch := F.cmp (s _ (end_mem (k:=r.2+1) (by omega) (by omega))) a
  have cl := F.cmp a (s _ (end_mem (k:=r.2+2) (by omega) fit))
  have hh : f x<f (r.1.headD 0) ↔ x<r.1.headD 0 := F.cmp a (s _ (head_mem t))
  unfold apEntry
  simp only [F.last,h,ch,cl,hh,mem,F.idx a r.1 s,F.get]
  split_ifs <;> try rfl
  simp only [Option.map_some,Option.some.injEq]
  have lo : cutLo r≤x := by unfold cutLo;omega
  have hi : x≤cutHi r := by unfold cutHi;omega
  change f (fromEnd r.1 2)+f x-f (cutLo r)=f (fromEnd r.1 2+x-cutLo r)
  rw [o,F.shift _ newOwner,affine x lo hi,F.shift (i+x-cutLo r) (by omega)]
  omega

end LogicUnity.Lanes.AstraA8

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K V P Q : Pat} {r : R} {L : ℕ→Prop} {f : ℕ→ℕ}

private theorem span_len_at_next (v : Valid (P++[r])) (pos : 0<cutLo r) :
    (spanRows P r).length=cutHi r-cutLo r := by
  have up := (cuts (rowAt_last v)).2
  simp only [spanRows,List.length_take,List.length_drop]
  rw [Nat.min_eq_left (by omega)]

private theorem own_in_span (v : Valid (P++[r]))
    (pos : 0<cutLo r) {j : ℕ} (m : j<(spanRows P r).length) :
    fromEnd (spanRows P r)[j].1 2=cutLo r+j := by
  obtain ⟨h,e⟩ := span_get j m
  have a := v.rows (cutLo r-1+j) (by rw [List.length_append];omega)
  rw [List.getElem_append_left h,←e] at a
  rw [a.own]
  omega

/-- Equality of the placed donor slices forces the exact affine law
through that interval, even if the placement compresses unused names
in other old intervals. The upper endpoint follows from length. -/
theorem matched_span_affine (F : Ren H.length K.length L f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (positive : 0<cutLo r) (named : ∀ x∈r.1,L x)
    (matched : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f)) :
    ∀ x,cutLo r≤x → x≤cutHi r → f x=f (cutLo r)+(x-cutLo r) := by
  let W := H++V
  let Z := K++V.map (mapRow f)
  let q := mapRow f r
  have rn := rowAt_last v
  have qLow : cutLo q=f (cutLo r) := F.last _ _
  have qHi : cutHi q=f (cutHi r) := F.last _ _
  have qPos : 0<cutLo q := by
    have up := F.lt (F.small 0 (by decide)) (named _ (end_mem (by omega) rn.step_fits)) positive
    change f 0 < f (cutLo r) at up
    rwa [F.fix 0 (by decide),←qLow] at up
  have len := congrArg List.length matched
  rw [List.length_map,span_len_at_next v positive,span_len_at_next w qPos] at len
  change cutHi q-cutLo q=cutHi r-cutLo r at len
  rw [qLow,qHi] at len
  have order : cutLo q<cutHi q := (cuts (rowAt_last w)).1
  rw [qLow,qHi] at order
  intro x lo hi
  by_cases hit : x=cutHi r
  · subst x
    omega
  let j := x-cutLo r
  have sJ : j<(spanRows W r).length := by
    rw [span_len_at_next v positive]
    unfold j
    omega
  have tJ : j<(spanRows Z q).length := by
    rw [matched,List.length_map]
    exact sJ
  have base : (spanRows Z q)[j]=mapRow f (spanRows W r)[j] := by
    have e := congrArg (fun t : Pat=>t.getD j ([],0)) matched
    rw [List.getD_eq_getElem _ _ tJ,List.getD_eq_getElem _ _ (by simpa using sJ),List.getElem_map] at e
    exact e
  have source := own_in_span v positive sJ
  have target := own_in_span w qPos tJ
  rw [base] at target
  change fromEnd ((spanRows W r)[j].1.map f) 2=cutLo q+j at target
  rw [F.last,source,qLow,show cutLo r+j=x by unfold j;omega] at target
  exact target

theorem matched_span_copy (F : Ren H.length K.length L f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (pos : 0<cutLo r) (head : ∀ x∈r.1,L x)
    (onRead : OnRows L (spanRows (H++V) r))
    (readEq : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (fit : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r))) :
    Fits r (spanRows (H++V) r) ∧
    (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f) := by
  have affine := matched_span_affine F v w pos head readEq
  rw [readEq] at fit ⊢
  have ok : ∀ t∈spanRows (H++V) r, ∀ x∈t.1,
      ∃ y, apEntry r.1 r.2 x=some y ∧ apEntry (r.1.map f) r.2 (f x)=some (f y) := by
    intro t mt x mx
    obtain ⟨y,hy⟩ := fit _ (List.mem_map_of_mem mt) _ (List.mem_map_of_mem mx)
    change apEntry (r.1.map f) r.2 (f x)=_ at hy
    have cmp := F.entry_for_matched_slice (rowAt_last v) head (by rw [List.length_append];omega)
      affine (onRead _ mt _ mx)
    rw [cmp] at hy
    obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨z,hz,by rw [cmp,hz];rfl⟩
  refine ⟨fun t m x n=>by obtain ⟨y,c,_⟩ := ok t m x n; exact ⟨y,c⟩,?_⟩
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t mt
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x mx
  obtain ⟨y,hy,hy'⟩ := ok t mt x mx
  simp only [Function.comp_apply]
  rw [act_eq (rowAt_last v) hy]
  exact act_eq (rowAt_last w) hy'

theorem supported_act_image (F : Ren H.length K.length L f)
    (v : Valid (H++V++[r])) (rowNames : ∀ x∈r.1,L x)
    {x : ℕ} (marked : L x) (defn : Dom r x) : L (act r x) := by
  have row := rowAt_last v
  have fit := cuts row
  by_cases lower : x<cutLo r
  · obtain ⟨y,e⟩ := defn lower
    rw [act_eq row e]
    unfold apEntry at e
    erw [if_neg (show ¬cutHi r<x by omega)] at e
    split at e
    · exact (Option.some.inj e) ▸ marked
    rw [if_pos (show x<fromEnd r.1 (r.2+2) from lower)] at e
    split at e
    · rename_i m
      have lim := List.idxOf_lt_length_of_mem m
      have atCut : r.1.idxOf x<r.1.length-(r.2+2) := by
        have k : r.1.length-(r.2+2)<r.1.length := by have := row.step_fits;omega
        have cmp : r.1[r.1.idxOf x]<r.1[r.1.length-(r.2+2)] := by
          rw [List.getElem_idxOf,←List.getD_eq_getElem _ _ k]
          exact lower
        by_contra! hi
        rcases hi.eq_or_lt with eq|lt
        · exact cmp.ne (by congr 1;omega)
        exact (List.pairwise_iff_getElem.mp row.increasing _ _ k lim lt).asymm cmp
      have atMap : r.1.idxOf x+r.2<r.1.length := by omega
      rw [List.getD_eq_getElem _ _ atMap,Option.some.injEq] at e
      exact e ▸ rowNames _ (List.getElem_mem _)
    contradiction
  apply F.high
  unfold act
  rw [if_neg lower,row.own,List.length_append]
  omega

/-- Pair a literal M over a matched read, then compare only the routes
requested by the actual ordinary output. This applies to external
reads wholly below the old boundary as well as ordinary internal M. -/
theorem matched_slice_M (F : Ren H.length K.length L f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K) (on : OnRows L (V++[r]))
    (pos : 0<cutLo r) (onRead : OnRows L (spanRows (H++V) r))
    (readEq : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (fit : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (routes : DemandedRoutes H K L f (V++(spanRows (H++V) r).map (mapRow (act r)))) :
    ∃ D,M (H++V++[r])=some (H++D) ∧
      M (K++V.map (mapRow f)++[mapRow f r])=some (K++D.map (mapRow f)) ∧ OnRows L D := by
  have named := on r (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨fitH,copy⟩ := matched_span_copy F v w pos named onRead readEq fit
  have alignLow : cutLo (mapRow f r)=f (cutLo r) := F.last _ _
  have posK : 0<cutLo (mapRow f r) := by
    have h := F.lt (F.small 0 (by decide)) (named _ (end_mem (by omega) (rowAt_last v).step_fits)) pos
    change f 0 < f (cutLo r) at h
    rwa [F.fix 0 (by decide),←alignLow] at h
  let B := V++(spanRows (H++V) r).map (mapRow (act r))
  have cp : copied (H++V++[r])=some (H++B) := by
    rw [copied_of_fits_pos v pos (by rw [List.length_append];have := F.baseLen;omega) fitH,
      List.append_assoc]
  have cq : copied (K++V.map (mapRow f)++[mapRow f r])=some (K++B.map (mapRow f)) := by
    unfold B
    rw [copied_of_fits_pos w posK (by rw [List.length_append];have := F.baseLen;have := F.le;omega) fit,
      copy,List.append_assoc,List.map_append]
  have support : OnRows L B := by
    intro t mt x mx
    rcases List.mem_append.mp mt with old|fresh
    · exact on _ (List.mem_append_left _ old) _ mx
    obtain ⟨r,read,rfl⟩ := List.mem_map.mp fresh
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    exact supported_act_image F v named (onRead _ read _ my) (fitH.dom _ read _ my)
  have vB := copied_valid v cp
  obtain ⟨eq,covers⟩ := finish_of_demanded_routes F vB (copied_valid w cq) left right support routes
  let D := (finish (H++B)).drop H.length
  have native : finish (H++B)=H++D := by
    unfold D
    rw [finish_block vB left,List.drop_left]
  exact ⟨D,((finish_copy v cp).1).trans (congrArg some native),
    ((finish_copy w cq).1).trans (congrArg some eq),covers⟩

/-- In a minimum failed stable block a genuinely matched external
read is not an irreducible old exit. It has a strict native child;
if that child were still Clear, the universal native certificate
would pay this exact receiving result. -/
theorem matched_external_debt_has_native_clear_loss {Γ : List ℕ} {p : ℕ} {Y : Pat}
    (move : SparseMove Γ p (V++[r]) f) (link : H.length+1=p) (pin : K.length+1=f p)
    (old : Worlds.Real Worlds.Complete (Γ.map f) K)
    (minimum : Worlds.NativeMinimalClear H Γ p (V++[r]))
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K)
    (phys : Raw.case (K++V.map (mapRow f)++[mapRow f r])=.M)
    (pos : 0<cutLo r)
    (onRead : OnRows (Names Γ p (V++[r])) (spanRows (H++V) r))
    (matchRead : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (fit : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (route : DemandedRoutes H K (Names Γ p (V++[r])) f (V++(spanRows (H++V) r).map (mapRow (act r))))
    (step : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) (bad : ¬A Y) :
    ∃ D,Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++(V++[r])) ∧
      Worlds.Complete (H++D) ∧ M (H++V++[r])=some (H++D) ∧ ¬Clear Γ p D := by
  have F : Ren H.length K.length (Names Γ p (V++[r])) f := by
    rw [show H.length=p-1 by omega,show K.length=f p-1 by omega]
    exact move.ren
  have on : OnRows (Names Γ p (V++[r])) (V++[r]) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  obtain ⟨D,runH,runK,body⟩ :=
    matched_slice_M F v w left right on pos onRead matchRead fit route
  have readH := (matched_span_copy F v w pos (on r (by simp)) onRead matchRead fit).1
  have copyH := copied_of_fits_pos v pos (by rw [List.length_append];have := F.baseLen;omega) readH
  have targetKind : Raw.kind (K++V.map (mapRow f)++[mapRow f r])=.M := by
    unfold Raw.case at phys
    split at phys
    · contradiction
    split at phys
    · contradiction
    exact phys
  have nativeKind := (kind_map F (on r (by simp))).symm.trans targetKind
  have actual : Raw.case (H++V++[r])=.M := by
    unfold Raw.case
    rw [if_neg (by simp only [List.length_append,List.length_singleton];have := F.baseLen;omega),
      copyH,if_neg (by simp),nativeKind]
  have nativeStep : StepR rawStep (H++D) (H++(V++[r])) := by
    rw [←List.append_assoc]
    exact ⟨0,by rw [rawStep,actual];simpa using runH⟩
  have recStep := step_M phys runK step.choose_spec
  have goodH : Worlds.Complete (H++D) := ⟨M_valid v runH,RawStableSweep.M_stabilizes v runH⟩
  refine ⟨D,recStep,.single nativeStep,goodH,runH,?_⟩
  intro clear
  have block := minimum D (.single nativeStep) goodH clear
  have rebind := Unbounded.payment_shift_inherit move body
  have goodK : Worlds.Complete (K++D.map (mapRow f)) := ⟨M_valid w runK,RawStableSweep.M_stabilizes w runK⟩
  exact bad (recStep.symm ▸ block.2 D List.prefix_rfl f rebind K pin old goodK)

#print axioms matched_span_affine
#print axioms matched_slice_M
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
