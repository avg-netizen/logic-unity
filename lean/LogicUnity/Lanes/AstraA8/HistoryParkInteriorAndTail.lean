import LogicUnity.Lanes.AstraA8.HistoryInteriorRootFence

/-! All dormant addresses of a step-two width-six
donor can be parked around the second live image,
provided its actual paid suffix passes the old-name
fence. Numeric space is not a separate hypothesis. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Top Mid Λ : List ℕ} {W K J : Pat} {q : R} {ψ : ℕ→ℕ}

private theorem append_unowned_roots {g : ℕ→ℕ}
    (h : RoleShadow g W K) (pad : RootPadding g W K)
    (r : ∀ t∈J,∃ a b,t=([0,1,2,a,b],2)) :
    RoleShadow g W (K++J) ∧ RootPadding g W (K++J) := by
  refine ⟨⟨h.mono,h.fix,?_⟩,?_⟩
  · intro j hj
    have e := h.atRow j hj
    have pos := h.mono (show 0<j+1 by omega)
    rw [h.fix 0 (by decide)] at pos
    rw [List.getD_append _ _ _ _ (by have := e.1;omega)]
    exact ⟨e.1.trans (by simp),e.2⟩
  intro j hj no
  by_cases prior : j<K.length
  · rw [List.getElem_append_left prior]
    exact pad j prior no
  rw [List.getElem_append_right (by omega)]
  exact r _ (List.getElem_mem _)

def beforeSecondNames (Λ : List ℕ) (W : Pat) (q : R) (x : ℕ) : Prop :=
  activeOldNames Λ W q x

structure InteriorLive (Λ : List ℕ) (W : Pat) (q : R) (ψ : ℕ→ℕ) : Prop where
  fixes : ∀ x≤2,ψ x=x
  left : ∀ x∈Λ,x≤hd q
  below : ∀ x, beforeSecondNames Λ W q x → x < secondInput q → ψ x < History.receiving q
  order : ∀ {a b}, beforeSecondNames Λ W q a → beforeSecondNames Λ W q b →
    b < secondInput q → a<b → ψ a<ψ b
  read : ∀ t∈spanRows W q,∀ x∈t.1,x < secondInput q → ψ x=act q x

def interiorRoster (Top Mid Λ : List ℕ) (q : R) : List ℕ :=
  Top++secondInput q::(Mid++Λ)

def interiorParking (Top Mid : List ℕ) (W : Pat) (q : R) (ψ : ℕ→ℕ) (x : ℕ) : ℕ :=
  if cutLo q≤x then x+(W.length+Mid.length+Top.length-(cutLo q-1))
  else if x∈Top then parkedSlot (W.length+Mid.length) Top x
  else if x=secondInput q then History.receiving q+Mid.length
  else if x∈Mid then parkedSlot (History.receiving q-1) Mid x
  else ψ x

variable {n : ℕ}

private theorem parked_ge {D : List ℕ} {x n : ℕ} (mem : x∈D) :
    n+1≤parkedSlot n D x ∧ parkedSlot n D x≤n+D.length := by
  have b := List.idxOf_lt_length_iff.mpr mem
  unfold parkedSlot
  omega

/-- Layout and support certificate for both sorts of
dormant slots at once. This does not yet use existence
of a receiving world. -/
theorem interior_parking_ren (row : RowAt (W.length+1) q)
    (width : q.1.length=6) (step : q.2=2) (high : 3≤hd q)
    (fit : Fits q (spanRows W q)) (live : InteriorLive Λ W q ψ)
    (topD : Top.Pairwise (·>·)) (midD : Mid.Pairwise (·>·))
    (top : ∀ x∈Top,secondInput q < x ∧ x<cutLo q)
    (mid : ∀ x∈Mid,hd q<x ∧ x < secondInput q) :
    Ren (cutLo q-1) (W.length+Mid.length+Top.length)
      (SelfReadNames (interiorRoster Top Mid Λ q) W q) (interiorParking Top Mid W q ψ) := by
  let m := interiorParking Top Mid W q ψ
  have a := step_two_exact row width step
  have pEq := step_two_target_eq_upper width step
  have ends := cuts row
  have headC : 3≤cutLo q := high.trans (head_le_cut row.increasing row.step_fits)
  have headSecond := a.2.2.2.1
  have secondC := a.2.2.2.2
  have pBound : History.receiving q≤W.length+1 := pEq.symm ▸ ends.2
  have pStrict : History.receiving q<W.length+1 := by
    have namedAt := (named row (j:=1) (by rw [a.1];decide)).2.2.2.1
    change q.1.getD (q.2+1) 0<W.length+1 at namedAt
    rwa [step] at namedAt
  have pLow : 0<History.receiving q := by rw [pEq];omega
  have eqTop {x : ℕ} (z : x∈Top) : m x=parkedSlot (W.length+Mid.length) Top x := by
    unfold m interiorParking
    rw [if_neg (top _ z).2.not_ge,if_pos z]
  have eqPivot : m (secondInput q)=History.receiving q+Mid.length := by
    unfold m interiorParking
    rw [if_neg secondC.not_ge,if_neg (fun z=>lt_irrefl _ (top _ z).1),if_pos rfl]
  have eqMid {x : ℕ} (z : x∈Mid) : m x=parkedSlot (History.receiving q-1) Mid x := by
    have odd := (mid _ z).2
    unfold m interiorParking
    rw [if_neg (odd.trans secondC).not_ge,
      if_neg (fun h=>(top _ h).1.not_ge odd.le),if_neg odd.ne,if_pos z]
  have eqLive {x : ℕ} (lo : x≤hd q) : m x=ψ x := by
    have e : x < secondInput q := lo.trans_lt headSecond
    unfold m interiorParking
    rw [if_neg (e.trans secondC).not_ge,if_neg (fun z=>(top _ z).1.not_ge e.le),
      if_neg e.ne,if_neg (fun z=>(mid _ z).1.not_ge lo)]
  have lowCases {x : ℕ} (names : SelfReadNames (interiorRoster Top Mid Λ q) W q x) (lo : x<cutLo q) :
      (beforeSecondNames Λ W q x ∧ x≤hd q) ∨ x∈Mid ∨ x=secondInput q ∨ x∈Top := by
    rcases names with sm|m|inside|⟨t,mt,mx⟩
    · exact .inl ⟨.inl sm,by omega⟩
    · unfold interiorRoster at m
      rcases List.mem_append.mp m with p|l
      · exact .inr (.inr (.inr p))
      rcases List.mem_cons.mp l with e|e
      · exact .inr (.inr (.inl e))
      rcases List.mem_append.mp e with m|m
      · exact .inr (.inl m)
      exact .inl ⟨.inr (.inl m),live.left _ m⟩
    · omega
    by_cases loH : x≤hd q
    · exact .inl ⟨.inr (.inr ⟨t,mt,mx⟩),loH⟩
    exact .inr (.inr (.inl ((step_two_inputs_all row width step (by omega) lo (fit.dom _ mt _ mx)).resolve_left (by omega))))
  have liveRange {x : ℕ} (z : beforeSecondNames Λ W q x ∧ x≤hd q) : m x < History.receiving q := by
    rw [eqLive z.2]
    exact live.below _ z.1 (z.2.trans_lt headSecond)
  have midRange {x : ℕ} (z : x∈Mid) :
      History.receiving q≤m x ∧ m x<History.receiving q+Mid.length := by
    rw [eqMid z]
    have e := parked_ge (n:=History.receiving q-1) z
    omega
  have topRange {x : ℕ} (z : x∈Top) :
      W.length+Mid.length<m x ∧ m x≤W.length+Mid.length+Top.length := by
    rw [eqTop z]
    have e := parked_ge (n:=W.length+Mid.length) z
    omega
  refine ⟨by omega,by omega,fun _ p=>.inl p,?_,fun _ p=>.inr (.inr (.inl (by omega))),?_,?_⟩
  · intro x l
    exact (eqLive (by omega)).trans (live.fixes _ l)
  · intro x l
    exact if_pos (by omega)
  intro x y nx ny xy
  change m x < m y
  by_cases hy : cutLo q≤y
  · by_cases hx : cutLo q≤x
    · unfold m interiorParking
      rw [if_pos hx,if_pos hy]
      omega
    have less : x<cutLo q := by omega
    have cap : m x≤W.length+Mid.length+Top.length := by
      rcases lowCases nx less with a|a|rfl|a
      · have e := liveRange a;omega
      · have e := (midRange a).2;omega
      · rw [eqPivot];omega
      exact (topRange a).2
    have e : m y=y+(W.length+Mid.length+Top.length-(cutLo q-1)) := if_pos hy
    rw [e]
    omega
  have hx : x<cutLo q := by omega
  have ylow : y<cutLo q := by omega
  rcases lowCases nx hx with xl|xm|rfl|xt <;> rcases lowCases ny ylow with yl|ym|rfl|yt
  · rw [eqLive xl.2,eqLive yl.2]
    exact live.order xl.1 yl.1 (yl.2.trans_lt headSecond) xy
  · exact (liveRange xl).trans_le (midRange ym).1
  · rw [eqPivot];have e := liveRange xl;omega
  · have e := liveRange xl;have z := (topRange yt).1;omega
  · have e := (mid _ xm).1;have z := yl.2;omega
  · rw [eqMid xm,eqMid ym]
    exact parkedSlot_order midD xm ym xy
  · rw [eqPivot];exact (midRange xm).2
  · have e := (midRange xm).2;have z := (topRange yt).1;omega
  · have z := yl.2;omega
  · have z := (mid _ ym).2;omega
  · omega
  · rw [eqPivot];have e := (topRange yt).1;omega
  · have z := (top _ xt).1;have t := yl.2;omega
  · have z := (top _ xt).1;have t := (mid _ ym).2;omega
  · have z := (top _ xt).1;omega
  rw [eqTop xt,eqTop yt]
  exact parkedSlot_order topD xt yt xy

/-- Inserting roots before one already paid target is
sound under its exact Tight suffix guard. Appending any
additional newest roots after that is independent. -/
theorem Real.interior_and_tail_archives {p m k : ℕ}
    (recv : Real Unbounded.Tape (p::Γ) W) (w : Unbounded.Tape W)
    (tight : Tight Γ p (W.drop (p-1))) (positive : 0<m) :
    ∃ K, K.length=W.length+m+k ∧ Unbounded.Tape K ∧
      Real Unbounded.Tape
        (rootSlots (W.length+m) k++((p+m)::(rootSlots (p-1) m++Γ))) K ∧
      RoleShadow (Raw.sh p m) W K ∧ RootPadding (Raw.sh p m) W K := by
  obtain ⟨_,lo,hi,base,block⟩ := pushed.mp recv
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have whole : H++D=W := List.take_append_drop ..
  have hl : H.length=p-1 := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)]
  have hbase : 2≤H.length := by omega
  have hV : Unbounded.Tape H := Unbounded.closed.pre w (List.take_prefix ..)
    (List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..) hbase)
  have dlen : D.length=W.length-(p-1) := List.length_drop ..
  have dn : D≠[] := by
    intro e
    rw [e,List.length_nil] at dlen
    omega
  let I := rootBuffer H.length m
  let K₀ := (H++I)++D.map (mapRow (Raw.sh p m))
  have plen : (H++I).length=H.length+m := by
    unfold I;rw [List.length_append,rootBuffer_length]
  have len0 : K₀.length=W.length+m := by
    unfold K₀
    rw [List.length_append,List.length_map,plen,hl,dlen]
    omega
  have e : insertShift H (H++I)=Raw.sh p m := by
    unfold insertShift
    rw [plen,hl,Nat.sub_add_cancel (by omega : 1≤p),Nat.add_sub_cancel_left]
  have shape : RoleShadow (Raw.sh p m) W K₀ := by
    have original : Valid (H++D) := whole.symm ▸ w.1
    have sh := roleShadow_insert (H:=H) (I:=I) (U:=D) hbase original
    change RoleShadow (insertShift H (H++I)) (H++D) ((H++I)++D.map (mapRow (insertShift H (H++I)))) at sh
    rw [e,whole] at sh
    exact sh
  have padding : RootPadding (Raw.sh p m) W K₀ := by
    have pr := padded_append_roots (X:=D) (I:=I) hV.1 (fun _ z=>rootBuffer_roots z)
    rw [e,whole] at pr
    exact pr
  have exactCut : p=H.length+1 := by omega
  obtain ⟨v₀,r₀⟩ := Real.certify_after_interior_root_slots base hV
    (show Unbounded.Tape (H++D) from whole.symm ▸ w) dn exactCut block tight positive
  change Unbounded.Tape K₀ at v₀
  change Real Unbounded.Tape ((p+m)::(rootSlots H.length m++Γ)) K₀ at r₀
  obtain ⟨v₁,r₁⟩ := append_rootSlots v₀ r₀ k
  obtain ⟨sh,pa⟩ := append_unowned_roots shape padding
    (J:=rootBuffer K₀.length k) (fun _ z=>rootBuffer_roots z)
  refine ⟨_,by rw [List.length_append,rootBuffer_length,len0],v₁,?_,sh,pa⟩
  simpa only [len0,hl] using r₁

/-- A full rank transfer for both dormant regions of a
step-two six-entry caller at once. The only receiving
world premise concerns the *active* target suffix; the
proof constructs all temporary dormant slots. -/
theorem Real.park_interior_and_tail_self_read
    (donor : Real Unbounded.Tape (cutLo q::interiorRoster Top Mid Λ q) W)
    (recv : Real Unbounded.Tape (History.receiving q::Λ.map ψ) W)
    (tight : Tight (Λ.map ψ) (History.receiving q) (W.drop (History.receiving q-1)))
    (w : Unbounded.Tape W) (tape : Unbounded.Tape (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=2) (fit : Fits q (spanRows W q))
    (live : InteriorLive Λ W q ψ)
    (topD : Top.Pairwise (·>·)) (midD : Mid.Pairwise (·>·)) (positive : 0<Mid.length)
    (top : ∀ x∈Top,secondInput q < x ∧ x<cutLo q)
    (mid : ∀ x∈Mid,hd q<x ∧ x < secondInput q) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y := by
  intro Y
  let f := interiorParking Top Mid W q ψ
  let p := History.receiving q
  let d := Mid.length
  let k := Top.length
  let b := secondInput q
  have row := rowAt_last tape.1
  have facts := step_two_exact row width step
  have bC : b<cutLo q := facts.2.2.2.2
  have hB : hd q<b := facts.2.2.2.1
  have cutP : cutHi q=p := (step_two_target_eq_upper width step).symm
  have cP : cutLo q<p := cutP ▸ (cuts row).1
  have p0 : 0<p := by
    have ordered : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
    omega
  have pW : p≤W.length := (pushed.mp recv).2.2.1
  obtain ⟨K,len,tk,world,sh,ro⟩ := Real.interior_and_tail_archives (k:=k) recv w tight positive
  have F := interior_parking_ren row width step high fit live topD midD top mid
  rw [←len] at F
  have topMap : Top.map f=rootSlots (W.length+d) k := by
    rw [←parkedSlot_list topD]
    apply List.map_congr_left
    intro x z
    unfold f interiorParking
    rw [if_neg (top _ z).2.not_ge,if_pos z]
  have midMap : Mid.map f=rootSlots (p-1) d := by
    rw [←parkedSlot_list midD]
    apply List.map_congr_left
    intro x z
    have e := (mid _ z).2
    unfold f interiorParking
    rw [if_neg (e.trans bC).not_ge,if_neg (fun m=>(top _ m).1.not_ge e.le),if_neg e.ne,if_pos z]
  have atB : f b=p+d := by
    unfold f b interiorParking
    rw [if_neg bC.not_ge,if_neg (fun z=>lt_irrefl _ (top _ z).1),if_pos rfl]
  have lives {x : ℕ} (lo : x≤hd q) : f x=ψ x := by
    have e := lo.trans_lt hB
    unfold f interiorParking
    rw [if_neg (e.trans bC).not_ge,if_neg (fun z=>(top _ z).1.not_ge e.le),
      if_neg e.ne,if_neg (fun z=>(mid _ z).1.not_ge lo)]
  have eq : (interiorRoster Top Mid Λ q).map f=
      rootSlots (W.length+d) k++((p+d)::(rootSlots (p-1) d++Λ.map ψ)) := by
    unfold interiorRoster
    rw [List.map_append,List.map_cons,topMap,List.map_append,midMap,show f (secondInput q)=p+d from atB]
    exact congrArg (fun L=>rootSlots (W.length+d) k++((p+d)::(rootSlots (p-1) d++L)))
      (List.map_congr_left (fun x mx=>lives (live.left _ mx)))
  have reads : ∀ t∈spanRows W q,∀ x∈t.1,
      f x=retargetOwner (Raw.sh p d) W.length (K.length+1) (act q x) := by
    intro t mt x mx
    by_cases low : x<cutLo q
    · by_cases xh : x≤hd q
      · have names : beforeSecondNames Λ W q x := .inr (.inr ⟨t,mt,mx⟩)
        have xf : ψ x<p := live.below _ names (xh.trans_lt hB)
        have actx := live.read t mt x mx (xh.trans_lt hB)
        have below : act q x<p := actx.symm.trans_lt xf
        rw [lives xh,retarget_old (below.le.trans pW),Raw.sh,if_pos below]
        exact actx
      have h : hd q≤x := by omega
      obtain eq|eq := step_two_inputs_all row width step h low (fit.dom _ mt _ mx)
      · omega
      change x=b at eq
      rw [eq,atB,show act q b=p from facts.2.2.1,retarget_old pW]
      exact (if_neg (by omega : ¬p<p)).symm
    have c : cutLo q≤x := by omega
    unfold f interiorParking act
    rw [if_pos c,if_neg low,row.own]
    unfold retargetOwner
    rw [if_neg (by omega),len]
    omega
  exact Real.clean_interior_buffered_rank donor (eq.symm ▸ world) tape tk sh ro high fit F reads

#print axioms interior_parking_ren
#print axioms Real.park_interior_and_tail_self_read
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
