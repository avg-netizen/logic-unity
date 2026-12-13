import LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFence

/-! Earlier placement of the dormant interior band keeps
passive later old references above its fence. Shift
only that band's hypothetical addresses; active images
and the actual copied tail are unchanged. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Top Mid Λ Γ : List ℕ} {W H B D K : Pat} {q : R} {ψ : ℕ→ℕ} {s p k d : ℕ}

def leftParkBand (p s d x : ℕ) : ℕ :=
  if p≤x ∧ x<p+d then x-(p-s) else x

theorem leftParkBand_live {x : ℕ} (below : x<p) : leftParkBand p s d x=x :=
  if_neg (fun h=>below.not_ge h.1)

theorem leftParkBand_after {x : ℕ} (top : p+d≤x) : leftParkBand p s d x=x :=
  if_neg (fun h=>h.2.not_ge top)

theorem leftParkBand_strict (sp : s≤p) {x y : ℕ}
    (hx : x<s ∨ p≤x) (hy : y<s ∨ p≤y) (xy : x<y) :
    leftParkBand p s d x < leftParkBand p s d y := by
  unfold leftParkBand
  split_ifs <;> rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

private theorem leftPark_slot (sp : s≤p) (s0 : 0<s) {x : ℕ} (m : x∈Mid) :
    leftParkBand p s Mid.length (parkedSlot (p-1) Mid x)=parkedSlot (s-1) Mid x := by
  have n := List.idxOf_lt_length_iff.mpr m
  unfold leftParkBand parkedSlot
  rw [if_pos (by constructor <;> omega)]
  omega

private theorem exact_front (row : RowAt (W.length+1) q) (width : q.1.length=6) (step : q.2=2)
    (high : 3≤hd q) (fit : Fits q (spanRows W q)) (live : InteriorLive Λ W q ψ)
    {x : ℕ} (named : SelfReadNames (interiorRoster Top Mid Λ q) W q x) (old : x<cutLo q) :
    (beforeSecondNames Λ W q x ∧ x≤hd q) ∨ x∈Mid ∨ x=secondInput q ∨ x∈Top := by
  have a := step_two_exact row width step
  rcases named with small|paid|tail|⟨t,mt,mx⟩
  · exact .inl ⟨.inl small,by omega⟩
  · unfold interiorRoster at paid
    rcases List.mem_append.mp paid with top|rest
    · exact .inr (.inr (.inr top))
    rcases List.mem_cons.mp rest with h|rest
    · exact .inr (.inr (.inl h))
    rcases List.mem_append.mp rest with mid|liveName
    · exact .inr (.inl mid)
    exact .inl ⟨.inr (.inl liveName),live.left _ liveName⟩
  · omega
  by_cases lo : x≤hd q
  · exact .inl ⟨.inr (.inr ⟨t,mt,mx⟩),lo⟩
  exact .inr (.inr (.inl ((step_two_inputs_all row width step (by omega) old (fit.dom _ mt _ mx)).resolve_left (by omega))))

theorem Real.early_interior_and_tail_archives
    (w : Unbounded.Tape W) (h : Unbounded.Tape H)
    (whole : H++B++D=W) (sEq : s=H.length+1) (pEq : p=(H++B).length+1)
    (u : Real Unbounded.Tape Γ H)
    (prep : Block Unbounded.Tape Γ s B) (prepSafe : Tight Γ s B)
    (target : Block Unbounded.Tape Γ p D) (safe : OldFenceSafe Γ s D)
    (used : D≠[]) (d0 : 0<d) :
    ∃ K, K.length=W.length+d+k ∧ Unbounded.Tape K ∧
      Real Unbounded.Tape (rootSlots (W.length+d) k++((p+d)::(rootSlots (s-1) d++Γ))) K ∧
      RoleShadow (Raw.sh s d) W K ∧ RootPadding (Raw.sh s d) W K := by
  let I := rootBuffer H.length d
  let K₀ := (H++I)++(B++D).map (mapRow (Raw.sh s d))
  have v : Unbounded.Tape (H++B++D) := whole.symm ▸ w
  have len : K₀.length=W.length+d := by
    unfold K₀ I
    simp only [List.length_append,rootBuffer_length,List.length_map]
    have t := congrArg List.length whole
    simp only [List.length_append] at t
    omega
  have e : insertShift H (H++I)=Raw.sh s d := by
    unfold insertShift I
    rw [List.length_append,rootBuffer_length,Nat.add_sub_cancel_left,←sEq]
  have assoc : H++(B++D)=W := (List.append_assoc ..).symm.trans whole
  have base := h.1.base_len
  have old : Valid (H++(B++D)) := assoc.symm ▸ w.1
  have a := roleShadow_insert (H:=H) (I:=I) (U:=B++D) base old
  change RoleShadow (insertShift H (H++I)) (H++(B++D))
    ((H++I)++(B++D).map (mapRow (insertShift H (H++I)))) at a
  rw [e,assoc] at a
  have b := padded_append_roots (X:=B++D) (I:=I) h.1 (fun _ z=>rootBuffer_roots z)
  rw [e,assoc] at b
  obtain ⟨t0,u0⟩ := Real.pay_early_root_fence (k:=d) u h v sEq pEq prep prepSafe target safe used d0
  change Unbounded.Tape K₀ at t0
  change Real Unbounded.Tape ((p+d)::(rootSlots H.length d++Γ)) K₀ at u0
  obtain ⟨tk,uk⟩ := append_rootSlots t0 u0 k
  obtain ⟨sh,ro⟩ := append_unowned_roots a b (J:=rootBuffer K₀.length k) (fun _ z=>rootBuffer_roots z)
  refine ⟨_,by rw [List.length_append,rootBuffer_length,len],tk,?_,sh,ro⟩
  have eH : H.length=s-1 := by omega
  simpa only [len,eH] using uk

/-- Same donor theorem as the late Tight variant, but
the target suffix now only needs its original Clear
test and the old-name guard at the earlier insertion.
The prefix block certifies the intervening archive. -/
theorem Real.park_after_early_fence
    (donor : Real Unbounded.Tape (cutLo q::interiorRoster Top Mid Λ q) W)
    (u : Real Unbounded.Tape (Λ.map ψ) H) (h : Unbounded.Tape H)
    (whole : H++B++D=W) (sEq : s=H.length+1) (pEq : History.receiving q=(H++B).length+1)
    (prep : Block Unbounded.Tape (Λ.map ψ) s B) (prepSafe : Tight (Λ.map ψ) s B)
    (target : Block Unbounded.Tape (Λ.map ψ) (History.receiving q) D)
    (safe : OldFenceSafe (Λ.map ψ) s D) (used : D≠[])
    (w : Unbounded.Tape W) (tape : Unbounded.Tape (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=2) (fit : Fits q (spanRows W q))
    (live : InteriorLive Λ W q ψ)
    (beforeFence : ∀ x,beforeSecondNames Λ W q x → x < secondInput q → ψ x<s)
    (topD : Top.Pairwise (·>·)) (midD : Mid.Pairwise (·>·)) (positive : 0<Mid.length)
    (top : ∀ x∈Top,secondInput q < x ∧ x<cutLo q)
    (mid : ∀ x∈Mid,hd q<x ∧ x < secondInput q) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y := by
  intro Y
  let p := History.receiving q
  let d := Mid.length
  let k := Top.length
  let b := secondInput q
  let F := interiorParking Top Mid W q ψ
  let f := leftParkBand p s d ∘ F
  have row := rowAt_last tape.1
  have fact := step_two_exact row width step
  have eP : s≤p := by unfold p;rw [sEq,pEq,List.length_append];omega
  have s3 : 3≤s := by have := h.1.base_len;omega
  have c : 3≤cutLo q := high.trans (head_le_cut row.increasing row.step_fits)
  have pW : p≤W.length := by
    have len := congrArg List.length whole
    simp only [List.length_append] at len
    have active := List.length_pos_of_ne_nil used
    unfold p;rw [pEq,List.length_append]
    omega
  obtain ⟨K,len,wk,recv,sh,ro⟩ :=
    Real.early_interior_and_tail_archives (d:=d) (k:=k) w h whole sEq pEq u prep prepSafe target safe used positive
  have baseRen := interior_parking_ren row width step high fit live topD midD top mid
  change Ren _ _ _ F at baseRen
  have FTop {x : ℕ} (m : x∈Top) : F x=parkedSlot (W.length+d) Top x := by
    unfold F interiorParking
    rw [if_neg (top _ m).2.not_ge,if_pos m]
  have FPivot : F b=p+d := by
    unfold F b interiorParking
    rw [if_neg fact.2.2.2.2.not_ge,if_neg (fun z=>lt_irrefl _ (top _ z).1),if_pos rfl]
  have FMid {x : ℕ} (m : x∈Mid) : F x=parkedSlot (p-1) Mid x := by
    have l := (mid _ m).2
    unfold F interiorParking
    rw [if_neg (l.trans fact.2.2.2.2).not_ge,
      if_neg (fun z=>(top _ z).1.not_ge l.le),if_neg l.ne,if_pos m]
  have FLive {x : ℕ} (sm : x≤hd q) : F x=ψ x := by
    have l := sm.trans_lt fact.2.2.2.1
    unfold F interiorParking
    rw [if_neg (l.trans fact.2.2.2.2).not_ge,if_neg (fun z=>(top _ z).1.not_ge l.le),
      if_neg l.ne,if_neg (fun z=>(mid _ z).1.not_ge sm)]
  have bounds {x : ℕ} (m : SelfReadNames (interiorRoster Top Mid Λ q) W q x) : F x<s ∨ p≤F x := by
    by_cases hi : cutLo q≤x
    · right
      change p ≤ interiorParking Top Mid W q ψ x
      unfold interiorParking
      rw [if_pos hi]
      have e : cutLo q≤W.length := by have := (cuts row).1;have := (cuts row).2;omega
      omega
    have small : x<cutLo q := by omega
    rcases exact_front row width step high fit live m small with liveName|midName|eq|topName
    · rw [FLive liveName.2]
      exact .inl (beforeFence _ liveName.1 (liveName.2.trans_lt fact.2.2.2.1))
    · rw [FMid midName]
      exact .inr (by have b := parked_ge (n:=p-1) midName;omega)
    · rw [show x=b from eq,FPivot]
      exact .inr (by omega)
    · rw [FTop topName]
      exact .inr (by have b := parked_ge (n:=W.length+d) topName;omega)
  have ren : Ren (cutLo q-1) K.length (SelfReadNames (interiorRoster Top Mid Λ q) W q) f := by
    refine ⟨baseRen.baseLen,by rw [len];exact baseRen.le,baseRen.small,?_,baseRen.high,?_,?_⟩
    · intro x base
      change leftParkBand p s d (F x)=x
      rw [baseRen.fix _ base,leftParkBand_live (by omega)]
    · intro x y
      change leftParkBand p s d (F x)=_
      rw [baseRen.shift _ y,←len,leftParkBand_after (by omega)]
    · intro a b aS bS lt
      exact leftParkBand_strict eP (bounds aS) (bounds bS) (baseRen.lt aS bS lt)
  have maps : (interiorRoster Top Mid Λ q).map f=
      rootSlots (W.length+d) k++((p+d)::(rootSlots (s-1) d++Λ.map ψ)) := by
    have et : Top.map f=rootSlots (W.length+d) k := by
      rw [←parkedSlot_list topD]
      apply List.map_congr_left
      intro x m
      change leftParkBand p s d (F x)=_
      rw [FTop m,leftParkBand_after (by have t := parked_ge (n:=W.length+d) m;omega)]
    have em : Mid.map f=rootSlots (s-1) d := by
      rw [←parkedSlot_list midD]
      apply List.map_congr_left
      intro x m
      change leftParkBand p s d (F x)=_
      rw [FMid m,leftPark_slot eP (by omega) m]
    have eb : f b=p+d := by
      change leftParkBand p s d (F b)=_
      rw [FPivot,leftParkBand_after le_rfl]
    have el : Λ.map f=Λ.map ψ := by
      apply List.map_congr_left
      intro x mx
      change leftParkBand p s d (F x)=_
      rw [FLive (live.left _ mx),leftParkBand_live
        ((beforeFence _ (.inr (.inl mx)) ((live.left _ mx).trans_lt fact.2.2.2.1)).trans_le eP)]
    unfold interiorRoster
    rw [List.map_append,List.map_cons,List.map_append,et,em,el,show f (secondInput q)=p+d from eb]
  have reads : ∀ t∈spanRows W q,∀ x∈t.1,
      f x=retargetOwner (Raw.sh s d) W.length (K.length+1) (act q x) := by
    intro t mt x mx
    by_cases old : x<cutLo q
    · by_cases lo : x≤hd q
      · have m : beforeSecondNames Λ W q x := .inr (.inr ⟨t,mt,mx⟩)
        have v := beforeFence _ m (lo.trans_lt fact.2.2.2.1)
        have eq := live.read t mt x mx (lo.trans_lt fact.2.2.2.1)
        have e : act q x<s := eq.symm.trans_lt v
        change leftParkBand p s d (F x)=_
        rw [FLive lo,leftParkBand_live (v.trans_le eP),retarget_old (e.le.trans (eP.trans pW)),
          Raw.sh,if_pos e]
        exact eq
      obtain no|bEq := step_two_inputs_all row width step (by omega) old (fit.dom _ mt _ mx)
      · omega
      change x=b at bEq
      rw [bEq]
      change leftParkBand p s d (F b)=_
      rw [FPivot,leftParkBand_after le_rfl,show act q b=p from fact.2.2.1,retarget_old pW]
      exact (if_neg eP.not_gt).symm
    change leftParkBand p s d (F x)=_
    unfold F interiorParking
    rw [if_pos (by omega),leftParkBand_after (by omega),act,if_neg old,row.own]
    unfold retargetOwner
    rw [if_neg (by omega),len]
    have top : cutLo q≤W.length := by have := (cuts row).1;have := (cuts row).2;omega
    dsimp only [d,k]
    omega
  exact Real.clean_interior_buffered_rank donor (maps.symm ▸ recv) tape wk sh ro high fit ren reads

#print axioms Real.early_interior_and_tail_archives
#print axioms Real.park_after_early_fence
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
