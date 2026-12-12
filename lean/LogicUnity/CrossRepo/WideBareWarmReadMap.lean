import LogicUnity.CrossRepo.WideBareWarmSource

/-! The empty-spine bottom map fixes the older atom's five
names and translates the entire warm-word archive uniformly. -/
namespace LogicUnity.CrossRepo.WideBareWarmReadMap

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmFan
open LogicUnity.CrossRepo.WideNativeBottomCopy (map_bareWarm)
open LogicUnity.CrossRepo.WideNativeBottomSource WideWarmRibbon WideWarmTall WideWarmEven
open LogicUnity.CrossRepo.WideWarmExit
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionRibbon (ranges_map)

theorem images {u v p b a c : ℕ} (e : Bool)
    (ord : (tall u v (spine p b e) a c (parityPad e)).Pairwise (·<·)) :
    let f := relocate u v (spine p b e) a c (parityPad e)
    f u=a ∧ f v=c ∧ f (v+1)=c+1 := by
  have small : parityPad e≤1 := by cases e <;> decide
  have pre : ∀ i≤2,i<step (spine p b e)-1-parityPad e := by
    intro i h
    cases e <;> simp [step,spine,parityPad] <;> omega
  have at0 := relocate_head_at small ord (pre 0 (by decide))
  have at1 := relocate_head_at small ord (pre 1 (by decide))
  have at2 := relocate_head_at small ord (pre 2 (by decide))
  change relocate u v (spine p b e) a c (parityPad e) u=a at at0
  change relocate u v (spine p b e) a c (parityPad e) v=c+1-1 at at1
  change relocate u v (spine p b e) a c (parityPad e) (v+1)=c+2-1 at at2
  exact ⟨at0,by omega,by omega⟩

theorem map_atom {s t p h u v j a c : ℕ} {f : ℕ→ℕ}
    (fs : f s=s) (ft : f t=t) (ft1 : f (t+1)=t+1) (fp : f p=p) (fh : f h=h)
    (fu : f u=a) (fv : f v=c) (f1 : f (v+1)=c+1)
    (fj : f j=c+2) (fj1 : f (j+1)=c+3) :
    mapRow f (atomAt s t p h u v j)=atom s t p h a c := by
  simp only [atom,atomAt,mapRow,List.map_cons,List.map_nil,fs,ft,ft1,fp,fh,fu,fv,f1,fj,fj1]

theorem map_blocks {u v p H a c J k : ℕ} {f : ℕ→ℕ}
    (fu : f u=a) (fv : f v=c) (f1 : f (v+1)=c+1) (fp : f p=c+2)
    (aff : ∀ i, f (H+i)=J+i) (q : ℕ) :
    (blocks u v p H k q).map (mapRow f)=blocks a c (c+2) J k q := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [blocks,blocks,List.map_append,ih,map_bareWarm fu fv f1 fp]
    intro i
    simpa only [Nat.add_assoc] using aff ((3*k+5)*j+i)

def destination (c k q : ℕ) : ℕ := c+3+(3*k+5)*q

def result {k : ℕ} {C : Chart k} (S : Stamp C) (q a c : ℕ) : Pat :=
  [atom S.s S.t S.p S.h a c]++blocks a c (c+2) (c+3) k q

theorem result_length {k : ℕ} {C : Chart k} (S : Stamp C) (q a c : ℕ) :
    (result S q a c).length=1+(3*k+5)*q := by
  simp [result,blocks_length,Nat.add_comm]

theorem carried_image {k : ℕ} {C : Chart k} (S : Stamp C) (q a c : ℕ)
    (e : Bool) (early : e=false → a=(C.copy q).owner+1)
    (late : e=true → (C.copy q).owner+1<a) (ac : a<c) :
    let f := relocate C.u C.v (spine C.parent (C.copy q).owner e) a c (parityPad e)
    (carried S q).rows.map (mapRow f)=result S q a c++
      [firstRow a c (c+2) (destination c k q)] := by
  let b := (C.copy q).owner
  let w := spine C.parent b e
  let pad := parityPad e
  let f := relocate C.u C.v w a c pad
  have vb : C.parent<b := (C.copy q).owner_gap
  have vp := C.parent_gap
  have uv := C.head_order
  have old := S.head_older
  have st := S.atom_order
  have ph := S.anchors.1
  have hu := S.anchors.2
  have ow := S.base_owner
  obtain ⟨lo,_,own⟩ := cuts C.u C.v C.parent b a c e early
  have ord := ordered e uv vp vb early late ac
  obtain ⟨fu,fv,f1⟩ := images e ord
  change f C.u=a at fu
  change f C.v=c at fv
  change f (C.v+1)=c+1 at f1
  have fixed (x : ℕ) (hx : x<C.u) : f x=x := if_pos hx
  have move (x : ℕ) (hi : C.parent≤x) : f x=c+2+x-(C.parent) := by
    unfold f relocate
    dsimp only
    rw [if_neg (by omega),lo,if_neg (by omega),own]
  have fp : f (C.parent)=c+2 := by rw [move _ le_rfl]; omega
  have bnd (i : ℕ) : f (C.owner+i)=c+3+i := by rw [move _ (by omega)]; omega
  have fd (i : ℕ) : f (b+i)=destination c k q+i := by
    have width : C.layout.width=3*k+5 := bareWarm_length ..
    have bd : b=C.owner+(3*k+5)*q := by simp [Chart.copy,b,width]
    rw [bd,show C.owner+(3*k+5)*q+i=C.owner+((3*k+5)*q+i) by omega,bnd]
    unfold destination
    omega
  have f0 : f b=destination c k q := by simpa only [Nat.add_zero] using fd 0
  have fj1 : f (C.parent+1)=c+3 := by rw [move _ (by omega)]; omega
  change ([atomAt S.s S.t S.p S.h C.u C.v C.parent]++C.layout.blocks C.owner q++
    [suffix C.u C.v (C.parent) b]).map (mapRow f)=_
  rw [layout_blocks, List.map_append,List.map_append,List.map_singleton,List.map_singleton,
    map_atom (fixed _ (by omega)) (fixed _ (by omega)) (fixed _ (by omega))
      (fixed _ (by omega)) (fixed _ hu) fu fv f1 fp fj1,
    map_blocks fu fv f1 fp bnd]
  simp only [suffix,X_head,firstRow,mapRow,List.map_cons,List.map_nil,fu,fv,f1,fp,f0,fd 1,result]

end LogicUnity.CrossRepo.WideBareWarmReadMap

#print axioms LogicUnity.CrossRepo.WideBareWarmReadMap.carried_image
