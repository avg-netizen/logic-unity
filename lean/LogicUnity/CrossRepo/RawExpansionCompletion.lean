import LogicUnity.CrossRepo.RawCompletionPrefix
import LogicUnity.CrossRepo.RawLinearExpansion

/-! A completion below the expansion cut commutes
literally with every positive fundamental choice.
The already copied band is only translated; no
extra completion of a replica is needed in this case. -/
namespace LogicUnity.CrossRepo.RawExpansionCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionLocality RawStableSweep

theorem old_bump_then_copy {a r d h : ℕ} (below : r<a) (x : ℕ) :
    sh (r+1) h (sh a d x)=sh (a+h) d (sh (r+1) h x) := by
  by_cases past : x<a
  · rw [show sh a d x=x from if_pos past]
    have still : sh (r+1) h x<a+h := by unfold sh; split <;> omega
    exact (if_pos still).symm
  · have xa : a≤x := Nat.le_of_not_gt past
    unfold sh
    rw [if_neg past,if_neg (by omega : ¬x+d<r+1),if_neg (by omega : ¬x<r+1),
      if_neg (by omega : ¬x+h<a+h)]
    omega

theorem blocks_earlier_shift {a r h : ℕ} (below : r<a) (B : Pat) (nz : 0<B.length)
    (bd : ∀ s∈B,∀ x∈s.1,x≤a+B.length) (k : ℕ) :
    let f := sh (r+1) h
    let B' := B.map (mapRow f)
    let pos : 0<B'.length := by simpa only [B',List.length_map] using nz
    let bound : ∀ s∈B',∀ x∈s.1,x≤a+h+B'.length := by
      intro s hs x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have ub := bd t ht y hy
      simp only [B',List.length_map,f,sh]
      split <;> omega
    ((suffixLayout a B nz bd).blocks a k).map (mapRow f)=
      (suffixLayout (a+h) B' pos bound).blocks (a+h) k := by
  intro f B' pos bound
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Layout.blocks,Layout.blocks,List.map_append,ih]
    congr 1
    have d₁ : a+B.length*k-a=B.length*k := Nat.add_sub_cancel_left ..
    have d₂ : a+h+B'.length*k-(a+h)=B.length*k := by
      simp only [B',List.length_map,Nat.add_sub_cancel_left]
    change (B.map (mapRow (sh a (a+B.length*k-a)))).map (mapRow f)=
      B'.map (mapRow (sh (a+h) (a+h+B'.length*k-(a+h))))
    rw [d₁,d₂]
    simp only [B',List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    exact old_bump_then_copy below x

theorem node_earlier_shift {i a n h : ℕ} (i2 : 2≤ i) (below : i+1<a) (fit : a≤n) :
    laterRow (i+1) h (nodeRow a n)=nodeRow (a+h) (n+h) := by
  have a0 : a≠0 := by omega
  have b0 : a+h≠0 := by omega
  have h0 : 0 < i+2 := by omega
  have h1 : 1 < i+2 := by omega
  have h2 : 2 < i+2 := by omega
  simp only [laterRow,bump_eq,nodeRow,a0,b0,if_false,List.map_cons,List.map_nil,sh,
    if_pos h0,if_pos h1,if_pos h2,if_neg (show ¬a < i+2 by omega),if_neg (show ¬n < i+2 by omega),
    if_neg (show ¬n+1 < i+2 by omega),Nat.add_assoc]
  congr 1
  rw [show 1+h=h+1 by omega]

theorem complete_before_cut {U B : Pat} (v : Valid U) {a n i : ℕ}
    (addr : U.length+1=a) (fit : a≤n) (index : i<U.length)
    (awake : suitable U[i].1=true) (pos : 0<B.length)
    (bound : ∀ r∈B,∀ x∈r.1,x≤a+B.length) (m : ℕ) :
    let P := (U++B)++[nodeRow a n]
    E (fullcomp P (i+1)) m=(E P m).map (fun Q=>fullcomp Q (i+1)) := by
  intro P
  let T := inserted U (gapLo U[i]) (gapHi U[i])
  let h := T.length
  let U' := fullcomp U (i+1)
  let G := laterRow (i+1) h
  let B' := B.map G
  have h3 : 3≤a := by have := v.base_len; omega
  have i2 : 2≤ i := suitable_after_base v index awake
  have before : i+1<a := by omega
  have pFit : 0<B'.length := by simpa only [B',List.length_map] using pos
  have width : B'.length=B.length := by simp [B']
  have nAddr : U'.length+1=a+h := by
    have e := full_length (P:=U) index
    change U'.length=U.length+h at e
    omega
  have nBound : ∀ s∈B',∀ x∈s.1,x≤a+h+B'.length := by
    intro s hs x hx
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have top := bound o ho y hy
    simp only [G,laterRow,width,bump]
    split <;> omega
  have shape : fullcomp P (i+1)=(U'++B')++[nodeRow (a+h) (n+h)] := by
    have e := fullcomp_append (D:=B++[nodeRow a n]) v index awake
    change fullcomp (U++(B++[nodeRow a n])) (i+1)=U'++(B++[nodeRow a n]).map G at e
    simpa only [P,G,B',List.append_assoc,List.map_append,List.map_singleton,
      node_earlier_shift i2 before fit] using e
  have old := E_suffix addr h3 pos bound n m
  change E P m=some _ at old
  rw [shape,E_suffix nAddr (by omega) pFit nBound,old,Option.map_some]
  have finished := fullcomp_append (D:=(suffixLayout a B pos bound).blocks a (2^m)) v index awake
  change fullcomp (U++(suffixLayout a B pos bound).blocks a (2^m)) (i+1)=
    U'++((suffixLayout a B pos bound).blocks a (2^m)).map G at finished
  rw [finished]
  have shifted : ((suffixLayout a B pos bound).blocks a (2^m)).map G=
     (suffixLayout (a+h) B' pFit nBound).blocks (a+h) (2^m) := by
    have repr : G=mapRow (sh (i+1+1) h) := by
      funext r
      simp only [G,laterRow,mapRow,bump_eq]
    simpa only [B',repr] using blocks_earlier_shift (h:=h) before B pos bound (2^m)
  rw [shifted]

end LogicUnity.CrossRepo.RawExpansionCompletion

#print axioms LogicUnity.CrossRepo.RawExpansionCompletion.complete_before_cut
