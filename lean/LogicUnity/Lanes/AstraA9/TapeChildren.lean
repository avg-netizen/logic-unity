import LogicUnity.Lanes.AstraA9.TapeDouble
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

/-- The retained root and the new node just before the cap. -/
def frame (P : Pat) (x y z i : ℕ) :=
  P++[w5 x y z i]++[w6 x y z i (i+1)]

theorem frame_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Book (frame P x y z i) := by
  have d : z < i := by have : z ≤ P.length := l.le; omega
  exact (p.snoc (.root e l)).snoc (.node (by simp [e]) (l.add d) d (.fresh e .root))

theorem pair_copy (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    copied (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (P++[w5 x y z i]++[w5 x y i (i+1)]) := by
  have ⟨xy,yz⟩ := l.ord p
  have zi : z < i := by have : z ≤ P.length := l.le; omega
  have s := p.size
  have d : i+1+(i+1)-i=i+2 := by omega
  rw [← List.append_nil (P++[w5 x y z i])]
  apply copied_block (pre:=P) (blk:=[w5 x y z i]) (mid:=[]) (blk':=[w5 x y i (i+1)])
    (t:=[z,i,i+1,i+1+1]) (l:=1) (by simp) e
  · change 1=i+1-i; omega
  · change P.length+1+0 ≠ 1; omega
  · simp [optMap,w5,ap,apEntry,fromEnd,show i ≠ 0 by omega,xy.trans yz,yz,
      zi,show ¬ i<z by omega,show ¬ i+1<z by omega,show ¬ i+1<x by omega,
      show ¬ i+1<y by omega,show ¬ i+1< i by omega,d]

/-- The copied root has gap (y,i). The chain i,z,y inserts exactly z. -/
theorem pair_complete (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    let U := P++[w5 x y z i]
    fullcomp (U++[w5 x y i (i+1)]) (U.length+1) =
      frame P x y z i++[w7 x y z i] := by
  let U := P++[w5 x y z i]
  let V := U++[w5 x y i (i+1)]
  have h : U.length=i := by simp [U,e]
  have zi : z < i := by have : z ≤ P.length := l.le; omega
  have yz := (l.ord p).2
  have atI : V.getD (i-1) ([],0)=w5 x y z i := by
    simp [V,U,List.getD_eq_getElem?_getD,show i-1=P.length by omega]
  have atZ : fromEnd (V.getD (z-1) ([],0)).1 3=y := by
    obtain ⟨r,m,ent⟩ := l.entryRow p
    obtain ⟨H,D,q,d⟩ := p.member m
    have dz : H.length+1=z := by cases ent <;> exact d
    simp [V,U,q,List.getD_eq_getElem?_getD,show z-1=H.length by omega]
    cases ent <;> rfl
  have chain : chainXs V y i i=[i,z,y] := by
    rw [chain_head V (yz.trans zi)]
    have hi : predecessor V i=z := by unfold predecessor; rw [atI]; rfl
    rw [hi,show i-1=i-2+1 by omega,chainXs,if_pos yz,atZ]
    change i::z::chainXs V y (i-2) y = _
    rw [chainXs_stop V (lt_irrefl y)]
  have last : V[U.length]?=some (w5 x y i (i+1)) := by simp [V]
  change fullcomp V (U.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp V (U.length+1) ((chainXs V y i i).drop 1).dropLast=_
  rw [chain]
  change comp V (U.length+1) [z]=_
  simp only [comp,Nat.add_sub_cancel,last,List.insertionSort]
  have tk : V.take U.length=U := by simp [V]
  have dr : V.drop (U.length+1)=[] := by simp [V]
  rw [tk,dr,h]
  simp only [List.map_nil,List.append_nil]
  rfl

theorem M_pair (st : Stable (P++[w5 x y z i])) (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (frame P x y z i++[w7 x y z i]) := by
  unfold frame
  rw [List.append_assoc (P++[w5 x y z i])]
  exact finish_last st (pair_copy p l e) (by simp [suitable,w5])
    (by rw [pair_complete p l e,frame,List.append_assoc (P++[w5 x y z i])])

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Raw.case (P++[w5 x y z i]++[w4 z i (i+1)])=.M := by
  have d := p.size
  have n : (P++[w5 x y z i]).length≠1 := by simp only [List.length_append,List.length_singleton]; omega
  have m : (P++[w5 x y z i]++[w4 z i (i+1)]).length≠2 := by
    simp only [List.length_append,List.length_singleton]; omega
  rw [Raw.case,if_neg m,pair_copy p l e,if_neg (by simp)]
  rw [w4,kind_concat n]
  simp


theorem pair_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Book (frame P x y z i++[w7 x y z i]) := by
  have zi : z< i := by have : z≤P.length := l.le; omega
  have u : Live (frame P x y z i) (.level x y z) :=
    (l.add (r:=w5 x y z i) zi).add zi
  exact (frame_book p l e).snoc (.sealRow (by simp [frame,e]) u zi
    (.fresh (by simp [Key.endAt,e]) .edge))

theorem act7 {h b : ℕ} (xy : x<y) (yz : y<z) (zh : z<h) (hb : h<b) (bk : b<k) :
    Action (seven x y z h b k) (twoDom x y z) (place x y z h b k) := by
  intro v w
  change (if h<v then none else if v<x then some v else if v<z then
    (if v ∈ [x,y,z,h,b,k,k+1] then some ([x,y,z,h,b,k,k+1].getD
      ([x,y,z,h,b,k,k+1].idxOf v + 3) 0) else none) else some (k+v-z)) = some w → _
  unfold place twoDom
  split_ifs <;> simp_all <;> grind

theorem M_seven {h b : ℕ} (p : Book P) (l : Live P (.level x y z)) (zh : z<h)
    (v : Live P (.link h b)) (e : P.length+1=k)
    (st : Stable P) (ok : Valid (P++[seven x y z h b k]))
    (c : Raw.case (P++[seven x y z h b k])=.M) :
    let Q := P++(span P z h).map (mapRow (place x y z h b k))
    M (P++[seven x y z h b k])=some Q ∧ Book Q ∧ copied (P++[seven x y z h b k])=some Q := by
  obtain ⟨xy,yz⟩ := l.ord p
  have hb := (v.edgeOrd p).2
  have bk : b<k := by have : b≤P.length := v.le;omega
  obtain ⟨s,cp⟩ := copy_rule (act7 xy yz zh hb bk)
    (i:=z) (j:=h) rfl rfl (by omega) (by omega) c
  obtain ⟨d,q⟩ := double_book p l v (by omega) (by omega) e s
  exact ⟨d.finish ok st rfl rfl rfl cp,q,cp⟩

theorem act8 {h b a : ℕ} (xy : x<y) (yz : y<z) (za : z<a) (ah : a<h) (hb : h<b) (bk : b<k) :
    Action (face x y z a h b k) (twoDom x y z) (place x y z h b k) := by
  intro v w
  change (if a <v then none else if v<x then some v else if v<z then
    (if v ∈ [x,y,z,a,h,b,k,k+1] then some ([x,y,z,a,h,b,k,k+1].getD
      ([x,y,z,a,h,b,k,k+1].idxOf v + 4) 0) else none) else some (k+v-z)) = some w → _
  unfold place twoDom
  split_ifs <;> simp_all <;> grind

theorem M_face {h b a : ℕ} (p : Book P) (l : Live P (.level x y z)) (za : z<a) (ah : a<h)
    (v : Live P (.link h b)) (e : P.length+1=k)
    (st : Stable P) (ok : Valid (P++[face x y z a h b k]))
    (c : Raw.case (P++[face x y z a h b k])=.M) :
    let Q := P++(span P z a ).map (mapRow (place x y z h b k))
    M (P++[face x y z a h b k])=some Q ∧ Book Q ∧ copied (P++[face x y z a h b k])=some Q := by
  obtain ⟨xy,yz⟩ := l.ord p
  have hb := (v.edgeOrd p).2
  have bk : b<k := by have : b≤P.length := v.le;omega
  obtain ⟨s,cp⟩ := copy_rule (act8 xy yz za ah hb bk)
    (i:=z) (j:=a ) rfl rfl (by omega) (by omega) c
  obtain ⟨d,q⟩ := double_book p l v (by omega) (by omega) e s
  exact ⟨d.finish ok st rfl rfl rfl cp,q,cp⟩

end LogicUnity.Lanes.AstraA9.Tape
