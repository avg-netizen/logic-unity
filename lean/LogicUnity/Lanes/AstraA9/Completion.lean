import LogicUnity.Lanes.AstraA9.Single
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy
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
  have atZ : V.getD (z-1) ([],0)=w4 x y z := by
    obtain ⟨H,D,q,d⟩ := p.member (l.entryRow p)
    change H.length+1=z at d
    simp [V,U,q,List.getD_eq_getElem?_getD,show z-1=H.length by omega]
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

theorem finish_last (p : Stable P) (c : copied Q=some (P++[r]))
    (s : suitable r.1=true) (h : fullcomp (P++[r]) (P.length+1)=P++B) :
    M Q=some (P++B) := by
  unfold M
  rw [c]
  simp only [Option.map_some,List.length_append,List.length_singleton,List.range_succ,
    List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons]
  have hr : (P++[r]).getD P.length ([],0) = r := by simp [List.getD_eq_getElem?_getD]
  rw [hr,s,if_pos rfl,List.foldl_cons,h]
  congr 1
  generalize eq : (List.range P.length).reverse.filter _ = ks
  have good : ∀ k∈ks, k<P.length ∧ suitable ((P++[r]).getD k ([],0)).1=true := by
    rw [←eq]; simp
  clear eq
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨lt,su⟩ := good k (by simp)
    have get : (P++B)[k]?=some P[k] := by
      rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_eq_getElem lt] at su
    rw [List.foldl_cons,fullcomp_triv get (p B _ (List.getElem_mem ..) su)]
    exact ih (fun j m => good j (by simp [m]))

theorem M_pair (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (frame P x y z i++[w7 x y z i]) := by
  unfold frame
  rw [List.append_assoc (P++[w5 x y z i])]
  exact finish_last (p.snoc (.root e l)).stable (pair_copy p l e) (by simp [suitable,w5])
    (by rw [pair_complete p l e,frame,List.append_assoc (P++[w5 x y z i])])

end LogicUnity.Lanes.AstraA9
