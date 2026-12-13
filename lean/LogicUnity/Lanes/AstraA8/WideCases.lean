import LogicUnity.Lanes.AstraA8.WideCompletion
import LogicUnity.Lanes.AstraA9.Closed

/-! Recovery of the four actions and the nontrivial completion at a pair.
We use the A9 grammar's replay lemmas for Book preservation. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open LogicUnity.Lanes.AstraA9
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

open RawStableCopy

theorem expand_stable (v : Valid C) (h : k≤C.length) (a : Stable (C.take k)) (D : Pat) :
    expand C k D=C.take k++D := by
  have triv (j) (hj : j<k) (m : j<C.length) (s : suitable C[j].1=true) :
      inserted C (gapLo C[j]) (gapHi C[j])=[] := by
    have mem : C[j]∈C.take k := List.mem_take_iff_getElem.mpr ⟨j,by omega,rfl⟩
    have e := a (C.drop k) _ mem s
    rw [List.take_append_drop] at e
    exact e
  clear a
  induction k generalizing D with
  | zero => simp [expand]
  | succ k ih =>
    have idx : k<C.length := h
    rw [expand,List.getD_eq_getElem _ _ idx,ih idx.le _ (fun j hj=>triv j (by omega)),List.take_succ_eq_append_getElem idx,
      List.append_assoc]
    by_cases s : suitable C[k].1=true
    · have nil := triv k (by omega) idx s
      have ident : sh (k+1+1) 0=id := by funext t;simp [sh]
      have mid : mapRow id=id := by funext t;simp [mapRow]
      rw [if_pos s,put,names,nil,List.reverse_nil,no_names (v.rows _ idx),
        List.length_nil,ident,mid,List.map_id]
    rw [if_neg s];rfl

theorem finish_stable (v : Valid C) (a : Stable C) : finish C=C := by
  simpa [finish] using expand_stable v le_rfl (by simpa) []

theorem finish_snoc (v : Valid (P++[r])) (p : Stable P) (s : suitable r.1=true) :
    finish (P++[r])=P++compBlock r (P.length+1) (names (P++[r]) r) := by
  unfold finish
  rw [List.length_append,List.length_singleton,expand]
  have slot : (P++[r]).getD P.length ([],0)=r := by simp [List.getD_eq_getElem?_getD]
  rw [slot,if_pos s,expand_stable v (by simp) (by rwa [List.take_left]),List.take_left]
  simp [put]

theorem M_action {S : ℕ→Prop} {f : ℕ→ℕ}
    (v : Valid (P++[r])) (h : 2≤P.length) (c : Raw.case (P++[r])=.M)
    (a : Action r S f) (lo : cutLo r=i) (hi : cutHi r=j)
    (book : Supports S (span P i j) → Book (P++(span P i j).map (mapRow f))) :
    let Q := P++(span P i j).map (mapRow f)
    M (P++[r])=some Q ∧ Book Q := by
  subst i j
  have ne : copied (P++[r])≠none := by intro e;simp [Raw.case,e] at c;split at c <;> contradiction
  obtain ⟨B,t⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨pos,s,rfl⟩ := (copy_iff v h).mp t
  have ok (q) (m : q∈spanRows P r) (x) (mx : x∈q.1) : S x ∧ send r x=f x :=
    a _ _ ((dispatch (rowAt_last v)).mpr ⟨s _ m _ mx,rfl⟩)
  have b := book (fun _ m _ mx=>(ok _ m _ mx).1)
  have eq : image P r=P++(span P (cutLo r) (cutHi r)).map (mapRow f) := by
    unfold image
    congr 1
    apply List.map_congr_left
    intro q m
    exact Prod.ext (List.map_congr_left (fun _ mx=>(ok _ m _ mx).2)) rfl
  exact ⟨(M_iff v h).mpr ⟨pos,s,by rw [eq,finish_stable b.valid b.stable]⟩,b⟩

theorem entry_case (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (c : Raw.case (P++[w4 x y k])=.M) :
    let Q := P++(span P y k).map (mapRow (single x y y k))
    M (P++[w4 x y k])=some Q ∧ Book Q := by
  have d : y≤P.length := l.le
  apply M_action (p.snoc (.entry e l)).valid p.size c (act4 (l.edgeOrd p).2 (by omega : y<k)) rfl rfl
  intro s
  have aim : Live P (.aim y) := by
    obtain ⟨U,a,b,c,V,rfl,E,g,_⟩ := l.edgeInfo p
    exact (Live.fresh E .node).more (g.mono (show y≤y+1 by omega))
  change Book (P++(span P y k).map (mapRow (single x y y k)))
  simpa using single_book (D:=[]) p (by simpa) l (by simp [High])
    (by simpa using aim : Live (P++[]) (.aim y)) le_rfl e (by simpa) (by simpa)

theorem root_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=k)
    (c : Raw.case (P++[w5 x y z k])=.M) :
    let Q := P++(span P y z).map (mapRow (single x y z k))
    M (P++[w5 x y z k])=some Q ∧ Book Q := by
  have h := l.ord p
  have d : z≤P.length := l.le
  apply M_action (p.snoc (.root e l)).valid p.size c (act5 h.1 h.2 (by omega : z<k)) rfl rfl
  intro s
  rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨U,V,rfl,E,g,w,b⟩
  · obtain ⟨T,rfl⟩ := p.starts
    change Raw.case (base++T++[nodeRow 0 k])=.M at c
    rw [case_node] at c;contradiction
  have pos := (b.edgeOrd w).1
  exact level_single p l (by omega) ((Live.fresh E (.start b.points)).more
    (g.mono (show z≤z+1 by omega))) le_rfl e s

theorem node_case (p : Book P) (l : Live P (.level x y z)) (lt : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k) (c : Raw.case (P++[w6 x y z j k])=.M) :
    let Q := P++(span P y z).map (mapRow (single x y j k))
    M (P++[w6 x y z j k])=some Q ∧ Book Q := by
  have h := l.ord p
  have d : j≤P.length := v.le
  apply M_action (p.snoc (.node e l lt v)).valid p.size c
    (act6 h.1 h.2 lt (by omega : j<k)) rfl rfl
  apply level_single p l _ v lt.le e
  rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨U,V,rfl,E,g,w,b⟩
  · obtain ⟨T,rfl⟩ := p.starts
    have eq : w6 0 1 2 j k=nodeRow j k := by simp [w6,nodeRow,show j≠0 by omega]
    rw [eq,case_node,if_neg (show j≠0 by omega)] at c;contradiction
  have := (b.edgeOrd w).1;omega

theorem cap_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (c : Raw.case (frame P x y z i++[w7 x y z i])=.M) :
    let F := frame P x y z i
    let Q := F++(span F z i).map (mapRow (double x y z i))
    M (F++[w7 x y z i])=some Q ∧ Book Q := by
  have h := l.ord p
  have d : z≤P.length := l.le
  exact M_action (G.cap p e l).valid (frame_book p l e).size c
    (act7 h.1 h.2 (by omega : z< i)) rfl rfl (cap_book p l e)

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)])=some (frame P x y z i++[w7 x y z i]) := by
  let U := P++[w5 x y z i]
  let V := U++[w5 x y i (i+1)]
  have u : Book U := p.snoc (.root e l)
  have h : U.length=i := by simp [U,e]
  have v := (u.snoc (.pair h ⟨P,x,y,rfl⟩)).valid
  have cp := pair_copy p l e
  have run := (finish_copy v cp).1
  rw [finish_snoc (copied_valid v cp) u.stable (by simp [suitable,w5])] at run
  have zi : z< i := by have : z≤P.length := l.le;omega
  have yz := (l.ord p).2
  have atI : V.getD (i-1) ([],0)=w5 x y z i := by
    simp [V,U,List.getD_eq_getElem?_getD,show i-1=P.length by omega]
  have atZ : V.getD (z-1) ([],0)=w4 x y z := by
    obtain ⟨H,D,q,d⟩ := p.member (l.entryRow p)
    change H.length+1=z at d
    simp [V,U,q,List.getD_eq_getElem?_getD,show z-1=H.length by omega]
  have one : names V (w5 x y i (i+1))=[z] := by
    change ((chainXs V y i i).drop 1).dropLast.reverse=_
    rw [chain_head V (yz.trans zi)]
    have hi : predecessor V i=z := by unfold predecessor;rw [atI];rfl
    rw [hi,show i-1=i-2+1 by omega,chainXs,if_pos yz,atZ]
    change ((i::z::chainXs V y (i-2) y).drop 1).dropLast.reverse=_
    rw [chainXs_stop V (lt_irrefl y)];rfl
  change M _=some (U++compBlock _ (U.length+1) (names V _)) at run
  rw [one,h] at run
  rw [frame,List.append_assoc (P++[w5 x y z i])]
  exact run

#print axioms expand_stable
#print axioms finish_stable
#print axioms finish_snoc
#print axioms M_action
#print axioms entry_case
#print axioms root_case
#print axioms node_case
#print axioms cap_case
#print axioms pair_case
end LogicUnity.Lanes.AstraA8.Wide
