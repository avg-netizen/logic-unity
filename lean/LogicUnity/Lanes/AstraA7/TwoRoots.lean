import LogicUnity.Lanes.AstraA7.Moving
import LogicUnity.Lanes.AstraA6.ShiftedSuccessorBoundary

namespace LogicUnity.Lanes.AstraA7.TwoRoots
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA.Relocation LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open RawPairWords RawPairEncoding RawMacroLeaves

/-- A block of translated quads always encodes a local pair word.
The start address of the block can exceed the local threshold. -/
private theorem translated {X : Pat} {i y : ℕ} (hy : 3≤y) (f : Four X)
    (atX : ∀ j (hj : j<X.length), RowAt (i+j) X[j]) :
    ∃ w, Good w ∧ Local y w ∧ X.map (shift y)=rows (y+i) w := by
  induction X generalizing i with
  | nil => exact ⟨[],by simp [Good],by simp [Local],rfl⟩
  | cons r X ih =>
    obtain ⟨b,a,j,rfl⟩ := f r (by simp)
    have fst := atX 0 (by simp)
    have eq : j=i := fst.own
    subst j
    have inc := fst.increasing
    simp [Increasing,List.pairwise_cons] at inc
    obtain ⟨w,g,l,eq⟩ := ih (i:=i+1) (fun r hr=>f _ (by simp [hr])) (by
      intro j hj
      rw [show i+1+j=i+(j+1) by omega]
      exact atX (j+1) (by simp [hj]))
    refine ⟨.pair (y+b) (y+a)::w,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [GoodL]; omega
      · exact g z hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [names]
      · exact l z hz
    · simp only [List.map_cons,eq,rows,rowOf,shift,List.map_nil,Nat.add_assoc]

def src (X : Pat) (z : ℕ) := owner (z+1) (X++[root z]) ++ [start (z+1)]
def dst (X : Pat) (z : ℕ) :=
  copiedPrefix (z+1) (X++[root z]) ++ X.map (shift (z+1)) ++ [child (z+1+2) (z+1+z)]

theorem three_moves {X : Pat} {z : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=z) :
    Valid (src X z) ∧ moves 3 (src X z)=some (dst X z) ∧ Valid (dst X z) := by
  have hv := v.base_len
  let y := z+1
  have hy : 4≤y := by unfold y; omega
  let Y := X++[root z]
  have len : (base++Y).length+1=y := by simp only [Y,y,List.length_append,List.length_singleton] at *; omega
  have vy : Valid (base++Y) := by
    unfold Y
    rw [←List.append_assoc]
    apply valid_snoc v
    rw [h]
    exact rowOf_rowAt (l:=.root) (by omega) trivial
  have ok : PairMoves.RootSuitable Y := by
    intro r hr su
    rcases List.mem_append.mp hr with hr|hr
    · exact four_suitable f _ hr su
    · exact ⟨z,List.mem_singleton.mp hr⟩
  have init := moving_valid vy len
  have m₁ := PairMoves.first hy len ok
  have m₂ := PairMoves.second hy len ok (by
    intro r hr x hx
    have bound := valid_suffix_bounds vy rfl (U:=base) (B:=Y) rfl r hr x hx
    simp [base] at bound len
    omega)
  let A := owner y Y
  let B := [unitRow y] ++ X.map (shift y)
  let C := A ++ [child y (y+1)] ++ B
  have size : A.length=y := by rw [show A=base++Y++[root y] from rfl,List.length_append,List.length_singleton,len]
  have e : copiedPrefix y Y ++ Y.map (shift y)=C++[([y,y+1,y+2,y+z,y+z+1],2)] := by
    simp [C,B,A,copiedPrefix,anchor,Y,root,shift,List.append_assoc,Nat.add_assoc]
  rw [e] at m₂
  have v₂ := M_valid (M_valid init m₁) m₂
  have st := RawStableFrontier.stable_prefix v₂ (RawStableSweep.M_stabilizes (M_valid init m₁) m₂)
    (List.prefix_append ..)
  obtain ⟨c₃,m₃,_⟩ := shifted_successor_boundary (mid:=B) (j:=y+z) (by omega) size st
  have eq : dst X z=C++[child (y+2) (y+z)] := by
    simp [dst,C,A,B,anchor,copiedPrefix,Y,y,List.append_assoc]
  rw [eq]
  refine ⟨init,?_,M_valid v₂ m₃⟩
  have c₁ : case (owner y Y ++ [start y])=.M := by
    rw [case,if_neg (by simp [owner,base]),if_neg (by intro h; simp [M,h] at m₁)]
    unfold start
    rw [kind_concat (by simp [owner,base])]; simp
  have c₂ : case (anchor y Y ++ [longLast y])=.M := by
    rw [case,if_neg (by simp [anchor,owner,base]),if_neg (by intro h; simp [M,h] at m₂)]
    unfold longLast
    rw [kind_concat (by simp [anchor,owner,base])]; simp
  change moves 3 (owner y Y ++ [start y])=_
  rw [moves,if_pos c₁,m₁,Option.bind_some,moves,if_pos c₂,m₂,Option.bind_some]
  change moves 1 (A++[([0,1,2,y,y+1,y+2],3)]++B++[([y,y+1,y+2,y+z,y+z+1],2)])=_
  erw [moves,if_pos c₃,m₃,Option.bind_some]
  rfl
#print axioms three_moves

/-- A history ending in a root can be used as long as the preceding
history consists of arbitrary four-entry rows. -/
theorem ranked {X : Pat} {z : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=z) : Ranked (src X z) := by
  obtain ⟨_,ms,vd⟩ := three_moves v f h
  let y := z+1
  have hv := v.base_len
  have hy : 3≤y := by unfold y; omega
  obtain ⟨w,g,l,e⟩ := translated (i:=3) hy f (by
    intro j hj
    have a := v.rows (2+j) (by simp [base]; omega)
    simp only [List.getElem_append_right (by change 2≤2+j; omega : base.length≤2+j),
      show base.length=2 from rfl,Nat.add_sub_cancel_left,show 2+j+1=3+j by omega] at a
    exact a)
  let W : Word := [.root,.root,.ptr y,.pair y (y+1)] ++ w ++ [.ptr (y+2)]
  have gg : Good W := by
    intro r hr
    simp [W] at hr
    rcases hr with rfl|rfl|rfl|hr|rfl
    all_goals first | exact g _ hr | (simp [GoodL,hy] <;> omega)
  have ll : Local z W := by
    intro r hr x hx
    simp [W] at hr
    rcases hr with rfl|rfl|rfl|hr|rfl
    all_goals first | exact le_trans (Nat.le_succ _) (l _ hr x hx) | (simp [names,y] at hx <;> omega)
  have wl : w.length=X.length := by simpa [rows_len] using (congrArg List.length e).symm
  have addr : z+4+w.length=y+z := by simp [base] at h; unfold y; omega
  have eq : dst X z=base++X++rows z W := by
    unfold W
    rw [rows_append,rows_append,List.length_append]
    change copiedPrefix y (X++[root z]) ++ X.map (shift y) ++ [child (y+2) (y+z)]=_
    rw [e]
    simp only [List.length_cons,List.length_nil,←Nat.add_assoc,addr]
    simp [rows,rowOf,copiedPrefix,anchor,owner,root,unitRow,child,y,List.append_assoc,Nat.add_assoc]
  rw [eq] at vd ms
  obtain ⟨α,r⟩ := tail_ranked v (four_stable f) (four_ranked v f) h gg ll vd
  exact ⟨α,rank_of_moves ms r⟩
#print axioms ranked
end LogicUnity.Lanes.AstraA7.TwoRoots
