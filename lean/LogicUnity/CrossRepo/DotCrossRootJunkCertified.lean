import LogicUnity.CrossRepo.DotCrossRootJunkBlocked
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawAffineTransient
open RawNodeProjection RawLiteralReach RawCallOrder RawMacroLeaves RawTransientClosure

/-- Every non-base row is either a genuine node or has a blocked-copy
certificate in its actual earlier rows. -/
def Certified (P : Pat) : Prop := ∀ r∈P.drop 2,label r≠1 ∨ Blocked P r

theorem blocked_append {P : Pat} {r : Row×ℕ} (D : Blocked P r) (B : Pat) : Blocked (P++B) r := by
  rcases D with z|⟨j,s,x,L,H,E,X,F⟩
  · exact .inl z
  · have J := (List.getElem?_eq_some_iff.mp E).choose
    exact .inr ⟨j,s,x,L,H,by rw [List.getElem?_append_left J,E],X,F⟩

theorem blocked_prefix {U : Pat} {r : Row×ℕ} (V : Valid U) (M : r∈U) (B : Pat)
    (D : Blocked (U++B) r) : Blocked U r := by
  rcases D with z|⟨j,s,x,L,H,E,X,F⟩
  · exact .inl z
  · obtain ⟨i,I,eq⟩:=List.getElem_of_mem M
    have row := V.rows i I
    rw [eq] at row
    have bound:=(cuts row).2
    have J : j<U.length := by omega
    rw [List.getElem?_append_left J] at E
    exact .inr ⟨j,s,x,L,H,E,X,F⟩

theorem certified_prefix {P U : Pat} (V : Valid U) (E : U<+:P) (C : Certified P) : Certified U := by
  obtain ⟨B,rfl⟩:=E
  intro r M
  have L : 2≤U.length:=V.base_len
  have Q : r∈(U++B).drop 2 := by rw [List.drop_append_of_le_length L];exact List.mem_append_left _ M
  rcases C r Q with H|F
  · exact .inl H
  · exact .inr (blocked_prefix V (List.mem_of_mem_drop M) B F)

theorem head_shift {a d : ℕ} (A : 3≤a) (r : Row×ℕ) :
    (mapRow (sh a d) r).1.headD 0=sh a d (r.1.headD 0) := by
  obtain ⟨s,l⟩:=r
  cases s with
  | nil => simp [mapRow,sh,show 0<a by omega]
  | cons x s => rfl

theorem badPin_shift {a d : ℕ} (A : 3≤a) {r : Row×ℕ} {x : ℕ} (B : BadPin r x) :
    BadPin (mapRow (sh a d) r) (sh a d x) := by
  have F : StrictMono (sh a d) := by intro x y H;unfold sh;split_ifs <;>omega
  refine ⟨?_,?_,?_⟩
  · rw [head_shift A];exact F.monotone B.1
  · change sh a d x<fromEnd (mapRow (sh a d) r).1 (r.2+2)
    rw [mapped_fromEnd _ (show sh a d 0=0 from if_pos (by omega))]
    exact F B.2.1
  · intro H
    change sh a d x∈r.1.map (sh a d) at H
    obtain ⟨y,M,E⟩:=List.mem_map.mp H
    exact B.2.2 (F.injective E ▸ M)

/-- Static failure witnesses survive shifted insertion, even when the
copy interval crosses the insertion seam. The missing pin is below the
source row, so it is unchanged whenever the witness source is external. -/
theorem blocked_insert {H U B : Pat} (A : 3≤H.length+1) {r : Row×ℕ}
    (C : Blocked (H++B) r) :
    Blocked (H++U++B.map (mapRow (sh (H.length+1) U.length)))
      (mapRow (sh (H.length+1) U.length) r) := by
  let a := H.length+1
  let f := sh a U.length
  have F : StrictMono f := by intro x y H;unfold f sh;split_ifs <;>omega
  have f0 : f 0=0 := if_pos (by omega)
  have lo : cutLo (mapRow f r)=f (cutLo r) := mapped_fromEnd f f0 r _
  have hi : cutHi (mapRow f r)=f (cutHi r) := mapped_fromEnd f f0 r _
  rcases C with z|⟨j,s,x,L,K,E,X,D⟩
  · exact .inl (by rw [lo,z,f0])
  · right
    let q := f (j+1)-1
    have Q : q+1=f (j+1) := by
      have Z:=F (show 0<j+1 by omega)
      rw [f0] at Z
      dsimp [q];omega
    have Qlo : cutLo (mapRow f r)≤q+1 := by rw [lo,Q];exact F.monotone L
    have Qhi : q+1<cutHi (mapRow f r) := by rw [hi,Q];exact F K
    have Pin := badPin_shift A D (d:=U.length)
    by_cases J : j<H.length
    · have J' : j+1<a := by dsimp [a];omega
      have qj : q=j := by dsimp [q,f];rw [sh,if_pos J'];omega
      have e : H[j]?=some s := by rwa [List.getElem?_append_left J] at E
      have e' : (H++U++B.map (mapRow f))[q]?=some s := by
        rw [qj,List.getElem?_append_left (by simp;omega),List.getElem?_append_left J,e]
      have Xlo := D.2.1
      have Fx : f x=x := if_pos (by dsimp [a];omega)
      refine ⟨q,s,f x,Qlo,Qhi,e',?_ ,Pin⟩
      rwa [Fx]
    · have J' : a≤j+1 := by dsimp [a];omega
      have qj : q=j+U.length := by dsimp [q,f];rw [sh,if_neg (by omega)];omega
      have e : B[j-H.length]?=some s := by rwa [List.getElem?_append_right (by omega)] at E
      have e' : (H++U++B.map (mapRow f))[q]?=some (mapRow f s) := by
        rw [qj,List.getElem?_append_right (by simp;omega),List.getElem?_map]
        rw [show j+U.length-(H++U).length=j-H.length by simp;omega,e,Option.map_some]
      exact ⟨q,mapRow f s,f x,Qlo,Qhi,e',List.mem_map.mpr ⟨x,X,rfl⟩,Pin⟩

theorem certified_insert {H U B : Pat} (A : 2≤H.length) (V : Valid (H++B))
    (C : Certified (H++B)) (D : Certified (H++U)) :
    Certified (H++U++B.map (mapRow (sh (H.length+1) U.length))) := by
  intro r M
  rw [List.drop_append_of_le_length (by simp;omega : 2≤(H++U).length)] at M
  rcases List.mem_append.mp M with M|M
  · rcases D r M with E|E
    · exact .inl E
    · exact .inr (blocked_append E _)
  · obtain ⟨r,M0,rfl⟩:=List.mem_map.mp M
    have M' : r∈(H++B).drop 2 := by rw [List.drop_append_of_le_length A];exact List.mem_append_right _ M0
    rcases C r M' with L|L
    · left
      obtain ⟨j,J,E⟩:=List.getElem_of_mem M0
      have J' : H.length+j<(H++B).length := by simp;omega
      have R:=V.rows (H.length+j) J'
      simp only [List.getElem_append_right (by omega : H.length≤H.length+j),Nat.add_sub_cancel_left,E] at R
      rw [label_shift (by omega : 3≤H.length+1) r (by rw [R.own];omega)]
      unfold sh;split <;> omega
    · exact .inr (blocked_insert (by omega) L)

theorem certified_noM {P : Pat} (V : Valid P) (C : Certified P) : Raw.case P≠.M := by
  intro M
  have L : 2<P.length := by
    have B:=V.base_len
    by_contra! N
    have E : P.length=2 := by omega
    simp [Raw.case,E] at M
  have J : P.length-1<P.length := by omega
  let r := P[P.length-1]
  have R : RowAt P.length r := by convert V.rows (P.length-1) J using 1;omega
  have last : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem J]
  have whole : P=P.dropLast++[r] := (List.dropLast_append_getLast? r (by rw [last];simp)).symm
  have mem : r∈P.drop 2 := by
    have F : P.length-1-2<(P.drop 2).length := by simp;omega
    have E : (P.drop 2)[P.length-1-2]=r := by simp only [List.getElem_drop,show 2+(P.length-1-2)=P.length-1 by omega,r]
    exact E ▸ List.getElem_mem F
  rcases C r mem with H|H
  · unfold label at H
    dsimp only at H
    rw [R.own] at H
    have v0:=V.dropLast L
    obtain ⟨B,E⟩:=v0.starts
    split at H
    · rename_i K
      have W : P=P.dropLast++[nodeRow 0 P.length] := by rw [←K];exact whole
      rw [W,←E,case_node,if_pos rfl] at M;contradiction
    split at H
    · rename_i K
      have W : P=P.dropLast++[nodeRow (fromEnd r.1 3) P.length] := by rw [←K.2];exact whole
      rw [W,←E,case_node,if_neg (by omega : fromEnd r.1 3≠0)] at M;contradiction
    · contradiction
  · have V' : Valid (P.dropLast++[r]) := whole ▸ V
    have L' : 2<(P.dropLast++[r]).length := whole ▸ L
    have B : copied P=none := by rw [whole];exact (blocked_iff V' L').mpr (whole ▸ H)
    simp [Raw.case,show P.length≠2 by omega,B] at M

#print axioms blocked_insert
#print axioms certified_insert
#print axioms certified_noM
end LogicUnity.CrossRepo.DotCrossRootJunkWord
