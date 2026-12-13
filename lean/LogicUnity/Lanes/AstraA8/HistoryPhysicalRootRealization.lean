import LogicUnity.Lanes.AstraA8.HistoryRootPaddedPolicy

/-! Realize a monotone address placement by inserting
canonical roots, not by assuming the receiver can be
changed freely. The last old owner may be followed by
a final gap right up to the affine tail's first owner. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q D : Pat} {g : ℕ→ℕ} {i j : ℕ}

def rootAtIndex (g : ℕ→ℕ) (P : Pat) (j : ℕ) : R :=
  match (List.range P.length).find? (fun i=>g (i+1)==j+1) with
  | some i => roleRow g (P.getD i ([],0))
  | none => nodeRow 0 (j+1)

def rootRealization (g : ℕ→ℕ) (P : Pat) : Pat :=
  (List.range (g (P.length+1)-1)).map (rootAtIndex g P)

theorem rootRealization_length :
    (rootRealization g P).length=g (P.length+1)-1 := by simp [rootRealization]

theorem rootRealization_getElem (hj : j<(rootRealization g P).length) :
    (rootRealization g P)[j]=rootAtIndex g P j := by
  simp [rootRealization]

private theorem found_of_owned (mono : StrictMono g) (hi : i < P.length) (eq : g (i+1)=j+1) :
    (List.range P.length).find? (fun i=>g (i+1)==j+1)=some i := by
  cases res : (List.range P.length).find? (fun i=>g (i+1)==j+1) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp res _ (List.mem_range.mpr hi)) (beq_iff_eq.mpr eq))
  | some a =>
    have found : (g (a+1)==j+1)=true := List.find?_some (p:=fun i=>g (i+1)==j+1) res
    have own := beq_iff_eq.mp found
    congr 1
    have e := mono.injective (own.trans eq.symm)
    omega

theorem rootRealization_shadow (mono : StrictMono g) (fix : ∀ x ≤ 2,g x=x) :
    RoleShadow g P (rootRealization g P) := by
  refine ⟨mono,fix,?_⟩
  intro i hi
  have lt := mono (show i+1 < P.length+1 by omega)
  have pos : 0 < g (i+1) := (by omega : 0 < i+1).trans_le (mono.id_le _)
  have len : g (i+1)≤(rootRealization g P).length := by rw [rootRealization_length];omega
  refine ⟨len,?_⟩
  rw [List.getD_eq_getElem _ _ (by omega),rootRealization_getElem,rootAtIndex,
    found_of_owned mono hi (Nat.sub_add_cancel (by omega)).symm]
  simp only [List.getD_eq_getElem _ _ hi]

theorem rootRealization_padding :
    RootPadding g P (rootRealization g P) := by
  intro j hj blank
  simp only [rootRealization_getElem,rootAtIndex]
  have none : (List.range P.length).find? (fun i=>g (i+1)==j+1)=none := by
    rw [List.find?_eq_none]
    intro i im e
    exact blank (i+1) (by omega) (by have := List.mem_range.mp im;omega) (beq_iff_eq.mp e)
  rw [none]
  exact ⟨j+1,j+2,rfl⟩

theorem role_nice (mono : StrictMono g) (fix : ∀ x ≤ 2,g x=x) {r : R}
    (row : RowAt i r) (nice : Nice r) : Nice (roleRow g r) := by
  rcases nice with ⟨a,b,rfl⟩|⟨p,a,b,hp,rfl⟩|⟨high,su⟩
  · exact .inl ⟨g a,g a+1,by simp [roleRow,fromEnd,fix _ (by decide : (0:ℕ)≤2),
      fix _ (by decide : (1:ℕ)≤2),fix _ (by decide : (2:ℕ)≤2)]⟩
  · exact .inr (.inl ⟨g p,g a,g a+1,hp.trans (mono.id_le _),by
      simp [roleRow,fromEnd,fix _ (by decide : (0:ℕ)≤2),
        fix _ (by decide : (1:ℕ)≤2),fix _ (by decide : (2:ℕ)≤2)]⟩)
  exact .inr (.inr ⟨by rw [role_head row];exact high.trans (mono.id_le _),by
    unfold suitable at su ⊢
    rw [role_length (by have := row.nontrivial;omega)]
    exact su⟩)

private theorem root_rowAt (hi : 3 ≤ i) : RowAt i (nodeRow 0 i) := by
  refine ⟨?_,by change 3≤5; decide,rfl,rfl,by change StepAllowed 5 2; unfold StepAllowed; decide⟩
  simp [nodeRow,Increasing]
  omega

theorem rootRealization_tape (mono : StrictMono g) (fix : ∀ x ≤ 2,g x=x)
    (v : Unbounded.Tape P) : Unbounded.Tape (rootRealization g P) := by
  let Q := rootRealization g P
  have sh : RoleShadow g P Q := rootRealization_shadow mono fix
  have roots : RootPadding g P Q := rootRealization_padding
  have qLen : 2 ≤ Q.length := by
    unfold Q
    rw [rootRealization_length]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_right v.1.base_len 1).trans (mono.id_le _))
  have first : ∀ j (hj : j < base.length), (Q.take base.length)[j]'(by
      rw [List.length_take,Nat.min_eq_left (by change 2 ≤ Q.length;exact qLen)]
      exact hj)=base[j] := by
    intro j hj
    have jp : j < P.length := hj.trans_le v.1.starts.length_le
    have jq : j < Q.length := by change j < 2 at hj;omega
    have fixJ : g (j+1)=j+1 := fix _ (by change j < 2 at hj;omega)
    have e := (sh.atRow j jp).2
    rw [fixJ,Nat.add_sub_cancel,List.getD_eq_getElem _ _ jq] at e
    have orig : roleRow g P[j] = P[j] := by
      have a := role_eq_of_core (v.1.rows _ jp) (f:=id) (fun x hx=>fix x (by change j < 2 at hj;omega))
      rw [a,role_eq_map (g:=id) (v.1.rows _ jp) rfl]
      simp [mapRow]
    rw [List.getElem_take,e,orig]
    exact (v.1.starts.getElem hj).symm
  have starts : base<+:Q := List.prefix_iff_eq_take.mpr (List.ext_getElem (by
    rw [List.length_take,Nat.min_eq_left (by change 2 ≤ Q.length;exact qLen)]) (fun j hj _=>(first j hj).symm))
  have info : ∀ j (hj : j < Q.length),
      RowAt (j+1) Q[j] ∧ (3 ≤ j+1 → Nice Q[j]) := by
    intro j hj
    by_cases owned : ∃ i, i < P.length ∧ g (i+1)=j+1
    · obtain ⟨i,hi,eq⟩ := owned
      have map := (sh.atRow i hi).2
      rw [eq,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj] at map
      have row := v.1.rows i hi
      rw [map,←eq]
      refine ⟨role_rowAt mono row,?_⟩
      intro high
      have real : 3 ≤ i+1 := by
        by_contra! no
        rw [fix _ (by omega)] at high
        omega
      exact role_nice mono fix row (v.2 _ (List.getElem_mem hi) (by rwa [row.own]))
    have blank : Unowned g P.length (j+1) := by
      intro i lo hi eq
      exact owned ⟨i-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
    have high : 3 ≤ j+1 := by
      by_contra! low
      exact blank (j+1) (by omega) (by have := v.1.base_len;omega) (fix _ (by omega))
    have none : (List.range P.length).find? (fun i=>g (i+1)==j+1)=none := by
      rw [List.find?_eq_none]
      intro i im eq
      exact owned ⟨i,List.mem_range.mp im,beq_iff_eq.mp eq⟩
    have atRoot : Q[j]=nodeRow 0 (j+1) := by
      change (rootRealization g P)[j]=_
      rw [rootRealization_getElem,rootAtIndex,none]
    rw [atRoot]
    exact ⟨root_rowAt high,fun _=>.inl ⟨j+1,j+2,rfl⟩⟩
  refine ⟨⟨starts,fun j hj=>(info j hj).1⟩,?_⟩
  intro r mem hi
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  exact (info j hj).2 (by rwa [(info j hj).1.own] at hi)

theorem rootRealization_six (mono : StrictMono g) (fix : ∀ x ≤ 2,g x=x)
    (v : Six P) : Six (rootRealization g P) := by
  have tape := rootRealization_tape mono fix (show Unbounded.Tape P from ⟨v.1,v.2.1⟩)
  exact ⟨tape.1,tape.2,padded_width (rootRealization_shadow mono fix) rootRealization_padding v.1 (by decide) v.2.2⟩

/-- At the affine cut the tested suffix is appended
without padding or marker skew. Only the receiving
archive below that cut is enlarged. -/
theorem rootRealization_append (move : Move (P.length+1) g)
    (v : Unbounded.Tape (P++D)) (pLen : 2 ≤ P.length) :
    let Q := rootRealization g P
    let R := Q++D.map (mapRow g)
    RoleShadow g (P++D) R ∧ RootPadding g (P++D) R ∧ Unbounded.Tape R := by
  intro Q R
  have vp := Unbounded.closed.pre v (List.prefix_append ..)
    (List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) pLen)
  have w : Unbounded.Tape Q := rootRealization_tape move.mono move.fix vp
  have arc : RoleShadow g P Q := rootRealization_shadow move.mono move.fix
  have pad : RootPadding g P Q := rootRealization_padding
  have pin : g (P.length+1)=Q.length+1 := by
    have ge : P.length+1≤g (P.length+1) := move.mono.id_le _
    unfold Q
    rw [rootRealization_length,Nat.sub_add_cancel (by omega)]
  have F := move.total (i:=P.length+1) (j:=P.length+1) (by omega) le_rfl
  rw [Nat.add_sub_cancel,pin,Nat.add_sub_cancel] at F
  have rTape : Unbounded.Tape R := ren_tape F v w (fun _ _ _ _=>trivial)
  refine ⟨⟨move.mono,move.fix,?_⟩,?_,rTape⟩
  · intro j hj
    by_cases old : j < P.length
    · obtain ⟨bound,e⟩ := arc.atRow j old
      have last : g (j+1)-1 < Q.length := by
        have z : j+1≤g (j+1) := move.mono.id_le _
        omega
      refine ⟨bound.trans (List.prefix_append Q _).length_le,?_⟩
      unfold R
      rw [List.getD_append _ _ _ _ last,e,List.getElem_append_left old]
    let k := j-P.length
    have kj : k < D.length := by rw [List.length_append] at hj;dsimp [k];omega
    have place : g (j+1)=Q.length+k+1 := by
      rw [show j+1=P.length+1+k by dsimp [k];omega,move.add,pin]
      omega
    have adjacent : g (j+1+1)=g (j+1)+1 := by
      rw [show j+1+1=P.length+1+(k+1) by dsimp [k];omega,move.add,place,pin]
      omega
    have rIndex : Q.length+k < R.length := by
      unfold R
      simp only [List.length_append,List.length_map]
      omega
    refine ⟨by omega,?_⟩
    rw [place,Nat.add_sub_cancel,List.getD_eq_getElem _ _ rIndex]
    unfold R
    rw [List.getElem_append_right (by omega),List.getElem_map,
      role_eq_map (v.1.rows j hj) adjacent,List.getElem_append_right (by omega)]
    simp [k]
  · intro j hj empty
    have early : j < Q.length := by
      by_contra! no
      let k := j-Q.length
      have kD : k < D.length := by
        unfold R at hj
        simp only [List.length_append,List.length_map] at hj
        dsimp [k];omega
      have eq : g (P.length+1+k)=j+1 := by rw [move.add,pin];dsimp [k];omega
      exact empty (P.length+1+k) (by omega) (by simp;omega) eq
    obtain ⟨a,b,actual⟩ := pad j early (fun i lo cap e=>empty i lo (by simp;omega) e)
    exact ⟨a,b,(List.getElem_append_left early).trans actual⟩

theorem rootRealization_append_six (move : Move (P.length+1) g) (v : Six (P++D))
    (pLen : 2 ≤ P.length) : Six (rootRealization g P++D.map (mapRow g)) := by
  obtain ⟨h,roots,s⟩ := rootRealization_append move (show Unbounded.Tape (P++D) from ⟨v.1,v.2.1⟩) pLen
  exact ⟨s.1,s.2,padded_width h roots v.1 (by decide) v.2.2⟩

#print axioms rootRealization_shadow
#print axioms rootRealization_tape
#print axioms rootRealization_six
#print axioms rootRealization_append_six
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
