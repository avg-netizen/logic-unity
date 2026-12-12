import LogicUnity.CrossRepo.RawAncestrySignatures

/-! At a fixed live row, erase the first inserted name
of a completion face. The resulting support is the
literal source row's support. The erased position is
strictly before all moved names of an ordinary copy. -/
namespace LogicUnity.CrossRepo.RawBoundaryCore

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy

def core (r : Row×ℕ) : Row :=
  if r.1.length=2*r.2 then r.1.eraseIdx (r.2-1) else r.1

noncomputable def mask (r : Row×ℕ) : ℕ :=
  ∑ x ∈ (core r).toFinset, (2:ℕ)^x

noncomputable def budget (r : Row×ℕ) : ℕ×ℕ := (fromEnd r.1 3,mask r)
abbrev Less := Prod.Lex (α:=ℕ) (β:=ℕ) (·<·) (·<·)

theorem less_wf : WellFounded Less := Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf

theorem mem_original {r : Row×ℕ} {x : ℕ} (h : x∈core r) : x∈r.1 := by
  unfold core at h
  split at h
  · exact (List.eraseIdx_sublist ..).subset h
  · exact h

theorem at_core {r : Row×ℕ} {j : ℕ} (h : j<r.1.length) (outside : j≠r.2-1) :
    r.1[j]∈core r := by
  unfold core
  split
  next e =>
    by_cases below : j<r.2-1
    · have j' : j<(r.1.eraseIdx (r.2-1)).length := by rw [List.length_eraseIdx]; split <;> omega
      have p := List.getElem_eraseIdx j'
      rw [dif_pos below] at p
      exact p ▸ List.getElem_mem j'
    · have j' : j-1<(r.1.eraseIdx (r.2-1)).length := by rw [List.length_eraseIdx]; split <;> omega
      have p := List.getElem_eraseIdx j'
      rw [dif_neg (by omega : ¬j-1<r.2-1)] at p
      have same : j-1+1=j := by omega
      exact (p.trans (by simpa only [same] : r.1[j-1+1]=r.1[j])) ▸ List.getElem_mem j'
  · exact List.getElem_mem h

theorem full_half {i : ℕ} {r : Row×ℕ} (w : RowAt i r)
    (e : r.1.length=2*r.2) : 3≤r.2 := by
  have sz := w.nontrivial
  rcases w.step with o|small|big
  · have h := o.2; omega
  · omega
  · have h := big.1; omega

theorem head_core {i : ℕ} {r : Row×ℕ} (w : RowAt i r) :
    r.1.headD 0∈core r := by
  have nonempty : 0<r.1.length := by have := w.nontrivial; omega
  rw [head_getD,List.getD_eq_getElem _ _ nonempty]
  by_cases e : r.1.length=2*r.2
  · have e₁ := full_half w e
    exact at_core nonempty (by omega)
  · simp only [core,if_neg e]
    exact List.getElem_mem nonempty

theorem greater_core {r : Row×ℕ} {j : ℕ} (idx : j<r.1.length) (late : r.2≤j)
    (positive : 0<r.2) : r.1[j]∈core r :=
  at_core idx (by omega)

theorem core_third {i : ℕ} {r : Row×ℕ} (w : RowAt i r) :
    fromEnd (core r) 3=fromEnd r.1 3 := by
  by_cases e : r.1.length=2*r.2
  · have h := full_half w e
    have count : (r.1.eraseIdx (r.2-1)).length=r.1.length-1 :=
      List.length_eraseIdx.trans (if_pos (by omega))
    simp only [core,if_pos e,fromEnd,count]
    have a : r.1.length-1-3<(r.1.eraseIdx (r.2-1)).length := by rw [count]; omega
    have b : r.1.length-3<r.1.length := by omega
    rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b,
      List.getElem_eraseIdx,dif_neg (by omega : ¬r.1.length-1-3<r.2-1)]
    congr 1
    omega
  · simp [core,e]

private theorem segment_sum (b : ℕ) : 1+(∑ x ∈ Finset.range b, (2:ℕ)^x)=2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ,←add_assoc,ih,pow_succ]; omega

theorem mask_lt {r s : Row×ℕ} {a : ℕ} (lost : a∈core r) (missing : a∉core s)
    (fresh : ∀ x∈core s,x∉core r→x<a) : mask s<mask r := by
  let R := (core r).toFinset
  let S := (core s).toFinset
  let I := R∩S
  have old : I⊆R := Finset.inter_subset_left
  have young : I⊆S := Finset.inter_subset_right
  have outside : a∈R\I := by simp [R,S,I,lost,missing]
  have included : S\I⊆Finset.range a := by
    intro x mem
    have fs : x∈core s := by simpa only [S,List.mem_toFinset] using (Finset.mem_sdiff.mp mem).1
    have fd : x∉core r := by
      intro xr
      exact (Finset.mem_sdiff.mp mem).2 (by simp [I,R,S,xr,fs])
    exact Finset.mem_range.mpr (fresh x fs fd)
  have lostCost : (2:ℕ)^a≤∑ x ∈ R\I, (2:ℕ)^x :=
    Finset.single_le_sum (fun j _=>Nat.zero_le _) outside
  have newCost : (∑ x ∈ S\I, (2:ℕ)^x)≤∑ x ∈ Finset.range a, (2:ℕ)^x :=
    Finset.sum_le_sum_of_subset included
  have er := Finset.sum_sdiff (f:=fun x=>(2:ℕ)^x) old
  have es := Finset.sum_sdiff (f:=fun x=>(2:ℕ)^x) young
  have geo := segment_sum a
  change (∑ x ∈ S, (2:ℕ)^x)<∑ x ∈ R, (2:ℕ)^x
  omega

theorem row_last_eq {i : ℕ} {r : Row×ℕ} (w : RowAt i r) :
    r.1=r.1.dropLast++[i+1] := by
  have pos := w.nontrivial
  have j : r.1.length-1<r.1.length := by omega
  have e := w.next
  unfold fromEnd at e
  rw [List.getD_eq_getElem _ _ j] at e
  have g : r.1.getLast?=some (i+1) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem j,e]
  exact (List.dropLast_append_getLast? (i+1) (by rw [g]; simp)).symm

/-- The first even face of a real completion normalizes
back to the original odd row, at the same address. -/
theorem completed_core {i : ℕ} {r : Row×ℕ} (w : RowAt i r) (suit : suitable r.1=true)
    (z : ℕ) :
    let q := (completedCore r [z]++[i+1],r.2+1)
    core q=r.1 := by
  intro q
  have len := (suitable_size w suit).1
  let L := r.1.take r.2
  let R := (r.1.drop r.2).dropLast++[i+1]
  have first : L.length=r.2 := by simp [L,Nat.min_eq_left (by omega : r.2≤r.1.length)]
  have old : r.1=L++R := by
    have clip := row_last_eq w
    have e : (r.1.drop r.2).getLast?=some (i+1) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_drop]
      simp only [List.length_drop]
      rw [show r.2+(r.1.length-r.2-1)=r.1.length-1 by omega,←List.getLast?_eq_getElem?]
      rw [clip,List.getLast?_concat]
    rw [show R=r.1.drop r.2 from List.dropLast_append_getLast? (i+1) (by rw [e]; simp)]
    exact (List.take_append_drop ..).symm
  have qrow : q.1=L++z::R := by simp [q,L,R,completedCore,List.append_assoc]
  have qlength : q.1.length=2*q.2 := by
    have all : r.1.length=L.length+R.length := (congrArg List.length old).trans List.length_append
    rw [qrow,List.length_append,List.length_cons]
    change _=2*(r.2+1)
    omega
  rw [core,if_pos qlength,qrow]
  have e : q.2-1=L.length := by change (r.2+1)-1=L.length; omega
  rw [e,List.eraseIdx_eq_take_drop_succ,List.take_append_of_le_length le_rfl,
    show L.length+1=(L++[z]).length by simp]
  rw [List.take_length,show L++z::R=(L++[z])++R by simp [List.append_assoc],List.drop_left]
  exact old.symm

end LogicUnity.CrossRepo.RawBoundaryCore

#print axioms LogicUnity.CrossRepo.RawBoundaryCore.completed_core
