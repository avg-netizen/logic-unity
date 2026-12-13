import LogicUnity.Lanes.AstraA9.Copy
import LogicUnity.CrossRepo.RawAffineTransient

/-! The two lists of names for a literal copy. The address at the upper cut
occurs in the last row's entries even though its own row is excluded. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open LogicUnity.Lanes.AstraA9
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

def arity (r : R) := r.1.length - (r.2+2)
def inputs (r : R) := r.1.take (arity r)
def targets (r : R) := (r.1.drop r.2).take (arity r)

def allowed (r : R) (x : ℕ) :=
  x≤cutHi r ∧ (x<r.1.headD 0 ∨ x∈inputs r ∨ cutLo r≤x)

def send (r : R) (x : ℕ) :=
  if x<r.1.headD 0 then x else if x<cutLo r then
    (targets r).getD ((inputs r).idxOf x) 0
  else fromEnd r.1 2 + x - cutLo r

theorem lengths (u : RowAt n r) :
    (inputs r).length=arity r ∧ (targets r).length=arity r ∧
    (arity r=r.2 ∨ arity r+1=r.2 ∨ arity r+2=r.2) := by
  have := u.step
  unfold StepAllowed at this
  simp only [inputs,targets,List.length_take,List.length_drop,arity]
  omega

theorem named (u : RowAt n r) (h : j<arity r) :
    let a := r.1.getD j 0
    let b := r.1.getD (r.2+j) 0
    r.1.headD 0≤a ∧ a<cutLo r ∧ cutLo r≤b ∧ b<n ∧
      a∈inputs r ∧ send r a=b ∧ apEntry r.1 r.2 a=some b := by
  have fit := u.step_fits
  have le := (lengths u).2.2
  have J : j<r.1.length := by unfold arity at *;omega
  have B : r.2+j<r.1.length := by unfold arity at *;omega
  have L : arity r<r.1.length := by unfold arity;omega
  have ord {p q} (pL : p<r.1.length) (qL : q<r.1.length) (pq : p≤q) :
      r.1[p]≤r.1[q] := by
    rcases pq.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (List.pairwise_iff_getElem.mp u.increasing _ _ _ _ lt).le
  intro a b
  have low : r.1.headD 0≤a := by
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact (ord _ J (Nat.zero_le _)).trans_eq (List.getD_eq_getElem _ _ J).symm
  have pre : a<cutLo r := by
    change r.1.getD j 0<r.1.getD (arity r) 0
    rw [List.getD_eq_getElem _ _ J,List.getD_eq_getElem _ _ L]
    exact List.pairwise_iff_getElem.mp u.increasing _ _ _ _ h
  have post : cutLo r≤b := by
    change r.1.getD (arity r) 0≤r.1.getD (r.2+j) 0
    rw [List.getD_eq_getElem _ _ B,List.getD_eq_getElem _ _ L]
    exact ord _ _ (by omega)
  have last : b<n := by
    rw [←u.own,fromEnd,List.getD_eq_getElem _ _ (by omega)]
    dsimp only [b]
    rw [List.getD_eq_getElem _ _ B]
    exact List.pairwise_iff_getElem.mp u.increasing _ _ _ _ (by unfold arity at h;omega)
  have eq : r.1[j]=a := (List.getD_eq_getElem _ _ J).symm
  have J' : j<(inputs r).length := by rwa [(lengths u).1]
  have E : (inputs r)[j]=a := (List.getElem_take (h:=J')).trans eq
  have idx : (inputs r).idxOf a=j := by
    rw [←E]; exact (u.increasing.take.nodup).idxOf_getElem _ _
  have bd := cuts u
  refine ⟨low,pre,post,last,E ▸ List.getElem_mem J',?_,?_⟩
  · rw [send,if_neg (not_lt.mpr low),if_pos pre,idx,
      List.getD_eq_getElem _ _ (by rwa [(lengths u).2.1])]
    dsimp only [targets,b]
    rw [List.getElem_take,List.getElem_drop,List.getD_eq_getElem _ _ B]
  have idx' : r.1.idxOf a=j := by rw [←eq];exact u.increasing.nodup.idxOf_getElem _ _
  unfold apEntry
  erw [if_neg (show ¬cutHi r<a by omega),if_neg (not_lt.mpr low),if_pos pre,
    if_pos (show a∈r.1 from eq ▸ List.getElem_mem J),idx',Nat.add_comm j]

theorem dispatch (u : RowAt n r) :
    apEntry r.1 r.2 x=some y ↔ allowed r x ∧ y=send r x := by
  by_cases hi : cutHi r<x
  · unfold apEntry allowed
    erw [if_pos hi];simp [hi.not_ge]
  by_cases low : x<r.1.headD 0
  · unfold apEntry allowed send
    erw [if_neg hi,if_pos low,if_pos low]
    simp [-List.headD_eq_head?_getD,low,not_lt.mp hi,eq_comm]
  by_cases pre : x<cutLo r
  · by_cases mem : x∈r.1
    · obtain ⟨j,J,e⟩ := List.getElem_of_mem mem
      have l : j<arity r := by
        change x<r.1.getD (arity r) 0 at pre
        rw [List.getD_eq_getElem _ _ (by unfold arity;omega),←e] at pre
        by_contra! ne
        rcases ne.eq_or_lt with eq|lt
        · simp [eq] at pre
        exact (List.pairwise_iff_getElem.mp u.increasing _ _ _ _ lt).asymm pre
      have a := named u l
      simp only [List.getD_eq_getElem _ _ J,e] at a
      rw [a.2.2.2.2.2.2]
      simp [allowed,not_lt.mp hi,a.2.2.2.2.1,a.2.2.2.2.2.1,eq_comm]
    have no : x∉inputs r := fun m=>mem (List.mem_of_mem_take m)
    unfold apEntry allowed
    erw [if_neg hi,if_neg low,if_pos pre,if_neg mem]
    simp [-List.headD_eq_head?_getD,low,no,pre.not_ge]
  unfold apEntry allowed send
  erw [if_neg hi,if_neg low,if_neg pre,if_neg low,if_neg pre]
  simp [not_lt.mp hi,not_lt.mp pre,eq_comm];rfl

def image (P : Pat) (r : R) := P++(spanRows P r).map (mapRow (send r))

theorem copy_iff (v : Valid (P++[r])) (size : 2≤P.length) :
    copied (P++[r])=some Q ↔
    0<cutLo r ∧ Supports (allowed r) (spanRows P r) ∧ Q=image P r := by
  have u := rowAt_last v
  have fit := u.step_fits
  have bd := cuts u
  rw [show r=(r.1,r.2) from rfl,copied_concat (by omega)]
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows (P++[r]) r)).map ((P++[r]).dropLast++·))=some Q ↔ _
  by_cases p : 0<cutLo r
  · rw [if_neg (by omega),span_snoc p bd.1 bd.2,List.dropLast_concat]
    constructor
    · intro run
      obtain ⟨B,w,rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨s,rfl⟩ := actionRows (B:=spanRows P r)
        (show Action r (allowed r) (send r) from fun _ _ e=>(dispatch u).mp e) w
      exact ⟨p,s,rfl⟩
    rintro ⟨_,s,rfl⟩
    have e : optMap (remap r) (spanRows P r)=some ((spanRows P r).map (mapRow (send r))) := by
      apply optMap_eq_map
      intro t m
      have a : ap t.1 r.1 r.2=some (t.1.map (send r)) := by
        unfold ap
        erw [if_neg (show ¬(r.1.length<r.2+2 ∨ cutLo r=0) by omega)]
        exact optMap_eq_map fun x mx=>(dispatch u).mpr ⟨s t m x mx,rfl⟩
      simp [remap,a,mapRow]
    rw [e];rfl
  rw [if_pos (by omega)];simp [p]

#print axioms lengths
#print axioms named
#print axioms dispatch
#print axioms copy_iff
end LogicUnity.Lanes.AstraA8.Wide
