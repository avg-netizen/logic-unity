import LogicUnity.Lanes.AstraA8.Split

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}


def Before (t : R) (x : ℕ) :=
  x∈t.1 ∧ x<src t ∧ ∀ b∈t.1,b<src t → b≤x

theorem Before.unique {x y : ℕ} (a : Before t x) (b : Before t y) : x=y :=
  le_antisymm (b.2.2 _ a.1 a.2.1) (a.2.2 _ b.1 b.2.1)

theorem Before.stamp {x : ℕ} (a : Before t x) (e : src r=src t)
    (h : AstraA8.stamp r=AstraA8.stamp t) : Before r x := by
  have eq := congrArg (fun v : Stamp=>v.2.2) h
  change r.1.filter _=t.1.filter _ at eq
  have hit : x∈t.1.filter (fun y=>decide (y≤src t)) :=
    List.mem_filter.mpr ⟨a.1,decide_eq_true a.2.1.le⟩
  rw [←eq] at hit
  refine ⟨(List.mem_filter.mp hit).1,by rw [e];exact a.2.1,?_⟩
  intro b m l
  have mem : b∈r.1.filter (fun y=>decide (y≤src r)) :=
    List.mem_filter.mpr ⟨m,decide_eq_true l.le⟩
  rw [eq] at mem
  exact a.2.2 _ (List.mem_filter.mp mem).1 (l.trans_eq e)

theorem before_jump {x j : ℕ} (v : Valid (W++[q])) (hi : 3≤hd q)
    (one : OnlyLate q j) (l : cutLo q<j) (d : Dom q x) (ext : x<cutLo q)
    (eq : act q x=j) : Before q x := by
  have u := rowAt_last v
  have b := cuts u
  rw [Before,src,if_neg (by omega)]
  have mem : x∈q.1 := by
    obtain ⟨_,h⟩ := d ext
    rw [act_eq u h] at eq
    unfold apEntry at h
    erw [if_neg (show ¬cutHi q<x by omega)] at h
    split at h
    · have := Option.some.inj h;omega
    erw [if_pos ext] at h
    split at h
    · assumption
    contradiction
  refine ⟨mem,ext,?_⟩
  intro y m low
  by_contra! lt
  have dom : Dom q y := by
    intro _
    unfold apEntry
    erw [if_neg (show ¬cutHi q<y by omega)]
    split
    · exact ⟨_,rfl⟩
    erw [if_pos low]
    exact ⟨_,rfl⟩
  have := (act_ren u hi).lt d dom lt
  have := one y dom low (by omega)
  omega

theorem Link.before {x : ℕ} (v : Test o B) (l : Link o B t W q) (a : Before q x) :
    ∃ h, Before t h ∧ o.S h ∧ o.f h=x := by
  obtain ⟨mt,_,C,u,e,_,st,s,_,vx,_,_,_,rfl,se,_⟩ := l
  have d := fun y m=>s u (by simp) y m
  have ds := v.supported _ (show t∈B from mt) _ (src_mem
    (row_mem v.valid (List.mem_append_right _ (mt : t∈B))).choose_spec)
  obtain ⟨h,m,eq⟩ := List.mem_map.mp a.1
  refine ⟨h,Before.stamp ?_ e.symm st.symm,d _ m,eq⟩
  refine ⟨m,?_,?_⟩
  · rw [e];exact (v.ren.cmp (d _ m) ds).mp (eq.trans_lt (a.2.1.trans_eq se))
  intro b mb lt
  have le := a.2.2 _ (List.mem_map_of_mem mb)
    ((v.ren.lt (d _ mb) ds (lt.trans_eq e)).trans_eq se.symm)
  by_contra! sm
  have := v.ren.lt (d _ m) (d _ mb) sm
  omega

/-- In the previous coordinate system the unique predecessor is
strictly smaller. In actual coordinates the only potential reset is c. -/
theorem supplier_names {x : ℕ}
    (v : Valid (T++[r])) (sz : r.1.length=6) (hi : 3≤hd r) (one : OnlyLate r p)
    (_b : cutHi r≤p)
    (a : Test (relocate (copyOp T r) p d K) B)
    (l : Link (relocate (copyOp T r) p d K) B t W q)
    (sup : Supplier T r p t) (pred : Before q x) :
    ∃ y∈spanRows T r, ∃ h, src y=src t ∧ stamp y=stamp t ∧ Before y h ∧
      Dom r h ∧ h<src t ∧ act r h=x ∧ (x=h ∧ x<hd r ∨ x=cutLo r) ∧
      (x=cutLo r → r.2=2) := by
  obtain ⟨h,ph,dh,eq⟩ := l.before a pred
  obtain ⟨⟨y,my,ey,_,sy⟩,_,_,low,jump⟩ := sup
  have u := rowAt_last v
  have bnd := cuts u
  have ht := ph.2.1
  have dt := a.supported _ l.1 _ (src_mem
    (row_mem a.valid (List.mem_append_right _ l.1)).choose_spec)
  have lt := (act_ren u hi).lt dh dt ht
  have cap : act r h≤cutLo r := by
    by_contra! gt
    have := one _ dh (by omega) gt;omega
  change sh p d (act r h)=x at eq
  rw [sh,if_pos (by omega)] at eq
  refine ⟨y,my,h,ey,sy,ph.stamp ey sy,dh,ht,eq,?_,?_⟩
  · rcases cap.eq_or_lt with e|e
    · exact .inr (eq.symm.trans e)
    obtain ⟨_,_⟩ := external u e dh le_rfl
    omega
  intro reset
  have st := u.step
  unfold StepAllowed at st
  by_contra ne
  have k : r.2=3 := by omega
  have mem := (before_jump v hi one (by omega) dt low jump).1
  have l1 : hd r≤h := by
    by_contra! sm
    have fix := act_eq u (x:=h) (y:=h) (by
      unfold apEntry;erw [if_neg (show ¬cutHi r<h by omega),if_pos sm])
    omega
  obtain ⟨i,li,e⟩ := List.getElem_of_mem mem
  have inc := List.pairwise_iff_getElem.mp u.increasing
  rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega)] at l1
  rw [cutLo,fromEnd,sz,k,List.getD_eq_getElem _ _ (by omega)] at low
  change src t<r.1[1] at low
  by_cases z : i=0
  · subst i;omega
  rcases (show 1≤ i by omega).eq_or_lt with w|w
  · subst i;exact low.ne e.symm
  have := inc _ _ (by omega) li w;omega

#print axioms before_jump
#print axioms supplier_names
end LogicUnity.Lanes.AstraA8.Transform
