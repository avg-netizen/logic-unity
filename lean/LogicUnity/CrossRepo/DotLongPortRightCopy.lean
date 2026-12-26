import LogicUnity.CrossRepo.DotLongPortFresh

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

def RightName (r : Row×ℕ) (v : ℕ) : Prop :=
  v ∈ (r.1.drop r.2).dropLast

def RightSeen (P : Pat) (x v : ℕ) : Prop :=
  ∃ r∈P, x∈r.1.dropLast ∧ RightName r v

def RightGapClean (P : Pat) (v : ℕ) : Prop :=
  ∀ x, predecessor P v<x → x<v → ¬ RightSeen P x v

theorem right_active {r : Row×ℕ} {v : ℕ} (h : RightName r v) :
    v∈r.1.dropLast := by
  unfold RightName at h
  rw [List.dropLast_drop_eq_drop_dropLast] at h
  exact (List.drop_sublist ..).subset h

theorem map_right_preimage {s t : Row×ℕ} {u : Row} {y : ℕ}
    (h : ap s.1 t.1 t.2 = some u) (mem : RightName (u,s.2) y) :
    ∃ x, RightName s x ∧ apEntry t.1 t.2 x = some y := by
  unfold RightName at mem ⊢
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem
  rw [List.getElem_dropLast,List.getElem_drop] at e
  have rel := ap_rel h
  have len := rel.length_eq
  have jh : j+s.2<u.length := by simp only [List.length_dropLast,List.length_drop] at hj; omega
  have jh' : s.2+j<u.length := by omega
  have js : s.2+j<s.1.length := by omega
  have jd : j<(s.1.drop s.2).dropLast.length := by
    simp only [List.length_dropLast,List.length_drop] at hj ⊢
    omega
  refine ⟨s.1[s.2+j],?_ ,?_⟩
  · have eq : (s.1.drop s.2).dropLast[j]'jd=s.1[s.2+j] := by
      rw [List.getElem_dropLast,List.getElem_drop]
    rw [←eq]
    exact List.getElem_mem _
  · exact (rel.get js jh').trans (congrArg some e)

theorem entry_old_right_cases {n : ℕ} {t : Row × ℕ} (tag : RowAt n t)
    {x y : ℕ} (h : apEntry t.1 t.2 x = some y) (old : y<n) :
    (x<t.1.headD 0 ∧ y=x) ∨ (t.1.headD 0<y ∧ RightName t y) := by
  rcases entry_old_cases tag h old with left|right
  · exact Or.inl left
  · right
    refine ⟨right.1,?_⟩
    unfold apEntry at h
    split at h
    · contradiction
    split at h
    · have eq := (Option.some.inj h).symm
      omega
    split at h
    · rename_i bound
      split at h
      · rename_i mem
        have fit := tag.step_fits
        have pos := tag.step_pos
        have j := List.idxOf_lt_length_iff.mpr mem
        have jlo : t.1.length-(t.2+2)<t.1.length := by omega
        have iz : t.1.idxOf x<t.1.length-(t.2+2) := by
          by_contra! bad
          have ord := List.pairwise_iff_getElem.mp tag.increasing
          have e := List.getElem_idxOf j
          rw [fromEnd,List.getD_eq_getElem _ _ jlo,←e] at bound
          rcases eq_or_lt_of_le bad with eq|lt
          · simp only [eq] at bound
            omega
          · have q := ord _ _ jlo j lt
            omega
        have dst : t.1.idxOf x+t.2<t.1.length := by omega
        have jd : t.1.idxOf x<(t.1.drop t.2).dropLast.length := by
          simp only [List.length_dropLast,List.length_drop]
          omega
        have eq := (Option.some.inj h).symm
        rw [List.getD_eq_getElem _ _ dst] at eq
        unfold RightName
        have e : (t.1.drop t.2).dropLast[t.1.idxOf x]'jd=t.1[t.1.idxOf x+t.2] := by
          rw [List.getElem_dropLast,List.getElem_drop]
          congr 1
          omega
        rw [eq,←e]
        exact List.getElem_mem _
      · contradiction
    · rename_i b _
      have eq := (Option.some.inj h).symm
      rw [tag.own] at eq
      omega

theorem old_right_exposure {P : Pat} {n : ℕ} {t s : Row×ℕ} {u : Row}
    (tag : RowAt n t) (ht : t∈P) (hs : s∈P)
    (m : ap s.1 t.1 t.2 = some u)
    {x v : ℕ} (hx : x∈u.dropLast) (hv : RightName (u,s.2) v)
    (lt : x<v) (old : v<n) :
    ∃ y, x≤y ∧ y<v ∧ RightSeen P y v := by
  obtain ⟨a,ha,ea⟩ := map_active_preimage m hx
  obtain ⟨b,hb,eb⟩ := map_right_preimage m hv
  rcases entry_old_cases tag ea (lt.trans old) with ⟨alow,aeq⟩|⟨alo,amem⟩
  · rcases entry_old_right_cases tag eb old with ⟨blow,beq⟩|⟨bhigh,bmem⟩
    · subst a; subst b
      exact ⟨x,le_rfl,lt,s,hs,ha,hb⟩
    · have headmem : t.1.headD 0 ∈ t.1.dropLast := by
        have nz : 0<t.1.length := by have := tag.nontrivial; omega
        have hdrop : 0<t.1.dropLast.length := by
          simp only [List.length_dropLast]; have := tag.nontrivial; omega
        rw [head_getD,List.getD_eq_getElem _ _ nz,←List.getElem_dropLast (h:=hdrop)]
        exact List.getElem_mem _
      exact ⟨t.1.headD 0,by omega,bhigh,t,ht,headmem,bmem⟩
  · rcases entry_old_right_cases tag eb old with ⟨blow,beq⟩|⟨bhigh,bmem⟩
    · omega
    · exact ⟨x,le_rfl,lt,t,ht,amem,bmem⟩

theorem old_rightSeen_copy {P Q : Pat} {t : Row×ℕ} (tag : RowAt P.length t)
    (ht : t∈P) (run : copiedWith P t.1 t.2 = some Q)
    {x v : ℕ} (lt : x<v) (old : v<P.length) (h : RightSeen Q x v) :
    ∃ y, x≤y ∧ y<v ∧ RightSeen P y v := by
  obtain ⟨C,eq,rel⟩ := copy_view run
  obtain ⟨r,hr,hx,hv⟩ := h
  rw [eq,List.mem_append] at hr
  rcases hr with pre|post
  · exact ⟨x,le_rfl,lt,r,(List.dropLast_sublist _).subset pre,hx,hv⟩
  · obtain ⟨s,hs,m⟩ := paired_mem rel post
    unfold remap at m
    cases apE : ap s.1 t.1 t.2 with
    | none => simp [apE] at m
    | some u =>
      have e : (u,s.2)=r := by simpa [apE] using m
      subst r
      exact old_right_exposure tag ht (span_mem hs) apE hx hv lt old

theorem old_rightGapClean_copy {P Q : Pat} {t : Row×ℕ} (tag : RowAt P.length t)
    (ht : t∈P) (run : copiedWith P t.1 t.2 = some Q)
    {v : ℕ} (pos : 0<v) (old : v<P.length) (clean : RightGapClean P v) :
    RightGapClean Q v := by
  obtain ⟨C,eq,rel⟩ := copy_view run
  have len : v≤P.dropLast.length := by simp only [List.length_dropLast]; omega
  have pre : P.dropLast <+:Q := eq ▸ List.prefix_append ..
  have pa : predecessor Q v=predecessor P v :=
    (predecessor_prefix pre pos len).trans
      (predecessor_prefix (List.dropLast_prefix P) pos len).symm
  intro x low hi seen
  obtain ⟨y,xy,yv,hs⟩ := old_rightSeen_copy tag ht run hi old seen
  rw [pa] at low
  exact clean y (low.trans_le xy) yv hs

theorem fresh_rightGapClean_copy {P Q : Pat} (vp : Valid P)
    {t : Row×ℕ} (tag : RowAt P.length t)
    (run : copiedWith P t.1 t.2 = some Q)
    {v b : ℕ} (fresh : P.length≤v)
    (eb : apEntry t.1 t.2 b=some v)
    (ep : apEntry t.1 t.2 (predecessor P b)=some (predecessor Q v))
    (clean : RightGapClean P b) : RightGapClean Q v := by
  intro x low hi seen
  obtain ⟨C,eq,rel⟩ := copy_view run
  obtain ⟨r,hr,hx,hv⟩ := seen
  rw [eq,List.mem_append] at hr
  rcases hr with pre|post
  · have hvA := right_active hv
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem pre
    have hj' : j<P.length := by simp only [List.length_dropLast] at hj; omega
    have e' := (List.dropLast_prefix P).getElem hj
    rw [e'] at ej
    rw [←ej] at hvA
    have le := row_bound (vp.rows j hj') hvA
    simp only [List.length_dropLast] at hj
    omega
  · obtain ⟨s,hs,m⟩ := paired_mem rel post
    unfold remap at m
    cases apE : ap s.1 t.1 t.2 with
    | none => simp [apE] at m
    | some u =>
      have e : (u,s.2)=r := by simpa [apE] using m
      subst r
      obtain ⟨a,ha,ea⟩ := map_active_preimage apE hx
      obtain ⟨b',hb',eb'⟩ := map_right_preimage apE hv
      have e := entry_eq_iff tag eb' eb
      subst b'
      exact clean a (entry_reflect_lt tag ep ea low)
        (entry_reflect_lt tag ea eb hi) ⟨s,span_mem hs,ha,hb'⟩

#print axioms map_right_preimage
#print axioms old_rightGapClean_copy
#print axioms fresh_rightGapClean_copy
end LogicUnity.CrossRepo.DotLongPortExposure
