import LogicUnity.CrossRepo.RawValidCompletion

/-! Interior port exposure before rank assumptions. A reference is active
when it is not the obligatory final next-address. -/
namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

def Seen (P : Pat) (x v : ℕ) : Prop :=
  ∃ r ∈ P, x ∈ r.1.dropLast ∧ v ∈ r.1.dropLast

def GapClean (P : Pat) (v : ℕ) : Prop :=
  ∀ x, predecessor P v < x → x < v → ¬ Seen P x v

theorem seen_mono {P Q : Pat} (h : P <+: Q) {x v : ℕ}
    (s : Seen P x v) : Seen Q x v := by
  obtain ⟨r,hr,hx,hv⟩ := s
  exact ⟨r,h.subset hr,hx,hv⟩

theorem map_active_preimage {s t u : Row} {l y : ℕ}
    (h : ap s t l = some u) (mem : y ∈ u.dropLast) :
    ∃ x ∈ s.dropLast, apEntry t l x = some y := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem
  rw [List.getElem_dropLast] at e
  have rel := ap_rel h
  have same := rel.length_eq
  have hu : j < u.length := by simp only [List.length_dropLast] at hj; omega
  have hs : j < s.length := by omega
  have hj' : j < s.dropLast.length := by
    simp only [List.length_dropLast] at hj ⊢
    omega
  refine ⟨s[j],?_,?_⟩
  · have e' : s.dropLast[j]'hj' = s[j] := List.getElem_dropLast hj'
    exact e' ▸ List.getElem_mem (l := s.dropLast) hj'
  · exact (rel.get hs hu).trans (congrArg some e)

theorem entry_old_cases {n : ℕ} {t : Row × ℕ} (tag : RowAt n t)
    {x y : ℕ} (h : apEntry t.1 t.2 x = some y) (old : y < n) :
    (x < t.1.headD 0 ∧ y = x) ∨
      (t.1.headD 0 < y ∧ y ∈ t.1.dropLast) := by
  have fit := tag.step_fits
  have step := tag.step_pos
  unfold apEntry at h
  split at h
  · contradiction
  split at h
  · rename_i lt
    exact Or.inl ⟨lt,(Option.some.inj h).symm⟩
  split at h
  · rename_i bound
    split at h
    · rename_i mem
      have nz : 0 < t.1.length := by omega
      have ji : t.1.idxOf x < t.1.length := List.idxOf_lt_length_iff.mpr mem
      have jlo : t.1.length-(t.2+2)<t.1.length := by omega
      have iz : t.1.idxOf x < t.1.length-(t.2+2) := by
        by_contra! bad
        have le := List.pairwise_iff_getElem.mp tag.increasing
        have eq := List.getElem_idxOf ji
        rw [fromEnd,List.getD_eq_getElem _ _ jlo,←eq] at bound
        rcases eq_or_lt_of_le bad with e|lt
        · simp only [e] at bound; omega
        · have q := le _ _ jlo ji lt
          omega
      have jdst : t.1.idxOf x+t.2 < t.1.length-1 := by omega
      have jfit : t.1.idxOf x+t.2 < t.1.length := by omega
      have jdrop : t.1.idxOf x+t.2 < t.1.dropLast.length := by
        simp [List.length_dropLast]; omega
      have eq := (Option.some.inj h).symm
      rw [List.getD_eq_getElem _ _ jfit] at eq
      right
      constructor
      · rw [eq,head_getD,List.getD_eq_getElem _ _ nz]
        exact List.pairwise_iff_getElem.mp tag.increasing _ _ nz jfit (by omega)
      · rw [eq,←List.getElem_dropLast (h:=jdrop)]
        exact List.getElem_mem _
    · contradiction
  · rename_i low
    have e := (Option.some.inj h).symm
    rw [tag.own] at e
    omega

/-- Any newly visible interior point of an existing anchor is either
already visible or lies below another previously visible point.
A necessary condition for new exposure in a copy, with no bound on row width. -/
theorem old_exposure {P : Pat} {n : ℕ} {t s : Row × ℕ} {r : Row}
    (tag : RowAt n t) (ht : t ∈ P) (hs : s ∈ P)
    (m : ap s.1 t.1 t.2 = some r)
    {x v : ℕ} (hx : x ∈ r.dropLast) (hv : v ∈ r.dropLast)
    (lt : x < v) (old : v < n) :
    ∃ y, x ≤ y ∧ y < v ∧ Seen P y v := by
  obtain ⟨a,ha,ea⟩ := map_active_preimage m hx
  obtain ⟨b,hb,eb⟩ := map_active_preimage m hv
  rcases entry_old_cases tag ea (lt.trans old) with ⟨alow,aeq⟩|⟨alo,amem⟩
  · rcases entry_old_cases tag eb old with ⟨blow,beq⟩|⟨bhigh,bmem⟩
    · subst a; subst b
      exact ⟨x,le_rfl,lt,s,hs,ha,hb⟩
    · have headmem : t.1.headD 0 ∈ t.1.dropLast := by
        have nz : 0 < t.1.length := by have := tag.nontrivial; omega
        have hdrop : 0 < t.1.dropLast.length := by
          simp only [List.length_dropLast]; have := tag.nontrivial; omega
        rw [head_getD,List.getD_eq_getElem _ _ nz,←List.getElem_dropLast (h:=hdrop)]
        exact List.getElem_mem _
      exact ⟨t.1.headD 0,by omega,bhigh,t,ht,headmem,bmem⟩
  · rcases entry_old_cases tag eb old with ⟨blow,beq⟩|⟨bhigh,bmem⟩
    · omega
    · exact ⟨x,le_rfl,lt,t,ht,amem,bmem⟩

#print axioms map_active_preimage
#print axioms entry_old_cases
#print axioms old_exposure
end LogicUnity.CrossRepo.DotLongPortExposure
