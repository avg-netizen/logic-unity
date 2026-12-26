import LogicUnity.CrossRepo.DotLongPortExposure

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem paired_mem {α β : Type} {R : α → β → Prop}
    {A : List α} {B : List β} (h : List.Forall₂ R A B) {b : β}
    (hb : b ∈ B) : ∃ a ∈ A, R a b := by
  induction h with
  | nil => simp at hb
  | @cons a c as cs r rel ih =>
    rcases List.mem_cons.mp hb with e|m
    · subst c
      exact ⟨a,List.mem_cons_self ..,r⟩
    · obtain ⟨d,hd,rd⟩ := ih m
      exact ⟨d,List.mem_cons_of_mem _ hd,rd⟩

theorem copy_view {P Q : Pat} {t : Row×ℕ}
    (h : copiedWith P t.1 t.2 = some Q) :
    ∃ C : Pat, Q = P.dropLast ++ C ∧
      List.Forall₂ (fun a b => remap t a = some b) (spanRows P t) C := by
  change (if t.1.length < t.2+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows P t)).map (P.dropLast++·))=some Q at h
  split at h
  · contradiction
  cases e : optMap (remap t) (spanRows P t) with
  | none => simp [e] at h
  | some C =>
    refine ⟨C, ?_,optMap_rel _ e⟩
    simpa [e,eq_comm] using h

theorem span_mem {P : Pat} {t : Row×ℕ} {r : Row×ℕ} (h : r ∈ spanRows P t) :
    r ∈ P := by
  exact ((List.take_sublist ..).trans (List.drop_sublist ..)).subset h

theorem row_bound {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    {x : ℕ} (hx : x ∈ r.1.dropLast) : x ≤ i := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem hx
  rw [List.getElem_dropLast] at e
  have size := row.nontrivial
  have jp : j ≤ r.1.length-2 := by simp only [List.length_dropLast] at hj; omega
  have k : r.1.length-2 < r.1.length := by omega
  have jfit : j < r.1.length := by omega
  have own := row.own
  rw [fromEnd,List.getD_eq_getElem _ _ k] at own
  rcases eq_or_lt_of_le jp with q|q
  · subst j
    exact le_of_eq (e.symm.trans own)
  · have h := List.pairwise_iff_getElem.mp row.increasing _ _ jfit k q
    omega

theorem seen_bound {P : Pat} (vp : Valid P) {x v : ℕ} (seen : Seen P x v) :
    v ≤ P.length := by
  obtain ⟨r,hr,_,hv⟩ := seen
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem hr
  rw [←e] at hv
  have le := row_bound (vp.rows j hj) hv
  omega

theorem predecessor_prefix {P Q : Pat} (pre : P <+: Q) {v : ℕ}
    (pos : 0 < v) (bound : v ≤ P.length) : predecessor Q v = predecessor P v := by
  have hp : v-1<P.length := by omega
  have hq : v-1<Q.length := hp.trans_le pre.length_le
  unfold predecessor
  rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq,pre.getElem hp]
  rfl

theorem old_seen_copy {P Q : Pat} {t : Row×ℕ} (tag : RowAt P.length t)
    (ht : t ∈ P) (run : copiedWith P t.1 t.2 = some Q)
    {x v : ℕ} (lt : x < v) (old : v < P.length) (h : Seen Q x v) :
    ∃ y, x ≤ y ∧ y < v ∧ Seen P y v := by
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
      exact old_exposure tag ht (span_mem hs) apE hx hv lt old

theorem old_gapClean_copy {P Q : Pat} {t : Row×ℕ} (tag : RowAt P.length t)
    (ht : t ∈ P) (run : copiedWith P t.1 t.2 = some Q)
    {v : ℕ} (pos : 0<v) (old : v<P.length) (clean : GapClean P v) :
    GapClean Q v := by
  obtain ⟨C,eq,rel⟩ := copy_view run
  have len : v ≤ P.dropLast.length := by simp only [List.length_dropLast]; omega
  have pre : P.dropLast <+: Q := eq ▸ List.prefix_append .. 
  have pa : predecessor Q v = predecessor P v :=
    (predecessor_prefix pre pos len).trans
      (predecessor_prefix (List.dropLast_prefix P) pos len).symm
  intro x low hi seen
  obtain ⟨y,xy,yv,hs⟩ := old_seen_copy tag ht run hi old seen
  rw [pa] at low
  exact clean y (low.trans_le xy) yv hs

#print axioms old_seen_copy
#print axioms old_gapClean_copy
end LogicUnity.CrossRepo.DotLongPortExposure
