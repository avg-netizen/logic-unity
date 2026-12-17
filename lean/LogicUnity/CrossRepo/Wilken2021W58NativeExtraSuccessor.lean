import LogicUnity.CrossRepo.Wilken2021W57NativePrefixAttachment

namespace LogicUnity.CrossRepo.Wilken2021W58NativeExtraSuccessor
open Ordinal Order OriginalProblems.Patterns
open scoped Classical Ordinal
open LogicUnity.CrossRepo.RnSerialCalibration
  (SameType sameType_of_rows rows_le eval_congr eval_congr_eq rows2_rows1)
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness (rows1_between' rows1_trans')
open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof
open LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange
open LogicUnity.CrossRepo.Wilken2021W57NativePrefixAttachment

noncomputable section

private abbrev anchor : Ord := X bigE
private abbrev roof : Ord := Y bigE

def mapAt (k n : ℕ) (u : Ord) : Ord :=
  if u< anchor then u else relocate k n (u-anchor)

private theorem copied_type (hR : presents (· ≤ 2) false R)
    {k n N : ℕ} (hk : 1≤ k) {u : ℕ → Ord}
    (good : ∀ i< N, (u i< anchor ∧ u i< bigE*(k:Ord)) ∨ (anchor≤ u i ∧ offsets n (u i-anchor))) :
    SameType R N u (fun i => mapAt k n (u i)) := by
  apply sameType_of_rows
  intro i hi j hj
  rcases good i hi with ⟨ia,ik⟩|⟨ai,oi⟩ <;> rcases good j hj with ⟨ja,jk⟩|⟨aj,oj⟩
  · simp [mapAt,ia,ja]
  · simp only [mapAt,if_pos ia,if_neg (not_lt.2 aj)]
    have order : u i≤ relocate k n (u j-anchor) := ik.le.trans (relocate_bounds k n oj).1
    have row := relocate_attached hR hk ik n oj
    rw [Ordinal.add_sub_cancel_of_le aj] at row
    exact ⟨iff_of_true (ia.le.trans aj) order,fun m hm => by rcases hm with rfl|rfl; exacts [row.1,row.2]⟩
  · simp only [mapAt,if_neg (not_lt.2 ai),if_pos ja]
    have l1 : u j< u i := ja.trans_le ai
    have l2 : u j< relocate k n (u i-anchor) := jk.trans_le (relocate_bounds k n oi).1
    exact ⟨iff_of_false l1.not_ge l2.not_ge,fun m hm =>
      iff_of_false (fun h => l1.not_ge (rows_le hR (by omega) h))
        (fun h => l2.not_ge (rows_le hR (by omega) h))⟩
  · simp only [mapAt,if_neg (not_lt.2 ai),if_neg (not_lt.2 aj)]
    have ei := Ordinal.add_sub_cancel_of_le ai
    have ej := Ordinal.add_sub_cancel_of_le aj
    have ord : u i≤ u j ↔ relocate k n (u i-anchor)≤ relocate k n (u j-anchor) := by
      have strict : relocate k n (u j-anchor)<relocate k n (u i-anchor) ↔ u j<u i := by
        rw [relocate_order k n oj oi,← add_lt_add_iff_left anchor,ej,ei]
      exact (not_lt (a := u j) (b := u i)).symm.trans
        ((not_congr strict.symm).trans not_lt)
    refine ⟨ord,fun m hm => ?_⟩
    by_cases le : u i≤ u j
    · have le' : u i-anchor≤ u j-anchor := by rwa [← add_le_add_iff_left anchor,ei,ej]
      have chart := relocate_signed hR hk n oi oj le'
      rw [ei,ej] at chart
      rcases hm with rfl|rfl
      · exact chart.1
      · exact chart.2
    · exact iff_of_false (fun h => le (rows_le hR (by omega) h))
        (fun h => le (ord.2 (rows_le hR (by omega) h)))

/-- Every finite signed tuple below the extra successor can be placed below
its anchor, fixing all entries already below the anchor. -/
theorem finite_fixed_transport (hR : presents (· ≤ 2) false R) {N : ℕ} (u : ℕ → Ord)
    (bound : ∀ i< N, u i≤ roof) :
    ∃ w : ℕ → Ord, (∀ i< N, w i< anchor) ∧
      (∀ i< N, u i< anchor → w i=u i) ∧ SameType R N u w := by
  let S := (Finset.range N).image u
  let low := S.filter (fun z => z< anchor)
  let offsetsBelow := (S.filter (fun z => anchor≤ z ∧ z< roof)).image (fun z => z-anchor)
  have g0 : 0 < anchor := (epsilon_pos ω).trans_le (Ordinal.le_mul_left _ omega0_pos)
  have B : low.sup id < anchor := (Finset.sup_lt_iff g0).2 (fun _ h => (Finset.mem_filter.1 h).2)
  obtain ⟨k,k1,kG⟩ := attached_exists hR B
  have C : offsetsBelow.sup id < bigE := (Finset.sup_lt_iff (epsilon_pos ω)).2 (by
    intro a h
    obtain ⟨z,zS,rfl⟩ := Finset.mem_image.1 h
    have hh := (Finset.mem_filter.1 zS).2
    change z-anchor<bigE
    rw [← add_lt_add_iff_left anchor,Ordinal.add_sub_cancel_of_le hh.1]
    exact hh.2)
  obtain ⟨n,nD⟩ := lt_eps_omega_iff C
  have H : ∀ i< N, (u i< anchor ∧ u i< bigE*(k:Ord)) ∨ (anchor≤ u i ∧ offsets n (u i-anchor)) := by
    intro i hi
    have mem : u i ∈ S := Finset.mem_image_of_mem u (Finset.mem_range.2 hi)
    rcases lt_or_ge (u i) anchor with lo|high
    · have f : u i∈low := Finset.mem_filter.2 ⟨mem,lo⟩
      exact .inl ⟨lo,(Finset.le_sup (f := id) f).trans_lt kG⟩
    · refine .inr ⟨high,?_⟩
      rcases (bound i hi).eq_or_lt with toe|toe
      · right
        rw [toe]
        exact Ordinal.add_sub_cancel _ _
      · have f : (u i-anchor) ∈ offsetsBelow := Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨mem,high,toe⟩)
        exact .inl ((Finset.le_sup (f := id) f).trans_lt nD)
  refine ⟨fun i => mapAt k n (u i),?_,?_,copied_type hR k1 H⟩
  · intro i hi
    rcases H i hi with ⟨lo,_⟩|⟨high,ho⟩
    · change mapAt k n (u i)<anchor
      simp [mapAt,lo]
    · change mapAt k n (u i)<anchor
      rw [mapAt,if_neg (not_lt.2 high)]
      exact (relocate_bounds k n ho).2
  · intro i _ lo
    exact if_pos lo

theorem native_extra_successor (hR : presents (· ≤ 2) false R) : R 1 anchor (roof+1) := by
  rw [hR.2 1 one_pos (show (1:ℕ)≤2 by decide)]
  refine ⟨le_self_add.trans le_self_add,?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,fun i => (ha i).trans_le (le_self_add.trans le_self_add),h⟩
    · rintro ⟨a,ha,h⟩
      let u : ℕ → Ord := fun i => if q : i< m then a ⟨i,q⟩ else v (i-m)
      have bounds : ∀ i< m+n, u i≤ roof := by
        intro i hi
        by_cases e : i< m
        · simpa only [u,dif_pos e] using Order.lt_add_one_iff.1 (ha ⟨i,e⟩)
        · simp only [u,dif_neg e]
          exact (hv _ (by omega)).le.trans le_self_add
      obtain ⟨w,small,fixed,typ⟩ := finite_fixed_transport hR u bounds
      refine ⟨fun i => w i,fun i => small _ (by have := i.isLt; omega),?_⟩
      intro hp
      apply h
      have hs' : p.inScope (m+n) := by simpa using hs
      refine (eval_congr hR p _ _ _ hs' typ).2 ?_
      refine (eval_congr_eq hR p hs' (w := w) ?_).1 hp
      intro i hi
      by_cases e : i< m
      · simp [e]
      · have pre : u i< anchor := by simpa [u,e] using hv (i-m) (by omega)
        simp only [u,dif_neg e] at pre
        have eq := fixed i hi (show u i< anchor by simpa [u,e] using pre)
        simpa [u,e] using eq.symm
  | _ :: _ :: _, hl => exact absurd hl (by simp)

theorem native_greatest_strict_rowOne_pred (hR : presents (· ≤ 2) false R) :
    R 1 anchor (roof+1) ∧ ∀ u < roof+1, R 1 u (roof+1) → u≤ anchor := by
  refine ⟨native_extra_successor hR,?_⟩
  intro u hu h
  by_contra! above
  let D := blockData_eps_omega hR
  rcases (Order.lt_add_one_iff.1 hu).eq_or_lt with e|e
  · subst u
    exact roof_no_rowOne_succ hR D h
  · have eu := Ordinal.add_sub_cancel_of_le above.le
    have bE : u-anchor < bigE := by rw [← add_lt_add_iff_left anchor,eu]; exact e
    have r := rows1_between' hR e.le le_self_add h
    have z := (rowOne_block_roof_iff hR D bE).1 (by rwa [eu])
    exact above.ne (by simpa [z] using eu)

theorem native_corrected_exact (hR : presents (· ≤ 2) false R) :
    R 1 anchor (roof+1) ∧
    (∀ u < roof+1, R 1 u (roof+1) → u≤ anchor) ∧
    (∀ u < roof+1, ¬ R 2 u (roof+1)) :=
  ⟨(native_greatest_strict_rowOne_pred hR).1,(native_greatest_strict_rowOne_pred hR).2,
    fun _ h => roof_succ_no_rowTwo_pred hR (blockData_eps_omega hR) h⟩

theorem native_rowOne_predecessors_exact (hR : presents (· ≤ 2) false R)
    {u : Ord} (hu : u<roof+1) : R 1 u (roof+1) ↔ oldRoot u ∨ u=anchor := by
  constructor
  · intro h
    have ua := (native_greatest_strict_rowOne_pred hR).2 u hu h
    rcases ua.eq_or_lt with rfl|lt
    · exact .inr rfl
    · have ⟨e,_⟩ := past_top hR (z := anchor) lt le_rfl le_self_add
      exact .inl (e.1 (rows1_between' hR lt.le (le_self_add.trans le_self_add) h))
  · rintro (h|rfl)
    · obtain ⟨j,hj,rfl⟩ := h
      exact rows1_trans' hR ((blockData_eps_omega hR).chain_omega hR hj) (native_extra_successor hR)
    · exact native_extra_successor hR

theorem native_epsilon_reaches_evaluated_chain (hR : presents (· ≤ 2) false R) :
    R 1 bigE (LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation.value
      LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation.coreOps
      LogicUnity.CrossRepo.Wilken2021W50CriticalKappa.correctedSample) := by
  rw [LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation.corrected_chain_value]
  rw [mul_add_one]
  have h : oldRoot bigE := ⟨1,le_rfl,by simp⟩
  exact (native_rowOne_predecessors_exact hR
    (show bigE<roof+1 from ((Ordinal.le_mul_left _ omega0_pos).trans le_self_add).trans_lt (lt_add_one _))).2 (.inl h)

end
end LogicUnity.CrossRepo.Wilken2021W58NativeExtraSuccessor

open LogicUnity.CrossRepo.Wilken2021W58NativeExtraSuccessor
#print axioms finite_fixed_transport
#print axioms native_extra_successor
#print axioms native_greatest_strict_rowOne_pred
#print axioms native_corrected_exact
#print axioms native_rowOne_predecessors_exact
#print axioms native_epsilon_reaches_evaluated_chain
