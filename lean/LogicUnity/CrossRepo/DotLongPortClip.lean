import LogicUnity.CrossRepo.DotLongPortCopy

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem chain_pair_parent {P : Pat} (vp : Valid P) (lo : ℕ) :
    ∀ f a, a≤P.length → ∀ {x v}, x∈chainXs P lo f a →
      v∈chainXs P lo f a → x<v → x≤predecessor P v
  | 0,a,_,x,v,hx,hv,hlt => by
    simp [chainXs] at hx hv
    omega
  | f+1,a,bound,x,v,hx,hv,hlt => by
    by_cases b : lo<a
    · simp only [chainXs,b,if_pos,List.mem_cons] at hx hv
      have p := predecessor_lt vp (by omega : 0<a) bound
      have h := chain_desc vp lo f (predecessor P a) (by omega)
      change x = a ∨ x ∈ chainXs P lo f (predecessor P a) at hx
      change v = a ∨ v ∈ chainXs P lo f (predecessor P a) at hv
      rcases hv with rfl|vt
      · rcases hx with e|xt
        · omega
        · exact h.2 _ xt
      · rcases hx with e|xt
        · have less := h.2 _ vt
          omega
        · exact chain_pair_parent vp lo f (predecessor P a) (by omega) xt vt hlt
    · simp [chainXs,b] at hx hv
      omega

theorem inserted_chain_mem {P : Pat} {lo hi x : ℕ}
    (h : x∈inserted P lo hi) : x∈chainXs P lo hi hi :=
  ((List.dropLast_sublist _).trans (List.drop_sublist ..)).subset h

theorem inserted_pair_parent {P : Pat} (vp : Valid P) {lo hi x v : ℕ}
    (bound : hi≤P.length)
    (hx : x∈inserted P lo hi) (hv : v∈inserted P lo hi) (lt : x<v) :
    x≤predecessor P v :=
  chain_pair_parent vp lo hi hi bound (inserted_chain_mem hx) (inserted_chain_mem hv) lt

theorem inserted_below_parent {P : Pat} (vp : Valid P) {lo hi x : ℕ}
    (bound : hi≤P.length) (hx : x∈inserted P lo hi) :
    x≤predecessor P hi := by
  have lt := (inserted_desc vp bound).2 x hx |>.2
  have mem : hi ∈ chainXs P lo hi hi := by
    cases hi with
    | zero => simp [chainXs]
    | succ hi => by_cases b : lo<hi+1 <;> simp [chainXs,b]
  exact chain_pair_parent vp lo hi hi bound (inserted_chain_mem hx) mem lt

theorem active_of_member {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    {x : ℕ} (mem : x∈r.1) (le : x≤ i) : x∈r.1.dropLast := by
  have eq := row_split_last row
  rw [eq] at mem ⊢
  rw [List.dropLast_append_of_ne_nil (by simp : [i,i+1] ≠ [])]
  simp only [List.dropLast_cons_cons,List.dropLast_singleton,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at mem ⊢
  rcases mem with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  · omega

theorem core_old_or_inserted {r : Row×ℕ} {T : Row} {x : ℕ}
    (h : x∈completedCore r T) : x∈r.1 ∨ x∈T := by
  simp only [completedCore,List.mem_append] at h
  rcases h with (h|h)|h
  · exact Or.inl ((List.take_sublist ..).subset h)
  · exact Or.inr h
  · exact Or.inl (((List.dropLast_sublist _).trans (List.drop_sublist ..)).subset h)

theorem block_old_or_inserted {r q : Row×ℕ} {i : ℕ} {T : Row}
    (row : RowAt i r) (hr : q∈compBlock r i T) {x : ℕ}
    (hx : x∈q.1.dropLast) (le : x≤ i) :
    x∈r.1.dropLast ∨ x∈T := by
  have m : x∈q.1 := (List.dropLast_sublist _).subset hx
  unfold compBlock at hr
  rcases List.mem_append.mp hr with even|odd
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp even
    rw [←e] at m
    rcases List.mem_append.mp m with core|ran
    · rcases core_old_or_inserted core with old|ins
      · exact Or.inl (active_of_member row old le)
      · exact Or.inr ((List.take_sublist ..).subset ins)
    · have b := List.mem_range'.mp ran
      omega
  · obtain rfl := List.mem_singleton.mp odd
    rcases List.mem_append.mp m with core|ran
    · rcases core_old_or_inserted core with old|ins
      · exact Or.inl (active_of_member row old le)
      · exact Or.inr ins
    · have b := List.mem_range'.mp ran
      omega

theorem gap_disjoint {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) {x : ℕ} (hx : x∈r.1.dropLast) :
    x≤gapLo r ∨ gapHi r≤x := by
  have eq := List.take_append_drop r.2 r.1
  have ne : r.1.drop r.2 ≠ [] := by
    have spec := suitable_size row suit
    intro e
    have l := congrArg List.length e
    simp only [List.length_drop,List.length_nil] at l
    omega
  have hs : x∈r.1.take r.2 ++ (r.1.drop r.2).dropLast := by
    rw [←List.dropLast_append_of_ne_nil ne,eq]
    exact hx
  rcases List.mem_append.mp hs with pre|post
  · exact Or.inl ((gap_bounds row suit).2.2.1 _ pre)
  · exact Or.inr ((gap_bounds row suit).2.2.2 _ post).1

theorem gapHi_active {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) : gapHi r∈r.1.dropLast := by
  have spec := suitable_size row suit
  have b : r.2<r.1.length := by omega
  apply active_of_member row _ (le_of_lt (gap_bounds row suit).2.1)
  rw [gapHi,List.getD_eq_getElem _ _ b]
  exact List.getElem_mem _

/-- For the newly constructed completion rows, all old-coordinate
interior exposure was already below a prior exposure, except at the
lowest inserted point where the parent chain crosses the old top. -/
theorem block_exposure_clip {P : Pat} (vp : Valid P)
    {i : ℕ} {r q : Row×ℕ} (row : RowAt i r) (hr : r∈P)
    (ib : i≤P.length) (suit : suitable r.1=true)
    {T : Row} (hT : ∀ z∈T,z∈inserted P (gapLo r) (gapHi r))
    (hq : q∈compBlock r i T)
    {x v : ℕ} (hx : x∈q.1.dropLast) (hv : v∈q.1.dropLast)
    (low : predecessor P v<x) (lt : x<v) (old : v≤ i) :
    (∃ y, x≤y ∧ y<v ∧ Seen P y v) ∨
      (v∈inserted P (gapLo r) (gapHi r) ∧
        x≤gapLo r ∧ predecessor P v<gapLo r ∧
        ∀ z∈inserted P (gapLo r) (gapHi r), v≤z) := by
  have hi : gapHi r≤P.length := (gap_bounds row suit).2.1.le.trans ib
  rcases block_old_or_inserted row hq hx (lt.le.trans old) with hx0|hx1
  · rcases block_old_or_inserted row hq hv old with hv0|hv1
    · exact Or.inl ⟨x,le_rfl,lt,r,hr,hx0,hv0⟩
    · have hvI := hT v hv1
      have vb := (inserted_desc vp hi).2 v hvI
      have xb := gap_disjoint row suit hx0
      have xlo : x≤gapLo r := by omega
      right
      refine ⟨hvI,xlo,by omega,?_⟩
      intro z hz
      by_contra! zv
      have pl := inserted_pair_parent vp hi hz hvI zv
      have zb := (inserted_desc vp hi).2 z hz
      omega
  · have hxI := hT x hx1
    rcases block_old_or_inserted row hq hv old with hv0|hv1
    · have xb := (inserted_desc vp hi).2 x hxI
      have vb := gap_disjoint row suit hv0
      have hvlo : gapHi r≤v := by omega
      by_cases eq : gapHi r=v
      · have p := inserted_below_parent vp hi hxI
        rw [eq] at p
        omega
      · exact Or.inl ⟨gapHi r,xb.2.le,by omega,r,hr,gapHi_active row suit,hv0⟩
    · have p := inserted_pair_parent vp hi hxI (hT v hv1) lt
      omega

#print axioms chain_pair_parent
#print axioms block_exposure_clip
end LogicUnity.CrossRepo.DotLongPortExposure
