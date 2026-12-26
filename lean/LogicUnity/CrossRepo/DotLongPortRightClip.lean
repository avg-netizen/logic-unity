import LogicUnity.CrossRepo.DotLongPortRightCopy
import LogicUnity.CrossRepo.DotLongPortClip

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem right_core {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (T w : Row) (ne : w≠[]) :
    ((completedCore r T ++ w).drop (r.2+T.length)).dropLast =
      (r.1.drop r.2).dropLast ++ w.dropLast := by
  have len : (r.1.take r.2++T).length=r.2+T.length := by
    simp only [List.length_append,List.length_take]
    have fit := row.step_fits
    omega
  rw [show completedCore r T++w=(r.1.take r.2++T)++
      ((r.1.drop r.2).dropLast++w) by simp [completedCore,List.append_assoc]]
  rw [←len,List.drop_append_of_le_length le_rfl,List.drop_length]
  simp only [List.nil_append]
  exact List.dropLast_append_of_ne_nil ne

theorem right_block_old {i : ℕ} {r q : Row×ℕ} (row : RowAt i r)
    {T : Row} (hq : q∈compBlock r i T)
    {v : ℕ} (hv : RightName q v) (old : v≤ i) : RightName r v := by
  unfold compBlock at hq
  rcases List.mem_append.mp hq with even|odd
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp even
    have kT : k<T.length := List.mem_range.mp hk
    rw [←e] at hv
    unfold RightName at hv
    change v∈((completedCore r (T.take (k+1))++List.range' (i+1) (k+1)).drop
      (r.2+k+1)).dropLast at hv
    have tn : (T.take (k+1)).length=k+1 := by simp [List.length_take]; omega
    have ee : r.2+k+1=r.2+(T.take (k+1)).length := by omega
    rw [ee,right_core row _ _ (by simp)] at hv
    rcases List.mem_append.mp hv with orig|added
    · exact orig
    · have ran := List.mem_range'.mp ((List.dropLast_sublist _).subset added)
      omega
  · obtain rfl := List.mem_singleton.mp odd
    unfold RightName at hv
    change v∈((completedCore r T++List.range' (i+1) (T.length+1)).drop
      (r.2+T.length)).dropLast at hv
    rw [right_core row _ _ (by simp)] at hv
    rcases List.mem_append.mp hv with orig|added
    · exact orig
    · have ran := List.mem_range'.mp ((List.dropLast_sublist _).subset added)
      omega

theorem right_ge_gapHi {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) {v : ℕ} (h : RightName r v) :
    gapHi r≤v := (gap_bounds row suit).2.2.2 v h |>.1

/-- The new clipped point in block_exposure_clip is strictly on the left.
A right-half old receiver cannot gain a higher exposed interior name
in any full completion row, including intermediate even rows. -/
theorem block_right_exposure {P : Pat} (vp : Valid P)
    {i : ℕ} {r q : Row×ℕ} (row : RowAt i r) (hr : r∈P)
    (ib : i≤P.length) (suit : suitable r.1=true)
    {T : Row} (hT : ∀ z∈T,z∈inserted P (gapLo r) (gapHi r))
    (hq : q∈compBlock r i T)
    {x v : ℕ} (hx : x∈q.1.dropLast) (hv : RightName q v)
    (low : predecessor P v<x) (lt : x<v) (old : v≤ i) :
    ∃ y, x≤y ∧ y<v ∧ RightSeen P y v := by
  have hi : gapHi r≤P.length := (gap_bounds row suit).2.1.le.trans ib
  have hv0 := right_block_old row hq hv old
  rcases block_old_or_inserted row hq hx (lt.le.trans old) with hx0|hx1
  · exact ⟨x,le_rfl,lt,r,hr,hx0,hv0⟩
  · have hxI := hT x hx1
    have xb := (inserted_desc vp hi).2 x hxI
    have vb := right_ge_gapHi row suit hv0
    by_cases eq : gapHi r=v
    · have p := inserted_below_parent vp hi hxI
      rw [eq] at p
      omega
    · exact ⟨gapHi r,xb.2.le,by omega,r,hr,gapHi_active row suit,hv0⟩

#print axioms right_block_old
#print axioms block_right_exposure
end LogicUnity.CrossRepo.DotLongPortExposure
