import LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTail
import LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedReadExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 2000000

def both₉ := interior₈++[nodeRow 0 9]
def both₁₀ := both₉++[nodeRow 5 10]
def both₁₁ := both₁₀++[nodeRow 8 11]
def bothOld := both₁₁++[nodeRow 0 12]
def bothCall : R := ([5,8,10,12,13,14],2)
def bothLive (x : ℕ) : ℕ := if x≤2 then x else if x=3 then 5 else if x=4 then 8 else 10

private theorem both_old_live {x : ℕ}
    (m : Worlds.beforeSecondNames [5,4,3] bothOld bothCall x) (low : x < Worlds.secondInput bothCall) :
    x≤5 := by
  rcases m with a|b|⟨t,mt,mx⟩
  · omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    omega
  · have e : spanRows bothOld bothCall=[nodeRow 5 10,nodeRow 8 11] := by decide
    rw [e] at mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
    change x<8 at low
    rcases mt with rfl|rfl
    · change x∈[0,1,2,5,10,11] at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      omega
    · change x∈[0,1,2,8,11,12] at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      omega

private theorem both_live_placement : Worlds.InteriorLive [5,4,3] bothOld bothCall bothLive := by
  refine ⟨?_,by decide,?_,?_,?_⟩
  · intro x l;unfold bothLive;rw [if_pos l]
  · intro x m l
    have z := both_old_live m l
    change bothLive x<12
    unfold bothLive
    split_ifs <;> omega
  · intro x y hx hy l xy
    have left := both_old_live hx (xy.trans l)
    have right := both_old_live hy l
    unfold bothLive
    split_ifs <;> omega
  · intro t mt x mx low
    have z := both_old_live (.inr (.inr ⟨t,mt,mx⟩)) low
    rcases show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · have e : spanRows bothOld bothCall=[nodeRow 5 10,nodeRow 8 11] := by decide
      rw [e] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      rcases mt with rfl|rfl <;> contradiction
    · have e : spanRows bothOld bothCall=[nodeRow 5 10,nodeRow 8 11] := by decide
      rw [e] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      rcases mt with rfl|rfl <;> contradiction
    · decide

private theorem both_donor : Unbounded.Real [10,9,8,7,6,5,4,3] bothOld := by
  have b : Unbounded.Tape base := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have b0 : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc b.1).mp ⟨_,.zero (by decide)⟩⟩
  have u9 : Unbounded.Real [9,8,7,6,5,4,3] both₉ := (Worlds.append_rootSlots b b0 7).2
  have v10 : Unbounded.Tape both₁₀ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v11 : Unbounded.Tape both₁₁ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v12 : Unbounded.Tape bothOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u10 : Unbounded.Real [10,9,8,7,6,5,4,3] both₁₀ :=
    Worlds.Real.cons Unbounded.policy u9 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v10
  have u11 : Unbounded.Real [10,9,8,7,6,5,4,3] both₁₁ :=
    Worlds.Real.extend Unbounded.policy u10
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v11
  exact Worlds.Real.extend Unbounded.policy u11
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v12

private theorem both_active_context : Unbounded.Real [12,10,8,5] bothOld := by
  have v : Unbounded.Tape interiorContext := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have earlier : Unbounded.Real [8,5] interior₈ :=
    interior_receiving.tail.tail.tail.tail.restrictRight v.1 (clean_stable v.1 v.2)
      (by decide) (by decide) (by decide)
  have v9 : Unbounded.Tape both₉ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v10 : Unbounded.Tape both₁₀ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v11 : Unbounded.Tape both₁₁ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v12 : Unbounded.Tape bothOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u9 : Unbounded.Real [8,5] both₉ := Worlds.Real.extend Unbounded.policy earlier
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v9
  have u10 : Unbounded.Real [10,8,5] both₁₀ := Worlds.Real.cons Unbounded.policy u9
    (by decide) (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v10
  have u11 : Unbounded.Real [10,8,5] both₁₁ := Worlds.Real.extend Unbounded.policy u10
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v11
  exact Worlds.Real.cons Unbounded.policy u11 (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v12

/-- The real active context has only four saves. The
rank theorem supplies two interstitial and one newest
temporary slot without changing a physical write. -/
theorem park_both_dormant_regions_in_literally_fresh_call :
    History.needsTarget [10,9,8,7,6,5,4,3] bothOld bothCall ∧
    Worlds.interiorParking [9] [7,6] bothOld bothCall bothLive 6=12 ∧
    Worlds.interiorParking [9] [7,6] bothOld bothCall bothLive 7=13 ∧
    Worlds.interiorParking [9] [7,6] bothOld bothCall bothLive 9=15 ∧
    Ranked (bothOld++[bothCall]) ∧
    M (bothOld++[bothCall])=some (bothOld++[nodeRow 10 13,nodeRow 12 14]) := by
  have w : Unbounded.Tape bothOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have t : Unbounded.Tape (bothOld++[bothCall]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have result := Worlds.Real.park_interior_and_tail_self_read
    (Top:=[9]) (Mid:=[7,6]) (Λ:=[5,4,3]) (W:=bothOld) (q:=bothCall) (ψ:=bothLive)
    both_donor both_active_context (by unfold Tight OnRows;decide) w t (by decide)
    (by decide) (by decide) (fits_of_copy t.1 (by decide) (by decide))
    both_live_placement (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨nodeRow 8 11,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,result.1,result.2⟩

#print axioms park_both_dormant_regions_in_literally_fresh_call
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
