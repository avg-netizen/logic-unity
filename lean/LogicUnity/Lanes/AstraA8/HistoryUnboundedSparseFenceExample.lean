import LogicUnity.Lanes.AstraA8.HistoryUnboundedSparseFence

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- The gap at 7 is not a supported name. The adjacent
actual images 3 and 4 leave no free strictly ordered
image for that original coordinate. -/
def squeezeFence (x : ℕ) :=
  if x≤2 then x else if x=5 then 3 else if x=9 then 4 else if 11≤x then x+2 else 0

private theorem squeeze_fence_move : SparseMove [5,9] 11 [] squeezeFence := by
  have visible {x : ℕ} (hx : Names [5,9] 11 [] x) : x≤2 ∨ x=5 ∨ x=9 ∨ 11≤x := by
    rcases hx with low|save|tail|⟨t,mt,_⟩
    · exact .inl low
    · rcases (by simpa using save : x=5 ∨ x=9) with rfl|rfl
      · exact .inr (.inl rfl)
      exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr tail))
    simp at mt
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x hx
    simp [squeezeFence,hx]
  · intro k
    simp [squeezeFence,show ¬11+k≤2 by omega,show 11+k≠5 by omega,show 11+k≠9 by omega,
      show 11≤11+k by omega]
    omega
  intro x y nx ny lt
  rcases visible nx with low|rfl|rfl|late <;> rcases visible ny with lo|rfl|rfl|high <;>
    unfold squeezeFence <;> split_ifs <;> omega

/-- A valid sparse test cannot even be extended by a
new *strict* slot at 7. The virtual cut at 4 still
exactly separates all its supported names. -/
theorem compressed_gap_has_a_named_fence :
    squeezeFence 7=0 ∧
    (¬∃ j, squeezeFence 5<j ∧ j<squeezeFence 9) ∧
    NamedFence [5,9] 11 [] squeezeFence 7 4 := by
  obtain ⟨j,f⟩ := squeeze_fence_move.namedFence (by decide : 7≤11)
  have lo : squeezeFence 5<j := (f.savedSplit 5 (by decide)).mp (by decide)
  have hi : j≤squeezeFence 9 :=
    Nat.le_of_not_gt ((f.savedSplit 9 (by decide)).not.mp (by decide))
  change 3<j at lo
  change j≤4 at hi
  have eq : j=4 := by omega
  exact ⟨rfl,by rintro ⟨k,a,b⟩;change 3<k at a;change k<4 at b;omega,eq ▸ f⟩

#print axioms compressed_gap_has_a_named_fence
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
