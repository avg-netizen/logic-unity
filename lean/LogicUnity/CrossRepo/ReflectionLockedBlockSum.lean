import LogicUnity.CrossRepo.ReflectionLockedCompletion
import LogicUnity.CrossRepo.ReflectionBlockSum

/-! Ordered sums of locked active systems. The ordinary block sum
is reused when the local active languages have the pointer axiom
(for example when each component supports at most one step). -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

open LogicUnity.CrossRepo.ReflectionCompletion.BlockSum (World block point tag lt_iff point_lt
  block_tag point_tag Same)
variable {ι Ω : Type*} [LinearOrder ι] [LinearOrder Ω]

/-- Reuse the ordinary block-sum reflection proof; a locked gap
cannot acquire a point from a different block. -/
noncomputable def orderedSum
    (S : ι → LockedSys (Ω := Ω))
    (pointer : ∀ i (x0 x1 x2 a b c : Ω),
       (S i).Act [x0,x1,x2] 1 → (S i).Act [x0,x1,x2,a,b,c] 3 →
       (S i).Act [a,b,c] 1) :
    LockedSys (Ω := World ι Ω) := by
  let L (i : ι) : ReflectionCertificates.Sys Ω :=
    ⟨(S i).Act,(S i).reflect,pointer i⟩
  let T := ReflectionCompletion.BlockSum.system L
  refine ⟨⟨T.Fact,T.reflect⟩,?_⟩
  intro xs l fact size small lo hi hlo hhi
  change ReflectionCompletion.BlockSum.Fact L xs l at fact
  obtain ⟨i,all,localFact⟩ := fact
  have inLo := List.mem_of_getElem? hlo
  have inHi := List.mem_of_getElem? hhi
  have el := all _ inLo
  have eh := all _ inHi
  intro h
  obtain ⟨x,lx,xh⟩ := h
  have xBlock : block x = i := by
    rcases (lt_iff lo x).mp lx with earlier | same
    · rw [el] at earlier
      rcases (lt_iff x hi).mp xh with later | same
      · rw [eh] at later
        exact (lt_asymm earlier later).elim
      · exact same.1.trans eh
    · exact same.1.symm.trans el
  have left : (xs.map point)[l-1]? = some (point lo) := by
    simp [List.getElem?_map,hlo]
  have right : (xs.map point)[l]? = some (point hi) := by
    simp [List.getElem?_map,hhi]
  exact (S i).locked _ _ localFact (by simpa using size) small _ _ left right
    ⟨point x,point_lt (el.trans xBlock.symm) lx,point_lt (xBlock.trans eh.symm) xh⟩

/-- Empty space between domains is harmless; it contributes neither
active facts nor completion obligations. -/
def emptyLocked : LockedSys (Ω := Ω) where
  toSys := ⟨fun _ _ => False,fun _ _ _ bad => bad.elim⟩
  locked _ _ bad := bad.elim

theorem orderedSum_fact (S : ι → LockedSys (Ω := Ω)) (ptr)
    (i : ι) {xs : List Ω} {l : ℕ} (row : (S i).Act xs l) :
    (orderedSum S ptr).Act (xs.map (tag i)) l := by
  refine ⟨i,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact block_tag _ _
  · change (S i).Act ((xs.map (tag i)).map point) l
    simpa [List.map_map,Function.comp_def] using row

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.orderedSum
