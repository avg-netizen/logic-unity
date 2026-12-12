import LogicUnity.CrossRepo.WidePackedChildStep
import LogicUnity.CrossRepo.WideFourthEndpoints

/-! The child case is executed on every actual endpoint
selected by the original minimum final sibling choice. -/
namespace LogicUnity.CrossRepo.WideActualChildStep

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideFourthEndpoints WidePackedX WidePackedChildStep
open LogicUnity.CrossRepo.WideCoreDeletion WidePacketWord
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideArchiveTailKind (lastChoice)

theorem actual_fourth_child_step (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ)
    (y : Choices (2^(j+1)-1)) (z t : ℕ) (w : Choices (2^(t+1)-1))
    (a b : ℕ) (minimal : lastChoice (2^(l+1)) x=0) :
    let Q := fourthCold m l x j y z t w
    let k := 2^(m+1)-2
    ∃ (V : ColdWord Q k 2) (S : Opened V) (ws : List ℕ),
      V.packed.word=ws++[1] ∧ S.packed.word=V.packed.word ∧
      E Q (a+1)=some S.pattern ∧ case S.pattern=.limit ∧
      E S.pattern (b+1)=some ((S.older++[core S.packed.head.p S.packed.head.q V.u V.v S.owner])++
        rows V.u V.v S.owner k (S.owner+1) (ws++List.replicate (2^(b+1)) 0)) ∧
      archiveWeight (ws++List.replicate (2^(b+1)) 0)<archiveWeight V.packed.word := by
  obtain ⟨V,_,⟨ws,tail⟩,_⟩ := fourthCold_word m l x j y z t w
  obtain ⟨S,word,move⟩ := ColdWord.outer_E V a
  have last : V.packed.word=ws++[1] := by simpa [minimal] using tail
  have child : S.packed.word=ws++[0+1] := word.trans last
  obtain ⟨kind,e,less⟩ := S.child_E ws 0 b child
  exact ⟨V,S,ws,last,word,move,kind,e,word ▸ less⟩

end LogicUnity.CrossRepo.WideActualChildStep

#print axioms LogicUnity.CrossRepo.WideActualChildStep.actual_fourth_child_step
