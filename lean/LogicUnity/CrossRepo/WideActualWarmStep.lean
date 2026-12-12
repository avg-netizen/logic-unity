import LogicUnity.CrossRepo.WidePackedWarmStep
import LogicUnity.CrossRepo.WideFourthEndpoints

/-! Verify the exact fourth-cold warm branch for all
nonminimum original final sibling choices. -/
namespace LogicUnity.CrossRepo.WideActualWarmStep

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideFourthEndpoints WidePackedX WidePackedChildStep WidePackedWarmStep
open LogicUnity.CrossRepo.WideWarmRun WideWarmExit WideRenewedBottom WideNormalizationTrace WidePacketWord
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideArchiveTailKind (lastChoice)

theorem actual_fourth_warm_step (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ)
    (y : Choices (2^(j+1)-1)) (z t : ℕ) (w : Choices (2^(t+1)-1))
    (a : ℕ) (larger : lastChoice (2^(l+1)) x≠0) :
    let Q := fourthCold m l x j y z t w
    let k := 2^(m+1)-2
    ∃ (V : ColdWord Q k 2) (S : Opened V) (C : HeadSite k) (T : Returned C) (ws : List ℕ),
      V.packed.word=ws++[0] ∧ E Q (a+1)=some S.pattern ∧
      T.newDepth=3 ∧ T.packing.word=ws ∧ archiveWeight T.packing.word<archiveWeight V.packed.word ∧
      Replay (7*2^m+4) S.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      case (mixedLimit T.prefixRows C.u C.v T.a T.c)=.limit := by
  obtain ⟨V,_,⟨ws,tail⟩,_⟩ := fourthCold_word m l x j y z t w
  obtain ⟨S,word,e⟩ := ColdWord.outer_E V a
  let r := 2^m-1
  have pos := Nat.two_pow_pos m
  have ev : 2^(m+1)-2=2*r := by dsimp only [r]; rw [pow_succ]; omega
  have exactLast : V.packed.word=ws++[0] := by simpa [larger] using tail
  obtain ⟨C,T,_,_,td,hw,less,run,lim,_,_,_,_⟩ :=
    Opened.warm_step S ws r ev (word.trans exactLast)
  have len : 7*r+2*2+7=7*2^m+4 := by dsimp only [r]; omega
  exact ⟨V,S,C,T,ws,exactLast,e,td,hw,word ▸ less,len ▸ run,lim⟩

end LogicUnity.CrossRepo.WideActualWarmStep

#print axioms LogicUnity.CrossRepo.WideActualWarmStep.actual_fourth_warm_step
