import LogicUnity.CrossRepo.WideSeedNumeric

/-! The remaining bare ranks in the exact seed formula
really are the certified older-head rereads. -/
namespace LogicUnity.CrossRepo.WideSeedHeadExit

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideFourthEndpoints WideFourthBare WidePacketMacro WideSeedNumeric
open LogicUnity.CrossRepo.RawNumericLeaves RawMacroLeaves WideBareExit WideLastWarmClone WideWarmArchiveRun
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem fourthState_ready (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ)
    (y : Choices (2^(j+1)-1)) (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    (fourthState m l x j y z t w).Ready := by
  let V := Classical.choose (fourthCold_word_origin m l x j y z t w)
  obtain ⟨_,⟨ws,tail⟩,band,x⟩ := Classical.choose_spec (fourthCold_word_origin m l x j y z t w)
  refine ⟨band,?_,x⟩
  change V.packed.word≠[]
  intro e
  change V.packed.word=ws++[_] at tail
  rw [e] at tail
  have len := congrArg List.length tail
  simp at len

theorem stateAt_ready (i : Args) : (stateAt i).Ready := by
  rcases i with ⟨m,l,x,j,y,z,t,w⟩
  exact fourthState_ready m l x j y z t w

theorem all_bare_have_archive (a : AllLeaves) : Nonempty (ArchiveHead a.2.1 (2^(a.1.1+1)-2)) := by
  rcases a with ⟨i,⟨P,R,path,exit⟩⟩
  exact archive_head_at_exit (width_even i.1) (ready_before (width_even i.1) path (stateAt_ready i)) exit

noncomputable def bareArchive (a : AllLeaves) : ArchiveHead a.2.1 (2^(a.1.1+1)-2) :=
  Classical.choice (all_bare_have_archive a)

theorem all_bare_have_warm_head (a : AllLeaves) : Nonempty (WarmHeadExit a.2.1 (2^(a.1.1+1)-2)) :=
  ⟨(bareArchive a).oneWarm⟩

noncomputable def bareWarmHead (a : AllLeaves) : WarmHeadExit a.2.1 (2^(a.1.1+1)-2) :=
  (bareArchive a).oneWarm

theorem all_bare_have_head (a : AllLeaves) : Nonempty (HeadExit a.2.1) :=
  ⟨(bareWarmHead a).head⟩

noncomputable def bareHead (a : AllLeaves) : HeadExit a.2.1 := (bareWarmHead a).head

theorem seed_exact_after_rereads {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔ (∀ a : AllLeaves,Ranked (bareHead a).read) ∧
      α=⨆ a : AllLeaves,value (bareHead a).read := by
  rw [seed_rank_iff_exact_bare]
  have equiv (a : AllLeaves) : Ranked a.2.1 ↔ Ranked (bareHead a).read :=
    ⟨fun ⟨b,r⟩=>⟨b,(bareHead a).rank_iff.mp r⟩,fun ⟨b,r⟩=>⟨b,(bareHead a).rank_iff.mpr r⟩⟩
  have eqVal (a : AllLeaves) (r : Ranked a.2.1) : value a.2.1=value (bareHead a).read :=
    (value_eq ((bareHead a).rank_iff.mp (value_rank r))).symm
  constructor
  · rintro ⟨all,e⟩
    refine ⟨fun a=>(equiv a).mp (all a),e.trans ?_⟩
    exact congrArg (fun f : AllLeaves → Ordinal.{0}=>⨆ a,f a) (funext fun a=>eqVal a (all a))
  · rintro ⟨all,e⟩
    have h (a : AllLeaves) := (equiv a).mpr (all a)
    refine ⟨h,e.trans ?_⟩
    exact congrArg (fun f : AllLeaves → Ordinal.{0}=>⨆ a,f a) (funext fun a=>(eqVal a (h a)).symm)

end LogicUnity.CrossRepo.WideSeedHeadExit

#print axioms LogicUnity.CrossRepo.WideSeedHeadExit.all_bare_have_head
#print axioms LogicUnity.CrossRepo.WideSeedHeadExit.seed_exact_after_rereads
