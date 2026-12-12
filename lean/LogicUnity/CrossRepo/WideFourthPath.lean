import LogicUnity.CrossRepo.WideSeedNumeric
import LogicUnity.CrossRepo.RawLiteralReach

/-! Every nested choice in the fourth cold fan gives an
actual call path, independently of a rank assignment. -/
namespace LogicUnity.CrossRepo.WideFourthPath

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNextLimit WideNextFrame WideSiblingDrain WideLimitPair
open LogicUnity.CrossRepo.WideWarmNormalize WideXEndpoints WideXDrain
open LogicUnity.CrossRepo.WideFourthEndpoints WideFourthBare WideSeedNumeric
open LogicUnity.CrossRepo.WideMixedLimit WideWarmExit WideWarmSweep WideWindowX WideXSup
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.RawLiteralReach

theorem sibling_path :
    ∀ k (F : WideSiblingDrain.Frame k) (x : Choices k),Reaches F.pattern (drain k F x).pattern
  | 0,F,_ => .refl _
  | k+1,F,x => (Reaches.openAt F.is_limit (F.next_E (x.1+1))).trans
      (sibling_path k (F.next (x.1+1)) x.2)

theorem x_path {u v : ℕ} :
    ∀ k (F : XFrame u v k) (x : Choices k),Reaches F.pattern (xDrain k F x).pattern
  | 0,F,_ => .refl _
  | k+1,F,x => by
    obtain ⟨Q,e,r⟩ := F.E_then_M x.1
    exact ((Reaches.openAt F.is_limit e).trans (replay_reaches r)).trans
      (x_path k (F.next x.1) x.2)

theorem next_path (m : ℕ) : Reaches seed (nextLimit m) := by
  obtain ⟨P,e,run,_⟩ := nextLimit_spec m
  exact (Reaches.openAt WideCompletionWord.candidate_is_limit e).trans (replay_reaches run)

theorem drained_path (m l : ℕ) (x : Choices (2^(l+1))) :
    Reaches (nextLimit m) (drained m l x) := by
  let F := nextFrame m
  have shape : nextLimit m=paired (F.older++F.window) F.owner F.childAt :=
    (Classical.choose_spec (nextLimit_frame m)).1
  have addr : (F.older++F.window).length+1=F.childAt := by
    have := F.owner_at
    have := F.window_at
    simp only [List.length_append]
    omega
  have e : E (nextLimit m) (l+1)=some (F.withCount (2^(l+1))).pattern := by
    rw [shape]
    exact WideLimitPair.first_E _ _ _ _ addr F.window_nonempty
      (by have := F.owner_large; have := F.window_nonempty; omega)
  exact (Reaches.openAt (Classical.choose_spec (nextLimit_spec m)).2.2 e).trans
    (sibling_path _ (F.withCount _) x)

theorem cold_path (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    Reaches seed (coldNext m l x j y) := by
  obtain ⟨run,lim,⟨K⟩⟩ := mixedNext_spec m l x
  obtain ⟨Q,e,r⟩ := mixed_to_x K j
  have path := ((next_path m).trans (drained_path m l x)).trans (replay_reaches run)
  rw [coldNext_eq m l x j y K]
  exact ((path.trans (Reaches.openAt lim e)).trans (replay_reaches r)).trans (x_path _ _ y)

theorem fourth_path (i : Args) : Reaches seed (endpoint i) := by
  rcases i with ⟨m,l,x,j,y,z,t,w⟩
  change Reaches seed (fourthCold m l x j y z t w)
  obtain ⟨k,C,T,_,hist,baseOld,_,_,e,run,em⟩ := thirdMixed_spec m l x j y z
  have mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
    rw [thirdMixed,em]
    rfl
  have mid := ((cold_path m l x j y).trans (Reaches.openAt (coldNext_limit m l x j y) e)).trans
    (replay_reaches run)
  let F := frameOfWindow T.window hist T.older baseOld (2^(t+1)-1)
  rw [fourthCold,fourthCold_eq m l x j y z T hist baseOld mix t w]
  obtain ⟨A,exp,move⟩ := frame_open T.window hist T.older baseOld t
  have lim : case (thirdMixed m l x j y z)=.limit := by
    have ep : T.window.older<+:T.prefixRows := ⟨T.window.window,T.window.shape.symm⟩
    obtain ⟨D,eq⟩ := (baseOld.trans ep).trans (List.prefix_append T.prefixRows [firstRow C.u C.v T.a T.c])
    rw [mix]
    change case ((T.prefixRows++[firstRow C.u C.v T.a T.c])++[nodeRow T.c (T.c+1)])=.limit
    rw [←eq,case_node]
    have p := T.window.nonempty
    simp [show T.c≠0 by omega]
  rw [←mix] at exp
  exact (((mid.trans (Reaches.openAt lim exp)).trans (replay_reaches move)).trans (x_path _ F w))

end LogicUnity.CrossRepo.WideFourthPath
