import LogicUnity.CrossRepo.DotCrossRootMJunkUnion
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawFrozenSuffixCopy RawIsolatedProduct
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open DotCrossRootJunkWord
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open scoped Ordinal
open Tm
private abbrev O := Ordinal.{0}

/-- Prefer the verified compressed input, so a huge padded tape is
not first subjected to the older search. Fall back to the original
program if the compact input has no answer at this fuel. -/
def eraseFirstName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if erasureCheck P then (unionName fuel (eraseJunk P)).orElse fun _=>unionName fuel P
  else unionName fuel P

theorem eraseFirstName_sound {fuel : ℕ} {P : Pat} {i : CutAddr}
    (r : eraseFirstName fuel P=some i) : Names P i := by
  unfold eraseFirstName at r
  split at r
  next check=>
    rcases orElse_cases r with r|r
    · obtain ⟨v,x,rk,d⟩ := unionName_sound r
      have eq := (erasureCheck_sound check).2 x
      obtain ⟨Q,f,vq,sq,hq,p⟩ := (erasureCheck_iff_image P).mp check
      have vp : Valid P := p.symm ▸ padMap_valid hq vq
      exact ⟨vp,x,eq.mpr rk,d⟩
    · exact unionName_sound r
  next=>exact unionName_sound r

theorem eraseFirstName_halts {P : Pat} (h : PaddedUnionInput P) :
    ∃ N,∀ f,N≤f→(eraseFirstName f P).isSome=true := by
  rcases h with h|⟨e,h⟩
  · obtain ⟨N,d⟩ := unionName_halts h
    refine ⟨N,fun f hf=>?_⟩
    have q := d f hf
    unfold eraseFirstName
    split
    · cases k : unionName f (eraseJunk P) <;> simp [k,q]
    · exact q
  · obtain ⟨N,d⟩ := unionName_halts h
    refine ⟨N,fun f hf=>?_⟩
    have q := d f hf
    unfold eraseFirstName
    rw [if_pos e]
    cases k : unionName f (eraseJunk P) <;> simp [k] at q ⊢

theorem eraseFirstName_cmp {P Q : Pat} {fuel fuel' : ℕ} {i j : CutAddr} {x y : O}
    (H : eraseFirstName fuel P=some i) (J : eraseFirstName fuel' Q=some j)
    (R : HasRankRaw P x) (S : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,_,r,d⟩:=eraseFirstName_sound H
  obtain ⟨_,_,s,e⟩:=eraseFirstName_sound J
  rw [hasRankRaw_unique R r,hasRankRaw_unique S s]
  exact cmpE_spec epsilon_jump d e

def junkDemoChild : Pat := base++[nodeRow 0 3,nodeRow 0 4]
theorem junkDemo_child : childOf junkDemo=some junkDemoChild := by decide
theorem junkDemoChild_valid : Valid junkDemoChild := valid_iff_syntax.mpr (by decide)
theorem junkDemoChild_clear : Clear junkDemoChild := (noMOK_iff _ junkDemoChild_valid).mp (by decide)

theorem junkDemo_union : UnionInput junkDemo :=
  .back (.clear junkDemoChild_valid junkDemoChild_clear) junkDemo_valid (childOf_iff.mp junkDemo_child)

theorem junkDemo_padded_union (n : ℕ) : PaddedUnionInput (padFrom (gapDemo n) 1 junkDemo) :=
  paddedUnion_on_image (gapDemo_padMap n) junkDemo_valid junkDemo_NodeHigh junkDemo_union

/-- Every amount of actual M-bearing junk now has accepted names
from the raw tape, with correctness on all successful fuels. -/
theorem junkDemo_padded_names (n : ℕ) :
    ∃ N,∀ fuel,N≤fuel→(eraseFirstName fuel (padFrom (gapDemo n) 1 junkDemo)).isSome=true :=
  eraseFirstName_halts (junkDemo_padded_union n)

theorem junkDemo_fast_first (n fuel : ℕ) {i : CutAddr} (h : unionName fuel junkDemo=some i) :
    eraseFirstName fuel (padFrom (gapDemo n) 1 junkDemo)=some i := by
  simp [eraseFirstName,junkDemo_reader n,junkDemo_erase n,h]

#print axioms eraseFirstName_sound
#print axioms eraseFirstName_halts
#print axioms eraseFirstName_cmp
#print axioms junkDemo_padded_names
#print axioms junkDemo_fast_first
end LogicUnity.CrossRepo.DotCrossRootMJunk
