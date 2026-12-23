import LogicUnity.CrossRepo.DotCrossRootMJunkReader
import LogicUnity.CrossRepo.DotCrossRootJunkUnionHalt
set_option maxHeartbeats 2200000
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

/-- Integrate the new decidable compression rule into the existing
union of raw-tape naming clauses. Try the existing program first,
so its domain cannot shrink. No unchecked normalization. -/
def paddedUnionName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (unionName fuel P).orElse fun _=>
    if erasureCheck P then unionName fuel (eraseJunk P) else none

def PaddedUnionInput (P : Pat) : Prop :=
  UnionInput P ∨ (erasureCheck P=true ∧ UnionInput (eraseJunk P))

theorem paddedUnionName_sound {fuel : ℕ} {P : Pat} {i : CutAddr}
    (r : paddedUnionName fuel P=some i) : Names P i := by
  unfold paddedUnionName at r
  rcases orElse_cases r with r|r
  · exact unionName_sound r
  · split at r
    next check=>
      obtain ⟨v,x,rk,d⟩ := unionName_sound r
      have eq := (erasureCheck_sound check).2 x
      obtain ⟨Q,f,vq,sq,hq,p⟩ := (erasureCheck_iff_image P).mp check
      have vp : Valid P := p.symm ▸ padMap_valid hq vq
      exact ⟨vp,x,eq.mpr rk,d⟩
    next=>contradiction

theorem paddedUnionName_halts {P : Pat} (h : PaddedUnionInput P) :
    ∃ N,∀ f,N≤f → (paddedUnionName f P).isSome=true := by
  rcases h with h|⟨e,h⟩
  · obtain ⟨N,d⟩ := unionName_halts h
    refine ⟨N,fun f hf=>?_⟩
    have q := d f hf
    unfold paddedUnionName
    cases k : unionName f P <;> simp [k] at q ⊢
  · obtain ⟨N,d⟩ := unionName_halts h
    refine ⟨N,fun f hf=>?_⟩
    have q := d f hf
    unfold paddedUnionName
    cases k : unionName f P <;> simp [k,e,q]

theorem paddedUnionName_cmp {P Q : Pat} {fuel fuel' : ℕ} {i j : CutAddr} {x y : O}
    (H : paddedUnionName fuel P=some i) (J : paddedUnionName fuel' Q=some j)
    (R : HasRankRaw P x) (S : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,_,r,d⟩:=paddedUnionName_sound H
  obtain ⟨_,_,s,e⟩:=paddedUnionName_sound J
  rw [hasRankRaw_unique R r,hasRankRaw_unique S s]
  exact cmpE_spec epsilon_jump d e

/-- In particular every padded image of a NodeHigh source already
belonging to UnionInput now has an exact accepted name, independent of
the amount and positions of the inert rows. -/
theorem paddedUnion_on_image {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P)
    (s : NodeHighPat P) (u : UnionInput P) : PaddedUnionInput (padFrom f 1 P) := by
  refine .inr ⟨erasureCheck_complete h v s,?_⟩
  rw [eraseJunk_padFrom h v (nodeHigh_noJunk s)]
  exact u

#print axioms paddedUnionName_sound
#print axioms paddedUnionName_halts
#print axioms paddedUnionName_cmp
#print axioms paddedUnion_on_image
end LogicUnity.CrossRepo.DotCrossRootMJunk
