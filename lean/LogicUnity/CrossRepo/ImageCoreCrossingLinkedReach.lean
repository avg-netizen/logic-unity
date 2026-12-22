import LogicUnity.CrossRepo.ImageCoreCrossingRenewing
import LogicUnity.CrossRepo.ImageCoreCofinalLiftDenseRoof

/-!
# Two overlapping pairs of rows enforce a limit of zeta steps
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

/-- The right endpoint b can lower the first pair of triples while
keeping any given finite lower support fixed. -/
theorem renewing_of_reach (h : Fact [a,b,x] 1) (w : Fact [x,y,z] 1)
    (l : z < c) (u : Reach b c) (d₀ : ¬Sparse b) : Renewing a b := by
  obtain ⟨ab,bx⟩ := triple_shape h
  obtain ⟨xy,yz⟩ := triple_shape w
  refine ⟨ab,fun t i => ?_⟩
  obtain ⟨q,j,k,m⟩ := not_sparse_later d₀ (max_lt ab i)
  obtain ⟨aq,tq⟩ := max_lt_iff.mp j
  have yc := yz.trans l
  have xc := xy.trans yc
  have bc := bx.trans xc
  let F : Finset Ω := {t,a,b,x,y,z}
  have low : ∀ r ∈ F, r < c := by simp [F,i.trans bc,ab.trans bc,bc,xc,yc,l]
  obtain ⟨f,s,r⟩ := (m.reach.trans u).2 _ low
  have e := s.2.1 a (by simp [F]) aq
  have j := s.2.1 t (by simp [F]) tq
  refine ⟨f b,f x,f y,f z,j.symm.trans_lt (s.1 _ (by simp [F]) _ (by simp [F]) i),
    (r _ (by simp [F])).trans k,?_,s.2.2 [x,y,z] 1 (by simp [F]) w⟩
  simpa only [List.map_cons,List.map_nil,e] using s.2.2 [a,b,x] 1 (by simp [F]) h

/-- Eight labels suffice. The last row only needs one unused
interior point to ensure a cofinal set of predecessors of b. -/
def LinkedReach (a b : Ω) :=
  ∃ x y z c d e, Fact [a,b,x] 1 ∧ Fact [x,y,z] 1 ∧ z < c ∧
    Fact [b,c,e] 1 ∧ c < d ∧ d < e

theorem LinkedReach.renewing (k : LinkedReach a b) : Renewing a b := by
  obtain ⟨x,y,z,c,d,e,h,w,l,o,i,j⟩ := k
  exact renewing_of_reach h w l (show Pin b c from ⟨_,o⟩).reach
    (fun t => (t.triple_covBy o).2 i j)

include reg in
theorem LinkedReach.support (k : LinkedReach a b) :
    ∃ H, (∀ t ∈ H, a ≤ t) ∧ FullForces reg zetaOmega a H := by
  obtain ⟨x,y,z,c,d,e,h,w,l,o,i,j⟩ := k
  obtain ⟨ab,bx⟩ := triple_shape h
  obtain ⟨xy,yz⟩ := triple_shape w
  have ax := ab.trans bx
  have ay := ax.trans xy
  have az := ay.trans yz
  have ac := az.trans l
  have ad := ac.trans i
  let G : Finset Ω := {a,b,x,y,z,c,d,e}
  refine ⟨G,by simp [G,ab.le,ax.le,ay.le,az.le,ac.le,ad.le,(ad.trans j).le],by simp [G],?_⟩
  intro f s
  have m : LinkedReach (f a) (f b) :=
    ⟨f x,f y,f z,f c,f d,f e,s.2.2 [a,b,x] 1 (by simp [G]) h,
     s.2.2 [x,y,z] 1 (by simp [G]) w,s.1 _ (by simp [G]) _ (by simp [G]) l,
     s.2.2 [b,c,e] 1 (by simp [G]) o,s.1 _ (by simp [G]) _ (by simp [G]) i,
     s.1 _ (by simp [G]) _ (by simp [G]) j⟩
  exact m.renewing.depth reg

#print axioms renewing_of_reach
#print axioms LinkedReach.renewing
#print axioms LinkedReach.support

end LogicUnity.CrossRepo.ImageCoreCofinalLift
