import LogicUnity.CrossRepo.ImageCoreCrossingActiveRay
import LogicUnity.CrossRepo.ImageCoreCrossingThreads

/-!
# There is a greatest countable cut and it is a positive core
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

structure GreatestCut (a : Ω) : Prop where
  small : (Set.Iio a).Countable
  cut : Cut a
  greatest : ∀ t : Ω, (Set.Iio t).Countable → Cut t → t ≤ a

include reg in
theorem greatestCut_exists : ∃ a : Ω, GreatestCut a := by
  obtain ⟨r,b,c,v⟩ := high_activeRay reg (Iio_botI_countable reg)
  obtain ⟨t,step,j,w⟩ := ImageCore.step reg c
  have d : ∀ x, Cut x → x < t → x ≤ r :=
    fun x k l => v.cut_le (j.mono (fun _ h => h.trans l)) k
  rcases cut_limit_or_last reg t (b.trans step) with u|⟨a,h⟩
  · obtain ⟨p,l,m,k⟩ := u {r} (by simpa)
    exact ((m _ (Finset.mem_singleton_self _)).not_ge (d _ k l)).elim
  exact ⟨a,j.mono (fun _ i => i.trans h.lt),h.cut,
    fun x g k => h.greatest x k ((v.cut_le g k).trans_lt step)⟩

theorem GreatestCut.unique (v : GreatestCut a) (w : GreatestCut b) : a = b :=
  (w.greatest _ v.small v.cut).antisymm (v.greatest _ w.small w.cut)

theorem GreatestCut.threaded (v : GreatestCut a) (u : a ≤ b) (k : (Set.Iio b).Countable) :
    Threaded a b :=
  CutBase.threaded ⟨v.cut,u,fun _ c l => v.greatest _ (k.mono (fun _ i => i.trans_le l)) c⟩

include reg in
theorem GreatestCut.positive (v : GreatestCut a) : PosCoreI a := by
  obtain ⟨b,m,k,_⟩ := next_spec reg v.small
  exact positive_core_of_cover_reach m (v.threaded b k).reach

include reg in
theorem ActiveRay.positive (v : ActiveRay a) (k : (Set.Iio a).Countable) : PosCoreI a := by
  obtain ⟨b,m,c,_⟩ := next_spec reg k
  obtain ⟨t,h,u⟩ := v.pins c
  exact positive_core_of_cover_reach m (u.reach.trim b h.le)

include reg in
theorem GreatestCut.separates (v : GreatestCut a) : Separates a Set.univ := by
  refine ⟨fun _ => v.cut,?_⟩
  intro xs l low y z b _ t _
  have e (x) (h : a ≤ x) : Fact (xs ++ [x]) l ↔ Fact (xs ++ [a]) l :=
    cut_interval v.cut ⟨h,Local.of_covers (v.positive reg)⟩ le_rfl h low
  exact (e _ b).trans (e _ t).symm

theorem GreatestCut.last (v : GreatestCut a) (h : a < S) : LastCut a S :=
  ⟨v.cut,h,fun _ k t => v.greatest _
    ((next_spec reg (Iio_botI_countable reg)).2.2.1.mono (fun _ i => i.trans t)) k⟩

#print axioms greatestCut_exists
#print axioms GreatestCut.unique
#print axioms GreatestCut.threaded
#print axioms GreatestCut.positive
#print axioms ActiveRay.positive
#print axioms GreatestCut.separates
#print axioms GreatestCut.last

end LogicUnity.CrossRepo.ImageCoreCofinalLift
