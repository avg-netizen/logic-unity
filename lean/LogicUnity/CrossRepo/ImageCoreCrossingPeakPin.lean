import LogicUnity.CrossRepo.ImageCoreCrossingFloorPeak
import LogicUnity.CrossRepo.ImageCoreCrossingEarly

/-!
# Persistent triples and sparse ancestors at the limit of signed starts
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

/-- Reflection of a triple descends at any point reaching its roof
when the two proper labels lie below that point. -/
theorem triple_lower (h : Fact [x,y,p] 1) (yr : y < r) (v : Reach r p) :
    Fact [x,y,r] 1 := by
  have xy := (triple_shape h).1
  refine fact_of_basic (c:=r) rfl ⟨⟨by simp [xy,yr,xy.trans yr],by decide,by simp⟩,
    ?_,by omega⟩ (by simp [Suitable])
  exact Local.refl (xs:=[x,y]) (by simp [yr,xy.trans yr]) (by simp)
    v.1 (Local.of_le v.1) v.2 (fact_unfold (c:=p) rfl h).1.2.1

theorem StartPeak.pin_iff (w : StartPeak reg a p) :
    Pin a p ↔ ∃ y, p ≤ y ∧ y ≤ S ∧ Pin a y :=
  ⟨fun h => ⟨p,le_rfl,w.upper,h⟩,fun ⟨_,k,u,h⟩ =>
    h.ancestor w.above (w.reach.trim k u)⟩

theorem StartPeak.triple (w : StartPeak reg a p) (v : LastCut a S) (h : ¬ Pin a p) :
    ∃ x y, a < x ∧ x < y ∧ y < p ∧
      (∀ z, p ≤ z → z ≤ S → Fact [x,y,z] 1 ∧ ¬Pin a z) ∧
      ∀ r, y < r → r ≤ p → Reach r p → Fact [x,y,r] 1 ∧ (Pin a r → Contact a) := by
  have i : InternalTerminal a p := by
    by_contra u
    have r := (v.reach reg).trim w.above.le w.upper
    exact h ((Cut.pin_inside reg v.cut u r le_rfl w.above).mpr r)
  obtain ⟨x,y,ax,k⟩ := i
  have e := triple_shape k
  have l := ax.lt_of_ne fun t => w.limit reg v _
    ((Cut.first v.cut).sparse.triple_covBy (t.symm ▸ k))
  refine ⟨x,y,l,e.1,e.2,fun z pz zs =>
    ⟨lift_fact (xs:=[x,y]) (w.reach.trim pz zs) k,fun j =>
      h ((w.pin_iff reg).mpr ⟨_,pz,zs,j⟩)⟩,?_⟩
  intro r yr _ rp
  have a := triple_lower k yr rp
  exact ⟨a,fun b => b.contact ax a⟩

theorem StartPeak.unpinned (w : StartPeak reg a p) (v : LastCut a S)
    (n : ¬Contact a) (h : ¬Pin a p) :
    ∃ t < p, ∀ x, t < x → x ≤ p → Reach x S → ∀ y, x ≤ y → y ≤ S → ¬ Pin a y := by
  obtain ⟨_,t,i,j,k,_,r⟩ := w.triple reg v h
  refine ⟨t,k,?_⟩
  intro x tx xp xs y xy ys e
  exact n ((r x tx xp (xs.trim xp w.upper)).2
    (e.ancestor (i.trans (j.trans tx)) (xs.trim xy ys)))

theorem StartPeak.stretch (w : StartPeak reg a p) (ps : p < S)
    (u : StepBarrier reg a S F) (h : Pin a p) (k : t < p) (H : Finset Ω) :
    ∃ f, Copy O (F ∪ H) f ∧ (∀ x ∈ F ∪ H, f x < S) ∧ t < f a ∧ f a ≤ p ∧
      Reach (f a) S ∧ Pin a (f a) ∧ Stretched a F f := by
  obtain ⟨f,j,m,l,i,r⟩ := w.near _ (max_lt w.above k) (F ∪ H)
  have ax := (max_lt_iff.mp l).1
  have e := h.ancestor ax ((r ps).trim i w.upper)
  have s : F ⊆ F ∪ H := Finset.subset_union_left
  have g (x) (b : x ∈ F) : a ≤ f x := ax.le.trans
    ((u.high _ b).eq_or_lt.elim (fun t => (congrArg f t).le)
      (fun t => (j.1 _ (s u.start) _ (s b) t).le))
  have z := (u.obstacle f (copy_mono_subset j s) (fun _ b => ⟨g _ b,m _ (s b)⟩)).2
  exact ⟨_,j,m,(max_lt_iff.mp l).2,i,r ps,e,z.resolve_left (not_not.mpr e)⟩

theorem StartPeak.ancestors (w : StartPeak reg a p) (v : LastCut a S)
    (n : ¬Covers (stepUp reg a) S) (ps : p < S) (h : Pin a p) (k : t < p) :
    ∃ r, t < r ∧ r < p ∧ Pin a r ∧ Sparse r ∧ Reach r S := by
  obtain ⟨_,u⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  obtain ⟨f,_,_,i,l,z,m,s⟩ := w.stretch reg ps u h k ∅
  obtain ⟨r,_,j,b,g,w,y⟩ := s.many m.lt (.inr m) i
  exact ⟨r,j,b.trans_le l,g,w,y.reach.trans z⟩

#print axioms triple_lower
#print axioms StartPeak.pin_iff
#print axioms StartPeak.triple
#print axioms StartPeak.unpinned
#print axioms StartPeak.stretch
#print axioms StartPeak.ancestors

end LogicUnity.CrossRepo.ImageCoreCofinalLift
