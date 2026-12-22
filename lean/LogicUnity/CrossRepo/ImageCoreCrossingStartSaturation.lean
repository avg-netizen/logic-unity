import LogicUnity.CrossRepo.ImageCoreCrossingRoomGuard
import LogicUnity.CrossRepo.ImageCoreCrossingGateReach

/-!
# Positive diagrams below an upper bound on signed starts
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

/-- Every upper diagram has a positive realization in each tail. -/
def UpperTails (a b : Ω) :=
  a < b ∧ ∀ t < b, ∀ G : Finset Ω, (∀ x ∈ G, a ≤ x) → Fits G t b

theorem UpperTails.age (u : UpperTails a b) : UpperAge a b :=
  u.2 _ u.1

theorem Fits.pull (v : Fits G r b) (e : Reach r b) (h : t < r) : Fits G t r := by
  obtain ⟨f,k,m,u⟩ := v
  let A := insert t (G.image f)
  have sub (z) (i : z ∈ G) : f z ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have l (x) (i : x ∈ A) : x < b := by
    rcases Finset.mem_insert.mp i with eq|j
    · exact eq.trans_lt (h.trans_le e.1)
    obtain ⟨p,q,rfl⟩ := Finset.mem_image.mp j
    exact (k _ q).2
  obtain ⟨g,j,p⟩ := e.2 A l
  have it : t ∈ A := Finset.mem_insert_self ..
  refine ⟨g ∘ f,fun _ i => ⟨(j.2.1 _ it h).ge.trans
    (j.1 _ it _ (sub _ i) (h.trans_le (k _ i).1)).le,p _ (sub _ i)⟩,
    fun _ i _ s v => j.1 _ (sub _ i) _ (sub _ s) (m _ i _ s v),?_⟩
  intro xs n i v
  rw [← List.map_map]
  apply j.2.2 _ _ _ (u _ _ i v)
  intro z iz
  obtain ⟨x,ix,rfl⟩ := List.mem_map.mp iz
  exact sub _ (i _ ix)

theorem UpperTails.pull (u : UpperTails a b) (ar : a < r) (rb : r < b) (h : Reach r b) :
    UpperTails a r :=
  ⟨ar,fun _ i G v => (u.2 _ rb G v).pull h i⟩

theorem LastCut.start_room (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (k : t < b) (hi : ∀ x ∈ G, a ≤ x) :
    ∃ r, t < r ∧ r < b ∧ Fits G t r ∧ ∃ q < S, Pin r q ∧ Fits G r q := by
  obtain ⟨H,i,h,w⟩ := (v.rooms reg hi).guard reg
  obtain ⟨f,c,s,p⟩ := u.tail reg (v.bound_limit reg n u) k h
  obtain ⟨q,j,l,m,r⟩ := w f (posCopy_of_copy c)
  exact ⟨_,(s _ i).1,p _ i (u.above reg (v.guard reg)),r _ (s _ i).1,
    _,(s _ j).2,l,m⟩

theorem LastCut.tails (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) : UpperTails a b := by
  refine ⟨u.above reg (v.guard reg),?_⟩
  intro t l G hi
  obtain ⟨_,_,r,m,_⟩ := v.start_room reg n u l hi
  exact m.mono le_rfl r.le

/-- An internal bound is a limit of smaller points with all positive
upper diagrams in every tail. These points even reach the bound. -/
theorem LastCut.cofinal_tails (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (bs : b < S) (k : t < b) :
    ∃ r, t < r ∧ r < b ∧ UpperTails a r ∧ Reach r b := by
  have w := v.tails reg n u
  obtain ⟨d,l,m,z⟩ := u.gate reg bs
  obtain ⟨r,p,i,j⟩ := v.gate_crossing reg n u z l m (max_lt w.1 k)
  have e := j.trim i.le (l.trans (cov_step reg d).1.le)
  exact ⟨r,(max_lt_iff.mp p).2,i,w.pull (max_lt_iff.mp p).1 i e,e⟩

#print axioms UpperTails.age
#print axioms Fits.pull
#print axioms UpperTails.pull
#print axioms LastCut.start_room
#print axioms LastCut.tails
#print axioms LastCut.cofinal_tails

end LogicUnity.CrossRepo.ImageCoreCofinalLift
