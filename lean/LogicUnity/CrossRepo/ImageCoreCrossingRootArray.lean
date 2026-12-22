import LogicUnity.CrossRepo.ImageCoreCrossingRootTriples

/-!
# Exact triple obstructions yield uniform ordered arrays of translated pins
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

open Filter
variable {U V : Ultrafilter (Ω → Ω)}

structure EdgeColumn (link : Bool) (a y z r t : Ω) (f : Ω → Ω) : Prop where
  tall : t < f a
  above : a < f a
  low : f a < r
  path : r < S → Reach (f a) S
  pinned : Pin a (f a) ↔ link = true
  edge : Fact [f a,f y,f z] 1
  bound : f z < S
  miss : ¬Fact [a,f y,f z] 1

def EdgePair (link : Bool) (a y z : Ω) (f g : Ω → Ω) : Prop :=
  f a < g a ∧ (link = true → Pin (f a) (g a)) ∧ ¬Fact [f a,g y,g z] 1

theorem EdgeColumn.stretched (v : EdgeColumn reg true a y z r t f) :
    ¬f y ⋖ f z :=
  fun h => v.miss (((v.pinned.mpr rfl).trans (show Pin (f a) (f y) from ⟨_,v.edge⟩)).at_succ h)

theorem SignedLimit.keep_edge (v : SignedLimit a S U) {link : Bool}
    (h : EdgePair link a y z f g) :
    ∀ᶠ k in U.toFilter, EdgePair link a y z (k ∘ f) (k ∘ g) := by
  have p : ∀ᶠ k in U.toFilter, link = true → Pin (k (f a)) (k (g a)) := by
    by_cases l : link = true
    · obtain ⟨x,e⟩ := h.2.1 l
      exact (v {f a,g a,x}).mono fun k j _ => ⟨k x,
        (j.1.2.2 [f a,g a,x] 1 (by simp)).mp e⟩
    exact Eventually.of_forall fun _ e => (l e).elim
  refine ((v.preserve_lt reg h.1).and (p.and (v {f a,g y,g z}))).mono ?_
  exact fun _ j => ⟨j.1,j.2.1,fun t => h.2.2
    ((j.2.2.1.2.2 [f a,g y,g z] 1 (by simp)).mpr t)⟩

theorem LastCut.select_edge (s : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (v : SignedLimit a S U) :
    ∃ y z, ∃ link : Bool, Pin a y ∧ y ⋖ z ∧ (link = false → y = stepUp reg a) ∧
      ∀ᶠ f in U.toFilter, (Pin a (f a) ↔ link = true) ∧ EdgePair link a y z id f := by
  rcases U.em (fun f => Pin a (f a)) with h|h
  · obtain ⟨y,z,p,t,k⟩ := s.triple_missing reg n v
    exact ⟨_,_,true,p,t,by simp,(h.and k).mono fun _ l =>
      ⟨iff_of_true l.1 rfl,l.1.lt,fun _ => l.1,l.2⟩⟩
  let y := stepUp reg a
  let z := stepUp reg y
  have i : Pin a y := s.adjacent reg
  have e : y ⋖ z := cov_step reg y
  refine ⟨_,_,false,i,e,fun _ => rfl,
    (h.and ((v.root_above reg s n).and (v {a,y,z}))).mono ?_⟩
  rintro f ⟨m,k,u,_⟩
  have w : Fact [f a,f y,f z] 1 := (u.2.2 [a,y,z] 1 (by simp)).mp (i.at_succ e)
  exact ⟨iff_of_false m (by decide),k,by simp,fun r =>
    m ((show Pin a (f y) from ⟨_,r⟩).tree ⟨_,w⟩ k)⟩

theorem LastCut.edge_columns (s : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (v : FreeSignedLimit a S U) {link : Bool} (i : Pin a y) (e : y ⋖ z)
    (h : ∀ᶠ f in U.toFilter, (Pin a (f a) ↔ link = true) ∧ EdgePair link a y z id f)
    (k : t < imageRoof reg U a) :
    ∀ᶠ f in U.toFilter, EdgeColumn reg link a y z (imageRoof reg U a) t f := by
  have m : ¬RigidOver a a := fun r => n ((signed_step_iff_limit reg).mpr ⟨_,v.1,v.1.rigid r⟩)
  have p : ∀ᶠ f in U.toFilter, imageRoof reg U a < S → Reach (f a) S := by
    by_cases l : imageRoof reg U a < S
    · exact (s.roof_path reg v.1 (v.1.cut_up reg s.lt s.cut).1 (v.roof_limit reg m) l).mono
        fun _ r _ => r.2
    exact Eventually.of_forall fun _ u => (l u).elim
  refine (h.and ((v.roof_tail reg m k).and ((v.1.roof_low reg a).and
    (p.and (v.1 {a,y,z}))))).mono ?_
  rintro f ⟨⟨g,w⟩,r,j,l,b,u⟩
  exact ⟨r,w.1,j,l,g,(b.2.2 [a,y,z] 1 (by simp)).mp (i.at_succ e),u _ (by simp),w.2.2⟩

#print axioms EdgeColumn.stretched
#print axioms SignedLimit.keep_edge
#print axioms LastCut.select_edge
#print axioms LastCut.edge_columns

end LogicUnity.CrossRepo.ImageCoreCofinalLift
