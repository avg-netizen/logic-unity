import LogicUnity.CrossRepo.ImageCoreCrossingShiftArray

/-!
# A uniform missing triple at the last cut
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

theorem LastCut.adjacent (s : LastCut a S) : Pin a (stepUp reg a) :=
  Cut.first_pin reg s.cut ⟨S,s.lt,s.reach reg⟩

theorem SignedLimit.high_cut (v : SignedLimit a S U) (s : LastCut a S)
    (h : a ≤ x) : ∀ᶠ f in U.toFilter, a ≤ f x := by
  have e := (v.cut_up reg s.lt s.cut).2
  exact v.pull_high reg (e.trans_lt s.lt) (e.le.trans h)

theorem LastCut.triple_test (s : LastCut a S) :
    Covers (stepUp reg a) S ↔ ∃ U, SignedLimit a S U ∧
      ∀ y z, Pin a y → y ⋖ z → ∀ᶠ f in U.toFilter, Fact [a,f y,f z] 1 := by
  constructor
  · intro w
    obtain ⟨U,v,h⟩ := (signed_step_iff_limit reg).mp w
    refine ⟨U,v,fun y z j t => ?_⟩
    refine (Eventually.and h (v {a,y,z})).mono ?_
    rintro f ⟨e,k,_⟩
    have p := (k.2.2 [a,y,z] 1 (by simp)).mp (j.at_succ t)
    simpa only [List.map_cons,List.map_nil,e] using p
  rintro ⟨U,v,w⟩
  apply (upper_step_iff reg s.cut (s.positive reg) s.lt).mpr
  intro H i hi
  let y := stepUp reg a
  let z := stepUp reg y
  let G := insert y (insert z H)
  have sub : H ⊆ G := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have up (x) (j : x ∈ G) : a ≤ x := by
    rcases Finset.mem_insert.mp j with rfl|j
    · exact (cov_step reg _).1.le
    exact (Finset.mem_insert.mp j).elim
      (fun e => ((cov_step reg a).1.trans (cov_step reg y).1).le.trans_eq e.symm)
      (hi _)
  have t : ∀ᶠ f in U.toFilter, CarriesAdjacent a G f := by
    refine (eventually_all_finset G).mpr fun p _ => (eventually_all_finset G).mpr fun q _ => ?_
    by_cases h : Pin a p ∧ p ⋖ q
    · exact (w p q h.1 h.2).mono fun _ k _ _ => ⟨⟨_,k⟩,(Cut.first s.cut).sparse.triple_covBy k⟩
    exact Eventually.of_forall fun _ u m => (h ⟨u,m⟩).elim
  have r : ∀ᶠ f in U.toFilter, ∀ x ∈ G, a ≤ f x :=
    (eventually_all_finset G).mpr fun _ j => v.high_cut reg s (up _ j)
  obtain ⟨f,⟨k,m⟩,h,l⟩ := ((v G).and (r.and t)).exists
  obtain ⟨p,g⟩ := (carries_iff (sub i) k (h _ (sub i)) (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (s.adjacent reg) (cov_step reg y)).mp l
  exact ⟨_,copy_param (copy_mono_subset k sub) (botI_le reg _),
    fun _ j => ⟨h _ (sub j),m _ (sub j)⟩,p,fun _ j _ u => g _ (sub j) _ (sub u)⟩

theorem LastCut.triple_missing (s : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (v : SignedLimit a S U) :
    ∃ y z, Pin a y ∧ y ⋖ z ∧ ∀ᶠ f in U.toFilter, ¬Fact [a,f y,f z] 1 := by
  have k : ¬∀ y z, Pin a y → y ⋖ z → ∀ᶠ f in U.toFilter, Fact [a,f y,f z] 1 :=
    fun h => n ((s.triple_test reg).mpr ⟨_,v,h⟩)
  push Not at k
  exact k

theorem SignedLimit.root_above (v : SignedLimit a S U) (s : LastCut a S)
    (n : ¬Covers (stepUp reg a) S) : ∀ᶠ f in U.toFilter, a < f a := by
  have h := v.root_gap reg n s.lt (v.cut_up reg s.lt s.cut).1
  exact (imageRoof_high reg h).mono fun _ t => (cov_step reg _).1.trans_le t

#print axioms LastCut.adjacent
#print axioms SignedLimit.high_cut
#print axioms LastCut.triple_test
#print axioms LastCut.triple_missing
#print axioms SignedLimit.root_above

end LogicUnity.CrossRepo.ImageCoreCofinalLift
