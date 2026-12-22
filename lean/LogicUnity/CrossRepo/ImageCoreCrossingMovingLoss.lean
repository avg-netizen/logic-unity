import LogicUnity.CrossRepo.ImageCoreCrossingMovingCut

/-!
# A changing sign at the movement boundary gives changes arbitrarily late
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

/-- At and above an interior cut the only possible change is loss
of a terminal sign, including a loss at the stage itself. -/
structure StageChange (b : Ω) (xs : List Ω) (l : ℕ) : Prop where
  below : ∀ x ∈ xs, x < b
  yes : Fact (xs ++ [b]) l
  no : ¬ Fact (xs ++ [S]) l

theorem stage_change_iff (c : CutLimit S) (k : Cut b) (bs : b ≤ S) :
    ¬Separates b Set.univ ↔ ∃ xs l, StageChange reg b xs l := by
  refine ⟨?_,fun ⟨_,_,w⟩ u => w.no ((u.terminal w.below le_rfl trivial bs trivial).mp w.yes)⟩
  intro n
  by_contra! h
  apply n
  refine ⟨fun _ => k,?_⟩
  intro xs l u y z j _ m _
  have f (t) (bt : b ≤ t) : Fact (xs ++ [t]) l ↔ Fact (xs ++ [b]) l := by
    refine ⟨Cut.descend reg k le_rfl bt u,fun q => ?_⟩
    have v : Fact (xs ++ [S]) l := of_not_not (fun e => h xs l ⟨u,q,e⟩)
    rcases le_total t S with e|e
    · exact Cut.descend reg k bt e u v
    exact lift_fact ⟨e,Local.of_covers (c.positive reg (signed_stage_cofinal reg))⟩ v
  exact (f _ j).trans (f _ m).symm

theorem FirstMovable.separates (w : FirstMovable reg a a) (v : Covers a S)
    (c : CutLimit S) : Separates a Set.univ := by
  have k := w.le_stage reg v
  refine ⟨fun _ => w.cut reg v c,?_⟩
  intro xs l lo y z h _ j _
  exact (w.terminal reg v c k lo h).trans (w.terminal reg v c k lo j).symm

theorem StageChange.late (u : StageChange reg b xs l) (w : FirstMovable reg a b)
    (bs : b < S) (t' : t < S) (F : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧ (∀ x ∈ xs, x < a → f x = x) ∧
      (∀ x ∈ xs.map f, x < b) ∧ b < f b ∧ t < f b ∧ f b < f S ∧ f S < S ∧
      Fact (xs.map f ++ [f b]) l ∧ ¬Fact (xs.map f ++ [f S]) l := by
  let H := F ∪ (xs ++ [b,S]).toFinset
  have i : F ⊆ H := Finset.subset_union_left
  have j (x) (ix : x ∈ xs) : x ∈ H := Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_append_left _ ix))
  have ib : b ∈ H := by simp [H]
  have is' : S ∈ H := by simp [H]
  obtain ⟨f,k,m,q,r⟩ := w.split reg (max_lt bs t') H
  have e (z) (iz : z ∈ H) :
      Fact (xs ++ [z]) l ↔ Fact (xs.map f ++ [f z]) l := by
    have y := k.2.2 (xs ++ [z]) l (fun _ h => (List.mem_append.mp h).elim
      (j _) (fun g => (List.mem_singleton.mp g).symm ▸ iz))
    rwa [List.map_append,List.map_singleton] at y
  have lt := max_lt_iff.mp (r _ ib le_rfl)
  refine ⟨f,copy_mono_subset k i,fun _ z => m _ (i z),fun _ l => k.2.1 _ (j _ l),
    ?_,lt.1,lt.2,k.1 _ ib _ is' bs,m _ is',(e _ ib).mp u.yes,
    fun h => u.no ((e _ is').mpr h)⟩
  intro x l
  obtain ⟨z,iz,rfl⟩ := List.mem_map.mp l
  exact q _ (j _ iz) (u.below _ iz)

theorem StageChange.vanishes (u : StageChange reg b xs l) (w : FirstMovable reg a b)
    (c : Cut b) (bs : b < S) (t' : t < S) (F : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧ (∀ x ∈ xs, x < a → f x = x) ∧
      ∃ z, t < z ∧ z < S ∧ Vanishes b z (xs.map f) l := by
  obtain ⟨f,j,m,i,e,k,h,l,r,s,p⟩ := u.late reg w bs t' F
  obtain ⟨z,d,b',q⟩ := first_vanish reg c e k.le l.le s p
  exact ⟨f,j,m,i,z,h.trans d,b'.trans_lt r,q⟩

#print axioms stage_change_iff
#print axioms FirstMovable.separates
#print axioms StageChange.late
#print axioms StageChange.vanishes

end LogicUnity.CrossRepo.ImageCoreCofinalLift
