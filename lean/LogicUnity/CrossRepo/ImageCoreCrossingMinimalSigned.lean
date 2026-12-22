import LogicUnity.CrossRepo.ImageCoreCrossingSignedIdempotent

/-!
# Minimal left ideals of the semigroup of signed copies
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
variable {U V W : Ultrafilter (Ω → Ω)}

theorem SignedLimit.comp_free (v : SignedLimit a b U) (w : FreeSignedLimit a b V) :
    FreeSignedLimit a b (composeCopies U V) := by
  refine ⟨v.comp w.1,fun x n => ?_⟩
  rcases drift_or_sends U x with t|⟨y,k⟩
  · exact t.comp w.1
  exact k.comp_drift (w.2 y (v.flexible n k))

theorem signedLimit_closed (a b : Ω) : IsClosed {U : Ultrafilter (Ω → Ω) | SignedLimit a b U} := by
  have h : {U : Ultrafilter (Ω → Ω) | SignedLimit a b U} =
      ⋂ F : Finset Ω, {U | ∀ᶠ f in U.toFilter, Copy a F f ∧ ∀ x ∈ F, f x < b} := by
    ext
    simp only [Set.mem_setOf,Set.mem_iInter,SignedLimit]
  rw [h]
  exact isClosed_iInter fun _ => ultrafilter_isClosed_basic _

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem composeCopies_assoc (U V W : Ultrafilter (Ω → Ω)) :
    composeCopies (composeCopies U V) W = composeCopies U (composeCopies V W) :=
  Ultrafilter.coe_inj.mp (Filter.ext' fun _ => Iff.rfl)

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem composeCopies_continuous (V : Ultrafilter (Ω → Ω)) :
    Continuous (fun U => composeCopies U V) := by
  letI : Mul (Ω → Ω) := ⟨fun f g => g ∘ f⟩
  exact Ultrafilter.continuous_mul_left V

/-- A signed idempotent in a minimal left ideal. Any further signed
copy on the left can be followed on that side by a return to U. -/
structure MinimalSigned (a b : Ω) (U : Ultrafilter (Ω → Ω)) : Prop where
  free : FreeSignedLimit a b U
  idem : composeCopies U U = U
  back : ∀ V, SignedLimit a b V →
    ∃ W, SignedLimit a b W ∧ composeCopies W (composeCopies V U) = U

theorem minimalSigned_iff : Covers a b ↔ ∃ U, MinimalSigned a b U := by
  refine ⟨?_,fun ⟨_,u⟩ => freeSignedLimit_iff.mpr ⟨_,u.free⟩⟩
  intro c
  let M := {U : Ultrafilter (Ω → Ω) | SignedLimit a b U}
  let N := {U : Ultrafilter (Ω → Ω) | FreeSignedLimit a b U}
  let ideals : Set (Set (Ultrafilter (Ω → Ω))) :=
    {A | IsClosed A ∧ A.Nonempty ∧ A ⊆ N ∧
      ∀ U ∈ M, ∀ V ∈ A, composeCopies U V ∈ A}
  have hN : N ∈ ideals := ⟨freeSignedLimit_closed _ _,freeSignedLimit_iff.mp c,
    Set.Subset.rfl,fun _ j _ i => SignedLimit.comp_free j i⟩
  have ne : ∃ A, Minimal (· ∈ ideals) A := by
    refine zorn_superset _ fun C hc h => ?_
    rcases C.eq_empty_or_nonempty with e | k
    · exact ⟨N,hN,fun _ i => (e ▸ i : _ ∈ (∅ : Set (Set (Ultrafilter (Ω → Ω))))).elim⟩
    refine ⟨⋂₀ C,⟨isClosed_sInter fun _ i => (hc i).1,?_,?_,?_⟩,
      fun _ i => Set.sInter_subset_of_mem i⟩
    · rw [Set.sInter_eq_iInter]
      haveI := k.coe_sort
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        ((↑) : C → Set (Ultrafilter (Ω → Ω)))
        (DirectedOn.directed_val (IsChain.directedOn h.symm))
        (fun i => (hc i.prop).2.1) (fun i => (hc i.prop).1.isCompact) (fun i => (hc i.prop).1)
    · obtain ⟨A,i⟩ := k
      exact (Set.sInter_subset_of_mem i).trans (hc i).2.2.1
    · exact fun _ m _ j => Set.mem_sInter.mpr fun A i =>
        (hc i).2.2.2 _ m _ (Set.mem_sInter.mp j _ i)
  obtain ⟨A,i⟩ := ne
  obtain ⟨cl,n,sub,k⟩ := i.prop
  letI : Semigroup (Ultrafilter (Ω → Ω)) := { mul := composeCopies, mul_assoc := composeCopies_assoc }
  obtain ⟨U,u,e⟩ := exists_idempotent_in_compact_subsemigroup composeCopies_continuous
    A n cl.isCompact (fun _ h _ l => k _ (sub h).1 _ l)
  refine ⟨U,sub u,e,?_⟩
  intro V v
  let w := composeCopies V U
  have j : w ∈ A := k _ v _ u
  have eq : (fun r => composeCopies r w) '' M = A := by
    have sm : (fun r => composeCopies r w) '' M ⊆ A :=
      Set.image_subset_iff.mpr fun _ m => k _ m w j
    apply i.eq_of_subset _ sm
    refine ⟨((signedLimit_closed a b).isCompact.image (composeCopies_continuous w)).isClosed,
      ⟨_,V,v,rfl⟩,sm.trans sub,?_⟩
    rintro r m _ ⟨s,t,rfl⟩
    exact ⟨_,SignedLimit.comp m t,composeCopies_assoc _ _ _⟩
  exact (show U ∈ (fun r => composeCopies r w) '' M by rwa [eq])

#print axioms SignedLimit.comp_free
#print axioms signedLimit_closed
#print axioms composeCopies_assoc
#print axioms composeCopies_continuous
#print axioms minimalSigned_iff

end LogicUnity.CrossRepo.ImageCoreCofinalLift
