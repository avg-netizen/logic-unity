import LogicUnity.CrossRepo.DotIClosurePositiveRepairDrift
import LogicUnity.CrossRepo.ImageCoreCrossingSignedBounds

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
theorem FreePositiveLimit.comp (v : FreePositiveLimit a b U) (w : PositiveLimit a b V) :
    FreePositiveLimit a b (composeCopies U V) :=
  ⟨v.1.comp w,fun _ n => posDrifts_comp (v.2 _ n) w⟩

theorem freePositiveLimit_closed (a b : Ω) :
    IsClosed {U : Ultrafilter (Ω → Ω) | FreePositiveLimit a b U} := by
  have h : {U : Ultrafilter (Ω → Ω) | FreePositiveLimit a b U} =
      (⋂ F : Finset Ω, {U | ∀ᶠ f in U.toFilter, PosCopy a F f ∧ ∀ x ∈ F, f x < b}) ∩
      (⋂ x, ⋂ (_ : ¬PosRigidOver a x), ⋂ y, {U | ∀ᶠ f in U.toFilter, f x ≠ y}) := by
    ext
    simp only [Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter,FreePositiveLimit,PositiveLimit,Drifts]
  rw [h]
  exact IsClosed.inter (isClosed_iInter fun _ => ultrafilter_isClosed_basic _)
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ultrafilter_isClosed_basic _)

theorem PositiveLimit.idempotent_fixed (v : PositiveLimit a b U) (t : composeCopies U U = U)
    (e : SendsTo U x y) : x = y := by
  obtain ⟨f,m,j⟩ := (Filter.Eventually.and e ((comp_eventually (p:=fun f => f x = y) t).mp e)).exists
  exact v.inj e (by simpa only [SendsTo,Function.comp_apply,m] using j)
theorem PositiveLimit.comp_free (v : PositiveLimit a b U) (w : FreePositiveLimit a b V) :
    FreePositiveLimit a b (composeCopies U V) := by
  refine ⟨v.comp w.1,fun x n => ?_⟩
  rcases drift_or_sends U x with t|⟨y,k⟩
  · exact posDrifts_comp t w.1
  exact k.comp_drift (w.2 y (v.flexible n k))

theorem positiveLimit_closed (a b : Ω) : IsClosed {U : Ultrafilter (Ω → Ω) | PositiveLimit a b U} := by
  have h : {U : Ultrafilter (Ω → Ω) | PositiveLimit a b U} =
      ⋂ F : Finset Ω, {U | ∀ᶠ f in U.toFilter, PosCopy a F f ∧ ∀ x ∈ F, f x < b} := by
    ext
    simp only [Set.mem_setOf,Set.mem_iInter,PositiveLimit]
  rw [h]
  exact isClosed_iInter fun _ => ultrafilter_isClosed_basic _

/-- A positive idempotent in a minimal left ideal. Any further positive
copy on the left can be followed on that side by a return to U. -/
structure MinimalPositive (a b : Ω) (U : Ultrafilter (Ω → Ω)) : Prop where
  free : FreePositiveLimit a b U
  idem : composeCopies U U = U
  back : ∀ V, PositiveLimit a b V →
    ∃ W, PositiveLimit a b W ∧ composeCopies W (composeCopies V U) = U

theorem minimalPositive_iff : PosCovers a b ↔ ∃ U, MinimalPositive a b U := by
  refine ⟨?_,fun ⟨_,u⟩ => freePositiveLimit_iff.mpr ⟨_,u.free⟩⟩
  intro c
  let M := {U : Ultrafilter (Ω → Ω) | PositiveLimit a b U}
  let N := {U : Ultrafilter (Ω → Ω) | FreePositiveLimit a b U}
  let ideals : Set (Set (Ultrafilter (Ω → Ω))) :=
    {A | IsClosed A ∧ A.Nonempty ∧ A ⊆ N ∧
      ∀ U ∈ M, ∀ V ∈ A, composeCopies U V ∈ A}
  have hN : N ∈ ideals := ⟨freePositiveLimit_closed _ _,freePositiveLimit_iff.mp c,
    Set.Subset.rfl,fun _ j _ i => PositiveLimit.comp_free j i⟩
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
    refine ⟨((positiveLimit_closed a b).isCompact.image (composeCopies_continuous w)).isClosed,
      ⟨_,V,v,rfl⟩,sm.trans sub,?_⟩
    rintro r m _ ⟨s,t,rfl⟩
    exact ⟨_,PositiveLimit.comp m t,composeCopies_assoc _ _ _⟩
  exact (show U ∈ (fun r => composeCopies r w) '' M by rwa [eq])

#print axioms freePositiveLimit_closed
#print axioms PositiveLimit.idempotent_fixed
#print axioms minimalPositive_iff
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
