import LogicUnity.CrossRepo.ReflectionCleanTwoLeafZFC
import LogicUnity.CrossRepo.ReflectionCountableHull

/-! A countable carrier for the unconditional Clean twoLeaf result.
The existing full finite-response hull can be used without imposing
any new base facts: in a step-one-only system both pointer and
interpolation obligations are vacuous. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates

open ReflectionCompletion LogicUnity.TrackA.Raw

private noncomputable def stepOneSys {Ω : Type*} [LinearOrder Ω]
    (S : CleanRows.Sys Ω) (steps : ∀ xs l, S.Act xs l → l = 1) : Sys Ω where
  Fact := S.Act
  reflect := S.reflect
  pointer := fun _ _ _ _ _ _ _ t => by have h := steps _ _ t; omega

private theorem stepOneInterp {Ω : Type*} [LinearOrder Ω]
    (S : CleanRows.Sys Ω) (steps : ∀ xs l, S.Act xs l → l = 1) :
    SingleInterp (stepOneSys S steps) := by
  intro A B c t _ large H _
  have h := steps (A ++ B ++ [c]) A.length H
  omega

/-- Any Clean certificate in a step-one-only reflector restricts to a
countable well-ordered subcarrier without changing its named points. -/
theorem countable_clean_stepOne {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (S : CleanRows.Sys Ω) (steps : ∀ xs l, S.Act xs l → l = 1)
    {P : Pat} {θ : ℕ → Ω} (cert : CleanRows.Cert S P θ) :
    ∃ (A : Set Ω), A.Countable ∧
      ∃ (T : CleanRows.Sys A) (η : ℕ → A), CleanRows.Cert T P η ∧
        ∀ n, (η n).val = θ n := by
  let Z := stepOneSys S steps
  have J : SingleInterp Z := stepOneInterp S steps
  let seed := Set.range θ
  let W := CountableHull.carrier Z J seed
  have nonempty : seed.Nonempty := ⟨θ 0,Set.mem_range_self _⟩
  let full := CountableHull.restricted Z J seed nonempty
  let T : CleanRows.Sys W := ⟨full.Fact,full.reflect⟩
  let η (i : ℕ) : W := ⟨θ i,CountableHull.carrier_includes Z J seed (Set.mem_range_self _)⟩
  have mapEq (xs : List ℕ) : (xs.map η).map Subtype.val = xs.map θ := by
    rw [List.map_map]
    rfl
  refine ⟨W,CountableHull.carrier_countable Z J (Set.countable_range θ), T,η,
    ⟨cert.mono,?_⟩, fun _ => rfl⟩
  intro r hr
  obtain ⟨active,lim⟩ := cert.rows r hr
  constructor
  · intro p
    change S.Act ((r.1.map η).map Subtype.val) r.2
    rw [mapEq]
    exact active p
  · intro p i j h
    exact lim _ _ _ h

private theorem countable_clean_of_supply {κ : Ordinal.{0}}
    (supply : ∀ F : Finset (ForestHeight.Points κ),
      ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
        ∀ G : Finset (ForestHeight.Points κ),
          ∃ t, (∀ z ∈ G, z < t) ∧ RecursiveTriples.T u v t) :
    ∃ (O : Type 1) (ord : LinearOrder O),
      @WellFoundedLT O ord.toLT ∧ Countable O ∧
      ∃ (S : @CleanRows.Sys O ord) (θ : ℕ → O),
        @CleanRows.Cert O ord S Converse.twoLeaf θ := by
  obtain ⟨S,steps,θ,cert⟩ := PortConstruction.twoLeaf_of_canonical_supply_stepOne supply
  letI : WellFoundedLT (PortConstruction.World (ForestHeight.Points κ)) :=
    ⟨PortConstruction.world_wellFounded⟩
  obtain ⟨A,hA,T,η,C,_⟩ := countable_clean_stepOne S steps cert
  exact ⟨A,inferInstance,inferInstance,hA.to_subtype,T,η,C⟩

/-- The unconditional ZFC Clean certificate can use a countable
well-ordered carrier, with no additional reflection hypothesis. -/
theorem exists_countable_clean_twoLeaf_cert :
    ∃ (O : Type 1) (ord : LinearOrder O),
      @WellFoundedLT O ord.toLT ∧ Countable O ∧
      ∃ (S : @CleanRows.Sys O ord) (θ : ℕ → O),
        @CleanRows.Cert O ord S Converse.twoLeaf θ :=
  countable_clean_of_supply CleanTwoLeafZFC.canonical_supply

end LogicUnity.CrossRepo.ReflectionCertificates

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.countable_clean_stepOne
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.exists_countable_clean_twoLeaf_cert
