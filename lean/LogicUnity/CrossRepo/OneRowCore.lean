import LogicUnity.CrossRepo.GlobalMove
import LogicUnity.CrossRepo.GlobalImage

/-! The exact signed order-one core and the first change in minimality. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private noncomputable abbrev μ := epsilonIntersectionMin
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b : O} {m : ℕ}

/-- Every coordinate below μ is signed minimal somewhere. Every signed
minimal realization of a finite one-row diagram lies entirely below μ. -/
theorem one_row_core (hR : presents (· ≤ 1) true R) :
    sourceCore 1 true R = Set.Iio epsilonIntersectionMin :=
  Set.Subset.antisymm
    (sourceCore_one_subset_of_global_epsilon_move hR (global_epsilon_move hR))
    (one_row_initial hR)

theorem one_row_core_type : canonicalCoreType 1 true = epsilonIntersectionMin := by
  have eq : canonicalCore 1 true = Set.Iio μ := one_row_core hQ
  exact iio_iso_unique ((canonicalCore_orderIso 1 true).some.symm.trans
    (OrderIso.setCongr _ _ eq))

theorem iv6_iff_one_row_core_type (x : O) : iv6 x ↔ x = canonicalCoreType 1 true := by
  rw [one_row_core_type,iv6_exact_remaining]

theorem one_row_core_strict_subset : canonicalCore 1 true ⊂ canonicalCore 2 true := by
  change sourceCore 1 true Q ⊂ canonicalCore 2 true
  rw [one_row_core hQ]
  exact Set.ssubset_iff_of_subset (Set.Iio_subset_Iic_self.trans ii6_core_through_intersection)
    |>.mpr ⟨μ,ii6_core_through_intersection (show μ ≤ μ from le_rfl),lt_irrefl μ⟩

/-- An order-two minimal sample is already an order-one minimal sample
exactly when its first row agrees with the ordinary presentation and it
has no proper second-row pair. -/
theorem minimal_ordinary_iff (hR : presents (· ≤ 2) true R) {f : Fin m → O}
    {d : SignedDiagram 2 m} (hf : SignedMinimal R 2 true d f) :
    SignedMinimal Q 1 true (signedDiagram Q 1 true f) f ↔
      (∀ i j, R 1 (f i) (f j) ↔ Q 1 (f i) (f j)) ∧
      (∀ i j, R 2 (f i) (f j) ↔ i=j) := by
  obtain ⟨a,b,P⟩ := first_additive_pair hR
  have ma := intersection_lt_firstIncomingLimit.trans_le (first_additive_target_bounds hR P).1
  have low {g : Fin m → O} {e : SignedDiagram 1 m} (G : SignedMinimal Q 1 true e g) :
      (∀ i j, R 1 (g i) (g j) ↔ Q 1 (g i) (g j)) ∧ (∀ i j, R 2 (g i) (g j) ↔ i=j) := by
    have L (i : Fin m) : g i < a := lt_trans (show g i < μ from
      (one_row_core hQ).le ⟨_,_,g,G,i,rfl⟩) ma
    refine ⟨fun i j=>additive_agreement_to_target hR P _ ((L j).trans P.1).le _,?_⟩
    intro i j
    refine ⟨fun h=>G.1.1.injective ?_,fun e=>e ▸ row_reflexive hR (by decide : 0<2) le_rfl _⟩
    exact (presented_row_le hR le_rfl h).eq_or_lt.resolve_right
      (fun lt=>(L i).not_ge (P.2.2 _ _ lt h).1)
  refine ⟨fun h=>low h,?_⟩
  rintro ⟨one,two⟩
  obtain ⟨g,G,le⟩ := exists_signed_minimal_below
    (show RealizesSigned Q 1 true (signedDiagram Q 1 true f) f from ⟨hf.1.1,hf.1.2.1,rfl⟩)
  obtain ⟨g1,g2⟩ := low G
  obtain ⟨row,add⟩ := signedDiagram_exact.mp G.1.2.2
  have eq : g=f := by
    refine hf.2 g ⟨G.1.1,G.1.2.1,Eq.trans (signedDiagram_exact.mpr ⟨?_,add⟩) hf.1.2.2⟩ le
    intro k i j
    have K : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
    rcases K with h|h|h
    · rw [h,hR.1,hR.1,G.1.1.le_iff_le,hf.1.1.le_iff_le]
    · rw [h,g1,one]
      exact row 1 i j
    · rw [h,g2,two]
  exact eq ▸ G

/-- A sample staying below the first row-two target uses only old
coordinates. At that target the only obstruction is a proper pair. -/
theorem minimal_through_target (hR : presents (· ≤ 2) true R) (P : FirstStrictPair R 2 a b)
    {f : Fin m → O} {d : SignedDiagram 2 m} (hf : SignedMinimal R 2 true d f)
    (bound : ∀ i, f i ≤ b) :
    (∀ i, f i < epsilonIntersectionMin) ↔
      ¬ ∃ i j, f i < f j ∧ R 2 (f i) (f j) := by
  constructor
  · rintro h ⟨i,j,lt,e⟩
    exact ((h i).trans (intersection_lt_firstIncomingLimit.trans_le
      (first_additive_target_bounds hR P).1)).not_ge (P.2.2 _ _ lt e).1
  intro no
  have h := (minimal_ordinary_iff hR hf).mpr
    ⟨fun i j=>additive_agreement_to_target hR P _ (bound j) _,fun i j=>
      ⟨fun e=>hf.1.1.injective ((presented_row_le hR le_rfl e).eq_or_lt.resolve_right
        (fun lt=>no ⟨i,j,lt,e⟩)),fun eq=>eq ▸ row_reflexive hR (by decide : 0<2) le_rfl _⟩⟩
  exact fun i=>(one_row_core hQ).le ⟨_,_,f,h,i,rfl⟩
end LogicUnity.CrossRepo
