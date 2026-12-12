import LogicUnity.CrossRepo.IV6CanonicalBandDiagrams

/-! Auxiliary canonical cuts need not belong to the input diagram.
Adjoin both cuts, perform the exact move, and forget the auxiliary
points. The conclusion concerns only the original finite set. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem epsilon_band_transport_restrict {a d top : O} {F G : Finset O} {g : O→O}
    (T : EpsilonBandTransport R a d top F g) (S : G⊆F) :
    EpsilonBandTransport R a d top G g :=
  ⟨fun x hx=>T.old x (S hx),fun x hx=>T.new x (S hx),T.anchor,
    fun x hx y hy=>T.order x (S hx) y (S hy),
    fun x hx y hy z hz=>T.add x (S hx) y (S hy) z (S hz),
    fun x hx y hy=>T.tail x (S hx) y (S hy)⟩

theorem finite_diagram_transport_outside_canonical_strips (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    (G : Finset O) (hG : ∀ z∈G,z<a ∧ z<d)
    (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ)
    (K : Finset O)
    (hK : ∀ z∈K, ∃ x∈X, x.val≤z ∧ z<nextEpsLevel hR x.val 0 ∧
      (z≤multipleSuccessorPower x.val 2 (j x+2) ∨ multipleSuccessorPower x.val 2 (j x+3)≤z))
    (hKs : ∀ z∈K, ∀ x∈(EpsTerm.code z).support,
      (x.val<a ∧ x.val<d) ∨ x=⟨a,ea⟩ ∨ x∈X)
    (bands : ∀ x∈X,a < x.val ∧ x.val < nextEpsLevel hR a 1)
    (brackets : ∀ x∈X,
      multipleSuccessorPower x.val 2 (j x+2) ≤ insideCap hR a 1 x.val ∧
      insideCap hR a 1 x.val < multipleSuccessorPower x.val 2 (j x+3)) :
    ∃ g,EpsilonBandTransport R a d (nextEpsLevel hR d 1) (K∪G) g := by
  obtain ⟨g,T⟩ := canonical_band_diagrams_with_enrichment_transfer hR ea ed
    G hG X j K hK hKs bands brackets
  refine ⟨g,epsilon_band_transport_restrict T ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_diagram_transport_outside_canonical_strips
