import LogicUnity.CrossRepo.ReflectionDiagramUnmaskedOverlap

/-! If a suitable top exists, the least one is caps-elementarily
indistinguishable from an earlier cap where suitable is false.
Thus the missing high-at-cap bit is not recoverable from the entire
first-order theory of the masked view (conditional on existence). -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder DiagramLanguage Ordinal Order

def capTruth (p : language.Formula Unit) (d : Ordinal.{0}) : Prop := by
  letI := structureOf (view Fact d true)
  exact p.Realize (fun _ => (⟨d,show d ≤ d from le_rfl⟩ : Point d))

def SameCapTheory (e c : Ordinal.{0}) : Prop :=
  ∀ p : language.Formula Unit, capTruth p e ↔ capTruth p c

theorem map_gives_same_cap_theory {e c : Ordinal.{0}}
    (f : Map Fact e c true) (cap : (f.fn ⟨e,show e ≤ e from le_rfl⟩).val = c) :
    SameCapTheory e c := by
  letI E := structureOf (view Fact e true)
  letI C := structureOf (view Fact c true)
  intro p
  have hit : f.fn ⟨e,show e ≤ e from le_rfl⟩ = (⟨c,show c ≤ c from le_rfl⟩ : Point c) :=
    Subtype.ext cap
  have moved := (@FirstOrder.Language.ElementaryEmbedding.map_formula language _ _ E C f Unit p
    (fun _ => (⟨e,show e ≤ e from le_rfl⟩ : Point e)))
  change (p.Realize (fun _ => f.fn ⟨e,show e ≤ e from le_rfl⟩)) ↔
    (p.Realize (fun _ => (⟨e,show e ≤ e from le_rfl⟩ : Point e))) at moved
  rw [hit] at moved
  exact moved.symm

/-- The first occurrence of any property that supplies a proper
reflecting cap cannot be determined by the complete pointed theory
of the masked diagram. -/
theorem least_cap_countermodel {P : Ordinal.{0} → Prop}
    (reflects : ∀ c, P c → ∃ e < c, SameCapTheory e c)
    (someP : ∃ c, P c) :
    ∃ e c, e < c ∧ SameCapTheory e c ∧ ¬ P e ∧ P c := by
  let S : Set Ordinal.{0} := {d | P d}
  have nonempty : S.Nonempty := someP
  let c := wellFounded_lt.min S nonempty
  have hc : P c := (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → _ → Prop)).prop_min nonempty
  obtain ⟨e,ec,theory⟩ := reflects c hc
  refine ⟨e,c,ec,theory,?_ ,hc⟩
  intro he
  exact (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → _ → Prop)).not_lt_min S he ec

def SuitableAt (c : Ordinal.{0}) : Prop :=
  ∃ a b e g : Ordinal.{0}, Fact [a,b,e,g,c] 2

theorem suitable_reflects_cap (c : Ordinal.{0}) (h : SuitableAt c) :
    ∃ e < c, SameCapTheory e c := by
  obtain ⟨a,b,e,g,row⟩ := h
  let xs : List Ordinal.{0} := [a,b,e,g,c]
  have H := (fact_iff_candidate (show xs.getLast? = some c from rfl)).mp row
  change candidate Fact c xs 2 true at H
  obtain ⟨_,_,_,d,_,_,dc,f,pins⟩ := H
  exact ⟨d,dc,map_gives_same_cap_theory (show Map Fact d c true from f) pins.cap⟩

/-- The set of suitable tops is cap-theory invariant exactly if it
is empty. This forbids more than just a single first-order formula. -/
theorem suitable_capTheory_invariant_iff_empty :
    (∀ e c, SameCapTheory e c → (SuitableAt e ↔ SuitableAt c)) ↔
      ∀ c, ¬ SuitableAt c := by
  constructor
  · intro invari c hc
    obtain ⟨e,d,_,same,notE,yesD⟩ := least_cap_countermodel suitable_reflects_cap ⟨c,hc⟩
    exact notE ((invari e d same).mpr yesD)
  · intro empty e c _
    exact iff_of_false (empty _) (empty _)

theorem suitable_firstOrder_detectable_iff_empty :
    (∃ p : language.Formula Unit, ∀ c, capTruth p c ↔ SuitableAt c) ↔
      ∀ c, ¬ SuitableAt c := by
  constructor
  · rintro ⟨p,defn⟩
    apply suitable_capTheory_invariant_iff_empty.mp
    intro e c same
    exact (defn e).symm.trans ((same p).trans (defn c))
  · intro empty
    refine ⟨⊥,fun c => ?_⟩
    have no : ¬ capTruth (⊥ : language.Formula Unit) c := by
      letI := structureOf (view Fact c true)
      simp [capTruth]
    exact iff_of_false no (empty c)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.least_cap_countermodel
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.suitable_capTheory_invariant_iff_empty
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.suitable_firstOrder_detectable_iff_empty
