import LogicUnity.CrossRepo.DotRecoverFullGapQuotient
namespace LogicUnity.CrossRepo.DotRecoverFullLowerAction
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (A : Action K α)

/-- The two adjoints retract: the least upper preimage of a
lower image is exactly the original cut. -/
theorem pre_lower (a : K) (y : α) : pre A a (lowerImage A a y)=y := by
  apply le_antisymm
  · exact (pre_iff A a _ _).mpr (lower_bound A a y)
  · exact lower_mem A a y

theorem lower_gap_bounds (a : K) (x : α) :
    lowerImage A a (pre A a x)≤x ∧ x≤A.act a (pre A a x) :=
  ⟨(lower_iff A a _ _).mpr le_rfl,ceiling_ge _ _ _⟩

/-- A point strictly above the left endpoint of its own gap
forces that left endpoint to be omitted by the original map. -/
theorem endpoint_omitted {a : K} {x : α}
    (N : x∉Set.range (lowerImage A a)) :
    lowerImage A a (pre A a x)∉Set.range (A.act a) := by
  rintro ⟨z,E⟩
  let y := pre A a x
  have Z : z=y := by
    have H := congrArg (pre A a) E
    rw [pre_act,pre_lower] at H
    exact H
  subst z
  have P := lower_gap_bounds A a x
  have F : x=lowerImage A a y := le_antisymm (P.2.trans E.le) P.1
  exact N ⟨y,F.symm⟩

/-- The exact equalizer/range law descends to the lower-image
action. This is a new nontrivial strictness proof: at any
nonimage cut, the omitted original range gap determines a
strict separation of the two lower images. -/
theorem lower_range_eq (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (T : TransportsThreshold A) (R : ReflectsApplicationRange A) (a : K) (x : α) :
    x∈Set.range (lowerImage A a)↔lowerImage A a x=lowerImage A (A.app a a) x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (lower_braid A comp C a a y).symm
  · intro E
    by_contra N
    let y := pre A a x
    let l := lowerImage A a y
    have Bounds := lower_gap_bounds A a x
    have L : l<x := lt_of_le_of_ne Bounds.1 (fun H=>N ⟨y,H⟩)
    have Q : l∉Set.range (A.act a) := endpoint_omitted A N
    have P₀ : A.act (A.app a a) l<A.act a l := by
      apply (outside_pre_iff A a
        (fun K=>Q ((preserves_range A R a a l).mp K)) l).mpr
      rw [gap_action A T R a a Q,pre_lower]
    have M (v : α) (V : v<x) : A.act (A.app a a) v<A.act a l := by
      rcases lt_or_ge v l with G|G
      · exact ((A.strict (A.app a a)) G).trans P₀
      · have P : pre A a v=y := by
          apply le_antisymm
          · exact (pre_iff A a _ _).mpr (V.le.trans Bounds.2)
          · exact (lower_iff A a _ _).mp G
        have Nv : v∉Set.range (A.act a) := by
          rintro ⟨w,rfl⟩
          rw [pre_act] at P
          subst w
          exact V.not_ge Bounds.2
        apply (outside_pre_iff A a
          (fun K=>Nv ((preserves_range A R a a v).mp K)) l).mpr
        rw [gap_action A T R a a Nv,P]
    have U : lowerImage A (A.app a a) x≤A.act a l := (lower_spec A _ _ _).mpr M
    have G : A.act a l<lowerImage A a x :=
      (lower_spec A a x _).mp le_rfl l L
    exact G.not_ge (E ▸ U)

/-- The lower-image quotient is itself an action with the
braid law and exact equalizer/range law. -/
noncomputable def lowerAction (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (T : TransportsThreshold A) (R : ReflectsApplicationRange A) : Action K α where
  act := lowerImage A
  app := A.app
  strict := lower_strict A
  braid := lower_braid A comp C
  range_eq := lower_range_eq A comp C T R

/-- Take the left adjoints of the original threshold transport
identity. This holds on all cuts, not only omitted ones. -/
theorem adjoint_transport (T : TransportsThreshold A) (a b : K) (x : α) :
    lowerImage A b (pre A a x)=pre A a (lowerImage A (A.app a b) x) := by
  have E (u : α) : lowerImage A b (pre A a x)≤u↔
      pre A a (lowerImage A (A.app a b) x)≤u := by
    rw [lower_iff,pre_iff,pre_iff,lower_iff]
    have H : A.act a (pre A b u)=pre A (A.app a b) (A.act a u) := T a b u
    rw [H]
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)

/-- Taking the left adjoints once more gives threshold
transport for the new lower-image action itself. -/
theorem lower_transports (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (T : TransportsThreshold A) (R : ReflectsApplicationRange A) :
    TransportsThreshold (lowerAction A comp C T R) := by
  intro a b t
  let L := lowerAction A comp C T R
  change lowerImage A a (pre L b t)=pre L (A.app a b) (lowerImage A a t)
  have E (u : α) : lowerImage A a (pre L b t)≤u↔pre L (A.app a b) (lowerImage A a t)≤u := by
    rw [lower_iff,pre_iff,pre_iff]
    change t≤lowerImage A b (pre A a u)↔lowerImage A a t≤lowerImage A (A.app a b) u
    rw [lower_iff,adjoint_transport A T]
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)

/-- Extensional left distributivity is inherited under lower
images because the adjoints of equal maps are equal. -/
def LDAction : Prop :=
  ∀ a b c,A.act (A.app a (A.app b c))=A.act (A.app (A.app a b) (A.app a c))

theorem lower_ext {a b : K} (E : A.act a=A.act b) :
    lowerImage A a=lowerImage A b := by
  have P (x : α) : pre A a x=pre A b x := by
    have Q (y : α) : pre A a x≤y↔pre A b x≤y := by rw [pre_iff,pre_iff,E]
    exact le_antisymm ((Q _).mpr le_rfl) ((Q _).mp le_rfl)
  funext x
  have Q (y : α) : lowerImage A a x≤y↔lowerImage A b x≤y := by rw [lower_iff,lower_iff,P]
  exact le_antisymm ((Q _).mpr le_rfl) ((Q _).mp le_rfl)

theorem lower_LD (comp : K→K→K)
    (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (T : TransportsThreshold A) (R : ReflectsApplicationRange A) (H : LDAction A) :
    LDAction (lowerAction A comp C T R) :=
  fun a b c=>lower_ext A (H a b c)

/-- Range reflection for application follows from the exact
self-application equalizer, extensional LD and the braid law.
It need not be separately assumed at the next level. -/
theorem reflects_of_LD (H : LDAction A) : ReflectsApplicationRange A := by
  intro a b x
  rw [A.range_eq,A.range_eq]
  rw [←H a b b,A.braid,A.braid,(A.strict a).injective.eq_iff]

/-- All the interfaces needed to repeat the gap quotient. -/
structure ClosedAction (K α : Type*) [LinearOrder α] [WellFoundedLT α] where
  act : Action K α
  comp : K→K→K
  composition : ∀ a b x,act.act (comp a b) x=act.act a (act.act b x)
  transports : TransportsThreshold act
  ld : LDAction act

noncomputable def ClosedAction.lower (S : ClosedAction K α) : ClosedAction K α where
  act := lowerAction S.act S.comp S.composition S.transports (reflects_of_LD S.act S.ld)
  comp := S.comp
  composition := lower_comp S.act S.comp S.composition
  transports := lower_transports S.act S.comp S.composition S.transports (reflects_of_LD S.act S.ld)
  ld := lower_LD S.act S.comp S.composition S.transports (reflects_of_LD S.act S.ld) S.ld

noncomputable def ClosedAction.iterate (S : ClosedAction K α) : ℕ→ClosedAction K α
  | 0 => S
  | n+1 => (S.iterate n).lower

#print axioms lower_range_eq
#print axioms lower_transports
#print axioms reflects_of_LD
#print axioms ClosedAction.iterate
end LogicUnity.CrossRepo.DotRecoverFullLowerAction
