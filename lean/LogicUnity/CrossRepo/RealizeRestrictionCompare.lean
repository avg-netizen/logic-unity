import LogicUnity.CrossRepo.RealizeRestrictionGraph

/-!
# Finite tests for inclusion and equality of the old partial graphs

Testing only the named points suffices for inclusion of the graphs on
the whole iterate. A failed test has a witness on a named point.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

def Record.endAt (r t : Record) := max r.early.length t.early.length

def Record.refines (r t : Record) : Bool :=
  (r.step == t.step) && (List.range (r.endAt t)).all fun i =>
    (r.atSlot i).isNone || (r.atSlot i == t.atSlot i)

theorem Record.late (r : Record) (h : r.early.length ≤ i) :
    r.atSlot i = some (i+r.step) := List.getD_eq_default _ _ h

theorem Record.top (r t : Record) :
    r.atSlot (r.endAt t) = some (r.endAt t + r.step) ∧
    t.atSlot (r.endAt t) = some (r.endAt t + t.step) :=
  ⟨r.late (le_max_left _ _),t.late (le_max_right _ _)⟩

theorem refines_iff :
    r.refines t = true ↔ ∀ i k, r.atSlot i = some k → t.atSlot i = some k := by
  simp only [Record.refines,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨d,u⟩ i k h
    by_cases b : i < r.endAt t
    · rcases u i b with q|q
      · rw [h] at q;contradiction
      exact q.symm.trans h
    have a : max r.early.length t.early.length ≤ i := le_of_not_gt b
    rw [r.late ((le_max_left _ _).trans a),d] at h
    rwa [t.late ((le_max_right _ _).trans a)]
  intro h
  have b := h _ _ (r.top t).1
  rw [(r.top t).2,Option.some.injEq,Nat.add_right_inj] at b
  refine ⟨b.symm,fun i _ => ?_⟩
  cases z : r.atSlot i with
  | none => exact .inl rfl
  | some k => exact .inr (h i k z).symm

theorem witness (p : r.refines t = false) :
    ∃ i ≤ r.endAt t, ∃ k, r.atSlot i = some k ∧ t.atSlot i ≠ some k := by
  by_contra! h
  have l := h _ le_rfl _ (r.top t).1
  rw [(r.top t).2,Option.some.injEq,Nat.add_right_inj] at l
  apply Bool.false_ne_true (p.symm.trans (refines_iff.mpr ?_))
  intro i k a
  rcases le_total i (r.endAt t) with m|m
  · exact h i m k a
  rw [r.late ((le_max_left _ _).trans m)] at a
  rwa [t.late ((le_max_right _ _).trans m),l]

def old (C : ComposeLaws E) (j : E.A) (a : Code) : Set (IterUlt U × IterUlt U) :=
  {p | D.onMap E (eval C j a) (D.observe E j p.1) = D.observe E j p.2}

include L

theorem compare (c : check n a = some r) (d : check m b = some t) :
    r.refines t = true ↔ old D C j a ⊆ old D C j b := by
  rw [refines_iff]
  constructor
  · rintro h ⟨x,y⟩ z
    have f : ∀ i ∈ slots x,
        E.act (eval C j b) (κ i) = E.act (eval C j a) (κ i) := by
      intro i e
      have u : Hit E j (eval C j a) i := (D.domain E j _ x).mp ⟨y,Eq.symm z⟩ i e
      obtain ⟨k,l⟩ := u
      exact ((checked j L d i k).mp (h i k ((checked j L c i k).mpr l.symm))).trans l
    change D.onMap E _ (D.observe E j x) = D.observe E j y
    refine Eq.trans ?_ z
    unfold Representation.onMap Representation.observe Representation.includeOld
    rw [Function.comp_apply,D.commute,D.commute,←shift_comp,←shift_comp]
    exact congrArg D.into ((slot_agree _ _ x).mpr f)
  intro h i k d₀
  have z : (s i,s k) ∈ old D C j a :=
    (D.on_orbit E j _ _ _).mpr ((checked j L c i k).mp d₀)
  exact (checked j L d i k).mpr ((D.on_orbit E j _ _ _).mp (h z))

theorem equal (c : check n a = some r) (d : check m b = some t) :
    (r.refines t && t.refines r) = true ↔ old D C j a = old D C j b := by
  rw [Bool.and_eq_true,compare D j L c d,compare D j L d c]
  exact Set.Subset.antisymm_iff.symm

theorem differs (c : check n a = some r) (d : check m b = some t) (v : r.refines t = false) :
    ∃ i ≤ r.endAt t, ∃ k, (s i,s k) ∈ old D C j a ∧ (s i,s k) ∉ old D C j b := by
  obtain ⟨i,l,k,u,h⟩ := witness v
  exact ⟨i,l,k,(D.on_orbit E j _ _ _).mpr ((checked j L c i k).mp u),
    fun e => h ((checked j L d i k).mpr ((D.on_orbit E j _ _ _).mp e))⟩

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.refines_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.witness
#print axioms LogicUnity.CrossRepo.RealizeRestriction.compare
#print axioms LogicUnity.CrossRepo.RealizeRestriction.equal
#print axioms LogicUnity.CrossRepo.RealizeRestriction.differs
