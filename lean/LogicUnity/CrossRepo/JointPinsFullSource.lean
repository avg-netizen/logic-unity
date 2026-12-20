import LogicUnity.CrossRepo.JointPinsFullFrame

/-!
# Placing the action inside the original measured order

The smaller hull is included literally. The larger cofinal suborder
is a second copy of it with its own native relations. Every
equation on the distinguished subsequence is an equation on the
entire smaller hull.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Source
variable (v : Frame p H f)

noncomputable def chart : H ≃o Set.range f := v.elementary.mono.orderIso f

def old : H → Set.range f := Set.inclusion v.cover

include v in
theorem more (a : H) : ∃ b, a < b := by
  obtain ⟨n,l⟩ := v.cofinal a
  exact ⟨_,l⟩

include v in
theorem carrier : Products.Carrier (Set.range f) := by
  let e := chart v
  have u : ∀ x : Set.range f, ∃ y, x < y := by
    intro x
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨a,l⟩ := more v b
    exact ⟨_,e.strictMono l⟩
  have eq : (Subtype.val : Set.range f → I) = f ∘ e.symm := by
    funext x
    exact congrArg Subtype.val (e.apply_symm_apply x).symm
  constructor
  · rw [eq]
    exact v.elementary.comp (Products.iso_elementary _ u)
  intro n x y
  rw [eq]
  exact (Products.iso_rows e.symm n x y).trans (v.signs _ _ _)

theorem old_at (x : H) : old v x = chart v (v.act v.blocks.mono x) :=
  Subtype.ext (v.back x).symm

theorem elementary_old : Elementary (old v) := by
  intro φ x
  exact ((carrier v).incl φ (old v ∘ x)).symm.trans (v.incl φ x)

theorem pins_old (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (old v ∘ x) (old v ∘ y) :=
  (v.rows n x y).trans ((carrier v).pins n (old v ∘ x) (old v ∘ y)).symm

theorem at_seed (n : ℕ) : (point v.toSeedHull (chart v) (p n)).val = s n :=
  v.at_seed n

theorem old_actions (a : StrictMono q) (b : StrictMono r)
    (t : q ∘ p = p ∘ r) (x : H) :
    push v.toSeedHull (chart v) a (old v x) = old v (v.act b x) := by
  rw [old_at,along]
  exact Subtype.ext (v.act_old a b t x)

theorem old_equiv (a : StrictMono q) (b : StrictMono r) :
    (∀ x, push v.toSeedHull (chart v) a (old v x) = old v (v.act b x)) ↔ q ∘ p = p ∘ r := by
  refine ⟨fun h => ?_,fun t => old_actions v a b t⟩
  apply (v.faithful (a.comp v.blocks.mono) (v.blocks.mono.comp b)).mp
  funext x
  have u := h x
  rw [old_at,old_at,along] at u
  rw [v.act_comp a v.blocks.mono,v.act_comp v.blocks.mono b]
  exact (chart v).injective u

end Source

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.carrier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.elementary_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.pins_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.old_actions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.old_equiv
