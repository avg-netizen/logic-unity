import LogicUnity.CrossRepo.JointPinsFullSource

/-!
# Which images of old points are old?

A single finite test on the least support of the input detects return
to the smaller hull. The test works for every lifted action.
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


theorem graph (a : StrictMono q) (x y : H) :
    (push v.toSeedHull (chart v) a (old v x)).val = y.val ↔
      shift M _ (a.comp v.blocks.mono) x.val = shift M _ v.blocks.mono y.val := by
  change _ = (old v y).val ↔ _
  rw [Subtype.val_injective.eq_iff,old_at,old_at,along,(chart v).injective.eq_iff,
    ←v.act_comp a v.blocks.mono]
  exact Subtype.ext_iff

theorem trace (w : PairSlots.Reflect H) (a : StrictMono q) (x : H) :
    (push v.toSeedHull (chart v) a (old v x)).val ∈ H ↔
      ∀ i ∈ slots x.val, q (p i) ∈ Set.range p := by
  have t : (push v.toSeedHull (chart v) a (old v x)).val ∈ H ↔
      shift M _ (a.comp v.blocks.mono) x.val ∈ Set.range (shift M _ v.blocks.mono) := by
    constructor
    · intro m
      exact ⟨_,((graph v a x ⟨_,m⟩).mp rfl).symm⟩
    rintro ⟨y,h⟩
    have g : y ∈ H := w.reflects v.blocks.mono _ (h.symm ▸ w.maps (a.comp v.blocks.mono) x.property)
    exact ((graph v a x ⟨y,g⟩).mpr h.symm).symm ▸ g
  rw [t,range_iff,slots_shift]
  constructor
  · exact fun h i m => h _ (Finset.mem_image_of_mem _ m)
  intro h _ m
  obtain ⟨i,z,rfl⟩ := Finset.mem_image.mp m
  exact h i z

theorem stays (w : PairSlots.Reflect H) (a : StrictMono q) :
    (∀ x, (push v.toSeedHull (chart v) a (old v x)).val ∈ H) ↔
      ∃ r, ∃ b : StrictMono r, ∀ x,
        push v.toSeedHull (chart v) a (old v x) = old v (v.act b x) := by
  constructor
  · intro h
    have l (i : ℕ) : ∃ j, p j = q (p i) :=
      (trace v w a (v.point i)).mp (h _) i (by
        change i ∈ slots (s i)
        rw [slots_seed]
        exact Finset.mem_singleton_self _)
    choose r e using l
    have b : StrictMono r := by
      intro i j u
      exact v.blocks.mono.lt_iff_lt.mp (by rw [e,e];exact a (v.blocks.mono u))
    exact ⟨r,b,(old_equiv v a b).mpr (funext fun i => (e i).symm)⟩
  rintro ⟨r,b,t⟩ x
  rw [t]
  exact (v.act b x).property

theorem old_comparison (a : StrictMono q) (b : StrictMono r) (x : H) :
    push v.toSeedHull (chart v) a (old v x) = push v.toSeedHull (chart v) b (old v x) ↔
      ∀ i ∈ slots x.val, q (p i) = r (p i) := by
  rw [old_at,along,along,(chart v).injective.eq_iff,←v.act_comp a v.blocks.mono,
    ←v.act_comp b v.blocks.mono,Subtype.ext_iff]
  exact slot_agree (a.comp v.blocks.mono) (b.comp v.blocks.mono) _

end Source

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.trace
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.stays
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.old_comparison
