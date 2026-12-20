import LogicUnity.CrossRepo.JointPinsFullNatural

/-!
# Recovering all reindexing equations from a single increasing sequence

The new projection is defined on a full native hull, with the old
hull included literally in its range. It realizes exactly the pairs
of reindexings whose actions commute on the given sequence.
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


structure Placement (p : ℕ → ℕ) (e : ℕ → I) : Prop where
  blocks : Blocks p
  mono : StrictMono e
  axis : ∀ i, e (p i) = s i

structure Copy (p : ℕ → ℕ) (e : ℕ → I) (H : Set I) (f : H → I) : Prop
    extends Frame p H f where
  place : Placement p e
  along : ∀ {q r : ℕ → ℕ} (a : StrictMono q) (b : StrictMono r),
    (∀ x, f (toSeedHull.act a x) = shift M r b (f x)) ↔
      ∀ i, e (q i) = shift M r b (e i)
  points : ∀ i, slots (f (toSeedHull.point i)) = slots (e i)
  across : ∀ {q r : ℕ → ℕ} (a : StrictMono q) (b : StrictMono r) i j,
    shift M q a (f (toSeedHull.point i)) < shift M r b (f (toSeedHull.point j)) ↔
      shift M q a (e i) < shift M r b (e j)

variable {e : ℕ → IterUlt M}

theorem Placement.copy (t : Placement p e) (h : SeedHull H) (b : #H ≤ #Ω) :
    ∃ f : H → I, Copy p e H f := by
  have w : s 0 ≤ e 0 := (t.axis 0).symm.trans_le (t.mono.monotone t.blocks.zero.le)
  obtain ⟨u,g,d⟩ := Thin.projection h t.mono w b
  have a : Frame p H (g ∘ Subtype.val) := by
    refine ⟨h,t.blocks,?_,?_,fun x => d.back t.blocks t.axis x.property⟩
    · intro φ x
      exact (d.diagram.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans
        (h.incl φ x)
    intro n x y
    exact (h.rows _ _ _).trans (d.diagram.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  refine ⟨_,a,t,?_,?_,?_⟩
  · intro q r aq br
    refine ⟨fun v i => ?_,fun z x => d.commutes x.property aq br z⟩
    apply (d.recover br i (q i)).mp
    have y := v (h.point i)
    rw [h.act_point] at y
    exact y
  · intro i
    change slots (g (s i)) = _
    rw [d.target,Thin.dependencies d.strict]
  intro q r aq br i j
  change shift M q aq (g (s i)) < shift M r br (g (s j)) ↔ _
  rw [d.target,d.target,←Thin.natural,←Thin.natural,(Thin.mono d.strict).lt_iff_lt]

namespace Copy
variable (v : Copy p e H f)
local notation "c" => Source.chart v.toFrame

theorem shifted (a : StrictMono q) (b : StrictMono r) :
    (∀ x : Set.range f, (push v.toSeedHull c a x).val = shift M r b x.val) ↔
      ∀ i, e (q i) = shift M r b (e i) := by
  rw [←v.along a b]
  constructor
  · intro u x
    have h := u (c x)
    rw [Full.along] at h
    exact h
  intro u x
  obtain ⟨x,rfl⟩ := (c).surjective x
  rw [Full.along]
  exact u x

end Copy

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Placement.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Copy.shifted
