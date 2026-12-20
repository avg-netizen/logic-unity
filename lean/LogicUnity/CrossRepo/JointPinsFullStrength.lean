import LogicUnity.CrossRepo.JointPinsFullPattern

/-!
# Full application on small internal domains is equivalent to total Laver F

The hypothesis about the old functions applies to the smaller hull.
The larger domain lies inside the unchanged iterate. Necessity uses
only local finiteness of the generated critical points.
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

theorem from_local {X : Type v} [LinearOrder X] [WellFoundedLT X]
    (B : EmbeddingAlgebra X) (z : B.A)
    (u : LocallyFinite (Set.range (B.crit ∘ term B z))) : FTotal := by
  have l : LocallyFinite (Set.range (gamma B z)) := by
    intro y
    refine (u y).subset ?_
    rintro _ ⟨⟨n,rfl⟩,t⟩
    exact ⟨⟨shiftWord (2^n-1),rfl⟩,t⟩
  exact (cofinal_iff B z).mpr (fun _ => (RealizePair.finite_range (strict B z)).mp l _)

theorem Pattern.forces {B : EmbeddingAlgebra A} {z : B.A} (v : Pattern H A B z) : FTotal :=
  from_local B z (fun y => (v.bounded y).subset (fun _ l =>
    ⟨(Set.range_comp_subset_range ..) l.1,l.2⟩))

theorem choose_hull {T : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #T ≤ κ) (m : κ ≤ #Ω) (d : Blocks p) :
    ∃ (H : Set I) (f : H → I), T ⊆ H ∧ #(Set.range f) ≤ κ ∧
      PairSlots.Reflect H ∧ Inside p H f := by
  obtain ⟨H,t,g,v⟩ := PairSlots.reflect_hull l b
  obtain ⟨f,h⟩ := v.toSeedHull.project (g.trans m) d
  exact ⟨H,f,t,mk_range_le.trans g,v,h⟩

theorem generator (L : Leveled) : Blocks (kappa (system L) (gen L)) :=
  ⟨kappa_strictMono _ _,RealizeQiUniversality.slot_gamma L 0⟩

theorem solve (L : Leveled) (h : PairSlots.Reflect H)
    (v : Frame (kappa (system L) (gen L)) H f) :
    ∃ (B : EmbeddingAlgebra.{u,0} (Set.range f)) (C : ComposeLaws B) (z : B.A),
      Solution H (Set.range f) B C z := by
  let e := Source.chart v
  let B := algebra h.toSeedHull e (system L)
  let C := composition h.toSeedHull e (system L) (compositions L)
  let z : B.A := gen L
  have g : Function.Injective B.act := injective _ _ _ (fun _ _ a => Subtype.ext a)
  exact ⟨B,C,z,Source.pattern _ _ v h,laws _ _ _ (RealizeQiUniversality.laws L),g,
    fun d b => g.eq_iff.trans (free B z L d b)⟩

theorem strength {T : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #T ≤ κ) (m : κ ≤ #Ω) :
    FTotal ↔ ∃ (H A : Set I) (B : EmbeddingAlgebra.{u,0} A) (C : ComposeLaws B) (z : B.A),
      T ⊆ H ∧ #A ≤ κ ∧ Solution H A B C z := by
  constructor
  · intro t
    let L := leveled_of_F t
    obtain ⟨H,f,a,g,h,v⟩ := choose_hull l b m (generator L)
    obtain ⟨B,C,z,p⟩ := solve L h (Frame.ofInside v)
    exact ⟨H,_,B,C,z,a,g,p⟩
  rintro ⟨_,_,_,_,_,_,_,v⟩
  exact v.forces

theorem countable {T : Set I} (b : T.Countable) :
    FTotal ↔ ∃ (H A : Set I) (B : EmbeddingAlgebra.{u,0} A) (C : ComposeLaws B) (z : B.A),
      T ⊆ H ∧ A.Countable ∧ Solution H A B C z := by
  haveI := infinite_base M
  simpa only [le_aleph0_iff_set_countable] using
    (strength le_rfl (le_aleph0_iff_set_countable.mpr b) (aleph0_le_mk Ω))

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.from_local
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.forces
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.choose_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.generator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.solve
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.strength
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.countable
