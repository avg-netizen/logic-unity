import LogicUnity.CrossRepo.JointPinsFullCopy
import LogicUnity.CrossRepo.JointPinsFullTracks

/-!
# Realizing an arbitrary tracked index algebra on an internal domain

The new projection works for all its actions. On any prescribed
family of orbit words the original omissions hold throughout the
entire domain, including points outside the input hull.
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
open RealizeQiUniversality (initial root ops build)
variable {S : Set ℕ} {e : ℕ → IterUlt M}
variable {B : EmbeddingAlgebra.{0,w} ℕ} {z : B.A}


theorem Tracks.place (t : Tracks S B z e) (b : kappa B z 0 = 0) :
    Placement (kappa B z) e :=
  ⟨⟨kappa_strictMono B z,b⟩,t.mono,t.axis⟩

theorem Tracks.copy (t : Tracks S B z e) (b : kappa B z 0 = 0)
    {T : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ) (a : #T ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H : Set I) (f : H → I), T ⊆ H ∧ #(Set.range f) ≤ κ ∧
      PairSlots.Reflect H ∧ Copy (kappa B z) e H f := by
  obtain ⟨H,y,d,v⟩ := PairSlots.reflect_hull l a
  obtain ⟨g,w⟩ := (t.place b).copy v.toSeedHull (d.trans m)
  exact ⟨H,g,y,mk_range_le.trans d,v,w⟩

variable (B : EmbeddingAlgebra.{0,w} ℕ) (z : B.A) (v : Copy (kappa B z) e H f)
local notation "D" => algebra v.toSeedHull (Source.chart v.toFrame) B

theorem tracked_iff (S : Set ℕ) :
    Matches S (Set.range f) D z ↔ Tracks S B z e := by
  have t (n) : (∀ x : Set.range f, ((D).act (uWord D z n) x).val = omitSlot M n x.val) ↔
      ∀ i, e (B.act (uWord B z n) i) = omitSlot M n (e i) := by
    rw [word]
    exact v.shifted (B.act_strictMono _) (skipAt_mono _)
  constructor
  · exact fun h => ⟨v.place.mono,v.place.axis,fun n l => (t n).mp (h.keeps _ l)⟩
  exact fun h => ⟨Subtype.strictMono_coe _,Source.orbit_seed B z v.toFrame,
    fun n l => (t n).mpr (h.keeps _ l)⟩

include v in
theorem compatible (h : PairSlots.Reflect H) (t : Tracks S B z e)
    {C : ComposeLaws B} (u : Laver B C) :
    ∃ (Q : EmbeddingAlgebra.{u,w} (Set.range f)) (c : ComposeLaws Q) (x : Q.A),
      Pattern H (Set.range f) Q x ∧ Laver Q c ∧ Matches S (Set.range f) Q x ∧
      (Function.Injective B.act → Solution H (Set.range f) Q c x) := by
  have a : Pattern H (Set.range f) D z := Source.pattern B z v.toFrame h
  have g := laws v.toSeedHull (Source.chart v.toFrame) B u
  refine ⟨D,_,z,a,g,(tracked_iff B z v S).mpr t,fun i => ?_⟩
  have j := injective v.toSeedHull (Source.chart v.toFrame) B i
  exact ⟨a,g,j,fun d b => j.eq_iff.trans (free D z (leveled_of_F a.forces) d b)⟩

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Tracks.place
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Tracks.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.tracked_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.compatible
