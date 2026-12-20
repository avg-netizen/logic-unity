import LogicUnity.CrossRepo.JointPinsCardinalNative

/-!
# Realization and sharp coverage below the selector size

The countable address and table tests continue to suffice throughout
this range. If the selector and signed thresholds coincide, the size
condition is sharp for obtaining solutions around every prescribed
set. No restriction on the size of an attempted larger carrier can
remove the obstruction.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
namespace Native
variable {S : Set ℕ} {e : ℕ → IterUlt M} {B : EmbeddingAlgebra.{0,v} ℕ} {z : B.A}
variable {T : Set (IterUlt M)} {c : Cardinal.{u}}
variable (l : ℵ₀ ≤ c) (a : #T ≤ c) (m : c < selectorSize M)
include l a m

theorem tracked (t : Tracks S B z e) (b : kappa B z 0 = 0) :
    ∃ (H : Set I) (f : H → I), T ⊆ H ∧ #(Set.range f) ≤ c ∧
      PairSlots.Reflect H ∧ Full.Copy (kappa B z) e H f := by
  obtain ⟨H,y,d,v⟩ := PairSlots.reflect_hull l a
  obtain ⟨g,w⟩ := Symmetric.copy (t.place b) v.toSeedHull (d.trans_lt m)
  exact ⟨H,g,y,mk_range_le.trans d,v,w⟩

theorem criterion : Addresses M S ↔ NativeOn S T c := by
  refine ⟨?_,NativeOn.addresses⟩
  rintro ⟨L,e,t⟩
  obtain ⟨H,f,y,d,h,v⟩ := tracked l a m t (at_zero L)
  have u : Laver (initial L) (ops L) := laver _
  obtain ⟨B,C,z,w,k,r,_⟩ := compatible _ _ v h t u
  exact ⟨H,_,B,C,z,y,d,w,k,r⟩

theorem faithful (v : Entries M S) : FaithfulOn S T c := by
  obtain ⟨L,e,t⟩ := v
  obtain ⟨H,f,y,d,h,v⟩ := tracked l a m t (generator L).zero
  obtain ⟨B,C,z,_,_,r,u⟩ := compatible _ _ v h t (RealizeQiUniversality.laws L)
  exact ⟨H,_,B,C,z,y,d,u (fun _ _ w => Subtype.ext w),r⟩

theorem critical : NativeOn Set.univ T c ↔ Limit.Critical :=
  (criterion l a m).symm.trans (Limit.addresses M)

theorem roots : NativeOn Set.univ T c ↔ Limit.Stages.AllRoots :=
  (critical l a m).trans Limit.Stages.critical_iff

theorem table (h : Limit.Tables) : FaithfulOn Set.univ T c :=
  faithful l a m ((Limit.entries M).mpr h)

omit a m

theorem measured_iff (h : threshold M = selectorSize M) :
    (∀ T : Set I, #T ≤ c → MeasuredOn T c) ↔ c < selectorSize M := by
  refine ⟨fun v => lt_of_not_ge fun w => ?_,fun b _ t => Paired.measured_domain l t b⟩
  obtain ⟨F,e,n⟩ := (signed_exact M).1
  exact n (signed_measured (v F (e.trans_le (h.trans_le w))))

theorem native_iff (h : threshold M = selectorSize M) :
    (∀ T : Set I, #T ≤ c → NativeOn S T c) ↔ Addresses M S ∧ c < selectorSize M := by
  refine ⟨fun v => ⟨(v ∅ (by simp)).addresses,lt_of_not_ge fun w => ?_⟩,
    fun p _ t => (criterion l t p.2).mp p.1⟩
  obtain ⟨F,e,n⟩ := (signed_exact M).1
  exact n (signed_native (v F (e.trans_le (h.trans_le w))))

theorem all_iff (h : threshold M = selectorSize M) :
    (∀ T : Set I, #T ≤ c → NativeOn Set.univ T c) ↔
      Limit.Stages.AllRoots ∧ c < selectorSize M :=
  (native_iff l h).trans (and_congr_left' ((Limit.addresses M).trans Limit.Stages.critical_iff))

theorem faithful_iff (h : threshold M = selectorSize M) (v : Entries M S) :
    (∀ T : Set I, #T ≤ c → FaithfulOn S T c) ↔ c < selectorSize M :=
  ⟨fun f => ((native_iff l h).mp fun T b => (f T b).native).2,
    fun p _ b => faithful l b p v⟩

theorem maximal (p : pseudoNumber Ω = 2 ^ #Ω) :
    ((∀ T : Set I, #T ≤ c → MeasuredOn T c) ↔ c < 2 ^ #Ω) ∧
    ((∀ T : Set I, #T ≤ c → NativeOn Set.univ T c) ↔
      Limit.Stages.AllRoots ∧ c < 2 ^ #Ω) ∧
    (Limit.Tables → ((∀ T : Set I, #T ≤ c → FaithfulOn Set.univ T c) ↔ c < 2 ^ #Ω)) := by
  have w := (exact_of_max_pseudo M p).1
  have b := (cardinal_chain M).2.1
  have e := le_antisymm ((selector_le_threshold M).trans_eq w) (p.symm.trans_le b)
  have h := w.trans e.symm
  simpa only [e] using And.intro (measured_iff l h) (And.intro (all_iff l h)
    (fun t : Limit.Tables => faithful_iff l h ((Limit.entries M).mpr t)))

end Native

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.tracked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.roots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.table
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.measured_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.native_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.all_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.faithful_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.maximal
