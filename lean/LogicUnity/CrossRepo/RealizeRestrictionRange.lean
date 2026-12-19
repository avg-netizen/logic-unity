import LogicUnity.CrossRepo.RealizeRestrictionHoles

/-!
# Range of the restriction operation on compiler expressions

The possible old domains and, separately, all possible total actions
on the old model. A domain has a unique finite set of forbidden slots.
A total action is a finite composite of the elementary insertions.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} (C : ComposeLaws E) (j : E.A)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

def returns (w : Code) (x : IterUlt U) : Prop :=
  D.onMap E (eval C j w) (D.observe E j x) ∈ Set.range (D.observe E j)

def avoids (F : Finset ℕ) (x : IterUlt U) := ∀ i ∈ slots x, i ∉ F

omit [WellFoundedLT Ω] in
theorem avoids_seed (F : Finset ℕ) (i : ℕ) : avoids F (s i) ↔ i ∉ F := by
  simp [avoids,slots_seed]

omit [WellFoundedLT Ω] in
theorem detects {F G : Finset ℕ} (h : ∀ x : IterUlt U, avoids F x ↔ avoids G x) : F = G := by
  ext i
  exact not_iff_not.mp (by simpa only [avoids_seed] using h (s i))

theorem forbidden (w : Code) : ∃! F, ∀ x, returns D C j w x ↔ avoids F x := by
  have h := (holes_exact C j {i | ¬Hit E j (eval C j w) i}).mp ⟨w,fun _ => Iff.rfl⟩
  have e (x) : returns D C j w x ↔ avoids h.toFinset x := by
    simp [returns,D.domain,avoids,h.mem_toFinset]
  exact ⟨_,e,fun _ u => detects fun x => (u x).symm.trans (e x)⟩

theorem holes_all (V : Set (IterUlt U)) :
    (∃ w, ∀ x, returns D C j w x ↔ x ∈ V) ↔
      ∃ F, ∀ x, x ∈ V ↔ avoids F x := by
  constructor
  · rintro ⟨w,t⟩
    obtain ⟨F,h,_⟩ := forbidden D C j w
    exact ⟨F,fun x => (t x).symm.trans (h x)⟩
  rintro ⟨F,h⟩
  refine ⟨avoiding F 1,fun x => ?_⟩
  rw [returns,D.domain,h,avoids]
  exact forall₂_congr fun i _ => avoiding_iff C j _ Nat.one_pos i

theorem action_iff (w : Code) {f : ℕ → ℕ} (m : StrictMono f) :
    (∀ x, D.onMap E (eval C j w) (D.observe E j x) = D.observe E j (shift U f m x)) ↔
      Acts C j w f := by
  constructor
  · intro h i
    apply (D.on_orbit E j _ _ _).mp
    rw [h,shift_seed]
  exact fun h x => D.actOld (kappa_strictMono E j) (E.act_strictMono _) m h x

theorem all_total (f : ℕ → ℕ) (m : StrictMono f) :
    (∃ w, ∀ x, D.onMap E (eval C j w) (D.observe E j x) = D.observe E j (shift U f m x)) ↔
      ∃ n > 0, ∃ b, ∀ i ≥ b, f i = i+n := by
  rw [exists_congr (fun w => action_iff D C j w m),total_iff,TotalMap,and_iff_right m]

theorem total_returns (w : Code) :
    (∀ x, returns D C j w x) ↔ ∀ i, Hit E j (eval C j w) i := by
  refine ⟨fun h i => (D.seed_domain E j _ _).mp (h (s i)),fun h x => ?_⟩
  exact (D.domain E j _ x).mpr fun i _ => h i

theorem total_shift {w : Code} (h : ∀ x, returns D C j w x) :
    ∃ f, ∃ m : StrictMono f, ∀ x,
      D.onMap E (eval C j w) (D.observe E j x) = D.observe E j (shift U f m x) := by
  obtain ⟨f,e⟩ := tot_action C j ((total_returns D C j w).mp h)
  have m := ((total_iff C j f).mp ⟨w,e⟩).1
  exact ⟨f,m,(action_iff D C j w m).mpr e⟩

theorem pure_total (a : LTerm) (h : ∀ x, returns D C j (RealizeQiComparison.pure a) x) :
    ∃ p, ∃ m : StrictMono (skip p), ∀ x,
      D.onMap E (eval C j (RealizeQiComparison.pure a)) (D.observe E j x) =
        D.observe E j (shift U (skip p) m x) := by
  obtain ⟨p,e⟩ := unit_total C j ((total_returns D C j _).mp h) (length_pure a)
  have m := ((total_iff C j _).mp ⟨_,e⟩).1
  exact ⟨p,m,(action_iff D C j _ m).mpr e⟩

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.detects
#print axioms LogicUnity.CrossRepo.RealizeRestriction.forbidden
#print axioms LogicUnity.CrossRepo.RealizeRestriction.holes_all
#print axioms LogicUnity.CrossRepo.RealizeRestriction.action_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.all_total
#print axioms LogicUnity.CrossRepo.RealizeRestriction.total_returns
#print axioms LogicUnity.CrossRepo.RealizeRestriction.total_shift
#print axioms LogicUnity.CrossRepo.RealizeRestriction.pure_total
