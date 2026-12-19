import LogicUnity.CrossRepo.RealizeObserverTransport

/-!
# Idempotent witnesses as names of actual marked points

The same name is recognized by the maximal initial segment on which
its experiments agree with the direct tests. Order and equality can
be computed at the level of the two profiles.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

variable {P Q R : Ultrafilter Stack} {x y z : Y}

def AtMark (P : Ultrafilter Stack) (n : ℕ) := FreeIdem P ∧ lim P profile = edge n

def Finite (P : Ultrafilter Stack) := ∃ n, AtMark P n

def Names (P : Ultrafilter Stack) (x : Y) := ∃ n, AtMark P n ∧ x = mark D j n

def Same (P Q : Ultrafilter Stack) := lim P profile = lim Q profile

def Before (P Q : Ultrafilter Stack) :=
  comp (lim P profile) (lim Q profile) = lim P profile ∧ ¬ Same P Q


theorem attainable (n : ℕ) : ∃ P, AtMark P n := (realize_idem _).mpr (idem_edge n)

theorem names_mark (h : AtMark P n) : Names D j P (mark D j n) := ⟨n,h,rfl⟩

theorem marks_named (n : ℕ) : ∃ P, Names D j P (mark D j n) := by
  obtain ⟨P,e⟩ := attainable n
  exact ⟨P,names_mark D j e⟩

theorem Names.free (h : Names D j P x) : FreeIdem P := by
  obtain ⟨_,e,_⟩ := h
  exact e.1

theorem Names.finite (h : Names D j P x) : Finite P := by
  obtain ⟨_,e,_⟩ := h
  exact ⟨_,e⟩

theorem named_of (h : Finite P) : ∃ x, Names D j P x := by
  obtain ⟨n,e⟩ := h
  exact ⟨_,names_mark D j e⟩

variable {D j}

theorem Names.same (h : Names D j P x) (g : Names D j Q y) : Same P Q ↔ x = y := by
  obtain ⟨i,u,rfl⟩ := h
  obtain ⟨k,v,rfl⟩ := g
  rw [Same,u.2,v.2,edge_inj,(mark_mono D j).injective.eq_iff]

theorem Names.before (h : Names D j P x) (g : Names D j Q y) : Before P Q ↔ x < y := by
  rw [Before,h.same g]
  obtain ⟨i,u,rfl⟩ := h
  obtain ⟨k,v,rfl⟩ := g
  rw [u.2,v.2,edge_comp,edge_inj,min_eq_left_iff,(mark_mono D j).lt_iff_lt,
    (mark_mono D j).injective.eq_iff,lt_iff_le_and_ne]

theorem Names.unique (h : Names D j P x) (g : Names D j P y) : x = y :=
  (h.same g).mp rfl

include L in
theorem Names.image (h : Names D j P x) (c : Code) :
    Names D j (liftList c P) (D.onMap E (W c) x) := by
  obtain ⟨n,t,rfl⟩ := h
  let H := RealizeHull.levels E j
  refine ⟨_,⟨lift_idempotent c t.1,?_⟩,act_mark D j L H c n⟩
  rw [lift_profile,t.2,edge_image H]

theorem Names.cut_eq (h : Names D j P x) : cut D j (Set.Iio x) = lim P profile := by
  obtain ⟨n,t,rfl⟩ := h
  rw [cut_prefix,t.2]

theorem prefix_bound {n : ℕ} (h : cut D j (Set.Iio x) = edge n) :
    x ≤ mark D j n := by
  rw [cut_bounded D j _ bddAbove_Iio,edge_inj] at h
  by_contra! l
  have r := ht_bound D j (Set.Iio x) bddAbove_Iio (y:=mark D j n) l
  rw [gauge_at,h] at r
  omega

variable (D j)

include L in
theorem greatest (f : Finite P) :
    Names D j P x ↔ IsGreatest {y | ∀ a b, Tests D (Set.Iio y) C j a b ↔
      Experiments D C j P a b} x := by
  obtain ⟨n,e⟩ := f
  have h := names_mark D j e
  have g : IsGreatest {y | ∀ a b, Tests D (Set.Iio y) C j a b ↔
      Experiments D C j P a b} (mark D j n) := by
    refine ⟨(correspondence D j L _ e.1).mpr h.cut_eq,?_⟩
    intro y l
    exact prefix_bound (((correspondence D j L _ e.1).mp l).trans e.2)
  exact ⟨fun t => by rw [t.unique h];exact g,fun t => by rw [t.unique g]; exact h⟩

include L in
theorem experiment_eq (p : FreeIdem P) (q : FreeIdem Q) :
    Same P Q ↔ ∀ a b, Experiments D C j P a b ↔ Experiments D C j Q a b := by
  simp only [Same,observation D j L]
  exact ⟨fun e _ _ => by rw [e],same_idem (idem_of p) (idem_of q)⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.attainable
#print axioms LogicUnity.CrossRepo.RealizeObservers.marks_named
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.same
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.before
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.image
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.cut_eq
#print axioms LogicUnity.CrossRepo.RealizeObservers.greatest
#print axioms LogicUnity.CrossRepo.RealizeObservers.experiment_eq
