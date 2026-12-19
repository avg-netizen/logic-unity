import LogicUnity.CrossRepo.RealizeObserverAmbient
import LogicUnity.CrossRepo.RealizeLimitWitness

/-!
# The congruence of experiments on any ambient subset

The idempotent representing the observations is the edge at the
largest precision there, or the identity for an unbounded subset.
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


variable (V : Set Y)

def Tests (C : ComposeLaws E) (j : E.A) (a b : Code) : Prop :=
  ∀ (h : Context) y, y ∈ V →
    (D.onMap E (eval C j (h.plug a)) y = y ↔ D.onMap E (eval C j (h.plug b)) y = y)

theorem tests_iff (a b : Code) (L : Laver E C) :
    Tests D V C j a b ↔ ∀ y ∈ V, residue (gauge D j y) a = residue (gauge D j y) b := by
  let H := RealizeHull.levels E j
  constructor
  · intro h y t
    have q := h (probe (delay (gauge D j y) a)) y t
    rw [plug_probe,plug_probe,measure D j L H,measure D j L H,success,detects] at q
    exact q.mp rfl
  intro e h y t
  rw [measure D j L H,measure D j L H,h.preserves (e y t)]

theorem on_original (S : Set (IterUlt U)) (a b : Code) :
    Tests D (D.observe E j '' S) C j a b ↔ Contextual D S C j a b := by
  simp only [Tests,Set.forall_mem_image,Contextual,Agree,old,Set.mem_setOf_eq]

theorem bounded_gauge : BddAbove (gauge D j '' V) ↔ BddAbove V := by
  constructor
  · rintro ⟨i,u⟩
    exact ⟨mark D j i,fun y h => ((gauge_le D j y i).mp (u ⟨y,h,rfl⟩)).le⟩
  rintro ⟨x,l⟩
  exact ⟨gauge D j x,by rintro _ ⟨y,h,rfl⟩; exact gauge_mono D j (l h)⟩

noncomputable def height := sSup (gauge D j '' V)

theorem ht_bound (h : BddAbove V) {y} (e : y ∈ V) : gauge D j y ≤ height D j V :=
  le_csSup ((bounded_gauge D j V).mpr h) ⟨_,e,rfl⟩

theorem ht_attained (h : BddAbove V) :
    height D j V = 0 ∨ height D j V ∈ gauge D j '' V := by
  rcases V.eq_empty_or_nonempty with rfl|z
  · left
    simp [height]
  exact .inr (Nat.sSup_mem (z.image _) ((bounded_gauge D j V).mpr h))

noncomputable def cut : Point := by
  classical
  exact if BddAbove V then edge (height D j V) else top

theorem cut_bounded (h : BddAbove V) : cut D j V = edge (height D j V) := by
  classical
  rw [cut,if_pos h]

theorem cut_free (h : ¬BddAbove V) : cut D j V = top := by
  classical
  rw [cut,if_neg h]

theorem cut_idem : Idem (cut D j V) := by
  by_cases h : BddAbove V
  · rw [cut_bounded D j V h]
    exact idem_edge _
  rw [cut_free D j V h,Idem,top_comp]

theorem cut_prefix (n : ℕ) : cut D j (Set.Iio (mark D j n)) = edge n := by
  have h : BddAbove (Set.Iio (mark D j n)) := bddAbove_Iio
  rw [cut_bounded D j _ h]
  congr 1
  apply le_antisymm
  · rcases ht_attained D j _ h with e|⟨y,l,e⟩
    · rw [e]; exact Nat.zero_le _
    rw [←e]
    exact (gauge_le D j _ n).mpr l
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have q : mark D j n ∈ Set.Iio (mark D j (n+1)) := mark_mono D j (Nat.lt_succ_self _)
    exact (gauge_at D j n).symm.le.trans (ht_bound D j _ h q)

theorem cut_all : cut D j Set.univ = top := by
  apply cut_free
  rw [not_bddAbove_iff]
  intro y
  obtain ⟨n,h⟩ := late D j y
  exact ⟨_,Set.mem_univ _,h⟩

def Kernel (p : Point) (a b : Code) := app p (codePoint a) = app p (codePoint b)

theorem kernel_edge (n : ℕ) (a b : Code) :
    Kernel (edge n) a b ↔ residue n a = residue n b := by
  rw [Kernel,edge_test,read_point,read_point]

theorem kernel_top (a b : Code) :
    Kernel top a b ↔ ∀ n, residue n a = residue n b := by
  rw [Kernel,top_app,top_app]
  simp only [←read_point]
  exact ⟨fun e _ => by rw [e],RealizeLaverLimit.ext _ _⟩

include L in
theorem classification (a b : Code) : Tests D V C j a b ↔ Kernel (cut D j V) a b := by
  rw [tests_iff D j V a b L]
  by_cases h : BddAbove V
  · rw [cut_bounded D j V h,kernel_edge]
    refine ⟨fun q => ?_, fun r y t => lower (ht_bound D j V h t) r⟩
    rcases ht_attained D j V h with e|⟨y,t,e⟩
    · rw [e]
      have p := bounds 0 a
      have u := bounds 0 b
      simp only [pow_zero] at p u
      omega
    rw [←e]
    exact q y t
  rw [cut_free D j V h,kernel_top]
  refine ⟨fun q n => ?_,fun e y _ => e _⟩
  obtain ⟨m,⟨y,t,rfl⟩,e⟩ := not_bddAbove_iff.mp (mt (bounded_gauge D j V).mp h) n
  exact lower e.le (q y t)

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.tests_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.on_original
#print axioms LogicUnity.CrossRepo.RealizeObservers.bounded_gauge
#print axioms LogicUnity.CrossRepo.RealizeObservers.cut_idem
#print axioms LogicUnity.CrossRepo.RealizeObservers.cut_prefix
#print axioms LogicUnity.CrossRepo.RealizeObservers.cut_all
#print axioms LogicUnity.CrossRepo.RealizeObservers.kernel_edge
#print axioms LogicUnity.CrossRepo.RealizeObservers.kernel_top
#print axioms LogicUnity.CrossRepo.RealizeObservers.classification
