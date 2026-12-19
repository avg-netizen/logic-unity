import LogicUnity.CrossRepo.RealizeObserverStrength
import LogicUnity.CrossRepo.RealizeTapeMinimum

/-!
# Deciding signed requirements on idempotent witnesses

The cutoff is one above the largest mentioned index. Tests may share
a single unknown word and may be negative. No global F and no measure
hypothesis is used anywhere in this module.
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


open AppFiniteCriticalAction
open RealizeRowSolver (Test)
variable {c : Code} {t : LTerm} {p : Point} {θ : ℕ → Ultrafilter Stack}

theorem level_at (l : i < n) (e : p.val n = evalL n t) : At p i ↔ sigN n t = i := by
  have same (k) (a : k ≤ n) : p.val k = evalL k t := earlier p (word t) a e
  rw [test_at,same i l.le,same (i+1) l,sigN_zero _ l.le,ne_eq,sigN_zero _ (show i+1 ≤ n from l)]
  omega

theorem first_test (l : i < n) (e : residue n c = evalL n t) (u : AtMark P i) :
    FirstMove c P ↔ sigN n t = i :=
  (first_profile u c).trans (level_at l ((read_point c n).trans e))

theorem advance_test (l : k < n) (e : residue n c = evalL n t)
    (u : AtMark P i) (v : AtMark Q k) : Same (liftList c P) Q ↔ actN n t i = k := by
  rw [step_profile u v,actN]
  apply level_at l
  rw [app_at,read_point,e]
  rfl

theorem row_exact {xs : List ℕ} (e : residue n c = evalL n t)
    (b : ∀ i ∈ xs, i < n) (u : ∀ i, AtMark (θ i) i) (l : ℕ) :
    RowTest c (xs.map θ) l ↔ RealizeRowSolver.check n t xs l = true := by
  rw [RealizeRowSolver.check_iff,RowTest,AppFiniteSourceSupply.Row]
  have a := List.length_map (f:=θ) (as:=xs)
  constructor
  · rintro ⟨⟨h,v⟩,m⟩
    rw [List.getElem_map] at v
    refine ⟨⟨by omega,(first_test (b _ (List.getElem_mem _)) e (u _)).mp v⟩,?_⟩
    intro i r
    have g := m i (by omega)
    simp only [List.getElem_map] at g
    exact (advance_test (b _ (List.getElem_mem _)) e (u _) (u _)).mp g
  rintro ⟨⟨h,v⟩,m⟩
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rw [List.getElem_map]
    exact (first_test (b _ (List.getElem_mem _)) e (u _)).mpr v
  intro i r
  simp only [List.getElem_map]
  exact (advance_test (b _ (List.getElem_mem _)) e (u _) (u _)).mpr (m i (by omega))

def Signed (θ : ℕ → Ultrafilter Stack) (c : Code) (T : List Test) :=
  ∀ q ∈ T, RowTest c (q.pins.map θ) q.step ↔ q.sign = true

theorem signs {T : List Test} (u : ∀ i, AtMark (θ i) i)
    (e : residue (RealizeRowSolver.cut T) c = evalL (RealizeRowSolver.cut T) t) :
    Signed θ c T ↔ RealizeRowSolver.passes T t = true := by
  simp only [Signed,RealizeRowSolver.passes,List.all_eq_true,beq_iff_eq]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro m
  rw [row_exact e (RealizeRowSolver.bound m) u]
  exact Bool.eq_iff_iff.symm

theorem solve (u : ∀ i, AtMark (θ i) i) (T : List Test) :
    (RealizeRowSolver.solve T).isSome = true ↔ ∃ c, Signed θ c T := by
  rw [RealizeRowSolver.solve_iff]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨RealizeQiComparison.pure w,(signs u (residue_pure _ _)).mpr h⟩
  rintro ⟨c,h⟩
  let n := RealizeRowSolver.cut T
  have e : residue n c = evalL n (sample (codePoint c) n) :=
    (read_point c n).symm.trans (sample_eq _ le_rfl).symm
  exact ⟨_,(signs u e).mp h⟩

theorem produces (u : ∀ i, AtMark (θ i) i) {T : List Test}
    (e : RealizeRowSolver.solve T = some t) :
    Signed θ (RealizeQiComparison.pure t) T :=
  (signs u (residue_pure _ _)).mpr (List.find?_some e)

theorem one_row (u : ∀ i, AtMark (θ i) i) (xs : List ℕ) (l : ℕ) :
    (RealizeRowSolver.witness xs l).isSome = true ↔ ∃ c, RowTest c (xs.map θ) l := by
  simp [RealizeRowSolver.witness,solve u,Signed]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.level_at
#print axioms LogicUnity.CrossRepo.RealizeObservers.first_test
#print axioms LogicUnity.CrossRepo.RealizeObservers.advance_test
#print axioms LogicUnity.CrossRepo.RealizeObservers.row_exact
#print axioms LogicUnity.CrossRepo.RealizeObservers.signs
#print axioms LogicUnity.CrossRepo.RealizeObservers.solve
#print axioms LogicUnity.CrossRepo.RealizeObservers.produces
#print axioms LogicUnity.CrossRepo.RealizeObservers.one_row
