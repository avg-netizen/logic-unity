import LogicUnity.CrossRepo.RealizeLaverLimit
import LogicUnity.CrossRepo.RealizeRestrictionRange
import LogicUnity.CrossRepo.RealizeQiDecision

/-!
# An exact finite test by repeated application to the generator

At level n the test asks for identity residue. In one period there
is a unique successful delay, the complement of the positive residue.
Any two words differing at this level can therefore be distinguished
by one explicitly specified context.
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

def codePoint : Code → Point
  | .gen => RealizeLaverLimit.gen
  | .app a b => app (codePoint a) (codePoint b)
  | .comp a b => comp (codePoint a) (codePoint b)

theorem read_point (a : Code) (n : ℕ) : (codePoint a).val n = residue n a := by
  induction a with
  | gen => rfl
  | app _ _ x y => rw [codePoint,app_at,x,y,residue]
  | comp _ _ x y => rw [codePoint,comp_at,x,y,residue]

theorem bounds (n : ℕ) (a : Code) : 0 < residue n a ∧ residue n a ≤ 2^n := by
  rw [←read_point]
  exact RealizeLaverLimit.range _ _

theorem lower (l : i ≤ n) (h : residue n a = residue n b) : residue i a = residue i b := by
  simp only [←read_point] at h ⊢
  exact earlier _ _ l h

def after (a : Code) : ℕ → Code
  | 0 => a
  | k+1 => .app (after a k) .gen

def delay (n : ℕ) (a : Code) := 2^n - residue n a

theorem delay_lt (n : ℕ) (a : Code) : delay n a < 2^n :=
  Nat.sub_lt (Nat.two_pow_pos _) (bounds n a).1

theorem after_eq (n k : ℕ) (a b : Code) :
    residue n (after a k) = residue n (after b k) ↔ residue n a = residue n b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [after,after,residue,residue,residue,residue,←ih]
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    rw [←prev_first (bounds n (after a k)),h,prev_first (bounds n (after b k))]

theorem before (l : k ≤ delay n a) : residue n (after a k) = residue n a + k := by
  unfold delay at l
  have z := (bounds n a).1
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [after,residue,residue,ih (by omega),(value_source _).first (by omega) (by omega), Nat.add_assoc]

theorem success (n : ℕ) (a : Code) : residue n (after a (delay n a)) = 2^n := by
  rw [before le_rfl,delay,Nat.add_sub_of_le (bounds _ _).2]

theorem unique (l : k < 2^n) : residue n (after a k) = 2^n ↔ k = delay n a := by
  refine ⟨fun h => ?_,fun e => e ▸ success n a⟩
  rcases le_or_gt k (delay n a) with u|u
  · rw [before u] at h
    unfold delay
    omega
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le u
  have p (q : ℕ) (d : delay n a + 1 + q < 2^n) :
      residue n (after a (delay n a + 1 + q)) = 1+q := by
    induction q with
    | zero =>
      rw [Nat.add_zero,after,residue,residue,success,
        (value_source _).top Nat.one_pos Nat.one_le_two_pow]
    | succ q ih =>
      rw [←Nat.add_assoc,after,residue,residue,ih (by omega),(value_source _).first (by omega) (by omega), Nat.add_assoc]
  rw [p q l] at h
  omega

theorem detects (n : ℕ) (a b : Code) :
    residue n (after b (delay n a)) = 2^n ↔ residue n a = residue n b := by
  rw [←after_eq n (delay n a) a b,success,eq_comm]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.read_point
#print axioms LogicUnity.CrossRepo.RealizeObservers.lower
#print axioms LogicUnity.CrossRepo.RealizeObservers.after_eq
#print axioms LogicUnity.CrossRepo.RealizeObservers.success
#print axioms LogicUnity.CrossRepo.RealizeObservers.unique
#print axioms LogicUnity.CrossRepo.RealizeObservers.detects
