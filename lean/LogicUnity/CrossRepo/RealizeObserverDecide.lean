import LogicUnity.CrossRepo.RealizeObserverSpectrum

/-!
# A least distinguishing old element, computable from two expressions

The old elements on which all fixed-point experiments agree form an
initial segment. For unequal words it ends at an explicitly computed
seed. One repeated application experiment there is returned as witness.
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


open RealizeQiDecision (same correct counterexample)

theorem reached (n : ℕ) : ∃ i, n ≤ precision H i := ⟨n,(prec_mono H).le_apply⟩

def threshold (n : ℕ) := Nat.find (reached H n)

theorem threshold_iff : threshold H n ≤ i ↔ n ≤ precision H i :=
  ⟨fun b => (Nat.find_spec (reached H n)).trans ((prec_mono H).monotone b),
    Nat.find_min' (reached H n)⟩

omit [WellFoundedLT Ω] in
theorem location (p : 0 < n) (x : IterUlt U) :
    depth H x < n ↔ x < s (threshold H n) := by
  rw [depth,Finset.sup_lt_iff p,slots_below]
  exact forall₂_congr fun i _ => by rw [←not_le,←threshold_iff,not_le]

theorem different (e : same H a b = false) : ∃ n, residue n a ≠ residue n b :=
  ⟨_,counterexample H a b e⟩

def firstDiff (e : same H a b = false) := Nat.find (different H e)

theorem positive (e : same H a b = false) : 0 < firstDiff H e := by
  by_contra! l
  have d : residue (firstDiff H e) a ≠ residue (firstDiff H e) b :=
    Nat.find_spec (different H e)
  rw [Nat.eq_zero_of_le_zero l] at d
  have p := bounds 0 a
  have q := bounds 0 b
  simp only [pow_zero] at p q
  omega

theorem first_iff (e : same H a b = false) (n) :
    residue n a = residue n b ↔ n < firstDiff H e :=
  ⟨fun c => lt_of_not_ge fun h => Nat.find_spec (different H e) (lower h c),
    fun l => not_not.mp (Nat.find_min (different H e) l)⟩

def witness (a b : Code) : Option (ℕ × ℕ) :=
  if e : same H a b = false then
    let i := threshold H (firstDiff H e)
    some (i,delay (precision H i) a)
  else none

theorem result (r : witness H a b = some (i,k)) :
    ∃ e : same H a b = false, i = threshold H (firstDiff H e) ∧ k = delay (precision H i) a := by
  unfold witness at r
  split at r
  · rename_i e
    simp only [Option.some.injEq,Prod.mk.injEq] at r
    exact ⟨e,r.1.symm,by rw [←r.1]; exact r.2.symm⟩
  contradiction

include L H

theorem equal_iff (a b : Code) : witness H a b = none ↔ W a = W b := by
  rw [←correct H j L,witness]
  split <;> simp [*]

theorem initial_segment (r : witness H a b = some (i,k)) (x : IterUlt U) :
    Contextual D {x} C j a b ↔ x < s i := by
  obtain ⟨e,h,_⟩ := result H r
  rw [all_contexts D j L H,Match]
  simp only [Set.mem_singleton_iff,forall_eq]
  rw [first_iff H e,h,location H (positive H e)]

theorem separates (r : witness H a b = some (i,k)) :
    k < 2^(precision H i) ∧ (s i,s i) ∈ old D C j (after a k) ∧
      (s i,s i) ∉ old D C j (after b k) := by
  obtain ⟨e,h,rfl⟩ := result H r
  refine ⟨delay_lt _ _,?_,?_⟩
  · rw [measured D j L H,depth_seed,success]
  rw [measured D j L H,depth_seed,detects,first_iff H e,h]
  exact not_lt_of_ge (Nat.find_spec (reached H (firstDiff H e)))

theorem least (r : witness H a b = some (i,k)) :
    IsLeast {x | ¬Contextual D {x} C j a b} (s i) := by
  simp only [initial_segment D j L H r,not_lt]
  exact isLeast_Ici

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.location
#print axioms LogicUnity.CrossRepo.RealizeObservers.first_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.result
#print axioms LogicUnity.CrossRepo.RealizeObservers.equal_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.initial_segment
#print axioms LogicUnity.CrossRepo.RealizeObservers.separates
#print axioms LogicUnity.CrossRepo.RealizeObservers.least
