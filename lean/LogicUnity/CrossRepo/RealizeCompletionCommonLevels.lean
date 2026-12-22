import LogicUnity.CrossRepo.RealizeCompletionCommonRequests
import LogicUnity.CrossRepo.RealizeCompletionForcedSplit

/-!
# A common minimal chart for a family with different requests

Take any number of doubles from the base.  The next triple uses
one of the intermediate addresses as its anchor. Sufficiently
high tower extensions all have the same explicit minimal chart.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

open RealizeTapePointwise (pure_doubling earlier)

theorem values_min (m : ℕ) : MinimalChart (beginTape m) (values m) := by
  have a := (pure_doubling m).least
  exact ⟨a.1,fun _ v w => antisymm w (a.2 _ v)⟩

theorem values_size (m : ℕ) : (values m).length = mark m+1 :=
  (values_min m).1.length

theorem last_values (m : ℕ) : last (values m) = 2^(2+m) :=
  powers_last (xs:=[0,1,2,4]) (q:=2) rfl m

theorem values_pow (m : ℕ) (u : i < mark m) : read (values m) (i+1) = 2^i := by
  induction m with
  | zero =>
    rw [mark_eq] at u
    interval_cases i <;> rfl
  | succ m ih =>
    change read (values m ++ [2^(2+m+1)]) (i+1) = _
    rcases lt_or_ge i (mark m) with l|l
    · rw [read_attach (by rw [values_size];omega : i+1 < (values m).length)]
      exact ih l
    have e : i = mark m := by rw [mark_eq] at u l ⊢;omega
    rw [e,←values_size,read_end,mark_eq]

theorem early (m k : ℕ) (h : i ≤ mark m) :
    read (levels m k) i = read (values m) i :=
  (read_prefix ((List.prefix_append ..).trans (Force.chart_prefix _ k))
    (by rw [values_size];omega)).symm

theorem first (m k : ℕ) : read (levels m k) 0 = 0 :=
  (early m k (Nat.zero_le _)).trans (pure_doubling m).zero

theorem second (m k : ℕ) : read (levels m k) 1 = 1 :=
  (early m k (by rw [mark_eq];omega)).trans (pure_doubling m).one

theorem dyadic (m k : ℕ) (h : i < mark m) :
    read (levels m k) (i+1) = 2^i :=
  (early m k h).trans (values_pow m h)

theorem middle (m k : ℕ) : read (levels m k) (mark m) = 2^(2+m) :=
  (early m k le_rfl).trans ((read_last (values_min m).1).trans (last_values m))

theorem owner (m k : ℕ) : last (levels m k) = tower (k+2) := last_attach ..

theorem above (H : Leveled) (h : i < mark m) :
    ∃ N, ∀ k > N, MinimalChart (prior m i k) (levels m k) := by
  have a := (values_min m).1
  have t := earlier a (Nat.le_of_lt_succ h)
  obtain ⟨q,r⟩ := triple_above H t
  refine ⟨max q (last (values m)),fun k v => ?_⟩
  have g : k < Force.start k :=
    ((Nat.lt_two_pow_self (n:=k)).trans (Nat.lt_two_pow_self (n:=2^k))).trans_le
      (Force.start_bounds k).1
  have y := v.trans g
  have w := (le_max_right _ _).trans_lt y
  have u := r _ ((le_max_left _ _).trans_lt y)
  have d : Admitted (stem m i) (values m ++ [Force.start k]) :=
    (attach_iff a.valid (Nat.le_of_lt_succ h)).mpr ⟨a,w,u⟩
  exact force_snoc (values_min _) (pure_doubling m).zero d (by omega)

/-- A single threshold for every request. -/
theorem eventually_all {R : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i < n, ∃ N, ∀ k > N, R i k) :
    ∃ N, ∀ k > N, ∀ i < n, R i k := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ v => by omega⟩
  | succ n ih =>
    obtain ⟨a,u⟩ := ih (fun i v => h i (by omega))
    obtain ⟨b,w⟩ := h n (Nat.lt_succ_self _)
    refine ⟨max a b,fun k t i l => ?_⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|v
    · exact w k ((le_max_right _ _).trans_lt t)
    exact u k ((le_max_left _ _).trans_lt t) i v

theorem common (H : Leveled) (m : ℕ) :
    ∃ N, ∀ k > N, ∀ i < mark m, MinimalChart (prior m i k) (levels m k) :=
  eventually_all _ (fun _ h => above H h)

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.dyadic
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.common
