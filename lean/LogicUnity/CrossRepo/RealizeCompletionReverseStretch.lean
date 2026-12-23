import LogicUnity.CrossRepo.RealizeCompletionReverseWords

/-!
# An equality test seen from the upper dyadic endpoint

When f fixes zero, its scaled values on the powers of two are
nondecreasing. Thus a pin f(x)=2^a at x≤2^b and a bound
f(2^(b+n))≤2^(a+n) force the pin to be precisely at 2^b.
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

namespace ReverseExample
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (Scale minimum_position zero_gap)
open DyadicRows (scaling)

set_option maxRecDepth 4096

variable {f : (initial H).A} {a x : ℕ}

theorem stretch (u : (initial H).act f 0 = 0) (b n : ℕ) :
    2^n*(initial H).act f (2^b) ≤ (initial H).act f (2^(b+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := initial H
    have t := carry_triple (jump_pow (b+n)) f
    rw [u] at t
    have pos : 0 < A.act f (2^(b+n)) :=
      u.symm.trans_lt (A.act_strictMono f (Nat.two_pow_pos _))
    have y := RealizeTapeGaps.triple pos t
    rw [Nat.zero_add] at y
    rw [pow_succ _ n,Nat.mul_comm _ 2,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans y

theorem strict_place (u : (initial H).act f 0 = 0)
    (l : x ≤ 2^b) (e : 2^a ≤ (initial H).act f x)
    (v : (initial H).act f (2^(b+n)) ≤ 2^(a+n)) : x = 2^b := by
  have w := (stretch u b n).trans v
  rw [pow_add,Nat.mul_comm (2^a)] at w
  have y := Nat.le_of_mul_le_mul_left w (Nat.two_pow_pos n)
  exact l.eq_or_lt.resolve_right fun t =>
    (e.trans_lt ((initial H).act_strictMono f t)).not_ge y

theorem fixed_sources (u : (initial H).act f 0 = 0)
    (x₀ : x ≤ 2^56) (y₀ : y ≤ 2^57) (r : 2^58 ≤ p)
    (a₀ : 2^60 ≤ (initial H).act f x) (a₁ : 2^61 ≤ (initial H).act f y)
    (a₂ : (initial H).act f p ≤ 2^62) : x = 2^56 ∧ y = 2^57 := by
  have k := ((initial H).act_strictMono f).monotone r
  exact ⟨strict_place (n:=2) u x₀ a₀ (k.trans a₂),
    strict_place (n:=1) u y₀ a₁ (k.trans a₂)⟩

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.fixed_sources
