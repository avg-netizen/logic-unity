import LogicUnity.CrossRepo.RealizeCompletionRaisedSplit

/-!
# Genuine raised tapes with arbitrary first departures

The thresholds for each possible split can be chosen before q.
Consequently, with a common endpoint forced by the stride-three
suffix, all the first departures occur and each has a numeral
earlier than every translation from the indicated old endpoint.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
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

namespace Raised
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}


open RealizeTapePointwise (Scale minimum_position zero_gap geometric_iff)
open DyadicRows (Band scaling addr entries entries_read entries_zero last_entries
  initialRows prefix_size Picks prev index row tape)
open ReverseExample (stretch)
variable {f g : (initial H).A}


open RealizeTapePointwise (Returns PosCross returns_pow exp_lt exp_le)
variable {a c x y₀ : ℕ}

open Proofs.III25 AppDyadicCritical AppFiniteSourceSupply
open RealizeLaverLimit (numeral_at lower_half_run)
variable {w : LTerm}
variable {z t : ℕ}

theorem high_cross (H : Leveled) (l : d+d ≤ m) :
    ∃ N, ∀ n > N, m < n ∧ ∀ q, Range q d n →
      ∀ i < d, Triple (2^(q+d+i)) (2^(q+m)) (2^(q+n)) := by
  have one (i) (u : i < d) :
      ∃ K, ∀ n > K, Triple (2^(d+i)) (2^m) (2^n) := by
    obtain ⟨K,g⟩ := triple_above H (pow_lt (show d+i < m by omega))
    exact ⟨K,fun n e => g _ (e.trans (Nat.lt_two_pow_self))⟩
  obtain ⟨K,g⟩ := DyadicTests.eventually_all d one
  refine ⟨max K m,?_⟩
  intro n e
  have r := (le_max_right K m).trans_lt e
  refine ⟨r,?_⟩
  intro q h i u
  have t : Scale q q := by
    obtain ⟨j,rfl⟩ := h.base
    exact Scale.pow j
  rw [Nat.add_assoc]
  exact t.triple (g n ((le_max_left _ _).trans_lt e) i u) (by omega) r
    (by have := h.top;omega)

theorem Latest.past (a : Latest q d p t x) (b : move t p x + 2^z < 2^p) : z < t := by
  have g := pow_le a.2.1
  unfold move at b
  exact exp_lt (by omega : 2^z < 2^t)

theorem lifted_breaks (H : Leveled) (l : d+d ≤ m) :
    ∃ N, ∀ n > N, m < n ∧ ∀ q, Range q d n → ∀ i, 2 ≤ i → i < d →
      let P := 2^(q+n)
      let Z := 2^(q+m)
      (∃ y, Fits q d n y ∧ y + 2^Z < 2^P ∧ BreakAt q d i y ∧
        actN (P+1) (shiftWord (y-1)) (2^(q+i)) = Z) ∧
      number q d n + 2^Z < 2^P ∧
      ∀ t x, Latest q d P t x → Z < t := by
  obtain ⟨N,g⟩ := high_cross H l
  refine ⟨N,?_⟩
  intro n v
  obtain ⟨u,w⟩ := g n v
  refine ⟨u,?_⟩
  intro q h i a b
  obtain ⟨y,r,e,k,j⟩ := h.split H (pow_le (Nat.add_le_add_left l q))
    (pow_lt (Nat.add_lt_add_left u q)) a b (w q h i b)
  have z := (Nat.add_le_add_right ((h.next_first H).2 r) _).trans_lt e
  refine ⟨⟨y,r,e,k,j⟩,z,?_⟩
  intro t x c
  obtain ⟨_,_,g,r⟩ := h.latest H
  obtain ⟨rfl,rfl⟩ := c.unique g
  rw [r] at z
  exact c.past z

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.lifted_breaks
