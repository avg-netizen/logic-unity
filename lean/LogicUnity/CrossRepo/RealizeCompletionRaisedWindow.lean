import LogicUnity.CrossRepo.RealizeCompletionRaisedContest

/-!
# Only the upper half of endpoint heights needs a new comparison

For a failure at the first admissible height, the bad lower-half
row must occur strictly above the previous endpoint height. Any
older lower-half row already has a better good witness. Thus each
new test only compares levels within a single factor of two.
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

def Window (q d n i : ℕ) :=
  ∀ z x, 2^(q+n-1) < z → z ≤ 2^(q+n) → Low q d z x → ¬ Base q d i x →
    ∃ t y, z ≤ t ∧ t ≤ 2^(q+n) ∧ Low q d t y ∧ Base q d i y ∧ Beats t y z x

theorem Range.window (_h : Range q d n) (l : d+d < n)
    (g : Contest q d (2^(q+n)) i) : Window q d n i := by
  intro z x v u a b
  exact g z x ((pow_le (by omega)).trans v.le) u a b

theorem Range.extend (_h : Range q d (n+1))
    (g : Contest q d (2^(q+n)) i) (w : Window q d (n+1) i) :
    Contest q d (2^(q+(n+1))) i := by
  intro z x r u a b
  rcases le_or_gt z (2^(q+n)) with l|l
  · obtain ⟨t,y,c,e,f,s,v⟩ := g z x r l a b
    exact ⟨t,y,c,e.trans (pow_le (Nat.le_succ _)),f,s,v⟩
  exact w z x (by rw [show q+(n+1)-1 = q+n by omega];exact l) u a b

theorem all_windows (H : Leveled) (p : Picks d (i::L)) :
    (∀ q n, Range q d n → Pass H q d n (i::L)) ↔
    (∀ q n, Range q d n → 4*d ≤ n → Window q d n i) := by
  constructor
  · intro a q n h l
    exact h.window (by have := h.room;omega) ((h.contest H p).mp (a q n h))
  intro a q n
  induction n with
  | zero => intro h;have := h.room;have := h.bottom;omega
  | succ n ih =>
    intro h
    rcases lt_or_ge (n+1) (4*d) with v|v
    · exact h.four H (by omega) _ p (by simp)
    have g : Range q d n := ⟨h.toFrame,by have := h.room;omega,by have := h.top;omega⟩
    exact (h.contest H p).mpr (h.extend ((g.contest H p).mp (ih g)) (a q _ h v))

theorem all_layouts (H : Leveled) (d : ℕ) (b : 3 ≤ d) :
    (∀ q n, Range q d n → Every H q d n) ↔
    (∀ q n, Range q d n → 4*d ≤ n → Window q d n (d-1)) := by
  have p : Picks d [d-1] := singleton (by omega) (by omega)
  rw [←all_windows H p]
  exact ⟨fun t q n h => (h.one_layout H b).mp (t q n h),
    fun t q n h => (h.one_layout H b).mpr (t q n h)⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.all_layouts
