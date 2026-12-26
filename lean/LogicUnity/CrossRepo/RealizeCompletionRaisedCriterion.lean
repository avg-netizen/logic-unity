import LogicUnity.CrossRepo.RealizeCompletionRaisedChoice

/-!
# A single finite equality for every layout at fixed raised pins

The expression in `Check` uses precisely the row solver and one finite
observation. The equivalence to every layout assumes the usual `Leveled`
parameter. No computation at the indicated table sizes is presumed.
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


def Check (q d n i : ℕ) :=
  actN (2^(q+n)+1) (selected q d n) (2^(q+i)) = 2^(q+d+i)

def Every (H : Leveled) (q d n : ℕ) :=
  ∀ L, Picks d L → L ≠ [] → Pass H q d n L

theorem Range.check (h : Range q d n) (H : Leveled) (v : i < d) :
    Check q d n i ↔ Hit H q d n i := by
  have b := h.bottom
  exact finite_image H
    ((pow_le (show q+i ≤ q+n by omega)).trans (Nat.le_succ _))
    (Nat.lt_succ_of_le (pow_le (show q+d+i ≤ q+n by omega)))

theorem Range.one_test (h : Range q d n) (H : Leveled) (p : Picks d (i::L)) :
    Pass H q d n (i::L) ↔ Check q d n i :=
  (h.head H p).trans (h.check H (p.2 i (by simp)).2).symm

theorem singleton (l : 2 ≤ i) (u : i < d) : Picks d [i] := by
  simp [Picks,l,u]

theorem Range.one_layout (h : Range q d n) (H : Leveled) (r : 3 ≤ d) :
    Every H q d n ↔ Pass H q d n [d-1] := by
  have p : Picks d [d-1] := singleton (by omega) (by omega)
  constructor
  · exact fun e => e _ p (by simp)
  intro a L b z
  apply (h.all_hits H b z).mpr
  intro i v
  exact h.down ((h.head H p).mp a) (Nat.le_sub_one_of_lt (b.2 _ v).2)

theorem Range.criterion (h : Range q d n) (H : Leveled) (r : 3 ≤ d) :
    Every H q d n ↔ Check q d n (d-1) :=
  (h.one_layout H r).trans (h.one_test H (singleton (by omega) (by omega)))

/-- The hypothesis `Universal H` is false (`Raised.not_universal` in `CodexForwardCounter`), and the conclusion fails for some
parameters (`Raised.failures`, with `Range.one_test`). Without it `Range.one_test` and `Range.criterion` still hold. -/
theorem Range.required (h : Range q d n) (a : DyadicTests.Universal H)
    (l : 2 ≤ i) (u : i < d) : Check q d n i := by
  have p := singleton l u
  exact (h.one_test H p).mp (a _ _ (h.step H p (by simp)) _ (h.front H [i]))

theorem Range.twice (h : Range q d n) (H : Leveled) (a : n ≤ d+d+1) :
    Every H q d n := by
  intro L p z
  exact (h.all_hits H p z).mpr fun i m =>
    (h.winner_ok H).twice h.toFrame a i (p.2 i m).2

theorem Range.half (h : Range q d n) (H : Leveled) (p : Picks d (i::L))
    (l : i+i ≤ d) (a : n < d+d+d) : Pass H q d n (i::L) := by
  obtain ⟨k,e⟩ := h.gap
  cases k with
  | zero => have := h.room;simp at e;omega
  | succ k =>
    exact h.near (j:=k) H p (by omega) (by rw [pow_succ] at e;omega)

theorem raised_pair (H : Leveled) : Pass H 16 4 9 [3,2] := by
  have h : Range 16 4 9 :=
    ⟨⟨by decide,by decide,⟨4,rfl⟩,⟨2,rfl⟩⟩,by decide,by decide⟩
  exact h.twice H (by decide) _ (by simp [Picks]) (by simp)

theorem raised_half (H : Leveled) : Pass H 16 4 11 [2] := by
  have h : Range 16 4 11 :=
    ⟨⟨by decide,by decide,⟨4,rfl⟩,⟨2,rfl⟩⟩,by decide,by decide⟩
  exact h.half H (singleton (by decide) (by decide)) (by decide) (by decide)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.criterion
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.required
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.raised_pair
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.raised_half
