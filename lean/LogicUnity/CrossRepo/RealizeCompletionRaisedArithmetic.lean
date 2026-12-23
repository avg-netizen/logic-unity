import LogicUnity.CrossRepo.RealizeCompletionRaisedCell

/-!
# A solver-free arithmetic statement equivalent to forward preservation

The two sets of rows in a single table are specified by one column
and two congruences. F here says that the more restrictive set starts
at the same row. This formulation does not require a chart, a word,
a test of minimality, or a hypothesis in the arithmetic statement.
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

def number (q d n : ℕ) := evalL (2^(q+n)+1) (selected q d n)

theorem Range.earliest (h : Range q d n) (H : Leveled) :
    IsLeast {x | Fits q d n x} (number q d n) := by
  refine ⟨(h.fits H).mp (h.winner_ok H),?_⟩
  intro x a
  change Fits q d n x at a
  let v := shiftWord (x-1)
  have u : evalL (2^(q+n)+1) v = x :=
    numeral_at a.1 (a.2.1.le.trans (pow_le (Nat.le_succ _)))
  have g := (h.fits H (w:=v)).mpr (u.symm ▸ a)
  have t : index q d < (whole q d n []).length := by rw [h.count];omega
  have e := choice_le H (h.admitted H []) t (w:=v) (by
    rw [h.at_row,h.row_map]
    exact g)
  rwa [h.endpt,(h.selection H []).1,u] at e

def Earlier (q d n i : ℕ) :=
  ∀ x, Fits q d n x → ∃ y ≤ x, Fits q d n y ∧ Base q d i y

theorem Range.arithmetic (h : Range q d n) (H : Leveled) (p : Picks d (i::L)) :
    Pass H q d n (i::L) ↔ Earlier q d n i := by
  rw [h.pass_iff_residue H p,←h.base_iff (p.2 i (by simp)).2.le]
  have g := h.earliest H
  constructor
  · exact fun u x a => ⟨_,g.2 a,g.1,u⟩
  intro t
  obtain ⟨y,l,b,u⟩ := t _ g.1
  rw [le_antisymm l (g.2 b)] at u
  exact u

theorem Range.arithmetic_all (h : Range q d n) (H : Leveled) (r : 3 ≤ d) :
    Every H q d n ↔ Earlier q d n (d-1) :=
  (h.one_layout H r).trans (h.arithmetic H (singleton (by omega) (by omega)))

theorem obstruction (H : Leveled) (h : Range q d n) (l : 2 ≤ i) (u : i < d)
    (b : Fits q d n x) (e : ∀ y ≤ x, Base q d i y → ¬ Fits q d n y) :
    ¬ DyadicTests.Universal H := by
  intro t
  have p := singleton l u
  have a := t _ _ (h.step H p (by simp)) _ (h.front H [i])
  obtain ⟨y,m,c,r⟩ := (h.arithmetic H p).mp a x b
  exact e y m r c

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.earliest
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.arithmetic_all
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.obstruction
