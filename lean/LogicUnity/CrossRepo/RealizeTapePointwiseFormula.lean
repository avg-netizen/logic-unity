import LogicUnity.CrossRepo.RealizeTapePointwiseOrder

/-!
# An arithmetic solver for every string of the first two anchors

Start at [0,1,2,4] and exponent 2. On a zero append the next
power of two and add one to the exponent. On a one round the
exponent up to a power of two, raise the current last address
accordingly and append its square. The output is the exact solver
selection at every successful cap. Omitting the raises, while
retaining the same exponent updates, gives exactly the separate
coordinate minima of the local tests.

The formulas for the selection, the exact cap threshold, and
the separate tests are unconditional.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Binary

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppDyadicCritical (Leveled)

variable {P : Pat} {xs : List ℕ} {b : Bool} {s : List Bool} {n e i : ℕ}

/-- Least power of two at least e, on the domain e ≥ 2. -/
def pivot (e : ℕ) := 2^((e-1).log2+1)

def update (e : ℕ) (b : Bool) := if b then 2^((e-1).log2+2) else e+1

def endAt (e : ℕ) : List Bool → ℕ
  | [] => e
  | b::s => endAt (update e b) s

def extend (xs : List ℕ) (e : ℕ) (b : Bool) :=
  if b then xs.dropLast ++ [2^(pivot e)] ++ [2^(update e true)] else xs ++ [2^(e+1)]

def build (xs : List ℕ) (e : ℕ) : List Bool → List ℕ
  | [] => xs
  | b::s => build (extend xs e b) (update e b) s

def separate (xs : List ℕ) (e : ℕ) : List Bool → List ℕ
  | [] => xs
  | b::s => separate (xs ++ [2^(update e b)]) (update e b) s

abbrev cost := endAt 2
abbrev answer := build [0,1,2,4] 2
abbrev minima := separate [0,1,2,4] 2

theorem pivot_range (h : 2 ≤ e) : 2^((e-1).log2) < e ∧ e ≤ pivot e := by
  have l := Nat.log2_self_le (by omega : e-1 ≠ 0)
  have u : e-1 < pivot e := Nat.lt_log2_self
  omega

theorem pivot_eq (h : 2 ≤ e) : pivot e = e ↔ Aligned e := by
  rw [aligned_iff]
  refine ⟨fun t => ⟨_,t.symm⟩,?_⟩
  rintro ⟨k,rfl⟩
  obtain ⟨l,u⟩ := pivot_range h
  have a := exp_lt l
  have d := exp_le u
  exact congrArg (fun i : ℕ => (2:ℕ)^i) (le_antisymm a d)

theorem prefix_rows (P : Pat) (s : List Bool) : P <+: rows P s := by
  induction s generalizing P with
  | nil => exact List.prefix_refl _
  | cons b s ih => exact (List.prefix_append ..).trans (ih (attach P b.toNat))

theorem Minimum.extend (m : Minimum P xs e) (b : Bool) :
    Minimum (attach P b.toNat) (Binary.extend xs e b) (update e b) := by
  cases b with
  | false => exact m.double
  | true =>
    obtain ⟨l,u⟩ := pivot_range m.size
    exact m.square l u

theorem Minimum.build (m : Minimum P xs e) (s : List Bool) :
    Minimum (rows P s) (Binary.build xs e s) (endAt e s) := by
  induction s generalizing P xs e with
  | nil => exact m
  | cons b s ih => exact ih (m.extend b)

theorem Minimum.selected (m : Minimum P xs e) (a : pool P n ≠ []) :
    select P n a = xs :=
  List.reverse_injective (le_antisymm (global a m.chart) (m.optimal _ (RealizeTapeMinimum.selected a).1))

theorem Minimum.separate (m : Minimum P xs e) (a : pool (rows P s) n ≠ []) :
    envelope (rows P s) n = Binary.separate (envelope P n) e s := by
  induction s generalizing P xs e with
  | nil => rfl
  | cons b s ih =>
    have z := m.extend b
    have t := pool_prefix a z.valid (prefix_rows _ s)
    rw [rows,ih z a,envelope_attach m.valid (index m.valid b) t,z.selected t,z.top]
    rfl

theorem formula (s : List Bool) : Minimum (tape s) (answer s) (cost s) :=
  base_minimum.build s

theorem threshold : pool (tape s) n ≠ [] ↔ 2^(cost s) ≤ n := by
  have m := formula s
  refine ⟨fun h => ?_,fun h => List.ne_nil_of_mem
    (pool_iff.mpr ⟨m.chart,m.top.trans_le h⟩)⟩
  have t := (RealizeTapeMinimum.selected h).2
  rwa [m.selected h,m.top] at t

theorem selection (a : pool (tape s) n ≠ []) : select (tape s) n a = answer s :=
  (formula s).selected a

theorem envelope_formula (a : pool (tape s) n ≠ []) :
    envelope (tape s) n = minima s := by
  have e := base_tight.exact_at (pool_prefix a base_valid (prefix_rows _ s))
  exact (base_minimum.separate a).trans (by rw [e])

theorem check_formula (s : List Bool) :
    check (tape s) (minima s) = test s := by
  rw [←envelope_formula (pool_nonempty s)]
  exact exact_test (pool_nonempty s)

theorem same_iff (s : List Bool) : answer s = minima s ↔ test s = true := by
  constructor
  · intro e
    rw [←check_formula,←e]
    exact (check_iff ..).mpr (formula s).chart
  intro h
  have t := pool_nonempty s
  exact ((selection t).symm.trans (RealizeTapePointwise.success t ((exact_test t).trans h)).2).trans
    (envelope_formula t)

theorem solve_formula (H : Leveled) (s : List Bool) :
    solve H (tape s) = some (answer s,output (tape s) (answer s)) := by
  rw [solve,dif_pos (valid_iff_syntax.mp (valid s)),minimum,selection]

theorem coordinate (H : Leveled) (h : i < (tape s).length+2) :
    IsLeast {k | ∃ xs, Admitted (tape s) xs ∧ read xs i = k} (read (minima s) i) := by
  rw [←envelope_formula (pool_nonempty s),read_envelope h]
  exact minimum_at H (pool_nonempty s) h

end LogicUnity.CrossRepo.RealizeTapePointwise.Binary

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.formula
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.threshold
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.selection
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.envelope_formula
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.same_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.solve_formula
