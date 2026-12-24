import LogicUnity.CrossRepo.GeminiWitnessForwardWindow
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork
import LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound
import LogicUnity.CrossRepo.GeminiWitnessForwardContest
/-! Scratch of N:check-witness-forward: statements in our own words. Not a library file. -/
namespace CheckWitnessForward
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open AppDyadicCritical RealizeCompletion RealizeCompletion.Raised
open RealizeTapePointwise (Triple Scale tower pow_lt pow_le)
open RoadmapFront (MinimalChart front exact_front)
open GeminiWitnessForwardBand (FirstFork firstFork_ge_four)

/-- (F) under a given `Leveled`, without the word `front`. -/
theorem F_iff (H : Leveled) : DyadicTests.Universal H ↔
    ∀ (P : Pat) (k : ℕ), Step P k → ∀ xs, MinimalChart P xs →
      MinimalChart (target P k) (forward H P k xs) := by
  simp only [DyadicTests.Universal, exact_front]

/-- The family is not empty where the open part begins. -/
example : Range 32 4 16 :=
  { room := by decide, wide := by decide, base := ⟨5, by decide⟩, gap := ⟨2, by decide⟩,
    bottom := by decide, top := by decide }

/-- What stands before the three modules: below 4d everything passes; below 8d a failure
needs the triple at the endpoint itself. -/
theorem before {q d n : ℕ} (h : Range q d n) (H : Leveled) :
    (n < 4*d → Every H q d n) ∧ (n < 8*d → ¬ Fork q d n → Every H q d n) :=
  ⟨fun u => h.four H (by omega), fun u t => h.no_fork H u t⟩

/-- `Every` below the first fork is the second half of `before`. -/
theorem below {q d n z₀ : ℕ} (h : Range q d n) (H : Leveled) (hf : FirstFork q d z₀)
    (u : n < 8*d) (l : 2^(q+n) < z₀) : Every H q d n :=
  h.no_fork H u fun t => l.not_ge (hf.2 ⟨pow_le (by have := h.bottom; omega), t⟩)

/-- If the finite test `Force.short k` succeeds, the first fork is the least value possible. -/
theorem fork_exact {q k n z₀ : ℕ} (h : Range q (2^k) n) (u : 4*2^k ≤ n)
    (s : Force.start k = tower k) (hf : FirstFork q (2^k) z₀) : z₀ = 2^(q+4*2^k) := by
  have t := (Force.start_spec k).mp s
  have e1 : (2:ℕ)^(k+1) = 2*2^k := by rw [pow_succ]; omega
  have e2 : (2:ℕ)^(k+2) = 4*2^k := by rw [pow_succ, pow_succ]; omega
  have p : 0 < 2^k := Nat.two_pow_pos k
  unfold tower at t
  rw [e1, e2] at t
  have c : Scale q q := by
    obtain ⟨j, rfl⟩ := h.base
    exact Scale.pow j
  have g := c.triple t (by omega) (by omega) (by have := h.top; omega)
  refine le_antisymm (hf.2 ⟨pow_le (by omega), ?_⟩) (firstFork_ge_four h.toFrame hf)
  rwa [show 2^k+2^k = 2*2^k by omega]

/-- Then no first fork lies strictly inside a window, and
`good_at_firstFork_lift_requires_low_and_cut` speaks of nothing. -/
theorem inside_empty {q k n z₀ : ℕ} (h : Range q (2^k) n) (u : 4*2^k ≤ n)
    (s : Force.start k = tower k) (hf : FirstFork q (2^k) z₀) :
    ¬ (2^(q+n-1) < z₀ ∧ z₀ < 2^(q+n)) := by
  rintro ⟨a, b⟩
  rw [fork_exact h u s hf] at a b
  rcases u.eq_or_lt with e | l
  · rw [e] at b; exact b.false
  · exact a.not_ge (pow_le (by omega))

/-- The obstruction covers every target height in the window, not only its top. -/
theorem blocked {q d n z p : ℕ} (h : Range q d n) (H : Leveled) (hn : 2*d+2 ≤ n)
    (a : 2^(q+n-1) < z) (b : z < p) (c : p ≤ 2^(q+n)) :
    ¬ Triple (GeminiWitnessForwardFirstFork.seedPreCut q d) z p := by
  intro t
  have r := (GeminiWitnessForwardFirstFork.seedPreCut_bounds h H).2
  have l : 2^(q+(d+d)) ≤ 2^(q+n-1) := pow_le (by omega)
  exact GeminiWitnessForwardFirstFork.seed_lift_blocked_in_window h H hn a (b.trans_le c)
    (t.raise (r.trans_le (l.trans a.le)) b c)

/-- But good rows exist at levels above any given one (module `…Contest`). -/
theorem good_high {q d n z : ℕ} (h : Range q d n) (H : Leveled) (l : 2^(q+(d+d)) ≤ z) :
    ∃ t y, z < t ∧ Low q d t y ∧ ∀ j < d, Base q d j y := by
  obtain ⟨N, g⟩ := GeminiWitnessForwardContest.good_low_unbounded h H l
  obtain ⟨t, y, a, _, b, c⟩ := g (N+1) (by omega)
  exact ⟨t, y, a, b, c⟩

/-! Statements that occur twice. -/
example {q d n i z₀ : ℕ} (h : Range q d n) (H : Leveled) (hq : 4*d ≤ q) (hf : FirstFork q d z₀)
    (h4 : 4*d ≤ n) (h8 : n < 8*d) (e : z₀ = 2^(q+n)) (hi : i < d) :
    Window q d n i ↔ ∀ x, Slice q d z₀ x → ¬ Base q d i x →
      ∃ y, Low q d z₀ y ∧ Base q d i y ∧ y < x := by
  rw [GeminiWitnessForwardWindow.window_at_firstFork_pow_iff h H hq hf h4 h8 e hi]
  constructor
  · intro g x a b; obtain ⟨y, u, v, w⟩ := g x a b; exact ⟨y, v, w, u⟩
  · intro g x a b; obtain ⟨y, u, v, w⟩ := g x a b; exact ⟨y, w, u, v⟩

example {q d n i z p : ℕ} (h : Range q d n) (H : Leveled) (a : 2^(q+(d+d)) ≤ z) (b : z < p)
    (c : 2 ≤ i) (e : i < d) (t : Triple (2^(q+d+i)) z p) :
    ∃ t, z < t ∧ t ≤ p ∧ ∃ x, Low q d t x ∧ BreakAt q d i x := by
  obtain ⟨t, x, u, v, w, r⟩ := GeminiWitnessForwardContest.bad_low_of_triple h H a b c e t
  exact ⟨t, u, v, x, w, r⟩

example {q d n : ℕ} (h : Range q d n) (H : Leveled) :
    2^(q+d+(d-1)) < GeminiWitnessForwardSplitBound.seedPreCut q d ∧
      GeminiWitnessForwardSplitBound.seedPreCut q d < 2^(q+(d+d)) :=
  GeminiWitnessForwardFirstFork.seedPreCut_bounds h H

end CheckWitnessForward

open Lean in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound | return
  for n in env.header.moduleData[i.toNat]!.constNames do logInfo m!"{n}"

#print axioms CheckWitnessForward.F_iff
#print axioms CheckWitnessForward.fork_exact
#print axioms CheckWitnessForward.inside_empty
#print axioms CheckWitnessForward.blocked
#print axioms CheckWitnessForward.good_high
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound.seedPreCut_bounds_sb
