import LogicUnity.CrossRepo.WindowDilation

/-! Arbitrarily delayed changes between inclusion and dilation on the same
minimal signed charts. Finite observations do not determine rank existence. -/
namespace LogicUnity.CrossRepo.Window.Machine

open Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- A cumulative count of dilation choices; each adjacent choice is zero or one. -/
structure Clock where
  count : ℕ → ℕ
  mono : Monotone count
  short : ∀ n m, count (n+m) ≤ count n + m

def Clock.machine (c : Clock) : Machine :=
  ⟨fun n i m => 2 ^ (c.count (n+m) - c.count n) * i⟩

theorem Clock.coherent (c : Clock) : c.machine.Coherent dyadicSize where
  valid n i m hi := by
    have hgap : c.count (n+m) - c.count n ≤ m := by have := c.short n m; omega
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgap
    have hi' : i ≤ 2^n := Nat.le_of_lt_succ hi
    change 2 ^ (c.count (n+m) - c.count n) * i < 2^(n+m)+1
    apply Nat.lt_succ_of_le
    calc
      _ ≤ 2^m * 2^n := Nat.mul_le_mul hp hi'
      _ = 2^(n+m) := by rw [←pow_add, Nat.add_comm]
  mono n i j m _ hij :=
    Nat.mul_lt_mul_of_pos_left hij (by positivity)
  self n i _ := by simp [Clock.machine]
  comp n i m k _ := by
    have hnm := c.mono (Nat.le_add_right n m)
    have hmk := c.mono (Nat.le_add_right (n+m) k)
    have e : c.count (n+m+k) - c.count (n+m) + (c.count (n+m) - c.count n) =
        c.count (n+(m+k)) - c.count n := by rw [←Nat.add_assoc]; omega
    change 2 ^ (c.count (n+m+k) - c.count (n+m)) *
      (2 ^ (c.count (n+m) - c.count n) * i) = _
    rw [←Nat.mul_assoc, ←pow_add, e]
    rfl

theorem Clock.exact {R : Rows} (c : Clock) (hR : presents (· ≤ 1) true R) :
    ExactCharts R c.coherent := by
  intro n m
  exact scale_exact hR n (2 ^ (c.count (n+m) - c.count n)) (by positivity)

/-- Beyond this stage no further dilation is performed. -/
def Clock.Settles (c : Clock) : Prop :=
  ∃ t, ∀ w, t ≤ w → c.count w = c.count t

private theorem clock_zero (c : Clock) (n : ℕ) :
    c.machine.Rank (.cut n 0) 0 := by
  have u : (⨆ _ : ℕ, (0 : O)) = 0 := by simp
  rw [←u]
  exact .lim _ (fun m => .scan n 0 (m+1)) rfl (fun _ => rfl)
    (fun _ => .trans rfl (by simp [Machine.M, Clock.machine, Machine.resolve]) (rank_base _))

/-- Once the clock has stopped, every cut has its literal natural index as rank. -/
theorem Clock.rank_after (c : Clock) (t : ℕ)
    (stop : ∀ w, t ≤ w → c.count w = c.count t) :
    ∀ n i, t ≤ n → c.machine.Rank (.cut n i) i := by
  intro n i hn
  induction i generalizing n with
  | zero => exact clock_zero c n
  | succ i ih =>
    have u : (⨆ _ : ℕ, ((i : O)+1)) = (i : O)+1 := by simp
    rw [Nat.cast_succ, ←u]
    refine .lim _ (fun m => .scan n (i+1) (m+1)) rfl (fun _ => rfl) ?_
    intro m
    have e : c.count (n+(m+1)) = c.count n := by rw [stop _ (by omega), stop _ hn]
    refine .trans (q := .tick (n+(m+1)) i) rfl ?_
      (.succ rfl (ih (n+(m+1)) (by omega)))
    simp [Machine.M, Clock.machine, Machine.resolve, e]

private theorem rank_transport {D : Machine} {size : ℕ → ℕ}
    (C : D.Coherent size) (all : D.Ranked size) (n i m : ℕ) (hi : i < size n)
    {a b : O} (ra : D.Rank (.cut n i) a)
    (rb : D.Rank (.cut (n+m) (D.lift n i m)) b) : a = b := by
  classical
  let v (n i : ℕ) : O := if h : i < size n then (all n i h).choose else 0
  have ranks (n i : ℕ) (hi : i < size n) : D.Rank (.cut n i) (v n i) := by
    simp only [v, dif_pos hi]
    exact (all n i hi).choose_spec
  have L := rank_labels C ranks
  exact (rank_unique ra (ranks n i hi)).trans
    ((L.agree n i m hi).symm.trans (rank_unique (ranks _ _ (C.valid n i m hi)) rb))

/-- If exactly `count t - count n` dilations remain, the rank is the index
after all of them. The time between those dilations has no effect. -/
theorem Clock.finite_rank (c : Clock) (t : ℕ)
    (stop : ∀ w, t ≤ w → c.count w = c.count t) (n i : ℕ) (hi : i < dyadicSize n) :
    c.machine.Rank (.cut n i) ((2 ^ (c.count t - c.count n) * i : ℕ) : O) := by
  have bounded (w : ℕ) : c.count w ≤ c.count t := by
    rcases le_total w t with h | h
    · exact c.mono h
    · exact (stop w h).le
  let v (n i : ℕ) : O := (2 ^ (c.count t - c.count n) * i : ℕ)
  have L : c.machine.Labels dyadicSize v := by
    refine ⟨?_, ?_⟩
    · intro n i j _ hij
      exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left hij (by positivity))
    · intro n i m _
      have h := c.mono (Nat.le_add_right n m)
      have b := bounded (n+m)
      have e : c.count t - c.count (n+m) + (c.count (n+m) - c.count n) =
          c.count t - c.count n := by omega
      change ((2 ^ (c.count t - c.count (n+m)) *
        (2 ^ (c.count (n+m) - c.count n) * i) : ℕ) : O) = _
      rw [←Nat.mul_assoc, ←pow_add, e]
  have all := L.ranked c.coherent
  obtain ⟨a, ra⟩ := all n i hi
  have tail : c.machine.Rank (.cut (n+t) (c.machine.lift n i t))
      ((2 ^ (c.count t - c.count n) * i : ℕ) : O) := by
    have r := c.rank_after t stop (n+t) (c.machine.lift n i t) (by omega)
    simpa only [Clock.machine, stop (n+t) (by omega)] using r
  exact (rank_transport c.coherent all n i t hi ra tail) ▸ ra

/-- Infinitely many future dilation choices prevent every positive cut from
having a rank, regardless of how sparse the choices are. -/
theorem Clock.no_rank_of_growth (c : Clock)
    (growth : ∀ n, ∃ w, c.count n < c.count w) (n i : ℕ) (hi : 0 < i) :
    ¬ ∃ a, c.machine.Rank (.cut n i) a := by
  rintro ⟨a, r⟩
  induction a using WellFoundedLT.induction generalizing n i with
  | ind a ih =>
    obtain ⟨w, hw⟩ := growth n
    have nw : n < w := by
      by_contra h
      exact hw.not_ge (c.mono (by omega))
    let m := w-n-1
    have width : n+(m+1) = w := by dsimp [m]; omega
    have gap : 1 ≤ c.count w - c.count n := by omega
    have hp : 2 ≤ 2 ^ (c.count w - c.count n) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) gap
    have product : 2 ≤ 2 ^ (c.count w - c.count n) * i := by
      simpa using Nat.mul_le_mul hp hi
    let j := 2 ^ (c.count w - c.count n) * i - 1
    have pos : 0 < j := by dsimp [j]; omega
    have e : c.machine.lift n i (m+1) = j+1 := by
      change 2 ^ (c.count (n+(m+1)) - c.count n) * i = j+1
      rw [width]
      dsimp [j]
      omega
    obtain ⟨b, lt, rb⟩ := jump_rank (D := c.machine) (.move m e) r
    exact ih b lt _ _ pos rb

/-- Exact global criterion for every positive valid slot. -/
theorem Clock.rank_iff_settles (c : Clock) (n i : ℕ)
    (hi : 0 < i) (valid : i < dyadicSize n) :
    (∃ a, c.machine.Rank (.cut n i) a) ↔ c.Settles := by
  refine ⟨?_, ?_⟩
  · intro r
    by_contra h
    have growth : ∀ n, ∃ w, c.count n < c.count w := by
      intro n
      by_contra hn
      push Not at hn
      apply h
      exact ⟨n, fun w hw => (hn w).antisymm (c.mono hw)⟩
    exact c.no_rank_of_growth growth n i hi r
  · rintro ⟨t, stop⟩
    exact ⟨_, c.finite_rank t stop n i valid⟩

/-- This entire signed-natural scaling family has only finite ranks. -/
theorem Clock.rank_finite (c : Clock) {n i : ℕ} {a : O}
    (valid : i < dyadicSize n) (r : c.machine.Rank (.cut n i) a) :
    ∃ k : ℕ, a = k := by
  by_cases hi : i = 0
  · subst i
    exact ⟨0, rank_unique r (clock_zero c n)⟩
  · obtain ⟨t, stop⟩ := (c.rank_iff_settles n i (Nat.pos_of_ne_zero hi) valid).mp ⟨a, r⟩
    exact ⟨_, rank_unique r (c.finite_rank t stop n i valid)⟩

theorem Clock.rank_lt_omega (c : Clock) {n i : ℕ} {a : O}
    (valid : i < dyadicSize n) (r : c.machine.Rank (.cut n i) a) : a < ω := by
  obtain ⟨k, rfl⟩ := c.rank_finite valid r
  exact natCast_lt_omega0 k

private theorem Clock.short_of_le (c : Clock) {a b : ℕ} (h : a ≤ b) :
    c.count b ≤ c.count a + (b-a) := by
  have e : a+(b-a) = b := by omega
  simpa only [e] using c.short a (b-a)

/-- Preserve the observed prefix, then use inclusion forever. -/
def Clock.stopped (c : Clock) (t : ℕ) : Clock where
  count n := c.count (min n t)
  mono := fun _ _ h => c.mono (by omega)
  short n m := by
    have h : min n t ≤ min (n+m) t := by omega
    have b := c.short_of_le h
    have e : min (n+m) t - min n t ≤ m := by omega
    omega

/-- Preserve the observed prefix, then dilate at every later stage. -/
def Clock.restarted (c : Clock) (t : ℕ) : Clock where
  count n := c.count (min n t) + (n-t)
  mono := fun _ _ h => Nat.add_le_add (c.mono (by omega))
    (Nat.sub_le_sub_right h t)
  short n m := by
    have h : min n t ≤ min (n+m) t := by omega
    have b := c.short_of_le h
    have e : min (n+m) t - min n t + (n+m-t) ≤ m+(n-t) := by omega
    omega

theorem Clock.stopped_ranked (c : Clock) (t : ℕ) :
    (c.stopped t).machine.Ranked dyadicSize := by
  intro n i hi
  refine ⟨_, (c.stopped t).finite_rank t ?_ n i hi⟩
  intro w hw
  simp only [Clock.stopped, Nat.min_eq_right hw, Nat.min_self]

/-- With the observed clock fixed through `t`, exactly `k` further dilations
give rank `2^k * i` at that final observed width. -/
theorem Clock.finite_continuation_rank (c : Clock) (t k i : ℕ) (hi : i < dyadicSize t) :
    ((c.restarted t).stopped (t+k)).machine.Rank (.cut t i) ((2^k*i : ℕ) : O) := by
  let d := (c.restarted t).stopped (t+k)
  have stop (w : ℕ) (hw : t+k ≤ w) : d.count w = d.count (t+k) := by
    simp only [d, Clock.stopped, Nat.min_eq_right hw, Nat.min_self]
  have r := d.finite_rank (t+k) stop t i hi
  simpa [d, Clock.stopped, Clock.restarted, Nat.min_eq_left (show t ≤ t+k by omega),
    Nat.min_eq_right (show t ≤ t+k by omega)] using r

theorem Clock.restarted_no_rank (c : Clock) (t n i : ℕ) (hi : 0 < i) :
    ¬ ∃ a, (c.restarted t).machine.Rank (.cut n i) a := by
  apply (c.restarted t).no_rank_of_growth _ n i hi
  intro w
  refine ⟨t+(c.restarted t).count w+1, ?_⟩
  change (c.restarted t).count w <
    c.count (min (t+(c.restarted t).count w+1) t) +
      (t+(c.restarted t).count w+1-t)
  omega

/-- Every relocation whose target width has already been observed is
identical in the two continuations. -/
theorem Clock.prefix_agree (c : Clock) (t n i m : ℕ) (observed : n+m ≤ t) :
    (c.stopped t).machine.lift n i m = c.machine.lift n i m ∧
    (c.restarted t).machine.lift n i m = c.machine.lift n i m := by
  have hn : n ≤ t := by omega
  simp [Clock.machine, Clock.stopped, Clock.restarted,
    Nat.min_eq_left observed, Nat.min_eq_left hn,
    Nat.sub_eq_zero_of_le observed, Nat.sub_eq_zero_of_le hn]

/-- The same arbitrarily long observed prefix extends to both rank outcomes. -/
theorem Clock.finite_prefix_separation (c : Clock) (t : ℕ) :
    (∀ n i m, n+m ≤ t →
      (c.stopped t).machine.lift n i m = c.machine.lift n i m ∧
      (c.restarted t).machine.lift n i m = c.machine.lift n i m) ∧
    (c.stopped t).machine.Ranked dyadicSize ∧
    ¬ (c.restarted t).machine.Ranked dyadicSize := by
  refine ⟨fun n i m h => c.prefix_agree t n i m h, c.stopped_ranked t, ?_⟩
  intro h
  exact c.restarted_no_rank t 0 1 (by decide) (h 0 1 (by decide))

end LogicUnity.CrossRepo.Window.Machine
