import LogicUnity.CrossRepo.RoadFootTwoOne

/-!
# The table: the size of 0 N for a list of bounds

One row, changed at the end; a last letter with jump j ≥ 2 passes at most `m j` points, kind = jump − 1. Read the bounds from left to right (`st`), beginning with (K, c, e) = (0, 0, 0):
a bound from 2 on, finite or none, gives (K + 1, 0, 0); a bound 1 gives (K, c + 1, 0); a bound 0 gives (K, c, e + 1).
The size of the word 0 N is that of D_0 (Ω^(Ω^c · (1 + e))), Ω = D_(K+1) 0, written as a word without bounds (`val`).

* `table_le`: at most, for every list.
* `table`: exactly, if no bound from 2 on is finite, or if at most one bound 1 stands behind the last bound from 2 on.
* `table_words`: the same for plain words of numbers.

Open is only "at least" for finite bounds from 2 on with two or more bounds 1 behind the last of them; first case: the bounds (2, 1, 1), start 0 5.
-/

namespace LogicUnity.CrossRepo.RoadFootBoundTable
open RoadFootReachMono RoadFootReachEnds RoadFootReachCount
open RoadFootRule (big)
open RoadFootTwoAll (start)
open RoadFootTermRank (word)
open RoadFootOnesSize (term nu nu_one nu_no nu_nu)
open Classical in
/-- The list read from left to right: K bounds from 2 on, then c bounds 1, then e bounds 0 (what is swallowed is not counted). -/
noncomputable def st (m : ℕ → ℕ∞) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | k + 1 => if 2 ≤ m (k + 1) then ((st m k).1 + 1, 0, 0) else if m (k + 1) = 1 then ((st m k).1, (st m k).2.1 + 1, 0) else ((st m k).1, (st m k).2.1, (st m k).2.2 + 1)
/-- D_0 (Ω^(Ω^c · (1 + e))) as a word without bounds. -/
def val : ℕ × ℕ × ℕ → F
  | (K, 0, 0) => start K
  | (K, 0, e + 1) => word (term K 0 e)
  | (K, c + 1, e) => word (term K (c + 1) e)
variable {m : ℕ → ℕ∞}
theorem not_big {i} (h : m i = 0 ∨ m i = 1) : i ∉ big m := fun c => by
  have c : 2 ≤ m i := c
  rcases h with r | r
  · rw [r] at c; exact absurd c (by decide)
  · rw [r] at c; exact absurd c (by decide)
/-- What the reading says about the list. -/
theorem st_spec (m : ℕ → ℕ∞) (t) : ∃ lam ≤ t, (lam = 0 ∨ 2 ≤ m lam) ∧ (st m t).1 = lv (big m) lam ∧ (∀ i, lam < i → i ≤ t → m i = 0 ∨ m i = 1) ∧
    (((st m t).2.1 = 0 ∧ t = lam + (st m t).2.2 ∧ ∀ i, lam < i → i ≤ t → m i = 0) ∨
      ∃ p, lam ≤ p ∧ p + 1 + (st m t).2.2 = t ∧ m (p + 1) = 1 ∧ (st m t).2.1 = nu lam m (p + 1) ∧ ∀ i, p + 1 < i → i ≤ t → m i = 0) := by
  induction t with
  | zero => exact ⟨0, le_rfl, .inl rfl, rfl, fun i a b => by omega, .inl ⟨rfl, rfl, fun i a b => by omega⟩⟩
  | succ t ih =>
    obtain ⟨lam, h1, h2, h3, h4, h5⟩ := ih
    have mid : ∀ k : ℕ, lam ≤ k → k ≤ t → lv (big m) k = lv (big m) lam := by
      intro k h
      induction k, h using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ k h ih => exact fun q => (lv_out (big m) (not_big (h4 (k + 1) (by omega) q))).trans (ih (by omega))
    by_cases a : 2 ≤ m (t + 1)
    · refine ⟨t + 1, le_rfl, .inr a, ?_, fun i a b => by omega, .inl ⟨?_, ?_, fun i a b => by omega⟩⟩
      · rw [st, if_pos a, lv_in (big m) a, mid t h1 le_rfl, h3]
      · rw [st, if_pos a]
      · rw [st, if_pos a]; rfl
    · by_cases b : m (t + 1) = 1
      · have e : st m (t + 1) = ((st m t).1, (st m t).2.1 + 1, 0) := by rw [st, if_neg a, if_pos b]
        rw [e]
        refine ⟨lam, by omega, h2, h3, fun i c d => ?_, .inr ⟨t, h1, rfl, b, ?_, fun i c d => by omega⟩⟩
        · by_cases q : i = t + 1
          · exact .inr (q ▸ b)
          · exact h4 i c (by omega)
        · rw [nu_one h1 b]
          have still : ∀ q, (∀ i, q < i → i ≤ t → m i = 0) → ∀ k, q ≤ k → k ≤ t → nu lam m k = nu lam m q := fun q hq k h => by
            induction k, h using Nat.le_induction with
            | base => exact fun _ => rfl
            | succ k h ih => exact fun r => by rw [nu_no (by rw [hq _ (by omega) r]; exact zero_ne_one), ih (by omega)]
          rcases h5 with ⟨u, _, v⟩ | ⟨p, u1, u2, u3, u4, u5⟩
          · change (st m t).2.1 + 1 = _; rw [u, still lam v t h1 le_rfl, (nu_nu _ _).z lam le_rfl]
          · change (st m t).2.1 + 1 = _; rw [u4, still (p + 1) u5 t (by omega) le_rfl]
      · have z : m (t + 1) = 0 := by
          have := RoadFootRule.le_one a
          by_contra c
          exact b (le_antisymm this (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 c)))
        have e : st m (t + 1) = ((st m t).1, (st m t).2.1, (st m t).2.2 + 1) := by rw [st, if_neg a, if_neg b]
        rw [e]
        refine ⟨lam, by omega, h2, h3, fun i c d => ?_, ?_⟩
        · by_cases q : i = t + 1
          · exact .inl (q ▸ z)
          · exact h4 i c (by omega)
        · have ex : ∀ q, (∀ i, q < i → i ≤ t → m i = 0) → ∀ i, q < i → i ≤ t + 1 → m i = 0 := fun q hq i c d => by
            by_cases r : i = t + 1
            · exact r ▸ z
            · exact hq i c (by omega)
          rcases h5 with ⟨u, v, w⟩ | ⟨p, u1, u2, u3, u4, u5⟩
          · exact .inl ⟨u, by change t + 1 = lam + ((st m t).2.2 + 1); omega, ex _ w⟩
          · exact .inr ⟨p, u1, by change p + 1 + ((st m t).2.2 + 1) = t + 1; omega, u3, u4, ex _ u5⟩
/-- No bound from 2 on at all behind the last kinds in question: the list (…, from 2 on). -/
theorem last_big {t} (h : t = 0 ∨ 2 ≤ m t) : (ends_bd m (start t)).rank = (ends (start (lv (big m) t))).rank := by
  rcases Nat.eq_zero_or_pos t with rfl | p
  · have h1 := RoadFootOnesSize.start_congr (m := m) (m' := fun _ => ⊤) (N := 0) fun i a b => by omega
    rw [h1, RoadFootOne.no_bound (m := fun _ => ⊤) (fun i => rfl)]; rfl
  · exact RoadFootRule.same p (h.resolve_left (by omega))
/-- **At most, for every list of bounds.** -/
theorem table_le (m : ℕ → ℕ∞) (t) : (ends_bd m (start t)).rank ≤ (ends (val (st m t))).rank := by
  obtain ⟨lam, h1, h2, h3, h4, h5⟩ := st_spec m t
  rcases hs : st m t with ⟨K, c, e⟩
  rw [hs] at h3 h5
  simp only at h3 h5
  subst h3
  rcases h5 with ⟨rfl, u, v⟩ | ⟨p, u1, u2, u3, u4, u5⟩
  · cases e with
    | zero => obtain rfl : t = lam := u; exact (last_big h2).le
    | succ e => obtain rfl : t = lam + 1 + e := by omega
                exact RoadFootAllSize.upper_zero h2 v
  · subst u2
    have := RoadFootAllSize.upper_one u1 h2 (fun i a b => h4 i a (by omega)) u3 u5
    rw [← u4] at this
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by rw [nu_one u1 u3] at u4; omega⟩
    exact this
/-- **The table.** Exact, if each bound is 0, 1 or none, or if at most one bound 1 stands behind the last bound from 2 on. -/
theorem table (m : ℕ → ℕ∞) (t) (h : (∀ i, 0 < i → i ≤ t → m i = 0 ∨ m i = 1 ∨ m i = ⊤) ∨ (st m t).2.1 ≤ 1) : (ends_bd m (start t)).rank = (ends (val (st m t))).rank := by
  obtain ⟨lam, h1, h2, h3, h4, h5⟩ := st_spec m t
  rcases hs : st m t with ⟨K, c, e⟩
  rw [hs] at h3 h5 h
  simp only at h3 h5 h
  subst h3
  rcases h5 with ⟨rfl, u, v⟩ | ⟨p, u1, u2, u3, u4, u5⟩
  · cases e with
    | zero => obtain rfl : t = lam := u; exact last_big h2
    | succ e => obtain rfl : t = lam + 1 + e := by omega
                exact RoadFootAllSize.size_zero h2 v
  · subst u2
    have r := nu_one u1 u3
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rcases h with h | h
    · refine (le_antisymm (RoadFootAllSize.upper_one u1 h2 (fun i a b => h4 i a (by omega)) u3 u5)
        (RoadFootAllSize.lower_one u1 (fun i a b => h i a (by omega)) (fun i a b => h4 i a (by omega)) u3 u5)).trans ?_
      rw [← u4]; rfl
    · obtain rfl : c = 0 := by omega
      refine RoadFootTwoOne.size_two u1 h2 u3 fun i a b q => ?_
      rcases Nat.lt_or_ge (p + 1) i with d | d
      · exact u5 i d b
      · refine (h4 i a b).resolve_right fun w => ?_
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have x := nu_one (K := lam) (show lam ≤ j by omega) w
        have y : nu lam m (j + 1) ≤ nu lam m p := (nu_nu lam m).mono (by omega)
        omega
/-- **The table for plain words** (`RoadFootWords`): a limit `m j` for each jump j from 2 on, a number or none; start 0 (t + 2). -/
theorem table_words (m : ℕ → Option ℕ) (t) (h : (∀ j, 2 ≤ j → j ≤ t + 1 → m j = some 0 ∨ m j = some 1 ∨ m j = none) ∨ (st (RoadFootWords.bound m) t).2.1 ≤ 1) :
    (RoadFootWords.ends m (N := t + 2) (by omega)).rank = (ends (val (st (RoadFootWords.bound m) t))).rank := by
  rw [RoadFootWords.rank_start m t]
  refine table _ t (h.imp_left fun h i a b => ?_)
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases h (i + 2) (by omega) (by omega) with q | q | q
  · exact .inl (by simp [RoadFootWords.bound, q])
  · exact .inr (.inl (by simp [RoadFootWords.bound, q]))
  · exact .inr (.inr (by simp [RoadFootWords.bound, q]))
end LogicUnity.CrossRepo.RoadFootBoundTable
