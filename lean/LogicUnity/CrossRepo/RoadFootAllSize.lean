import LogicUnity.CrossRepo.RoadFootAll
import LogicUnity.CrossRepo.RoadFootAllLow

/-!
# The size of the word 0 N for lists of bounds that end in 0 or 1

One row, changed at the end; kinds 1, …, t, each with a bound. `lam` is the last kind with a bound from 2 on (0 if there is none), lam < t, and l the
number of kinds with a bound from 2 on. Behind `lam` there are only bounds 0 and 1.
* `size_zero`: only bounds 0 behind `lam`, e + 1 of them. The word 0 (t + 2) has the rank of the written term D_0 (Ω^(e+2)), read as a word without bounds, Ω = D_(l+1) 0.
  Any bounds below `lam`, finite ones too.
* `size_one`: the last bound 1 is at p + 1, then e bounds 0; c the number of bounds 1 behind `lam`. The rank is that of D_0 (Ω^(Ω^c · (1 + e))). From above
  (`upper_one`) for any bounds below `lam`; the equality if those from 2 on are "none".
So a bound 0 or 1 below a later one from 2 on never counts. With `RoadFootRule.start_eq` (the last bound from 2 on) only one thing is open: finite bounds from 2
on together with a bound 1 behind them, from below.
-/

namespace LogicUnity.CrossRepo.RoadFootAllSize
open Ordinal RoadFootReachMono RoadFootReachEnds RoadFootReachCount
open RoadFootBuchholz RoadFootBuchholz.Bz RoadFootZerosUp RoadFootAllTerms RoadFootTermRank RoadFootTermSizes RoadFootTermMap
open RoadFootOnesUp (Nu ofs Ze) 
open RoadFootOnesLow (Kp ew)
open RoadFootOnesSize
open RoadFootRule (big blk)
open RoadFootTwoAll (start)
instance tp_lit (l : ℕ) : Tp (lit (l + 1)) := ⟨hBl⟩
variable {m : ℕ → ℕ∞} {l lam p t e : ℕ}

/-! ### From above -/
/-- The bounds behind `lam`, moved to stand behind l. -/
def sh (l lam : ℕ) (m : ℕ → ℕ∞) (i : ℕ) : ℕ∞ := m (i - l + lam)
theorem nu_sh (j) : nu l (sh l lam m) (l + j) = nu lam m (lam + j) := by
  induction j with
  | zero => rw [Nat.add_zero, Nat.add_zero, (nu_nu _ _).z l le_rfl, (nu_nu _ _).z lam le_rfl]
  | succ j ih =>
    have e : sh l lam m (l + j + 1) = m (lam + j + 1) := congrArg m (by omega)
    by_cases h : m (lam + j + 1) = 1
    · rw [show l + (j + 1) = l + j + 1 by omega, show lam + (j + 1) = lam + j + 1 by omega, nu_one (by omega) (e.trans h), nu_one (by omega) h, ih]
    · rw [show l + (j + 1) = l + j + 1 by omega, show lam + (j + 1) = lam + j + 1 by omega, nu_no (by rw [e]; exact h), nu_no h, ih]
theorem upper (hl : lam < t) (h0 : lam = 0 ∨ 2 ≤ m lam) (h01 : ∀ i, lam < i → i ≤ t → m i = 0 ∨ m i = 1) :
    (ends_bd m (start t)).rank ≤ typeLT (Ze (lit (lv (big m) lam + 1)) hBl (nu (lv (big m) lam) (sh (lv (big m) lam) lam m)) (t - lam)) := by
  let m1 : ℕ → ℕ∞ := fun i => if i ≤ t then m i else 0
  rw [start_congr (m := m) (m' := m1) fun i _ h => (if_pos h).symm]
  refine RoadFootAll.start_le (b := blk hl h0) (B := lit (lv (big m) lam + 1)) hl (fun i a c => ?_) fun i a => ?_
  · by_cases q : 2 ≤ m i
    · exact .inl (.inr q)
    · exact .inr (by rw [show m1 i = m i from if_pos (by omega)]; exact RoadFootRule.le_one q)
  · by_cases c : i + 1 ≤ t
    · rw [show m1 (i + 1) = m (i + 1) from if_pos c]
      refine (h01 (i + 1) (by omega) c).imp_right fun h => ⟨h, ?_⟩
      unfold RoadFootAll.gd
      rw [nu_sh, nu_sh, show lam + (i + 1 - lam) = i + 1 by omega, show lam + (i - lam) = i by omega, nu_one a h]
      exact Nat.lt_succ_self _
    · exact .inl (if_neg c)
theorem upper_one (hp : lam ≤ p) (h0 : lam = 0 ∨ 2 ≤ m lam) (h01 : ∀ i, lam < i → i ≤ p + 1 → m i = 0 ∨ m i = 1) (hp1 : m (p + 1) = 1)
    (h : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends_bd m (start (p + 1 + e))).rank ≤ (ends (word (term (lv (big m) lam) (nu lam m (p + 1)) e))).rank := by
  refine (upper (by omega) h0 fun i a c => ?_).trans ?_
  · by_cases q : i ≤ p + 1
    · exact h01 i a q
    · exact .inl (h i (by omega) c)
  · set l := lv (big m) lam
    have := ofs_eq (lit (l + 1)) hBl (m := sh l lam m) (p := l + (p - lam)) (by omega) (by unfold sh; rw [show l + (p - lam) + 1 - l + lam = p + 1 by omega]; exact hp1) e fun i a c => h _ (by omega) (by omega)
    rw [show l + (p - lam) + 1 + e - l = p + 1 + e - lam by omega, show l + (p - lam) + 1 = l + (p + 1 - lam) by omega, nu_sh, show lam + (p + 1 - lam) = p + 1 by omega] at this
    exact ze_le this
theorem upper_zero (h0 : lam = 0 ∨ 2 ≤ m lam) (h : ∀ i, lam < i → i ≤ lam + 1 + e → m i = 0) :
    (ends_bd m (start (lam + 1 + e))).rank ≤ (ends (word (term (lv (big m) lam) 0 e))).rank := by
  refine (upper (by omega) h0 fun i a c => .inl (h i a c)).trans (ze_le ?_)
  set l := lv (big m) lam
  have z : ∀ j, j ≤ 1 + e → nu lam m (lam + j) = 0 := fun j => by
    induction j with
    | zero => exact fun _ => (nu_nu _ _).z lam le_rfl
    | succ j ih => exact fun q => by rw [show lam + (j + 1) = lam + j + 1 by omega, nu_no (by rw [h _ (by omega) (by omega)]; exact zero_ne_one), ih (by omega)]
  have : ∀ n, n ≤ 1 + e → ofs (lit (l + 1)) hBl (nu l (sh l lam m)) n = rpl n ((lit (l + 1)).tp hBl (om (lit (l + 1)) hBl 0)) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun q => by rw [ofs, ih (by omega), show l + 1 + n = l + (n + 1) by omega, nu_sh, z _ q]; exact rpl_s _ _
  rw [show lam + 1 + e - lam = 1 + e by omega, this _ le_rfl, Nat.add_comm 1 e]

/-! ### From below -/
/-- The kinds in I, one after the other. -/
theorem ex_enum (I : Set ℕ) : ∀ q, ∃ κ : ℕ → ℕ, StrictMono κ ∧ κ 0 = 0 ∧ (∀ j, 1 ≤ j → j ≤ lv I q → κ j ∈ I) ∧ κ (lv I q) ≤ q := by
  intro q
  induction q with
  | zero => exact ⟨id, strictMono_id, rfl, fun j h h' => by rw [RoadFootReachCount.lv] at h'; omega, le_rfl⟩
  | succ q ih =>
    obtain ⟨κ, h1, h2, h3, h4⟩ := ih
    by_cases h : q + 1 ∈ I
    · rw [lv_in I h]
      refine ⟨fun j => if j ≤ lv I q then κ j else q + 1 + (j - (lv I q + 1)), strictMono_nat_of_lt_succ fun j => ?_, ?_, fun j a b => ?_, ?_⟩
      · by_cases c : j + 1 ≤ lv I q
        · simp only [c, (Nat.le_succ j).trans c, if_true]; exact h1 (Nat.lt_succ_self j)
        · by_cases c' : j ≤ lv I q
          · simp only [c, c', if_true, if_false]
            have := h1.monotone c'; omega
          · simp only [c, c', if_false]; omega
      · simp only [Nat.zero_le, if_true]; exact h2
      · by_cases c : j ≤ lv I q
        · simp only [c, if_true]; exact h3 j a c
        · simp only [c, if_false]; rw [show q + 1 + (j - (lv I q + 1)) = q + 1 by omega]; exact h
      · simp only [show ¬ lv I q + 1 ≤ lv I q by omega, if_false]; omega
    · rw [lv_out I h]; exact ⟨κ, h1, h2, h3, h4.trans (Nat.le_succ q)⟩
/-- Two enumerations, one behind the other. -/
theorem glue {κ1 κ2 : ℕ → ℕ} (h1 : StrictMono κ1) (h2 : StrictMono κ2) (h : κ1 l ≤ lam) : StrictMono fun j => if j ≤ l then κ1 j else κ2 (lam + (j - l)) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  by_cases c : j + 1 ≤ l
  · simp only [c, (Nat.le_succ j).trans c, if_true]; exact h1 (Nat.lt_succ_self j)
  · by_cases c' : j ≤ l
    · simp only [c, c', if_true, if_false]
      have := h1.monotone c'
      have := h2.le_apply (x := lam + (j + 1 - l)); omega
    · simp only [c, c', if_false]; exact h2 (by omega)
theorem lower_zero (h0 : lam = 0 ∨ 2 ≤ m lam) (e) : (ends (word (term (lv (big m) lam) 0 e))).rank ≤ (ends_bd m (start (lam + 1 + e))).rank := by
  classical
  obtain ⟨κ, k1, k2, k3, k4⟩ := ex_enum (big m) lam
  obtain ⟨a, ha⟩ := RoadFootTwoAll.start_ge (I := big m) (m := m) (fun i hi => hi) (lam + 1 + e) (ends_bd m _)
  refine le_trans ?_ ha
  let m1 : ℕ → ℕ∞ := fun i => if i ∈ big m then ⊤ else 0
  have q : Bd m1 = RoadFootReachMono.Max (big m) := by
    funext i A C; exact propext (RoadFootReachMono.bd_max (fun i h => if_neg h) (fun i h => if_pos h) i A C)
  have key := RoadFootAllLow.start_ge (K := lv (big m) lam) (e := e) (m := m1) (κ := fun j => if j ≤ lv (big m) lam then κ j else id (lam + (j - lv (big m) lam)))
    ⟨glue k1 strictMono_id k4, by simpa using k2, fun j a b => by simp only [b, if_true]; exact if_pos (k3 j a b)⟩
    (fun i => by by_cases c : i ∈ big m; exacts [.inr (.inr (if_pos c)), .inl (if_neg c)]) (t := lam + 1 + e) (by
      simp only [show ¬ lv (big m) lam + 1 + e ≤ lv (big m) lam by omega, if_false, id]; omega)
  have w : ∀ n, ew (lv (big m) lam) 0 n = RoadFootOnesLow.tw (lv (big m) lam) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [ew, ih]; rfl
  rw [word_term, w]
  refine key.trans (le_of_eq ?_)
  generalize ends_bd m1 (start (lam + 1 + e)) = b
  revert b; rw [q]; exact fun _ => rfl
/-- **Only bounds 0 at the end, any bounds before.** `lam` is the last kind with a bound from 2 on, then e + 1 bounds 0: the word 0 (lam + e + 3) has the rank of
the written term D_0 (Ω^(e+2)), read as a word without bounds. -/
theorem size_zero (h0 : lam = 0 ∨ 2 ≤ m lam) (h : ∀ i, lam < i → i ≤ lam + 1 + e → m i = 0) :
    (ends_bd m (start (lam + 1 + e))).rank = (ends (word (term (lv (big m) lam) 0 e))).rank := le_antisymm (upper_zero h0 h) (lower_zero h0 e)
theorem lower_one (hp : lam ≤ p) (h2 : ∀ i, 0 < i → i ≤ lam → m i = 0 ∨ m i = 1 ∨ m i = ⊤) (h01 : ∀ i, lam < i → i ≤ p + 1 → m i = 0 ∨ m i = 1) (hp1 : m (p + 1) = 1)
    (h : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends (word (term (lv (big m) lam) (nu lam m (p + 1)) e))).rank ≤ (ends_bd m (start (p + 1 + e))).rank := by
  classical
  let m1 : ℕ → ℕ∞ := fun i => if 0 < i ∧ i ≤ p + 1 + e then m i else 0
  let m2 : ℕ → ℕ∞ := fun i => if i ≤ lam then ⊤ else m1 i
  have a : ∀ {i}, 0 < i → i ≤ p + 1 + e → m1 i = m i := fun h h' => if_pos ⟨h, h'⟩
  have a2 : ∀ {i}, lam < i → m2 i = m1 i := fun h => if_neg (by omega)
  rw [start_congr (m := m) (m' := m1) fun i h h' => (a h h').symm, word_term, ← nu_congr (m := m2) (m' := m) (p + 1) fun i h h' => (a2 h).trans (a (by omega) (by omega))]
  obtain ⟨κ1, k1, k2, k3, k4⟩ := ex_enum (big m) lam
  have q1 : m2 (p + 1) = 1 := by rw [a2 (by omega), a (by omega) (by omega)]; exact hp1
  obtain ⟨κ2, j1, j2⟩ := ex_kp (m := m2) (e := e) hp (fun i _ h' => if_pos h') q1 fun i h' h'' => by rw [a2 (by omega), a (by omega) h'']; exact h i h' h''
  set c := nu lam m2 (p + 1)
  set l := lv (big m) lam
  have c1 : 1 ≤ c := by rw [show c = _ from nu_one hp q1]; omega
  have k5 : ∀ j, l < j → (if j ≤ l then κ1 j else κ2 (lam + (j - l))) = κ2 (lam + (j - l)) := fun j h => if_neg (by omega)
  have k6 : ∀ j, l < j → m1 (κ2 (lam + (j - l))) = m2 (κ2 (lam + (j - l))) := fun j h => (a2 (by have := j1.mono.le_apply (x := lam + (j - l)); omega)).symm
  refine RoadFootOnesLow.start_ge (κ := fun j => if j ≤ l then κ1 j else κ2 (lam + (j - l))) ⟨glue k1 j1.mono k4, by simpa using k2, fun j x y => ?_, fun j x y => ?_, fun j x y => ?_⟩ c1 (fun i => ?_) ?_
  · have u := k3 j x y
    have v := (k1.monotone y).trans k4
    have w := k1 (show 0 < j by omega)
    simp only [y, if_true]
    rw [a (by omega) (by omega)]
    rcases h2 (κ1 j) (by omega) v with r | r | r
    · have u : 2 ≤ m (κ1 j) := u
      rw [r] at u; exact absurd u (by simp)
    · have u : 2 ≤ m (κ1 j) := u
      rw [r] at u; exact absurd u (by decide)
    · exact r
  · simp only [k5 j x, k6 j x]; exact j1.one _ (by omega) (by omega)
  · simp only [k5 j (by omega), k6 j (by omega)]; exact j1.lo _ (by omega) (by omega)
  · by_cases c : 0 < i ∧ i ≤ p + 1 + e
    · rw [a c.1 c.2]
      by_cases r : i ≤ lam
      · exact h2 i c.1 r
      · by_cases r' : i ≤ p + 1
        · exact (h01 i (by omega) r').imp_right .inl
        · exact .inl (h i (by omega) c.2)
    · exact .inl (if_neg c)
  · simp only [k5 (l + c + e) (by omega)]
    rw [show lam + (l + c + e - l) = lam + c + e by omega]; exact j2
/-- **A bound 1 behind the last kind without a bound.** Each bound 0, 1 or none; `lam` the last kind without a bound (or 0), the last bound 1 at the kind p + 1 > lam, then e bounds 0;
c the number of bounds 1 behind `lam`, l the number of kinds without a bound. The word 0 (p + e + 3) has the rank of the written term D_0 (Ω^(Ω^c · (1 + e))), Ω = D_(l+1) 0, read as a word without
bounds. -/
theorem size_one (hp : lam ≤ p) (h0 : lam = 0 ∨ m lam = ⊤) (h2 : ∀ i, 0 < i → i ≤ lam → m i = 0 ∨ m i = 1 ∨ m i = ⊤) (h01 : ∀ i, lam < i → i ≤ p + 1 → m i = 0 ∨ m i = 1)
    (hp1 : m (p + 1) = 1) (h : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends_bd m (start (p + 1 + e))).rank = (ends (word (term (lv (big m) lam) (nu lam m (p + 1)) e))).rank :=
  le_antisymm (upper_one hp (h0.imp_right fun h => by rw [h]; exact le_top) h01 hp1 h) (lower_one hp h2 h01 hp1 h)
end LogicUnity.CrossRepo.RoadFootAllSize
