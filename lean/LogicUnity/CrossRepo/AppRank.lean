import LogicUnity.CrossRepo.LaverFBridge
import LogicUnity.TrackA.RawBLP
import Mathlib.SetTheory.Ordinal.Rank

/-!
# LogicUnity.CrossRepo.AppRank

Lane F2: does closure under application change *rank*?  (Steering note
`I1-STEERING-FABLE-2026-12-15.md` §4; report `lanes/claudep/F2-application-rank/REPORT.md`.)

The self-applicative extension of `LaverFBridge` is a `LevelSystem S` with Qi's semantic
order `S.Prec` lifted to terms; on leveled terms it is well-founded (`wf_on_leveled`), so
it has an ordinal rank `rk`.  This file computes that rank and compares it with Qi's rank
`HasRankRaw` on the successor chain `p₀ = base, p₁, p₂, p₃, …`.

§0  Embedding algebras: `crit (y·c) ≠ crit y`; in a realization of `p₁` the five cardinals
    are strictly increasing and the three rows share one critical point.
§1  Level and rank of a leveled term.  In a *projective* level system (the Laver tables
    are one) the application clause of `Prec` is contradictory on leveled terms, so
    `Prec x y ↔ lev x < lev y` and `rk` is a function of the level alone, below `ω`.
§2  The Laver tables are projective, every level is inhabited, and `rk x = lev x - 1`.
§3  The successor chain `succPat n` (`succPat 1 = p₁`): `HasRankRaw (succPat n) n`.
§4  Term labellings and the comparison: labelled by the critical point of the last row
    the chain collapses to one rank; labelled by Qi's last cardinal the two orders agree,
    for every labelling in every projective level system.
-/

namespace LogicUnity.CrossRepo.AppRank

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.LaverFBridge

/-! ## §0 Embedding algebras -/

section Algebra

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- An application `y·c` never has the critical point of `y`: the clause "same critical
point and `x = y·c`" is contradictory in every embedding algebra. -/
theorem crit_app_ne (A : EmbeddingAlgebra α) (y c : A.A) :
    A.crit (A.app y c) ≠ A.crit y := by
  rw [A.crit_app]
  rcases lt_trichotomy (A.crit c) (A.crit y) with h | h | h
  · rw [A.crit_fix y _ h]; exact ne_of_lt h
  · rw [h]; exact ne_of_gt (A.crit_lt y)
  · exact ne_of_gt ((A.crit_lt y).trans (A.act_strictMono y h))

/-- In every realization of `p₁` the five cardinals are strictly increasing: the order of
the rows' last cardinals `θ₂ < θ₃ < θ₄` does not depend on the realization. -/
theorem p1_theta_strictMono {A : EmbeddingAlgebra α} (P : P1Realization A) :
    P.θ 0 < P.θ 1 ∧ P.θ 1 < P.θ 2 ∧ P.θ 2 < P.θ 3 ∧ P.θ 3 < P.θ 4 := by
  obtain ⟨c1, a1, b1⟩ := P.r1
  obtain ⟨_, _, b2, d2⟩ := P.r2
  obtain ⟨_, _, b3, d3⟩ := P.r3
  have h01 : P.θ 0 < P.θ 1 := by rw [← a1, ← c1]; exact A.crit_lt _
  have h12 : P.θ 1 < P.θ 2 := by
    have := A.act_strictMono P.j₁ h01
    rwa [a1, b1] at this
  have h23 : P.θ 2 < P.θ 3 := by
    have := A.act_strictMono P.j₂ h12
    rwa [b2, d2] at this
  have h34 : P.θ 3 < P.θ 4 := by
    have := A.act_strictMono P.j₃ h12
    rwa [b3, d3] at this
  exact ⟨h01, h12, h23, h34⟩

/-- The three rows of `p₁` are realized by embeddings with one and the same critical
point. -/
theorem p1_rows_same_crit {A : EmbeddingAlgebra α} (P : P1Realization A) :
    A.crit P.j₁ = A.crit P.j₂ ∧ A.crit P.j₂ = A.crit P.j₃ :=
  ⟨P.r1.1.trans P.r2.1.symm, P.r2.1.trans P.r3.1.symm⟩

end Algebra

/-! ## §1 Level and rank in a level system -/

/-- The leveled terms: the field of `LevelSystem.wf_on_leveled`. -/
abbrev Leveled (S : LevelSystem) : Type := {t : S.T // ∃ n, S.val n t ≠ 0}

section Level

variable {S : LevelSystem}

/-- The level of a leveled term: its first nonzero level.  In the Laver tables this is
`k + 1` where `γ_k` is the critical point of the term. -/
def lev (x : Leveled S) : ℕ := Nat.find x.2

theorem val_lev_ne (x : Leveled S) : S.val (lev x) x.1 ≠ 0 := Nat.find_spec x.2

theorem val_ne_zero_iff (x : Leveled S) (n : ℕ) : S.val n x.1 ≠ 0 ↔ lev x ≤ n := by
  constructor
  · intro h; exact Nat.find_min' x.2 h
  · intro h h0; exact val_lev_ne x (S.zero_below h0 _ h)

theorem val_eq_zero_iff (x : Leveled S) (n : ℕ) : S.val n x.1 = 0 ↔ n < lev x := by
  rw [← not_le, ← val_ne_zero_iff, not_not]

theorem lev_pos (x : Leveled S) : 0 < lev x := by
  rcases Nat.eq_zero_or_pos (lev x) with h | h
  · exfalso
    have h1 := val_lev_ne x
    rw [h] at h1
    have h2 : S.val 0 x.1 = 0 := by simpa using S.bound 0 x.1
    exact h1 h2
  · exact h

/-- The first clause of `Prec` (smaller last cardinal) is comparison of levels. -/
theorem clause_one_iff (x y : Leveled S) :
    (∃ n, S.val n x.1 ≠ 0 ∧ S.val n y.1 = 0) ↔ lev x < lev y := by
  constructor
  · rintro ⟨n, hx, hy⟩
    exact lt_of_le_of_lt ((val_ne_zero_iff x n).1 hx) ((val_eq_zero_iff y n).1 hy)
  · intro h
    exact ⟨lev x, val_lev_ne x, (val_eq_zero_iff y _).2 h⟩

/-- The levels form a projective system: level `n` is level `n + 1` reduced mod `2^n`
(Dougherty–Jech Prop. 3.2(c); `LevelSystem` does not assume it). -/
def Projective (S : LevelSystem) : Prop := ∀ n t, S.val (n + 1) t % 2 ^ n = S.val n t

/-- At its level a leveled term has the value `2^(lev - 1)`: the only nonzero element of
`A_N` that projects to zero. -/
theorem val_at_lev (hP : Projective S) (x : Leveled S) :
    S.val (lev x) x.1 = 2 ^ (lev x - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, lev x = m + 1 := ⟨lev x - 1, by have := lev_pos x; omega⟩
  have h0 : S.val m x.1 = 0 := (val_eq_zero_iff x m).2 (by omega)
  have h1 : S.val (m + 1) x.1 ≠ 0 := (val_ne_zero_iff x _).2 (by omega)
  have h2 := S.bound (m + 1) x.1
  have h3 := hP m x.1
  rw [h0] at h3
  rw [hm, Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h3
  rw [pow_succ, hq] at h2
  have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left h2
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact h1 (by simpa using hq)
  have hq1 : q = 1 := by omega
  rw [hq, hq1, mul_one]

/-- **The application clause is dead.**  In a projective level system no two leveled
terms satisfy the second clause of `Prec` ("same nonzero levels and `x = y·c`"). -/
theorem clause_two_dead (hP : Projective S) (x y : Leveled S) :
    ¬ ((∀ n, S.val n x.1 ≠ 0 ↔ S.val n y.1 ≠ 0) ∧
        ∃ c, ∀ n, S.val n x.1 = S.val n (S.dot y.1 c)) := by
  rintro ⟨hsame, c, hc⟩
  have hlev : lev x = lev y := by
    apply le_antisymm
    · exact (val_ne_zero_iff x _).1 ((hsame _).2 (val_lev_ne y))
    · exact (val_ne_zero_iff y _).1 ((hsame _).1 (val_lev_ne x))
  have hx := val_at_lev hP x
  have hy := val_at_lev hP y
  rw [hlev] at hx
  have hne : S.val (lev y) x.1 ≠ 0 := by rw [← hlev]; exact val_lev_ne x
  have hc' := hc (lev y)
  rw [S.val_dot] at hc'
  rcases S.fls (lev y) _ (S.val (lev y) c) (val_lev_ne y) (S.bound _ _) (S.bound _ _)
    with h0 | hgt
  · exact hne (hc'.trans h0)
  · rw [← hc', hx, hy] at hgt
    exact lt_irrefl _ hgt

/-- In a projective level system Qi's lifted order on leveled terms is comparison of
levels.  The right side does not mention `dot` or `tab`. -/
theorem prec_iff_lev (hP : Projective S) (x y : Leveled S) :
    S.Prec x.1 y.1 ↔ lev x < lev y := by
  constructor
  · intro h
    rcases h with h | h
    · exact (clause_one_iff x y).1 h
    · exact absurd h (clause_two_dead hP x y)
  · intro h
    exact Or.inl ((clause_one_iff x y).2 h)

/-- `Prec` restricted to the leveled terms. -/
def PrecL (S : LevelSystem) : Leveled S → Leveled S → Prop := fun x y => S.Prec x.1 y.1

instance (S : LevelSystem) : IsWellFounded (Leveled S) (PrecL S) := ⟨S.wf_on_leveled⟩

/-- **The rank in the self-applicative extension**: the ordinal rank of a leveled term
under Qi's lifted order, which exists unconditionally by `wf_on_leveled`. -/
noncomputable def rk (x : Leveled S) : Ordinal.{0} := IsWellFounded.rank (PrecL S) x

theorem rk_lt_of_prec {x y : Leveled S} (h : S.Prec x.1 y.1) : rk x < rk y :=
  IsWellFounded.rank_lt_of_rel (r := PrecL S) h

theorem rk_le_of_lev_le (hP : Projective S) {x y : Leveled S} (h : lev x ≤ lev y) :
    rk x ≤ rk y := by
  show IsWellFounded.rank (PrecL S) x ≤ _
  rw [IsWellFounded.rank_eq (PrecL S) x]
  apply Ordinal.iSup_le
  rintro ⟨b, hb⟩
  rw [Order.succ_le_iff]
  exact rk_lt_of_prec ((prec_iff_lev hP b y).2 (lt_of_lt_of_le ((prec_iff_lev hP b x).1 hb) h))

theorem rk_lt_iff (hP : Projective S) (x y : Leveled S) : rk x < rk y ↔ lev x < lev y :=
  ⟨fun h => by
      by_contra hn
      exact absurd (rk_le_of_lev_le hP (not_lt.1 hn)) (not_le.2 h),
    fun h => rk_lt_of_prec ((prec_iff_lev hP x y).2 h)⟩

theorem rk_eq_iff (hP : Projective S) (x y : Leveled S) : rk x = rk y ↔ lev x = lev y := by
  constructor
  · intro h
    rcases lt_trichotomy (lev x) (lev y) with h1 | h1 | h1
    · exact absurd h (ne_of_lt ((rk_lt_iff hP x y).2 h1))
    · exact h1
    · exact absurd h (ne_of_gt ((rk_lt_iff hP y x).2 h1))
  · intro h
    exact le_antisymm (rk_le_of_lev_le hP h.le) (rk_le_of_lev_le hP h.ge)

/-- The rank is below the level. -/
theorem rk_lt_lev (hP : Projective S) :
    ∀ (n : ℕ) (x : Leveled S), lev x = n → rk x < (n : Ordinal.{0}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := lev_pos x; omega⟩
    have hle : rk x ≤ (m : Ordinal.{0}) := by
      show IsWellFounded.rank (PrecL S) x ≤ _
      rw [IsWellFounded.rank_eq (PrecL S) x]
      apply Ordinal.iSup_le
      rintro ⟨b, hb⟩
      have hb' : lev b < m + 1 := by rw [← hx]; exact (prec_iff_lev hP b x).1 hb
      rw [Order.succ_le_iff]
      have h1 : rk b < (lev b : Ordinal.{0}) := ih (lev b) hb' b rfl
      have h2 : (lev b : Ordinal.{0}) ≤ (m : Ordinal.{0}) := by
        exact_mod_cast Nat.lt_succ_iff.1 hb'
      exact lt_of_lt_of_le h1 h2
    have hlt : (m : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) := by
      exact_mod_cast Nat.lt_succ_self m
    exact lt_of_le_of_lt hle hlt

/-- **Ranks are blind to application.**  In a projective level system the rank of the
self-applicative extension is a function of the level alone, with the order of the
levels, and is finite.  Nothing on the right mentions application. -/
theorem rank_blind_to_application (hP : Projective S) (x y : Leveled S) :
    (S.Prec x.1 y.1 ↔ lev x < lev y) ∧ (rk x < rk y ↔ lev x < lev y) ∧
      (rk x = rk y ↔ lev x = lev y) ∧ rk x < Ordinal.omega0 :=
  ⟨prec_iff_lev hP x y, rk_lt_iff hP x y, rk_eq_iff hP x y,
    (rk_lt_lev hP _ x rfl).trans (Ordinal.natCast_lt_omega0 _)⟩

/-- No leveled term has an increasing `ω`-chain below it: the self-applicative extension
has no element of rank `ω`, so its order cannot reproduce a limit pattern together with
a fundamental sequence of strictly increasing rank. -/
theorem no_omega_chain_below (hP : Projective S) (x : ℕ → Leveled S) (y : Leveled S)
    (hx : ∀ m, S.Prec (x m).1 (x (m + 1)).1) (hy : ∀ m, S.Prec (x m).1 y.1) : False := by
  have h : ∀ m, m < lev (x m) := by
    intro m
    induction m with
    | zero => exact lev_pos _
    | succ m ih =>
      have := (prec_iff_lev hP _ _).1 (hx m)
      omega
  have h1 := (prec_iff_lev hP _ _).1 (hy (lev y))
  have h2 := h (lev y)
  omega

end Level

/-! ## §2 The Laver tables -/

section Laver

theorem laver_projective : Projective laverLevels := by
  intro n t
  show evalL (n + 1) t % 2 ^ (n + 1) % 2 ^ n = evalL n t % 2 ^ n
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ n)), ← evalL_proj n t]
  unfold Proofs.III25.PositiveResidue
  obtain ⟨h1, _⟩ := evalL_range (n + 1) t
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- The left-nested terms `g, g·g, (g·g)·g, …`; `rT k` has value `k + 1`. -/
def rT : ℕ → LTerm
  | 0 => .gen
  | k + 1 => .dot (rT k) .gen

theorem evalL_rT (n : ℕ) : ∀ k, k + 1 ≤ 2 ^ n → evalL n (rT k) = k + 1
  | 0, _ => rfl
  | k + 1, h => by
    show Proofs.III25.value (2 ^ n) (evalL n (rT k)) 1 = k + 1 + 1
    rw [evalL_rT n k (by omega)]
    exact (Proofs.III25.value_source (2 ^ n)).first (by omega) (by omega)

theorem evalL_pw (m n : ℕ) (h : m ≤ n) : evalL n (rT (2 ^ m - 1)) = 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hle : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [evalL_rT n (2 ^ m - 1) (by omega)]
  omega

theorem pw_ne (m : ℕ) : laverLevels.val (m + 1) (rT (2 ^ m - 1)) ≠ 0 := by
  show evalL (m + 1) (rT (2 ^ m - 1)) % 2 ^ (m + 1) ≠ 0
  have hp := Nat.two_pow_pos m
  rw [evalL_pw m (m + 1) (Nat.le_succ m), pow_succ, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pw_zero (m : ℕ) : laverLevels.val m (rT (2 ^ m - 1)) = 0 := by
  show evalL m (rT (2 ^ m - 1)) % 2 ^ m = 0
  rw [evalL_pw m m le_rfl, Nat.mod_self]

/-- A leveled term of value `2^m`, i.e. with critical point `γ_m`. -/
def pwL (m : ℕ) : Leveled laverLevels := ⟨rT (2 ^ m - 1), m + 1, pw_ne m⟩

/-- Every level is inhabited. -/
theorem lev_pwL (m : ℕ) : lev (pwL m) = m + 1 := by
  apply le_antisymm
  · exact (val_ne_zero_iff (pwL m) (m + 1)).1 (pw_ne m)
  · exact (val_eq_zero_iff (pwL m) m).1 (pw_zero m)

theorem laver_rk_ge :
    ∀ (m : ℕ) (x : Leveled laverLevels), lev x = m + 1 → (m : Ordinal.{0}) ≤ rk x
  | 0, x, _ => by
    have h : (0 : Ordinal.{0}) ≤ rk x := bot_le
    exact_mod_cast h
  | m + 1, x, hx => by
    have h1 : lev (pwL m) < lev x := by rw [lev_pwL, hx]; omega
    have h2 := rk_lt_of_prec ((prec_iff_lev laver_projective _ _).2 h1)
    have h3 := laver_rk_ge m (pwL m) (lev_pwL m)
    have h4 : (m : Ordinal.{0}) + 1 ≤ rk x := Order.add_one_le_of_lt (lt_of_le_of_lt h3 h2)
    exact_mod_cast h4

/-- **In the Laver tables the rank of the self-applicative extension is the index of the
critical point**: `rk x = lev x - 1`. -/
theorem laver_rk (x : Leveled laverLevels) : rk x = ((lev x - 1 : ℕ) : Ordinal.{0}) := by
  obtain ⟨m, hm⟩ : ∃ m, lev x = m + 1 := ⟨lev x - 1, by have := lev_pos x; omega⟩
  have h1 : rk x < ((m + 1 : ℕ) : Ordinal.{0}) := rk_lt_lev laver_projective (m + 1) x hm
  have h1' : rk x < (m : Ordinal.{0}) + 1 := by exact_mod_cast h1
  have h2 := laver_rk_ge m x hm
  rw [hm, Nat.add_sub_cancel]
  exact le_antisymm (Order.lt_add_one_iff.1 h1') h2

end Laver

/-! ## §3 The successor chain of Qi's patterns -/

section Chain

/-- The root rows `(0,1,2,k+3,k+4)/2`, `k < n`. -/
def rootRows (n : ℕ) : Pat := (List.range n).map (fun k => nodeRow 0 (k + 3))

/-- The successor chain: `succPat 0 = base` (the pattern of 0), `succPat 1 = p₁` (Qi's
first successor pattern), `succPat (n+1)` appends the root row `(0,1,2,n+3,n+4)/2`. -/
def succPat (n : ℕ) : Pat := base ++ rootRows n

theorem succPat_succ (n : ℕ) :
    succPat (n + 1) = base ++ rootRows n ++ [nodeRow 0 (n + 3)] := by
  simp [succPat, rootRows, List.range_succ]

/-- `p₁` (as in `LaverFBridge` §3) and its first two successors, literally. -/
theorem succPat_literal :
    succPat 1 = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2)] ∧
    succPat 2 = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2)] ∧
    succPat 3 = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2)] := by decide

/-- The rows of `p₃` from the second on are the patterns `p₀, p₁, p₂, p₃`: row `j + 2`
is the last row of the prefix `succPat j`. -/
theorem succPat_prefixes :
    (succPat 3).take 2 = succPat 0 ∧ (succPat 3).take 3 = succPat 1 ∧
    (succPat 3).take 4 = succPat 2 ∧ (succPat 3).take 5 = succPat 3 := by decide

/-- **Plain Candidate A rank of the chain**: Qi's rank of `succPat n` is `n`. -/
theorem rank_succPat : ∀ n : ℕ, HasRankRaw (succPat n) (n : Ordinal.{0})
  | 0 => by
    have h : HasRankRaw (succPat 0) 0 := HasRankRaw.zero (by decide)
    exact_mod_cast h
  | n + 1 => by
    have hc : case (succPat (n + 1)) = .successor := by
      have := case_node (rootRows n) 0 (n + 3)
      rw [if_pos rfl] at this
      rw [succPat_succ]
      exact this
    have hd : (succPat (n + 1)).dropLast = succPat n := by
      rw [succPat_succ, List.dropLast_concat]
      rfl
    have h := HasRankRaw.succ hc (by rw [hd]; exact rank_succPat n)
    exact_mod_cast h

/-- The plain Candidate A rank order on patterns. -/
def RankLtA (q p : Pat) : Prop :=
  ∃ α β : Ordinal.{0}, HasRankRaw q α ∧ HasRankRaw p β ∧ α < β

theorem rankLtA_succPat (i k : ℕ) : RankLtA (succPat i) (succPat k) ↔ i < k := by
  constructor
  · rintro ⟨α, β, hα, hβ, h⟩
    rw [hasRankRaw_unique hα (rank_succPat i), hasRankRaw_unique hβ (rank_succPat k)] at h
    exact_mod_cast h
  · intro h
    exact ⟨i, k, rank_succPat i, rank_succPat k, by exact_mod_cast h⟩

/-- The last row of a pattern. -/
def lastRow (q : Pat) : Row := (q.getLast?.map Prod.fst).getD []

/-- The name of the critical point of the last row (its first entry). -/
def critName (q : Pat) : ℕ := (lastRow q).headD 0

/-- The name of Qi's last cardinal (the last entry of the last row). -/
def topName (q : Pat) : ℕ := (lastRow q).getLastD 0

theorem lastRow_concat (q : Pat) (r : Row × ℕ) : lastRow (q ++ [r]) = r.1 := by
  simp [lastRow]

theorem lastRow_succPat_succ (n : ℕ) :
    lastRow (succPat (n + 1)) = [0, 1, 2, n + 3, n + 3 + 1] := by
  rw [succPat_succ, lastRow_concat]
  simp [nodeRow]

theorem critName_succPat : ∀ n, critName (succPat n) = 0
  | 0 => by decide
  | n + 1 => by rw [critName, lastRow_succPat_succ]; rfl

theorem topName_succPat : ∀ n, topName (succPat n) = n + 3
  | 0 => by decide
  | n + 1 => by
    rw [topName, lastRow_succPat_succ]
    show n + 3 + 1 = n + 1 + 3
    omega

end Chain

/-! ## §4 Term labellings and the comparison -/

section Compare

variable {S : LevelSystem}

/-- A labelling of a family of patterns by leveled terms of `S`: each name of a cardinal
gets a level (strictly increasing, as in every realization), each pattern gets a leveled
term, and the term sits at the level of the name `name` reads off the pattern.

Only this one condition on the labels is recorded.  A realization in the sense of
`P1Realization` satisfies it (with `name = critName` for the last row's embedding) and
much more; every theorem below is universal over labellings, so it holds a fortiori for
realizations. -/
structure Labelling (S : LevelSystem) {ι : Type} (fam : ι → Pat) (name : Pat → ℕ) where
  θ : ℕ → ℕ
  θ_mono : StrictMono θ
  lab : ι → Leveled S
  crit : ∀ i, lev (lab i) = θ (name (fam i))

variable {ι : Type} {fam : ι → Pat} {name : Pat → ℕ}

/-- The order of the self-applicative extension on a labelled family is the order of the
names: it depends on the patterns only, not on the level system, the labels, or `dot`. -/
theorem Labelling.prec_iff (hP : Projective S) (L : Labelling S fam name) (i k : ι) :
    S.Prec (L.lab i).1 (L.lab k).1 ↔ name (fam i) < name (fam k) := by
  rw [prec_iff_lev hP, L.crit, L.crit, L.θ_mono.lt_iff_lt]

theorem Labelling.rk_lt_iff (hP : Projective S) (L : Labelling S fam name) (i k : ι) :
    rk (L.lab i) < rk (L.lab k) ↔ name (fam i) < name (fam k) := by
  rw [AppRank.rk_lt_iff hP, L.crit, L.crit, L.θ_mono.lt_iff_lt]

theorem Labelling.rk_eq_iff (hP : Projective S) (L : Labelling S fam name) (i k : ι) :
    rk (L.lab i) = rk (L.lab k) ↔ name (fam i) = name (fam k) := by
  rw [AppRank.rk_eq_iff hP, L.crit, L.crit, L.θ_mono.injective.eq_iff]

/-- Two labellings of one family, in any two projective level systems, induce the same
order. -/
theorem Labelling.order_independent {S' : LevelSystem} (hP : Projective S)
    (hP' : Projective S') (L : Labelling S fam name) (L' : Labelling S' fam name) (i k : ι) :
    S.Prec (L.lab i).1 (L.lab k).1 ↔ S'.Prec (L'.lab i).1 (L'.lab k).1 := by
  rw [L.prec_iff hP, L'.prec_iff hP']

/-- **Reading B (Qi's last cardinal): agreement.**  Label each pattern of the successor
chain by a term at the level of its last cardinal.  Then the order of the
self-applicative extension is the plain Candidate A rank order, for every labelling in
every projective level system.  `i, k ≤ 3` is `p₁` and its first two successors. -/
theorem top_agrees (hP : Projective S) (L : Labelling S succPat topName) (i k : ℕ) :
    S.Prec (L.lab i).1 (L.lab k).1 ↔ RankLtA (succPat i) (succPat k) := by
  rw [L.prec_iff hP, topName_succPat, topName_succPat, rankLtA_succPat]
  exact Nat.add_lt_add_iff_right

theorem top_rk_agrees (hP : Projective S) (L : Labelling S succPat topName) (i k : ℕ) :
    rk (L.lab i) < rk (L.lab k) ↔ RankLtA (succPat i) (succPat k) := by
  rw [L.rk_lt_iff hP, topName_succPat, topName_succPat, rankLtA_succPat]
  exact Nat.add_lt_add_iff_right

/-- **Reading A (the row's own embedding): collapse.**  Label each pattern of the chain
by a term at the level of the critical point of its last row.  Then all patterns of the
chain have the same rank in the self-applicative extension and no two are `Prec`-related. -/
theorem crit_collapses (hP : Projective S) (L : Labelling S succPat critName) (i k : ℕ) :
    rk (L.lab i) = rk (L.lab k) ∧ ¬ S.Prec (L.lab i).1 (L.lab k).1 := by
  refine ⟨(L.rk_eq_iff hP i k).2 (by rw [critName_succPat, critName_succPat]), ?_⟩
  rw [L.prec_iff hP, critName_succPat, critName_succPat]
  exact lt_irrefl 0

/-- Under reading A the first disagreement is at `p₁` itself: Candidate A puts the
pattern of 0 strictly below `p₁`, the self-applicative extension gives them one rank. -/
theorem crit_disagrees_at_p1 (hP : Projective S) (L : Labelling S succPat critName) :
    RankLtA (succPat 0) (succPat 1) ∧ rk (L.lab 0) = rk (L.lab 1) ∧
      ¬ S.Prec (L.lab 0).1 (L.lab 1).1 :=
  ⟨(rankLtA_succPat 0 1).2 Nat.zero_lt_one, crit_collapses hP L 0 1⟩

/-- Both kinds of labelling exist in the Laver tables (neither theorem is vacuous). -/
def laverCritLabelling : Labelling laverLevels succPat critName where
  θ := fun n => n + 1
  θ_mono := fun _ _ h => Nat.succ_lt_succ h
  lab := fun _ => pwL 0
  crit := fun i => by rw [lev_pwL, critName_succPat]

def laverTopLabelling : Labelling laverLevels succPat topName where
  θ := fun n => n + 1
  θ_mono := fun _ _ h => Nat.succ_lt_succ h
  lab := fun i => pwL (i + 3)
  crit := fun i => by rw [lev_pwL, topName_succPat]

/-- The rank *value* is the level, not Qi's rank: in the Laver tables a label at the
last cardinal has rank `θ (n + 3) - 1`, while Qi's rank of `succPat n` is `n`. -/
theorem top_rk_value (L : Labelling laverLevels succPat topName) (n : ℕ) :
    rk (L.lab n) = ((L.θ (n + 3) - 1 : ℕ) : Ordinal.{0}) := by
  rw [laver_rk, L.crit, topName_succPat]

end Compare

end LogicUnity.CrossRepo.AppRank

#print axioms LogicUnity.CrossRepo.AppRank.crit_app_ne
#print axioms LogicUnity.CrossRepo.AppRank.p1_theta_strictMono
#print axioms LogicUnity.CrossRepo.AppRank.clause_two_dead
#print axioms LogicUnity.CrossRepo.AppRank.prec_iff_lev
#print axioms LogicUnity.CrossRepo.AppRank.rank_blind_to_application
#print axioms LogicUnity.CrossRepo.AppRank.no_omega_chain_below
#print axioms LogicUnity.CrossRepo.AppRank.laver_projective
#print axioms LogicUnity.CrossRepo.AppRank.lev_pwL
#print axioms LogicUnity.CrossRepo.AppRank.laver_rk
#print axioms LogicUnity.CrossRepo.AppRank.succPat_literal
#print axioms LogicUnity.CrossRepo.AppRank.succPat_prefixes
#print axioms LogicUnity.CrossRepo.AppRank.rank_succPat
#print axioms LogicUnity.CrossRepo.AppRank.rankLtA_succPat
#print axioms LogicUnity.CrossRepo.AppRank.Labelling.prec_iff
#print axioms LogicUnity.CrossRepo.AppRank.Labelling.order_independent
#print axioms LogicUnity.CrossRepo.AppRank.top_agrees
#print axioms LogicUnity.CrossRepo.AppRank.top_rk_agrees
#print axioms LogicUnity.CrossRepo.AppRank.crit_collapses
#print axioms LogicUnity.CrossRepo.AppRank.crit_disagrees_at_p1
#print axioms LogicUnity.CrossRepo.AppRank.laverCritLabelling
#print axioms LogicUnity.CrossRepo.AppRank.laverTopLabelling
#print axioms LogicUnity.CrossRepo.AppRank.top_rk_value
