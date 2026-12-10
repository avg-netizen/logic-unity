import Proofs.III25.DyadicLD
import Proofs.III25.DyadicRecurrence

/-!
# LogicUnity.TrackA.Foundations

Verified universal starter lemmas for Track A (reflection algebra):
1. `fls_step` and `fls_chain_bound` (LU-A-L1, finite Laver–Steel): directly
   from the imported `Proofs.III25.value_range`, any right-application chain
   `a₀, a₀ * b₀, ...` of non-identity elements in `Aₑ` (size `N = 2^e`) is
   strictly increasing and has length at most `N - 1`.
2. `room_lemma` and `prop_p1` (A-R01 §3): exact gap condition for strictly
   increasing conjugation on `ℕ`, and degeneracy of any bracket containing `sh`.
-/

namespace LogicUnity.TrackA

open Proofs.III25

/-! ### 1. Finite Laver–Steel (LU-A-L1) directly on `Proofs.III25.value` -/

/-- In any finite table of size `N` (`value N`), if `0 < a < N` and `0 < b ≤ N`,
then `a < value N a b`. -/
theorem fls_step {N a b : ℕ} (ha : 0 < a) (hlt : a < N) (hb : 0 < b) (hB : b ≤ N) :
    a < value N a b :=
  (value_range ha hlt.le hb hB).2.2 hlt

/-- Any chain `c : ℕ → ℕ` advancing by `c (k + 1) = value N (c k) (b k)` while
staying below `N` grows by at least 1 at every step: `c 0 + k ≤ c k`. -/
theorem fls_chain_growth {N r : ℕ} (c b : ℕ → ℕ)
    (hc0 : 0 < c 0)
    (hbelow : ∀ k ≤ r, c k < N)
    (hb : ∀ k < r, 0 < b k ∧ b k ≤ N)
    (hstep : ∀ k < r, c (k + 1) = value N (c k) (b k)) :
    ∀ k ≤ r, c 0 + k ≤ c k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < r := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hk_lt)
    have hck_pos : 0 < c k := Nat.lt_of_lt_of_le hc0 (Nat.le_trans (Nat.le_add_right _ _) ihk)
    have hlt := fls_step hck_pos (hbelow k (Nat.le_of_lt hk_lt)) (hb k hk_lt).1 (hb k hk_lt).2
    rw [← hstep k hk_lt] at hlt
    omega

/-- **Lemma FLS (LU-A-L1).** Every right-application chain `c 0, ..., c r` of
non-identity elements in `Aₑ` (or any `value N`) satisfies `r ≤ N - 2`
(at most `N - 1` elements). -/
theorem fls_chain_bound {N r : ℕ} (c b : ℕ → ℕ)
    (hc0 : 0 < c 0)
    (hbelow : ∀ k ≤ r, c k < N)
    (hb : ∀ k < r, 0 < b k ∧ b k ≤ N)
    (hstep : ∀ k < r, c (k + 1) = value N (c k) (b k)) :
    r + 2 ≤ N := by
  have h1 := fls_chain_growth c b hc0 hbelow hb hstep r le_rfl
  have h2 := hbelow r le_rfl
  omega

/-! ### 2. Room lemma and Proposition P1 (A-R01 §3) -/

/-- **Room lemma (A-R01 §3).** For strictly increasing `f g : ℕ → ℕ`, there exists
a strictly increasing `h : ℕ → ℕ` with `h (f n) = f (g n)` for all `n` iff
`f (n + 1) - f n ≤ f (g (n + 1)) - f (g n)` for all `n`. -/
theorem room_lemma {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) :
    (∃ h : ℕ → ℕ, StrictMono h ∧ ∀ n, h (f n) = f (g n)) ↔
      ∀ n, f (n + 1) - f n ≤ f (g (n + 1)) - f (g n) := by
  constructor
  · rintro ⟨h, hh, hconj⟩ n
    have hstep : ∀ d, h (f n) + d ≤ h (f n + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have : h (f n + d) < h (f n + (d + 1)) := by
          rw [← Nat.add_assoc]
          exact hh (Nat.lt_succ_self _)
        omega
    have hle : f n ≤ f (n + 1) := (hf (Nat.lt_succ_self n)).le
    have h1 := hstep (f (n + 1) - f n)
    rw [Nat.add_sub_of_le hle, hconj n, hconj (n + 1)] at h1
    have hgl : f (g n) ≤ f (g (n + 1)) := (hf (hg (Nat.lt_succ_self n))).le
    omega
  · intro hgap
    classical
    -- Define h by placing each x ≥ f 0 in its unique block [f n, f (n+1))
    have hblock : ∀ x, f 0 ≤ x → ∃ n, f n ≤ x ∧ x < f (n + 1) := by
      intro x hx
      have hunb : ∃ k, x < f k := ⟨x + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hf.id_le _)⟩
      let m := Nat.find hunb
      have hm_lt : x < f m := Nat.find_spec hunb
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [this] at hm_lt
        omega
      refine ⟨m - 1, ?_, ?_⟩
      · have hmin : ¬ x < f (m - 1) := Nat.find_min hunb (Nat.sub_lt hm_pos Nat.zero_lt_one)
        omega
      · rwa [Nat.sub_add_cancel hm_pos]
    let idx (x : ℕ) : ℕ :=
      if hx : f 0 ≤ x then Nat.find (hblock x hx) else 0
    let h (x : ℕ) : ℕ :=
      if f 0 ≤ x then f (g (idx x)) + (x - f (idx x)) else x
    have hidx_spec : ∀ x (hx : f 0 ≤ x), f (idx x) ≤ x ∧ x < f (idx x + 1) := by
      intro x hx
      dsimp [idx]
      rw [dif_pos hx]
      exact Nat.find_spec (hblock x hx)
    have hidx_fn : ∀ n, idx (f n) = n := by
      intro n
      have hx : f 0 ≤ f n := hf.monotone (Nat.zero_le n)
      have ⟨hle, hlt⟩ := hidx_spec (f n) hx
      have h1 : idx (f n) ≤ n := by
        by_contra hgt
        have := hf (Nat.lt_of_not_ge hgt)
        omega
      have h2 : n < idx (f n) + 1 := by
        by_contra hge
        have := hf.monotone (Nat.le_of_not_lt hge)
        omega
      omega
    have hidx_mono : ∀ {x y}, f 0 ≤ x → x ≤ y → idx x ≤ idx y := by
      intro x y hx hxy
      have hy : f 0 ≤ y := le_trans hx hxy
      have ⟨hlx, _⟩ := hidx_spec x hx
      have ⟨_, hry⟩ := hidx_spec y hy
      by_contra hgt
      have hle : idx y + 1 ≤ idx x := Nat.lt_of_not_ge hgt
      have := hf.monotone hle
      omega
    refine ⟨h, ?_, ?_⟩
    · intro x y hxy
      by_cases hy : f 0 ≤ y
      · by_cases hx : f 0 ≤ x
        · dsimp [h]
          rw [if_pos hx, if_pos hy]
          have ⟨hlx, hrx⟩ := hidx_spec x hx
          have ⟨hly, _⟩ := hidx_spec y hy
          have hle := hidx_mono hx hxy.le
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hlx hrx ⊢
            omega
          · have hgap_x := hgap (idx x)
            have hstep1 : f (g (idx x)) + (x - f (idx x)) < f (g (idx x + 1)) := by
              have hfx : f (idx x) < f (idx x + 1) := hf (Nat.lt_succ_self _)
              have hfg : f (g (idx x)) < f (g (idx x + 1)) := hf (hg (Nat.lt_succ_self _))
              omega
            have hstep2 : f (g (idx x + 1)) ≤ f (g (idx y)) :=
              hf.monotone (hg.monotone hlt)
            omega
        · dsimp [h]
          rw [if_neg hx, if_pos hy]
          have h0 : f 0 ≤ f (g (idx y)) := hf.monotone (Nat.zero_le _)
          omega
      · have hx : ¬ f 0 ≤ x := fun hfx => hy (le_trans hfx hxy.le)
        dsimp [h]
        rw [if_neg hx, if_neg hy]
        exact hxy
    · intro n
      have hx : f 0 ≤ f n := hf.monotone (Nat.zero_le n)
      dsimp [h]
      rw [if_pos hx, hidx_fn n, Nat.sub_self, Nat.add_zero]

/-- **Proposition P1 (A-R01 §3).** On strictly increasing self-maps of `ℕ`,
any bracket closed under `f[g] ∘ f = f ∘ g` forces `sh[sh] = sh`. -/
theorem prop_p1 (E : Set (ℕ → ℕ)) (br : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ))
    (hinc : ∀ f ∈ E, StrictMono f)
    (hclosed : ∀ f ∈ E, ∀ g ∈ E, br f g ∈ E)
    (hconj : ∀ f ∈ E, ∀ g ∈ E, ∀ n, br f g (f n) = f (g n))
    (hsh : (· + 1) ∈ E) :
    br (· + 1) (· + 1) = (· + 1) := by
  let sh : ℕ → ℕ := (· + 1)
  let s := br sh sh
  have hsE : s ∈ E := hclosed sh hsh sh hsh
  have hsMono : StrictMono s := hinc s hsE
  have hs_succ : ∀ n, s (n + 1) = n + 2 := fun n => hconj sh hsh sh hsh n
  have hs0 : s 0 = 1 := by
    have hs1 : s 1 = 2 := hs_succ 0
    have hlt : s 0 < s 1 := hsMono (by decide)
    by_contra hne
    have hs0_zero : s 0 = 0 := by omega
    let t := br s sh
    have htE : t ∈ E := hclosed s hsE sh hsh
    have htMono : StrictMono t := hinc t htE
    have ht0 : t 0 = 2 := by
      have := hconj s hsE sh hsh 0
      simpa [t, sh, hs0_zero, hs1] using this
    have ht2 : t 2 = 3 := by
      have := hconj s hsE sh hsh 1
      have hs2 : s 2 = 3 := hs_succ 1
      simpa [t, sh, hs1, hs2] using this
    have h01 : t 0 < t 1 := htMono (by decide)
    have h12 : t 1 < t 2 := htMono (by decide)
    omega
  funext n
  cases n with
  | zero => exact hs0
  | succ k => exact hs_succ k

#print axioms fls_chain_bound
#print axioms room_lemma
#print axioms prop_p1

end LogicUnity.TrackA
