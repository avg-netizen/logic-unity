import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.JointPinsLaneThresholds

/-!
# JOINTPINS (`E` side): general interior successor insertion, well-founded roof induction,
and exact incoming-row equivalence at the least sliding trap

This module develops two complementary structural results on the `E`-side successor-parameter
question (`FixedParam S_E q → FixedParam S_E (q + 1)` for `q ⋖ p`) in ZFC over any
well-order `(Ω, <)`:

1. **General interior successor insertion & well-founded roof-induction reduction**
   (`succInsertAny_of_qFree_reset_keep`, `exists_qFree_hard_reset_failure_of_succ_leastFailParam`):
   For `q ⋖ p`, we formulate general interior insertion `SuccInsertAtIdx q p j c` (inserting a
   fixed `p`-pin immediately after any fixed `q`-pin `x j = q = y j`, not just at `j = 0`).
   Using `E_lower_roof`, `E_lower_first_fixed`, `fixed_pred_excludes_succ_moving`, and
   **well-founded induction on the roof `c`**, we discharge *every* `q`-fixed row (including
   interior `(q, p)` fixed-pair rows `u r = v r = q ∧ u (r+1) = v (r+1) = p`), every `p`-leading
   fixed row (`u 0 = v 0 = p`), every `v m = p` row with `u m < p` or `v (m - 1) = q`, and every
   `p`-absent row.  Thus `SuccInsertAny q p c` reduces completely to point-reset preservation of
   `q`-free hard rows (`IsQFreeHardRow q p m u v`).  In particular, if `S_E < C_E` and
   `p* = leastFailParam` is a successor `q ⋖ p*`, there must exist a concrete `q`-free hard row
   below `C_E` whose point-reset fails.

2. **Exact `< p` incoming-row equivalence & uniform interval trapping at `d = leastTrap a p`**
   (`leastTrap_isLimit_of_canSlideUp`, `incoming_row_iff_at_leastTrap`,
   `reach_iff_at_leastTrap`, `uniform_trap_on_interval`):
   Whenever `CanSlideUp a p` holds (which is proved unconditionally from `LowerPinBelow a p` and
   `¬ FixedParam a p` when every `q < p` is fixed, hence for `(S_E, p*)` whenever `p*` is a
   successor or any lower pin), the least sliding trap `d = leastTrap a p` satisfies `p < d ≤ a`,
   is a limit, traps every `x ∈ [p, d)` uniformly below `d`, and has the *exact same* `< p`
   incoming rows (and `< p` reachers) as `p`.

What this does **not** prove: unconditional `QFreeResetKeepLe`, `FixedParam S_E q → FixedParam S_E p`,
and `S_E = C_E` all remain open.
-/

namespace LogicUnity.CrossRepo.JointPinsSuccInsertInduction

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

set_option linter.unusedSectionVars false

universe u

section CombinatoricsAndBasicE

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Insert `a` at index `k` in a sequence `f : ℕ → Ω`. -/
def insertAt (k : ℕ) (a : Ω) (f : ℕ → Ω) : ℕ → Ω :=
  fun i => if i < k then f i else if i = k then a else f (i - 1)

/-- Drop index `k` from a sequence `f : ℕ → Ω`. -/
def dropAt (k : ℕ) (f : ℕ → Ω) : ℕ → Ω :=
  fun i => if i < k then f i else f (i + 1)

@[simp] theorem insertAt_lt {k i : ℕ} {a : Ω} {f : ℕ → Ω} (h : i < k) :
    insertAt k a f i = f i := by
  simp [insertAt, h]

@[simp] theorem insertAt_self (k : ℕ) (a : Ω) (f : ℕ → Ω) :
    insertAt k a f k = a := by
  simp [insertAt]

@[simp] theorem insertAt_gt {k i : ℕ} {a : Ω} {f : ℕ → Ω} (h : k < i) :
    insertAt k a f i = f (i - 1) := by
  have h1 : ¬ i < k := by omega
  have h2 : i ≠ k := by omega
  simp [insertAt, h1, h2]

@[simp] theorem dropAt_lt {k i : ℕ} {f : ℕ → Ω} (h : i < k) :
    dropAt k f i = f i := by
  simp [dropAt, h]

@[simp] theorem dropAt_ge {k i : ℕ} {f : ℕ → Ω} (h : k ≤ i) :
    dropAt k f i = f (i + 1) := by
  have h1 : ¬ i < k := by omega
  simp [dropAt, h1]

theorem dropAt_insertAt (k : ℕ) (a : Ω) (f : ℕ → Ω) :
    dropAt k (insertAt k a f) = f := by
  funext i
  by_cases hi : i < k
  · simp [dropAt, insertAt, hi]
  · have h1 : ¬ i + 1 < k := by omega
    have h2 : i + 1 ≠ k := by omega
    simp [dropAt, insertAt, hi, h1, h2]

theorem insertAt_dropAt_eq {k : ℕ} {a : Ω} {f : ℕ → Ω} (hk : f k = a) :
    insertAt k a (dropAt k f) = f := by
  funext i
  by_cases hlt : i < k
  · simp [insertAt, dropAt, hlt]
  · by_cases heq : i = k
    · subst heq; simp [insertAt, hk]
    · have hgt : k < i := by omega
      have hge : ¬ (i - 1) < k := by omega
      have hsub : i - 1 + 1 = i := by omega
      simp [insertAt, dropAt, hlt, heq, hge, hsub]

/-- Drop a strictly positive coordinate `0 < k ≤ n` from an `E (n + 1)` row via `E.restrict`. -/
theorem E_dropAt {n k : ℕ} {x y : ℕ → Ω} (h : E (n + 1) x y) (hk0 : 0 < k) (hkn : k ≤ n) :
    E n (dropAt k x) (dropAt k y) := by
  let φ : ℕ → ℕ := fun i => if i < k then i else i + 1
  have hinc : ∀ i j, i < j → j ≤ n → φ i < φ j := by
    intro i j hij _
    dsimp only [φ]
    split_ifs <;> omega
  have hzero : φ 0 = 0 := by simp [φ, hk0]
  have hlast : φ n ≤ n + 1 := by
    dsimp only [φ]
    split_ifs <;> omega
  exact (h.restrict hinc hzero hlast).congr
    (fun i _ => by dsimp only [Function.comp_apply, φ, dropAt]; split_ifs <;> rfl)
    (fun i _ => by dsimp only [Function.comp_apply, φ, dropAt]; split_ifs <;> rfl)

/-- Lowering the roof `y n` of any `E n x y` row to `c ∈ [x n, y n]` above all `y i` (`i < n`). -/
theorem E_lower_roof {n : ℕ} {x y : ℕ → Ω} {c : Ω}
    (h : E n x y) (hxc : x n ≤ c) (hcy : c ≤ y n) (hgap : ∀ i < n, y i < c) :
    E n x (Function.update y n c) := by
  have hw := h.weaken (e := x n) (c := c) le_rfl hxc hcy hgap (.inr rfl)
  exact hw.congr (fun i _ => by rw [Function.update_eq_self]) (fun _ _ => rfl)

/-- Lowering the leading fixed coordinate `x 0 = y 0` of an `E (n + 1)` row to any `p ≤ x 0`. -/
theorem E_lower_first_fixed {n : ℕ} {x y : ℕ → Ω} {p : Ω}
    (h : E (n + 1) x y) (h0 : x 0 = y 0) (hp : p ≤ x 0) :
    E (n + 1) (Function.update x 0 p) (Function.update y 0 p) := by
  classical
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    rcases i with _ | i
    · rw [Function.update_self, Function.update_of_ne (Nat.ne_of_gt hij)]
      exact hp.trans_lt (h.shape.left 0 j hij hj)
    · rw [Function.update_of_ne (Nat.succ_ne_zero _),
          Function.update_of_ne (by omega)]
      exact h.shape.left _ _ hij hj
  · intro i j hij hj
    rcases i with _ | i
    · rw [Function.update_self, Function.update_of_ne (Nat.ne_of_gt hij)]
      exact (hp.trans_eq h0).trans_lt (h.shape.right 0 j hij hj)
    · rw [Function.update_of_ne (Nat.succ_ne_zero _),
          Function.update_of_ne (by omega)]
      exact h.shape.right _ _ hij hj
  · intro i hi
    rcases i with _ | i
    · simp
    · rw [Function.update_of_ne (Nat.succ_ne_zero _),
          Function.update_of_ne (Nat.succ_ne_zero _)]
      exact h.shape.le _ hi
  · rw [Function.update_of_ne (Nat.succ_ne_zero _)] at low
    obtain ⟨f, rf⟩ := h.respond F low
    refine ⟨f, rf.mono, ?_, ?_, ?_, rf.keep⟩
    · intro z hz hzp
      rw [Function.update_self] at hzp
      exact rf.fix z hz (hzp.trans_le hp)
    · intro i hi hyF
      rcases i with _ | i
      · rw [Function.update_self] at hyF ⊢
        rcases hp.lt_or_eq with hlt | rfl
        · exact rf.fix p hyF hlt
        · rw [h0] at hyF ⊢
          exact (rf.pin 0 (Nat.zero_le _) hyF).trans h0
      · rw [Function.update_of_ne (Nat.succ_ne_zero _)] at hyF ⊢
        exact rf.pin (i + 1) hi hyF
    · intro z hz
      rw [Function.update_of_ne (Nat.succ_ne_zero _)]
      exact rf.bound z hz

/-- Dropping a leading `q` when `q ⋖ p` and the next coordinate is fixed at `p`. -/
theorem E_drop_covBy_head {n : ℕ} {q p : Ω} {x y : ℕ → Ω} (hqp : q ⋖ p)
    (h : E (n + 2) (cons q (cons p x)) (cons q (cons p y))) :
    E (n + 1) (cons p x) (cons p y) := by
  classical
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    simpa [cons] using h.shape.left (i + 1) (j + 1) (by omega) (by omega)
  · intro i j hij hj
    simpa [cons] using h.shape.right (i + 1) (j + 1) (by omega) (by omega)
  · intro i hi
    simpa [cons] using h.shape.le (i + 1) (by omega)
  · let G : Finset Ω := insert q F
    have hFG : F ⊆ G := Finset.subset_insert q F
    have hqG : q ∈ G := Finset.mem_insert_self q F
    have hlowG : ∀ z ∈ G, z < cons q (cons p y) (n + 2) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [cons] using h.shape.right 0 (n + 2) (by omega) le_rfl
      · simpa [cons] using low z hz
    obtain ⟨f, rf⟩ := h.respond G hlowG
    have hfq : f q = q := by
      simpa [cons] using rf.pin 0 (Nat.zero_le _) (by simpa [cons] using hqG)
    refine ⟨f, fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab, ?_, ?_, ?_, ?_⟩
    · intro z hz hzp
      have hzp' : z < p := by simpa [cons] using hzp
      have hzq : z ≤ q := hqp.le_of_lt hzp'
      rcases hzq.lt_or_eq with hlt | rfl
      · exact rf.fix z (hFG hz) (by simpa [cons] using hlt)
      · exact hfq
    · intro i hi hyF
      simpa [cons] using rf.pin (i + 1) (by omega) (by simpa [cons] using hFG hyF)
    · intro z hz
      simpa [cons] using rf.bound z (hFG hz)
    · exact fun m u v hE huv =>
        rf.keep m u v hE fun i hi => ⟨hFG (huv i hi).1, hFG (huv i hi).2⟩

/-- **No moving successor after a fixed predecessor:**
If `q ⋖ p` and `E m u v` has a fixed coordinate `u j = q = v j` with `j < m` and `u (j + 1) = p`,
then `v (j + 1)` cannot exceed `p` (so `v (j + 1) = p`). -/
theorem fixed_pred_excludes_succ_moving {m j : ℕ} {q p : Ω} {u v : ℕ → Ω}
    (hqp : q ⋖ p) (h : E m u v) (hjm : j < m)
    (huj : u j = q) (hvj : v j = q) (huj1 : u (j + 1) = p) :
    v (j + 1) = p := by
  classical
  have hle : p ≤ v (j + 1) := huj1 ▸ h.shape.le (j + 1) (by omega)
  by_contra hne
  have hlt : p < v (j + 1) := lt_of_le_of_ne hle (Ne.symm hne)
  rcases (show j + 1 ≤ m by omega).eq_or_lt with htop | hmid
  · let F : Finset Ω := {q, p}
    have hlow : ∀ z ∈ F, z < v m := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqp.lt.trans (htop ▸ hlt)
      · rw [Finset.mem_singleton.mp hz]; exact htop ▸ hlt
    obtain ⟨f, rf⟩ := h.respond F hlow
    have hfq : f q = q := by
      have := rf.pin j (by omega) (by rw [hvj]; simp [F])
      rwa [hvj, huj] at this
    have hqp_lt : f q < f p := rf.mono q (by simp [F]) p (by simp [F]) hqp.lt
    have hfp_lt : f p < p := by
      have := rf.bound p (by simp [F])
      rwa [← htop, huj1] at this
    rw [hfq] at hqp_lt
    exact hqp.2 hqp_lt hfp_lt
  · let F : Finset Ω := {q, p, v (j + 1)}
    have hvm : v (j + 1) < v m := h.shape.right (j + 1) m hmid le_rfl
    have hlow : ∀ z ∈ F, z < v m := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqp.lt.trans (hlt.trans hvm)
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hlt.trans hvm
        · rw [Finset.mem_singleton.mp hz]; exact hvm
    obtain ⟨f, rf⟩ := h.respond F hlow
    have hfq : f q = q := by
      have := rf.pin j (by omega) (by rw [hvj]; simp [F])
      rwa [hvj, huj] at this
    have hfv : f (v (j + 1)) = p := by
      have := rf.pin (j + 1) (by omega) (by simp [F])
      rwa [huj1] at this
    have h1 : f q < f p := rf.mono q (by simp [F]) p (by simp [F]) hqp.lt
    have h2 : f p < f (v (j + 1)) := rf.mono p (by simp [F]) (v (j + 1)) (by simp [F]) hlt
    rw [hfq] at h1
    rw [hfv] at h2
    exact hqp.2 h1 h2

/-- When `q ⋖ p`, if `E (m + 1) a b` has `a (m + 1) = b (m + 1) > p`, `b m = q`, and
`a m ≤ q`, then lowering the terminal fixed coordinate `a (m + 1) = b (m + 1)` to `p`
produces a valid `E (m + 1)` row. -/
theorem E_lower_terminal_fixed_of_prev_covBy {m : ℕ} {q p : Ω} {a b : ℕ → Ω}
    (hqp : q ⋖ p) (h : E (m + 1) a b)
    (hbm : b m = q) (hp_lt : p < b (m + 1)) :
    E (m + 1) (Function.update a (m + 1) p) (Function.update b (m + 1) p) := by
  classical
  have ham : a m ≤ q := hbm ▸ h.shape.le m (by omega)
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hlt
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      have haim : a i ≤ a m := by
        rcases (show i ≤ m by omega).eq_or_lt with rfl | hil
        · exact le_rfl
        · exact (h.shape.left i m hil (by omega)).le
      exact (haim.trans ham).trans_lt hqp.lt
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.shape.left i j hij hj
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hlt
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      have hbim : b i ≤ b m := by
        rcases (show i ≤ m by omega).eq_or_lt with rfl | hil
        · exact le_rfl
        · exact (h.shape.right i m hil (by omega)).le
      exact (hbim.trans_eq hbm).trans_lt hqp.lt
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.shape.right i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.shape.le i hi
  · rw [Function.update_self] at low
    let G : Finset Ω := insert q F
    have hFG : F ⊆ G := Finset.subset_insert q F
    have hqG : q ∈ G := Finset.mem_insert_self q F
    have hlowG : ∀ z ∈ G, z < b (m + 1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqp.lt.trans hp_lt
      · exact (low z hz).trans hp_lt
    obtain ⟨f, rf⟩ := h.respond G hlowG
    have hfq : f q = a m := by
      have := rf.pin m (by omega) (by rwa [hbm])
      rwa [hbm] at this
    refine ⟨f, fun u hu v hv huv => rf.mono u (hFG hu) v (hFG hv) huv, ?_, ?_, ?_, ?_⟩
    · intro z hz hza
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.zero_lt_succ m))] at hza
      exact rf.fix z (hFG hz) hza
    · intro i hi hyF
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Function.update_self] at hyF
        exact absurd (low p hyF) (lt_irrefl p)
      · rw [Function.update_of_ne hlt.ne] at hyF
        rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
        exact rf.pin i hi (hFG hyF)
    · intro z hz
      rw [Function.update_self]
      have hzq : z ≤ q := hqp.le_of_lt (low z hz)
      rcases hzq.lt_or_eq with hlt | rfl
      · exact lt_trans (lt_of_lt_of_eq (rf.mono z (hFG hz) q hqG hlt) hfq)
          (lt_of_le_of_lt ham hqp.lt)
      · exact (hfq.le.trans ham).trans_lt hqp.lt
    · exact fun k u v hE huv =>
        rf.keep k u v hE fun i hi => ⟨hFG (huv i hi).1, hFG (huv i hi).2⟩

end CombinatoricsAndBasicE

section SuccInsertInduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- General interior successor insertion at roof `c`: for `q ⋖ p`, any `E (n + 1)` row with
roof `y (n + 1) = c`, a fixed `q`-pin at any index `j ≤ n`, and `p < x (j + 1)`, admits a
fixed `p`-pin inserted at index `j + 1`. -/
def SuccInsertAtRoof (q p c : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω) (j : ℕ), j ≤ n → E (n + 1) x y → y (n + 1) = c →
    x j = q → y j = q → p < x (j + 1) →
    E (n + 2) (insertAt (j + 1) p x) (insertAt (j + 1) p y)

/-- General interior successor insertion at all roofs `c' ≤ c`. -/
def SuccInsertAnyLe (q p c : Ω) : Prop :=
  ∀ c' ≤ c, SuccInsertAtRoof q p c'

/-- The exact residual class of `q`-free hard rows after discharging all `p`-absent rows,
all `q`-fixed rows (by roof induction), all `p`-leading fixed rows (by `E_lower_first_fixed`),
and all `v m = p` rows with `u m < p` or `v (m - 1) = q`. -/
def IsQFreeHardRow (q p : Ω) (m : ℕ) (u v : ℕ → Ω) : Prop :=
  E m u v ∧
  (¬ ∃ r ≤ m, u r = q ∧ v r = q) ∧
  ( (p < v m ∧ ( (∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p)
               ∨ (∃ k < m, u k < p ∧ v k = p)
               ∨ (∃ k ≤ m, u k = p ∧ p < v k) ))
    ∨ (0 < m ∧ u m = p ∧ v m = p ∧ v (m - 1) < q) )

/-- Point-reset preservation of `q`-free hard rows for all responses to rows with roof `≤ c`. -/
def QFreeResetKeepLe (q p c : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω) (j : ℕ), j ≤ n → E (n + 1) x y → y (n + 1) ≤ c →
    x j = q → y j = q → p < x (j + 1) →
    ∀ (F : Finset Ω) (h : Ω → Ω),
      q ∈ F → p ∈ F → (∀ z ∈ F, z < y (n + 1)) →
      Response (n + 1) x y E E F h → p < h p →
      ∀ (m : ℕ) (u v : ℕ → Ω),
        IsQFreeHardRow q p m u v →
        (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) →
        E m ((fun z => if z = p then p else h z) ∘ u)
            ((fun z => if z = p then p else h z) ∘ v)

/-- **Well-founded roof-induction reduction:**
For `q ⋖ p`, point-reset preservation of `q`-free hard rows up to roof `c` implies general
interior successor insertion `SuccInsertAnyLe q p c` at *every* index `j` and roof `≤ c`. -/
theorem succInsertAnyLe_of_qFree_reset_keep {q p c : Ω} (hqp : q ⋖ p)
    (hkeep : QFreeResetKeepLe q p c) : SuccInsertAnyLe q p c := by
  classical
  intro c₀ hc₀
  induction c₀ using WellFoundedLT.induction with
  | ind c₀ ih =>
    intro n x y j hjn hE hytop hxj hyj hpx
    have hpy : p < y (j + 1) := hpx.trans_le (hE.shape.le (j + 1) (by omega))
    -- Shape of the inserted row
    have hshape : Shape (n + 2) (insertAt (j + 1) p x) (insertAt (j + 1) p y) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab hb
        by_cases ha : a < j + 1
        · rw [insertAt_lt ha]
          by_cases hb1 : b < j + 1
          · rw [insertAt_lt hb1]; exact hE.shape.left a b hab (by omega)
          · by_cases hb2 : b = j + 1
            · subst hb2; rw [insertAt_self]
              rcases (show a ≤ j by omega).eq_or_lt with rfl | hal
              · rw [hxj]; exact hqp.lt
              · exact (hE.shape.left a j hal (by omega)).trans (hxj ▸ hqp.lt)
            · rw [insertAt_gt (by omega)]
              exact hE.shape.left a (b - 1) (by omega) (by omega)
        · by_cases ha2 : a = j + 1
          · subst ha2
            rw [insertAt_self, insertAt_gt hab]
            rcases (show j + 1 ≤ b - 1 by omega).eq_or_lt with heq | hlt
            · rw [← heq]; exact hpx
            · exact hpx.trans (hE.shape.left (j + 1) (b - 1) hlt (by omega))
          · rw [insertAt_gt (by omega), insertAt_gt (by omega)]
            exact hE.shape.left (a - 1) (b - 1) (by omega) (by omega)
      · intro a b hab hb
        by_cases ha : a < j + 1
        · rw [insertAt_lt ha]
          by_cases hb1 : b < j + 1
          · rw [insertAt_lt hb1]; exact hE.shape.right a b hab (by omega)
          · by_cases hb2 : b = j + 1
            · subst hb2; rw [insertAt_self]
              rcases (show a ≤ j by omega).eq_or_lt with rfl | hal
              · rw [hyj]; exact hqp.lt
              · exact (hE.shape.right a j hal (by omega)).trans (hyj ▸ hqp.lt)
            · rw [insertAt_gt (by omega)]
              exact hE.shape.right a (b - 1) (by omega) (by omega)
        · by_cases ha2 : a = j + 1
          · subst ha2
            rw [insertAt_self, insertAt_gt hab]
            rcases (show j + 1 ≤ b - 1 by omega).eq_or_lt with heq | hlt
            · rw [← heq]; exact hpy
            · exact hpy.trans (hE.shape.right (j + 1) (b - 1) hlt (by omega))
          · rw [insertAt_gt (by omega), insertAt_gt (by omega)]
            exact hE.shape.right (a - 1) (b - 1) (by omega) (by omega)
      · intro a ha
        by_cases ha1 : a < j + 1
        · rw [insertAt_lt ha1, insertAt_lt ha1]; exact hE.shape.le a (by omega)
        · by_cases ha2 : a = j + 1
          · subst ha2; simp
          · rw [insertAt_gt (by omega), insertAt_gt (by omega)]
            exact hE.shape.le (a - 1) (by omega)
    refine unfold_E.mpr ⟨hshape, fun F low => ?_⟩
    have hytop_ins : insertAt (j + 1) p y (n + 2) = y (n + 1) := by
      rw [insertAt_gt (by omega)]; rfl
    have hxtop_ins : insertAt (j + 1) p x (n + 2) = x (n + 1) := by
      rw [insertAt_gt (by omega)]; rfl
    rw [hytop_ins] at low
    let G : Finset Ω := insert q (insert p F)
    have hFG : F ⊆ G := fun z hz =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    have hqG : q ∈ G := Finset.mem_insert_self _ _
    have hpG : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hp_lt_ytop : p < y (n + 1) := by
      rcases (show j + 1 ≤ n + 1 by omega).eq_or_lt with heq | hlt
      · rwa [← heq]
      · exact hpy.trans (hE.shape.right (j + 1) (n + 1) hlt le_rfl)
    have hlowG : ∀ z ∈ G, z < y (n + 1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqp.lt.trans hp_lt_ytop
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hp_lt_ytop
        · exact low z hz
    obtain ⟨h, rh⟩ := hE.respond G hlowG
    have hhq : h q = q := by
      have := rh.pin j (by omega) (by rwa [hyj])
      rwa [hyj, hxj] at this
    have hp_le_hp : p ≤ h p := by
      have h1 : q < h p := hhq ▸ rh.mono q hqG p hpG hqp.lt
      exact hqp.ge_of_gt h1
    let h' : Ω → Ω := fun z => if z = p then p else h z
    have hh'p : h' p = p := by simp [h']
    have hh'ne : ∀ z, z ≠ p → h' z = h z := fun z hz => by simp [h', hz]
    refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
    · -- mono on F
      intro a ha b hb hab
      by_cases hap : a = p
      · have hpb : p < b := hap ▸ hab
        have hbne : b ≠ p := ne_of_gt hpb
        rw [hap, hh'p, hh'ne b hbne]
        exact hp_le_hp.trans_lt (rh.mono p hpG b (hFG hb) hpb)
      · by_cases hbp : b = p
        · rw [hh'ne a hap, hbp, hh'p]
          have haq : a ≤ q := hqp.le_of_lt (hbp ▸ hab)
          rcases haq.lt_or_eq with hlt | rfl
          · exact ((rh.mono a (hFG ha) q hqG hlt).trans_eq hhq).trans hqp.lt
          · exact hhq.le.trans_lt hqp.lt
        · rw [hh'ne a hap, hh'ne b hbp]
          exact rh.mono a (hFG ha) b (hFG hb) hab
    · -- fix < insertAt (j+1) p x 0 = x 0
      intro z hz hzx
      rw [insertAt_lt (Nat.zero_lt_succ j)] at hzx
      have hx0q : x 0 ≤ q := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hxj.le
        · exact (hE.shape.left 0 j hj0 (by omega)).le.trans hxj.le
      have hzne : z ≠ p := ne_of_lt ((hzx.trans_le hx0q).trans hqp.lt)
      rw [hh'ne z hzne]
      exact rh.fix z (hFG hz) hzx
    · -- pin insertAt (j+1) p y
      intro i hi hyF
      by_cases hi1 : i < j + 1
      · rw [insertAt_lt hi1] at hyF
        rw [insertAt_lt hi1, insertAt_lt hi1]
        have hyiq : y i ≤ q := by
          rcases (show i ≤ j by omega).eq_or_lt with rfl | hilt
          · exact hyj.le
          · exact (hE.shape.right i j hilt (by omega)).le.trans hyj.le
        have hne : y i ≠ p := ne_of_lt (hyiq.trans_lt hqp.lt)
        rw [hh'ne (y i) hne]
        exact rh.pin i (by omega) (hFG hyF)
      · by_cases hi2 : i = j + 1
        · subst hi2; simp [h']
        · have hgt : j + 1 < i := by omega
          rw [insertAt_gt hgt] at hyF
          rw [insertAt_gt hgt, insertAt_gt hgt]
          have hpyi : p < y (i - 1) := by
            rcases (show j + 1 ≤ i - 1 by omega).eq_or_lt with heq | hlt
            · rwa [← heq]
            · exact hpy.trans (hE.shape.right (j + 1) (i - 1) hlt (by omega))
          have hne : y (i - 1) ≠ p := ne_of_gt hpyi
          rw [hh'ne (y (i - 1)) hne]
          exact rh.pin (i - 1) (by omega) (hFG hyF)
    · -- bound < x (n+1)
      intro z hz
      rw [hxtop_ins]
      by_cases hzp : z = p
      · subst hzp; rw [hh'p]
        rcases (show j + 1 ≤ n + 1 by omega).eq_or_lt with heq | hlt
        · rwa [← heq]
        · exact hpx.trans (hE.shape.left (j + 1) (n + 1) hlt le_rfl)
      · rw [hh'ne z hzp]
        exact rh.bound z (hFG hz)
    · -- keep E on F
      intro m u v hRow huv
      have huvG : ∀ i ≤ m, u i ∈ G ∧ v i ∈ G := fun i hi =>
        ⟨hFG (huv i hi).1, hFG (huv i hi).2⟩
      -- Case 0: h p = p, so h' = h everywhere
      rcases hp_le_hp.eq_or_lt with hfixp | hmove
      · have hEq : h' = h := by
          funext z; dsimp only [h']; split_ifs with hz
          · rw [hz, ← hfixp]
          · rfl
        rw [hEq]
        exact rh.keep m u v hRow huvG
      -- Now p < h p. Check whether p appears in u or v on ≤ m.
      by_cases hnoP : ∀ i ≤ m, u i ≠ p ∧ v i ≠ p
      · exact (rh.keep m u v hRow huvG).congr
          (fun i hi => by simp [Function.comp_apply, hh'ne _ (hnoP i hi).1])
          (fun i hi => by simp [Function.comp_apply, hh'ne _ (hnoP i hi).2])
      push Not at hnoP
      -- Compare v m with p
      rcases lt_trichotomy (v m) p with hvm_lt | hvm_eq | hp_lt_vm
      · -- v m < p: impossible since p appears
        exfalso
        obtain ⟨i, him, hne⟩ := hnoP
        have hvi_le : v i ≤ v m := by
          rcases him.eq_or_lt with rfl | hilt
          · exact le_rfl
          · exact (hRow.shape.right i m hilt le_rfl).le
        have hui_lt : u i < p := (hRow.shape.le i him).trans_lt (hvi_le.trans_lt hvm_lt)
        have hvi_lt : v i < p := hvi_le.trans_lt hvm_lt
        exact ne_of_lt hvi_lt (hne (ne_of_lt hui_lt))
      · -- v m = p
        have hvi_lt_p : ∀ i < m, v i < p := fun i hi =>
          hvm_eq ▸ hRow.shape.right i m hi le_rfl
        have hui_lt_p : ∀ i < m, u i < p := fun i hi =>
          (hRow.shape.le i hi.le).trans_lt (hvi_lt_p i hi)
        have hhvi_lt_p : ∀ i < m, h (v i) < p := fun i hi => by
          have hvq : v i ≤ q := hqp.le_of_lt (hvi_lt_p i hi)
          rcases hvq.lt_or_eq with hlt | heq
          · exact ((rh.mono (v i) (huvG i hi.le).2 q hqG hlt).trans_eq hhq).trans hqp.lt
          · rw [heq, hhq]; exact hqp.lt
        rcases (hvm_eq ▸ hRow.shape.le m le_rfl).lt_or_eq with hum_lt | hum_eq
        · -- Subcase B1: u m < p = v m -> discharge via E_lower_roof!
          have hhum_lt : h (u m) < p := by
            have huq : u m ≤ q := hqp.le_of_lt hum_lt
            rcases huq.lt_or_eq with hlt | heq
            · exact ((rh.mono (u m) (huvG m le_rfl).1 q hqG hlt).trans_eq hhq).trans hqp.lt
            · rw [heq, hhq]; exact hqp.lt
          have hlow_row := E_lower_roof (rh.keep m u v hRow huvG) (c := p)
            (by simpa [Function.comp_apply] using hhum_lt.le)
            (by simpa [Function.comp_apply, hvm_eq] using hmove.le)
            (fun i hi => by simpa [Function.comp_apply] using hhvi_lt_p i hi)
          refine hlow_row.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp only [Function.comp_apply]
            have hne : u i ≠ p := by
              rcases hi.eq_or_lt with rfl | hilt
              · exact ne_of_lt hum_lt
              · exact ne_of_lt (hui_lt_p i hilt)
            rw [hh'ne _ hne]
          · rcases hi.eq_or_lt with rfl | hilt
            · simp [Function.update_self, Function.comp_apply, hvm_eq, hh'p]
            · simp only [Function.update_of_ne hilt.ne, Function.comp_apply]
              rw [hh'ne _ (ne_of_lt (hvi_lt_p i hilt))]
        · -- Subcase B2/B3/B4: u m = p = v m
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · -- m = 0: E.refl
            refine (E.refl (n := 0) (x := fun _ => p) (by omega)).congr ?_ ?_ <;>
              (intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
               simp [Function.comp_apply, hum_eq, hvm_eq, hh'p])
          · -- m > 0: compare v (m - 1) with q
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
            have hvprev_le : v m' ≤ q := hqp.le_of_lt (hvi_lt_p m' (Nat.lt_succ_self m'))
            rcases hvprev_le.eq_or_lt with hvprev_eq | hvprev_lt
            · -- Subcase B3: v m' = q -> discharge via E_lower_terminal_fixed_of_prev_covBy!
              have hterm := E_lower_terminal_fixed_of_prev_covBy hqp
                (rh.keep (m' + 1) u v hRow huvG)
                (by simp [Function.comp_apply, hvprev_eq, hhq])
                (by simpa [Function.comp_apply, hvm_eq] using hmove)
              refine hterm.congr (fun i hi => ?_) (fun i hi => ?_)
              · rcases hi.eq_or_lt with rfl | hilt
                · simp [Function.update_self, Function.comp_apply, hum_eq, hh'p]
                · simp only [Function.update_of_ne hilt.ne, Function.comp_apply]
                  rw [hh'ne _ (ne_of_lt (hui_lt_p i hilt))]
              · rcases hi.eq_or_lt with rfl | hilt
                · simp [Function.update_self, Function.comp_apply, hvm_eq, hh'p]
                · simp only [Function.update_of_ne hilt.ne, Function.comp_apply]
                  rw [hh'ne _ (ne_of_lt (hvi_lt_p i hilt))]
            · -- Subcase B4: v m' < q -> q-free hard row!
              have hqfree : ¬ ∃ r ≤ m' + 1, u r = q ∧ v r = q := by
                rintro ⟨r, hr, _, hvr⟩
                rcases hr.eq_or_lt with rfl | hrlt
                · exact hqp.lt.ne (hvr.symm.trans hvm_eq)
                · rcases (show r ≤ m' by omega).eq_or_lt with rfl | hrl2
                  · exact hvprev_lt.ne hvr
                  · exact ((hRow.shape.right r m' hrl2 (by omega)).trans hvprev_lt).ne hvr
              have hhard : IsQFreeHardRow q p (m' + 1) u v :=
                ⟨hRow, hqfree, Or.inr ⟨Nat.zero_lt_succ m', hum_eq, hvm_eq, by simpa using hvprev_lt⟩⟩
              exact hkeep n x y j hjn hE (hytop ▸ hc₀) hxj hyj hpx G h hqG hpG hlowG rh hmove
                (m' + 1) u v hhard huvG
      · -- Case C: p < v m
        -- Subcase C2: u 0 = p ∧ v 0 = p -> discharge via E_lower_first_fixed!
        by_cases hlead : u 0 = p ∧ v 0 = p
        · have hm0 : 0 < m := by
            by_contra h0
            have hm0' : m = 0 := by omega
            subst hm0'; exact hp_lt_vm.ne hlead.2.symm
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
          have hlow0 := E_lower_first_fixed (rh.keep (m' + 1) u v hRow huvG) (p := p)
            (by simp [Function.comp_apply, hlead.1, hlead.2])
            (by simpa [Function.comp_apply, hlead.1] using hmove.le)
          refine hlow0.congr (fun i hi => ?_) (fun i hi => ?_)
          · rcases i with _ | i
            · simp [Function.update_self, Function.comp_apply, hlead.1, hh'p]
            · simp only [Function.update_of_ne (Nat.succ_ne_zero _), Function.comp_apply]
              have hgt : p < u (i + 1) := hlead.1 ▸ hRow.shape.left 0 (i + 1) (Nat.zero_lt_succ _) hi
              rw [hh'ne _ (ne_of_gt hgt)]
          · rcases i with _ | i
            · simp [Function.update_self, Function.comp_apply, hlead.2, hh'p]
            · simp only [Function.update_of_ne (Nat.succ_ne_zero _), Function.comp_apply]
              have hgt : p < v (i + 1) := hlead.2 ▸ hRow.shape.right 0 (i + 1) (Nat.zero_lt_succ _) hi
              rw [hh'ne _ (ne_of_gt hgt)]
        · -- Subcase C3: ∃ r ≤ m, u r = q ∧ v r = q -> discharge via E_dropAt + IH!
          by_cases hqfix : ∃ r ≤ m, u r = q ∧ v r = q
          · obtain ⟨r, hrm, hur, hvr⟩ := hqfix
            have hrlt : r < m := by
              rcases hrm.eq_or_lt with rfl | hlt
              · exfalso; exact (hqp.lt.trans hp_lt_vm).ne hvr.symm
              · exact hlt
            have hp_le_ur1 : p ≤ u (r + 1) :=
              hqp.ge_of_gt (hur ▸ hRow.shape.left r (r + 1) (Nat.lt_succ_self r) (by omega))
            have hur1 : u (r + 1) = p := by
              by_contra hne
              have hp_lt_ur1 : p < u (r + 1) := lt_of_le_of_ne hp_le_ur1 (Ne.symm hne)
              obtain ⟨i, him, hpi⟩ := hnoP
              by_cases hir : i ≤ r
              · have hvi_le : v i ≤ q := by
                  rcases hir.eq_or_lt with rfl | hilt
                  · exact hvr.le
                  · exact (hRow.shape.right i r hilt hrm).le.trans hvr.le
                have hui_lt : u i < p := (hRow.shape.le i him).trans_lt (hvi_le.trans_lt hqp.lt)
                have hvi_lt : v i < p := hvi_le.trans_lt hqp.lt
                exact ne_of_lt hvi_lt (hpi (ne_of_lt hui_lt))
              · have hge : r + 1 ≤ i := by omega
                have hui_gt : p < u i := by
                  rcases hge.eq_or_lt with rfl | hilt
                  · exact hp_lt_ur1
                  · exact hp_lt_ur1.trans (hRow.shape.left (r + 1) i hilt him)
                have hvi_gt : p < v i := hui_gt.trans_le (hRow.shape.le i him)
                exact ne_of_gt hvi_gt (hpi (ne_of_gt hui_gt))
            have hvr1 : v (r + 1) = p :=
              fixed_pred_excludes_succ_moving hqp hRow hrlt hur hvr hur1
            have hr1_lt_m : r + 1 < m := by
              rcases (show r + 1 ≤ m by omega).eq_or_lt with heq | hlt
              · exfalso; exact hp_lt_vm.ne (heq ▸ hvr1).symm
              · exact hlt
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
            have hdrop : E (m' + 1) (dropAt (r + 1) u) (dropAt (r + 1) v) :=
              E_dropAt hRow (Nat.zero_lt_succ r) (by omega)
            have hdropG : ∀ i ≤ m' + 1, dropAt (r + 1) u i ∈ G ∧ dropAt (r + 1) v i ∈ G := by
              intro i hi
              dsimp only [dropAt]
              split_ifs with hlt
              · exact huvG i (by omega)
              · exact huvG (i + 1) (by omega)
            have hdrop_img : E (m' + 1) (h ∘ dropAt (r + 1) u) (h ∘ dropAt (r + 1) v) :=
              rh.keep (m' + 1) _ _ hdrop hdropG
            have hroof_lt : (h ∘ dropAt (r + 1) v) (m' + 1) < c₀ := by
              simp only [Function.comp_apply, dropAt_ge (show r + 1 ≤ m' + 1 by omega)]
              have hb := rh.bound (v (m' + 2)) (huvG (m' + 2) le_rfl).2
              exact hb.trans_le ((hE.shape.le (n + 1) le_rfl).trans_eq hytop)
            have hpx_img : p < (h ∘ dropAt (r + 1) u) (r + 1) := by
              simp only [Function.comp_apply, dropAt_ge le_rfl]
              have hu_gt : p < u (r + 2) :=
                hur1 ▸ hRow.shape.left (r + 1) (r + 2) (Nat.lt_succ_self _) (by omega)
              exact hmove.trans (rh.mono p hpG (u (r + 2)) (huvG (r + 2) (by omega)).1 hu_gt)
            have hins := ih ((h ∘ dropAt (r + 1) v) (m' + 1)) hroof_lt
              (hroof_lt.le.trans hc₀)
              m' (h ∘ dropAt (r + 1) u) (h ∘ dropAt (r + 1) v) r (by omega)
              hdrop_img rfl
              (by simp [Function.comp_apply, hur, hhq])
              (by simp [Function.comp_apply, hvr, hhq])
              hpx_img
            refine hins.congr (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hi1 : i < r + 1
              · simp only [insertAt_lt hi1, Function.comp_apply, dropAt_lt hi1]
                have hne : u i ≠ p := by
                  have hlt : u i < p := by
                    rcases (show i ≤ r by omega).eq_or_lt with rfl | hilt
                    · rw [hur]; exact hqp.lt
                    · exact (hRow.shape.left i r hilt (by omega)).trans (hur ▸ hqp.lt)
                  exact ne_of_lt hlt
                rw [hh'ne _ hne]
              · by_cases hi2 : i = r + 1
                · subst hi2; simp [Function.comp_apply, hur1, hh'p]
                · have hgt : r + 1 < i := by omega
                  have hge : r + 1 ≤ i - 1 := by omega
                  have hsub : i - 1 + 1 = i := by omega
                  simp only [insertAt_gt hgt, Function.comp_apply, dropAt_ge hge, hsub]
                  have hne : u i ≠ p := ne_of_gt (hur1 ▸ hRow.shape.left (r + 1) i hgt hi)
                  rw [hh'ne _ hne]
            · by_cases hi1 : i < r + 1
              · simp only [insertAt_lt hi1, Function.comp_apply, dropAt_lt hi1]
                have hne : v i ≠ p := by
                  have hlt : v i < p := by
                    rcases (show i ≤ r by omega).eq_or_lt with rfl | hilt
                    · rw [hvr]; exact hqp.lt
                    · exact (hRow.shape.right i r hilt (by omega)).trans (hvr ▸ hqp.lt)
                  exact ne_of_lt hlt
                rw [hh'ne _ hne]
              · by_cases hi2 : i = r + 1
                · subst hi2; simp [Function.comp_apply, hvr1, hh'p]
                · have hgt : r + 1 < i := by omega
                  have hge : r + 1 ≤ i - 1 := by omega
                  have hsub : i - 1 + 1 = i := by omega
                  simp only [insertAt_gt hgt, Function.comp_apply, dropAt_ge hge, hsub]
                  have hne : v i ≠ p := ne_of_gt (hvr1 ▸ hRow.shape.right (r + 1) i hgt hi)
                  rw [hh'ne _ hne]
          · -- Subcase C4: q-free hard row with p < v m!
            obtain ⟨k, hkm, hkp⟩ := hnoP
            have hdisj :
                (∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p) ∨
                (∃ k < m, u k < p ∧ v k = p) ∨
                (∃ k ≤ m, u k = p ∧ p < v k) := by
              by_cases huk : u k = p
              · rcases (huk ▸ hRow.shape.le k hkm).eq_or_lt with hvk | hvk
                · have hk_lt_m : k < m := by
                    rcases hkm.eq_or_lt with rfl | hlt
                    · exact absurd (hvk.symm ▸ hp_lt_vm) (lt_irrefl p)
                    · exact hlt
                  have hk_pos : 0 < k := by
                    rcases Nat.eq_zero_or_pos k with rfl | hpos
                    · exact absurd ⟨huk, hvk.symm⟩ hlead
                    · exact hpos
                  exact Or.inl ⟨k, hk_pos, hk_lt_m, huk, hvk.symm⟩
                · exact Or.inr (Or.inr ⟨k, hkm, huk, hvk⟩)
              · have hvk : v k = p := hkp huk
                have hk_lt_m : k < m := by
                  rcases hkm.eq_or_lt with rfl | hlt
                  · exact absurd (hvk ▸ hp_lt_vm) (lt_irrefl p)
                  · exact hlt
                have huk_lt : u k < p := lt_of_le_of_ne (hvk ▸ hRow.shape.le k hkm) huk
                exact Or.inr (Or.inl ⟨k, hk_lt_m, huk_lt, hvk⟩)
            have hhard : IsQFreeHardRow q p m u v :=
              ⟨hRow, hqfix, Or.inl ⟨hp_lt_vm, hdisj⟩⟩
            exact hkeep n x y j hjn hE (hytop ▸ hc₀) hxj hyj hpx G h hqG hpG hlowG rh hmove
              m u v hhard huvG

/-- `SuccInsertAtRoof q p b` for all `b ≥ a` upgrades `FixedParam a q` to `FixedParam a p`. -/
theorem fixedParam_succ_of_succInsertAtRoof {a q p : Ω} (hqp : q ⋖ p) (hpa : p < a)
    (hfix : FixedParam a q) (hins : ∀ b, a ≤ b → SuccInsertAtRoof q p b) :
    FixedParam a p := by
  intro b hab
  have h1 : E 1 (cons q (fun _ => a)) (cons q (fun _ => b)) := hfix b hab
  have h2 : E 2 (insertAt 1 p (cons q (fun _ => a))) (insertAt 1 p (cons q (fun _ => b))) :=
    hins b hab 0 (cons q (fun _ => a)) (cons q (fun _ => b)) 0 le_rfl h1 rfl rfl rfl hpa
  have h2' : E 2 (cons q (cons p (fun _ => a))) (cons q (cons p (fun _ => b))) := by
    refine h2.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | _ | i <;> simp [insertAt, cons]
    · rcases i with _ | _ | i <;> simp [insertAt, cons]
  exact E_drop_covBy_head hqp h2'

/-- Point-reset preservation of `q`-free hard rows up to every roof `b ≥ a` upgrades
`FixedParam a q` to `FixedParam a p`. -/
theorem fixedParam_succ_of_qFree_reset_keep {a q p : Ω} (hqp : q ⋖ p) (hpa : p < a)
    (hfix : FixedParam a q) (hkeep : ∀ b, a ≤ b → QFreeResetKeepLe q p b) :
    FixedParam a p :=
  fixedParam_succ_of_succInsertAtRoof hqp hpa hfix
    (fun b hab => succInsertAnyLe_of_qFree_reset_keep hqp (hkeep b hab) b le_rfl)

/-- **Obstruction for a successor `leastFailParam`:**
If `S_E < C_E` and `p* = leastFailParam` is a successor `q ⋖ p*`, then `QFreeResetKeepLe q p* C_E`
must fail: there exists a concrete `E (n + 1)` row with roof `≤ C_E`, a response `h` with
`p* < h p*`, and a `q`-free hard row `IsQFreeHardRow q p* m u v` whose point-reset fails. -/
theorem not_qFree_reset_keep_of_succ_leastFailParam
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap) :
    ¬ QFreeResetKeepLe q (leastFailParam hreg hgap) (coreLimit hreg) := by
  intro hkeep
  set S := (iterCore hreg 1).1
  set C := coreLimit hreg
  set pstar := leastFailParam hreg hgap
  have hSC : S ≤ C := hgap.le
  have hpS : pstar < S := leastFailParam_lt_stageOne hreg hgap
  have hfixq : FixedParam S q := fixedParam_of_lt_leastFailParam hreg hgap hqp.lt
  have h1 : E 1 (cons q (fun _ => S)) (cons q (fun _ => C)) := hfixq C hSC
  have hins := succInsertAnyLe_of_qFree_reset_keep hqp hkeep C le_rfl
    0 (cons q (fun _ => S)) (cons q (fun _ => C)) 0 le_rfl h1 rfl rfl rfl hpS
  have hins' : E 2 (cons q (cons pstar (fun _ => S))) (cons q (cons pstar (fun _ => C))) := by
    refine hins.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | _ | i <;> simp [insertAt, cons]
    · rcases i with _ | _ | i <;> simp [insertAt, cons]
  exact leastFailParam_not_E1 hreg hgap (E_drop_covBy_head hqp hins')

end SuccInsertInduction

section LeastTrapEquivalence

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A positive partial copy of a finite set `F` into `< a` that fixes `< p` and preserves
all `E`-rows supported on `F`. -/
def PosCopy (a p : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) ∧
  (∀ x ∈ F, x < p → f x = x) ∧
  (∀ x ∈ F, f x < a) ∧
  (∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (f ∘ u) (f ∘ v))

theorem PosCopy.comp {a p : Ω} {F G : Finset Ω} {f g : Ω → Ω}
    (hf : PosCopy a p F f) (hg : PosCopy a p G g)
    (hsub : ∀ x ∈ F, f x ∈ G) : PosCopy a p F (g ∘ f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hg.1 (f x) (hsub x hx) (f y) (hsub y hy) (hf.1 x hx y hy hxy)
  · intro x hx hxp
    simp only [Function.comp_apply, hf.2.1 x hx hxp]
    exact hg.2.1 x (hf.2.1 x hx hxp ▸ hsub x hx) hxp
  · intro x hx
    exact hg.2.2.1 (f x) (hsub x hx)
  · intro m u v hE huv
    have himg := hf.2.2.2 m u v hE huv
    exact hg.2.2.2 m (f ∘ u) (f ∘ v) himg
      (fun i hi => ⟨hsub _ (huv i hi).1, hsub _ (huv i hi).2⟩)

/-- `p` can slide strictly above itself on every finite test set `W ∋ p`. -/
def CanSlideUp (a p : Ω) : Prop :=
  ∀ W : Finset Ω, p ∈ W → ∃ f, PosCopy a p W f ∧ p < f p

/-- `d ∈ [p, a]` is a strict upper trap for `p` over positive partial copies into `< a`. -/
def IsTrap (a p d : Ω) : Prop :=
  p ≤ d ∧ d ≤ a ∧ ∃ W : Finset Ω, p ∈ W ∧ ∀ f, PosCopy a p W f → f p < d

theorem isTrap_self {a p : Ω} (hpa : p ≤ a) : IsTrap a p a :=
  ⟨hpa, le_rfl, {p}, Finset.mem_singleton_self p, fun _ hf => hf.2.2.1 p (Finset.mem_singleton_self p)⟩

/-- The least strict trap `d ∈ [p, a]` for `p` over positive partial copies into `< a`. -/
noncomputable def leastTrap {a p : Ω} (hpa : p ≤ a) : Ω :=
  WellFounded.min wellFounded_lt {d : Ω | IsTrap a p d} ⟨a, isTrap_self hpa⟩

theorem leastTrap_isTrap {a p : Ω} (hpa : p ≤ a) : IsTrap a p (leastTrap hpa) :=
  WellFounded.min_mem wellFounded_lt {d : Ω | IsTrap a p d} ⟨a, isTrap_self hpa⟩

theorem leastTrap_le {a p d : Ω} (hpa : p ≤ a) (hd : IsTrap a p d) : leastTrap hpa ≤ d :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {d : Ω | IsTrap a p d} hd)

theorem not_isTrap_of_lt_leastTrap {a p t : Ω} (hpa : p ≤ a) (ht : t < leastTrap hpa) :
    ¬ IsTrap a p t :=
  fun h => (leastTrap_le hpa h).not_gt ht

/-- Under `CanSlideUp a p`, `p < leastTrap hpa ≤ a` and `leastTrap hpa` is a limit (no
immediate predecessor). -/
theorem leastTrap_gt_and_limit {a p : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p) :
    p < leastTrap hpa ∧ leastTrap hpa ≤ a ∧
      ∀ t < leastTrap hpa, ∃ t', t < t' ∧ t' < leastTrap hpa := by
  classical
  set d := leastTrap hpa
  have hd : IsTrap a p d := leastTrap_isTrap hpa
  obtain ⟨hpd, hda, W₀, hpW₀, hW₀⟩ := hd
  have hp_lt_d : p < d := by
    rcases hpd.eq_or_lt with heq | hlt
    · exfalso
      obtain ⟨f, hf, hfp⟩ := hslide W₀ hpW₀
      exact hfp.not_gt (heq ▸ hW₀ f hf)
    · exact hlt
  refine ⟨hp_lt_d, hda, fun t htd => ?_⟩
  by_contra hno
  push Not at hno
  -- `hno : ∀ t', t < t' → d ≤ t'`, i.e., `t ⋖ d`, so every `z < d` has `z ≤ t`.
  have hle_t : ∀ z < d, z ≤ t := fun z hz => by
    by_contra hlt
    exact (hno z (not_le.mp hlt)).not_gt hz
  rcases lt_trichotomy t p with htp | htp | hpt
  · -- `t < p < d` gives `p` as witness `t'`
    exact (hno p htp).not_gt hp_lt_d
  · -- `t = p ⋖ d`: contradicts `CanSlideUp a p`
    obtain ⟨f, hf, hfp⟩ := hslide W₀ hpW₀
    exact (hle_t (f p) (hW₀ f hf)).not_gt (htp ▸ hfp)
  · -- `p < t ⋖ d`: compose two copies to get `t < f₂ (f₁ p) < d`, contradicting `t ⋖ d`
    have hnotTrap : ¬ IsTrap a p t := not_isTrap_of_lt_leastTrap hpa htd
    have hex1 : ∃ f₁, PosCopy a p W₀ f₁ ∧ t ≤ f₁ p := by
      by_contra hall
      push Not at hall
      exact hnotTrap ⟨hpt.le, htd.le.trans hda, W₀, hpW₀, hall⟩
    obtain ⟨f₁, hf₁, htf₁⟩ := hex1
    have hf₁_eq : f₁ p = t := le_antisymm (hle_t (f₁ p) (hW₀ f₁ hf₁)) htf₁
    let W₁ : Finset Ω := insert p (W₀.image f₁)
    have hpW₁ : p ∈ W₁ := Finset.mem_insert_self _ _
    have htW₁ : t ∈ W₁ :=
      Finset.mem_insert_of_mem (hf₁_eq ▸ Finset.mem_image_of_mem f₁ hpW₀)
    have hex2 : ∃ f₂, PosCopy a p W₁ f₂ ∧ t ≤ f₂ p := by
      by_contra hall
      push Not at hall
      exact hnotTrap ⟨hpt.le, htd.le.trans hda, W₁, hpW₁, hall⟩
    obtain ⟨f₂, hf₂, htf₂⟩ := hex2
    have hcomp : PosCopy a p W₀ (f₂ ∘ f₁) :=
      hf₁.comp hf₂ (fun x hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₁ hx))
    have hlt_d : f₂ (f₁ p) < d := hW₀ (f₂ ∘ f₁) hcomp
    have hle_t2 : f₂ t ≤ t := by
      calc f₂ t = f₂ (f₁ p) := by rw [hf₁_eq]
        _ ≤ t := hle_t _ hlt_d
    have hlt_t2 : t < f₂ t := htf₂.trans_lt (hf₂.1 p hpW₁ t htW₁ hpt)
    exact hle_t2.not_gt hlt_t2

/-- Under `CanSlideUp a p`, for every `t < leastTrap hpa` and finite `W ∋ p`, there exists a
positive copy `f` of `W` with `t < f p`. -/
theorem exists_posCopy_gt_of_lt_leastTrap {a p t : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p)
    (ht : t < leastTrap hpa) (W : Finset Ω) (hpW : p ∈ W) :
    ∃ f, PosCopy a p W f ∧ t < f p := by
  obtain ⟨hp_lt_d, hda, hlim⟩ := leastTrap_gt_and_limit hpa hslide
  obtain ⟨t', htt', ht'd⟩ := hlim t ht
  rcases le_total p t' with hpt' | ht'p
  · have hnot : ¬ IsTrap a p t' := not_isTrap_of_lt_leastTrap hpa ht'd
    by_contra hall
    push Not at hall
    exact hnot ⟨hpt', ht'd.le.trans hda, W, hpW, fun f hf => by
      by_contra hge
      exact (hall f hf).not_gt (htt'.trans_le (not_lt.mp hge))⟩
  · obtain ⟨f, hf, hfp⟩ := hslide W hpW
    exact ⟨f, hf, (htt'.trans_le ht'p).trans hfp⟩

/-- **Exact `< p` incoming-row equivalence at `d = leastTrap hpa`:**
Under `CanSlideUp a p`, a `< p`-supported row has roof `p` if and only if it has roof
`leastTrap hpa`. -/
theorem incoming_row_iff_at_leastTrap {a p : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p)
    {n : ℕ} {x y : ℕ → Ω} (hxn : x n < p) (hy : ∀ i < n, y i < p) :
    E n x (Function.update y n p) ↔ E n x (Function.update y n (leastTrap hpa)) := by
  classical
  set d := leastTrap hpa
  obtain ⟨hp_lt_d, _, _⟩ := leastTrap_gt_and_limit hpa hslide
  constructor
  · intro hE
    refine unfold_E.mpr ⟨⟨hE.shape.left, ?_, ?_⟩, fun F low => ?_⟩
    · intro i j hij hj
      rw [Function.update_of_ne (by omega)]
      rcases hj.eq_or_lt with rfl | hlt
      · rw [Function.update_self]; exact (hy i (by omega)).trans hp_lt_d
      · rw [Function.update_of_ne hlt.ne]
        have hi_ne : i ≠ n := by omega
        have := hE.shape.right i j hij hj
        simpa [Function.update_of_ne hi_ne, Function.update_of_ne hlt.ne] using this
    · intro i hi
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Function.update_self]; exact (hxn.trans hp_lt_d).le
      · rw [Function.update_of_ne hlt.ne]
        have := hE.shape.le i hi
        simpa [Function.update_of_ne hlt.ne] using this
    · rw [Function.update_self] at low
      let W : Finset Ω :=
        insert p ((Finset.range (n + 1)).image x ∪ (Finset.range n).image y)
      have hpW : p ∈ W := Finset.mem_insert_self _ _
      have hxW : ∀ i ≤ n, x i ∈ W := fun i hi =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem x (Finset.mem_range.mpr (by omega))))
      have hyW : ∀ i ≤ n, Function.update y n p i ∈ W := fun i hi => by
        rcases hi.eq_or_lt with rfl | hlt
        · simpa [Function.update_self] using hpW
        · rw [Function.update_of_ne hlt.ne]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem y (Finset.mem_range.mpr hlt)))
      -- Choose a copy `f` sending `p` strictly above every element of `F`
      have hcopy : ∃ f, PosCopy a p W f ∧ ∀ z ∈ F, z < f p := by
        rcases F.eq_empty_or_nonempty with rfl | hFne
        · obtain ⟨f, hf, _⟩ := hslide W hpW
          exact ⟨f, hf, by simp⟩
        · let t := F.max' hFne
          have htd : t < d := low t (F.max'_mem hFne)
          obtain ⟨f, hf, htfp⟩ := exists_posCopy_gt_of_lt_leastTrap hpa hslide htd W hpW
          exact ⟨f, hf, fun z hz => (F.le_max' z hz).trans_lt htfp⟩
      obtain ⟨f, hf, hFlt⟩ := hcopy
      have hfx : ∀ i ≤ n, f (x i) = x i := fun i hi => by
        have hxi_lt : x i < p := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hxn
          · exact (hE.shape.left i n hlt le_rfl).trans hxn
        exact hf.2.1 (x i) (hxW i hi) hxi_lt
      have hfy : ∀ i < n, f (y i) = y i := fun i hi =>
        hf.2.1 (y i) (by simpa [Function.update_of_ne hi.ne] using hyW i hi.le) (hy i hi)
      have hE' : E n x (Function.update y n (f p)) := by
        have himg := hf.2.2.2 n x (Function.update y n p) hE
          (fun i hi => ⟨hxW i hi, hyW i hi⟩)
        refine himg.congr (fun i hi => ?_) (fun i hi => ?_)
        · exact hfx i hi
        · rcases hi.eq_or_lt with rfl | hlt
          · simp [Function.comp_apply, Function.update_self]
          · simp [Function.comp_apply, Function.update_of_ne hlt.ne, hfy i hlt]
      obtain ⟨g, rg⟩ := hE'.respond F (by simpa [Function.update_self] using hFlt)
      refine ⟨g, rg.mono, rg.fix, ?_, rg.bound, rg.keep⟩
      intro i hi hyF
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Function.update_self] at hyF
        exact absurd (low d hyF) (lt_irrefl d)
      · rw [Function.update_of_ne hlt.ne] at hyF
        simpa [Function.update_of_ne hlt.ne] using rg.pin i hi (by simpa [Function.update_of_ne hlt.ne] using hyF)
  · intro hEd
    have hlow := E_lower_roof hEd (c := p) hxn.le (by simpa [Function.update_self] using hp_lt_d.le)
      (fun i hi => by simpa [Function.update_of_ne hi.ne] using hy i hi)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases hi.eq_or_lt with rfl | hlt
    · simp [Function.update_self]
    · simp [Function.update_of_ne hlt.ne]

/-- Corollary: under `CanSlideUp a p`, `< p` reachers of `p` are identical to `< p` reachers
of `leastTrap hpa`. -/
theorem reach_iff_at_leastTrap {a p e : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p) (hep : e < p) :
    Reach e p ↔ Reach e (leastTrap hpa) := by
  have h := incoming_row_iff_at_leastTrap hpa hslide (n := 0) (x := fun _ => e) (y := fun _ => p)
    hep (fun i hi => by omega)
  have hL : E 0 (fun _ => e) (Function.update (fun _ => p) 0 p) ↔ Reach e p :=
    ⟨fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp),
     fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp)⟩
  have hR : E 0 (fun _ => e) (Function.update (fun _ => p) 0 (leastTrap hpa)) ↔
      Reach e (leastTrap hpa) :=
    ⟨fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp),
     fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp)⟩
  exact hL.symm.trans (h.trans hR)

/-- **Uniform interval trapping below `leastTrap hpa`:**
Under `CanSlideUp a p`, every `x ∈ [p, leastTrap hpa)` is trapped strictly below `leastTrap hpa`
by some finite witness `W ∋ x`. -/
theorem uniform_trap_on_interval {a p x : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p)
    (hpx : p ≤ x) (hxd : x < leastTrap hpa) :
    ∃ W : Finset Ω, x ∈ W ∧ ∀ f, PosCopy a p W f → f x < leastTrap hpa := by
  classical
  set d := leastTrap hpa
  obtain ⟨_, _, W₀, hpW₀, hW₀⟩ := leastTrap_isTrap hpa
  rcases hpx.eq_or_lt with rfl | hlt
  · exact ⟨W₀, hpW₀, hW₀⟩
  · obtain ⟨f₁, hf₁, hxf₁⟩ := exists_posCopy_gt_of_lt_leastTrap hpa hslide hxd W₀ hpW₀
    let W : Finset Ω := insert x (W₀.image f₁)
    refine ⟨W, Finset.mem_insert_self _ _, fun f hf => ?_⟩
    have hcomp : PosCopy a p W₀ (f ∘ f₁) :=
      hf₁.comp hf (fun z hz => Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₁ hz))
    have hfd : f (f₁ p) < d := hW₀ (f ∘ f₁) hcomp
    have hfx : f x < f (f₁ p) :=
      hf.1 x (Finset.mem_insert_self _ _) (f₁ p)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₁ hpW₀)) hxf₁
    exact hfx.trans hfd

/-- `FixedParam` is upward-monotone in the target ceiling: `z ≤ a → FixedParam z p → FixedParam a p`. -/
theorem fixedParam_mono_right {z a p : Ω} (hpz : p < z) (hza : z ≤ a) (h : FixedParam z p) :
    FixedParam a p := by
  intro b hab
  have h1 : E 1 (cons p (fun _ => z)) (cons p (fun _ => b)) := h b (hza.trans hab)
  have hw := h1.weaken (e := a) (c := b) (by simpa [cons] using hza) hab (by simp [cons])
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [cons] using hpz.trans_le (hza.trans hab))
    (Or.inl Nat.zero_lt_one)
  refine hw.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | i
    · simp [Function.update, cons]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]
  · rcases i with _ | i
    · simp [Function.update, cons]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]

/-- Contrapositive: if `¬ FixedParam a p` and `p < z ≤ a`, then `¬ FixedParam z p`. -/
theorem not_fixedParam_of_le_of_not_fixedParam {z a p : Ω} (hpz : p < z) (hza : z ≤ a)
    (hnot : ¬ FixedParam a p) : ¬ FixedParam z p :=
  fun hz => hnot (fixedParam_mono_right hpz hza hz)

/-- **Bridge from `LowerPinBelow` + `¬ FixedParam` to `CanSlideUp`:**
If every `q < p` is a fixed parameter of `a`, `p < a`, `p` has a predecessor/lower element,
`LowerPinBelow a p` holds, and `¬ FixedParam a p`, then `CanSlideUp a p` holds. -/
theorem canSlideUp_of_lowerPin_and_not_fixedParam [NoMaxOrder Ω] {a p : Ω}
    (hfix : ∀ q < p, FixedParam a q) (hpa : p < a) (hq₀ : ∃ q₀, q₀ < p)
    (hlow : LowerPinBelow a p) (hnot : ¬ FixedParam a p) : CanSlideUp a p := by
  classical
  by_contra hno
  unfold CanSlideUp at hno
  push Not at hno
  obtain ⟨W, hpW, hW⟩ := hno
  obtain ⟨q₀, hq₀p⟩ := hq₀
  obtain ⟨kL, QL, iL, ⟨vL, hvL, hvLi⟩, hLmin⟩ := hlow
  apply hnot
  intro b hab
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa.trans_le hab
  · intro i hi
    rcases i with _ | i
    · exact le_rfl
    · exact hab
  let G : Finset Ω :=
    insert q₀ (insert p (F ∪ (W ∪ Finset.univ.image vL)))
  have hFG : F ⊆ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hWG : W ⊆ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hq₀G : q₀ ∈ G := Finset.mem_insert_self _ _
  have hvLG (j : Fin (kL + 1)) : vL j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem vL (Finset.mem_univ j)))))
  let Low : Finset Ω := G.filter (· < p)
  have hLowne : Low.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀G, hq₀p⟩⟩
  let q : Ω := Low.max' hLowne
  have hqLow : q ∈ Low := Low.max'_mem hLowne
  have hqp : q < p := (Finset.mem_filter.mp hqLow).2
  have hle_q : ∀ x ∈ G, x < p → x ≤ q := fun x hx hxp =>
    Low.le_max' x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
  obtain ⟨b', hb'⟩ : ∃ b', ∀ x ∈ insert a G, x < b' := by
    obtain ⟨m, hm⟩ := (insert a G).exists_max_image id ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b', hb'⟩ := exists_gt m
    exact ⟨b', fun x hx => (hm.2 x hx).trans_lt hb'⟩
  have hab' : a ≤ b' := (hb' a (Finset.mem_insert_self _ _)).le
  have hGb' : ∀ x ∈ G, x < b' := fun x hx => hb' x (Finset.mem_insert_of_mem hx)
  obtain ⟨h, rh⟩ := (hfix q hqp b' hab').respond G (by simpa [cons] using hGb')
  have hfixLow : ∀ x ∈ G, x < p → h x = x := by
    intro x hx hxp
    rcases (hle_q x hx hxp).lt_or_eq with hlt | rfl
    · exact rh.fix x hx (by simpa [cons] using hlt)
    · simpa [cons] using rh.pin 0 (Nat.zero_le _) (by simpa [cons] using hx)
  have hbound : ∀ x ∈ G, h x < a := fun x hx => by simpa [cons] using rh.bound x hx
  have hposW : PosCopy a p W h :=
    ⟨fun x hx y hy hxy => rh.mono x (hWG hx) y (hWG hy) hxy,
     fun x hx hxp => hfixLow x (hWG hx) hxp,
     fun x hx => hbound x (hWG hx),
     fun m u v hE huv => rh.keep m u v hE fun i hi => ⟨hWG (huv i hi).1, hWG (huv i hi).2⟩⟩
  have hpU : h p ≤ p := hW h hposW
  have hpL : p ≤ h p := by
    have hreal := realizesParam_map hvL hvLG rh.mono rh.keep hfixLow
    have := hLmin (h ∘ vL) hreal (fun j => hbound _ (hvLG j))
    simpa [Function.comp_apply, hvLi] using this
  have hpp : h p = p := le_antisymm hpU hpL
  refine ⟨h, fun x hx y hy hxy => rh.mono x (hFG hx) y (hFG hy) hxy, ?_, ?_, ?_, ?_⟩
  · intro x hx hxp
    exact hfixLow x (hFG hx) (by simpa [cons] using hxp)
  · intro i hi hyF
    rcases i with _ | i
    · simpa [cons] using hpp
    · have : b ∈ F := by simpa [cons] using hyF
      exact absurd (by simpa [cons] using low b this) (lt_irrefl b)
  · intro x hx
    simpa [cons] using hbound x (hFG hx)
  · exact fun m u v hE inF =>
      rh.keep m u v hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩

/-- **Instantiation at `(S_E, p*)` for any lower-pinned `p*` (including any successor `q ⋖ p*`):**
`CanSlideUp S_E p*` holds unconditionally, so `d = leastTrap` is a limit strictly between
`p*` and `S_E` (or equal to `S_E`), with exact `< p*` incoming-row equivalence, `< p*` reach
equivalence, and uniform trapping on `[p*, d)`. -/
theorem canSlideUp_stageOne_leastFailParam [NoMaxOrder Ω]
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hlow : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    CanSlideUp (iterCore hreg 1).1 (leastFailParam hreg hgap) :=
  canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ hq => fixedParam_of_lt_leastFailParam hreg hgap hq)
    (leastFailParam_lt_stageOne hreg hgap)
    ⟨botElem hreg, botElem_lt_leastFailParam hreg hgap⟩
    hlow
    (leastFailParam_not_fixedParam hreg hgap)

theorem canSlideUp_stageOne_of_succ_leastFailParam [NoMaxOrder Ω]
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap) :
    CanSlideUp (iterCore hreg 1).1 (leastFailParam hreg hgap) :=
  canSlideUp_stageOne_leastFailParam hreg hgap ((lowerPin_of_covBy hqp).below _)

end LeastTrapEquivalence

/-! ## `R1Calculator` corroboration below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo

/-- `R1Calculator` checks (`by decide`) on small `< ε₀` successor/limit pairs in pure `R₁`:
`0 <₁ 1` fails, `ω ≤₁ ω + 1` holds (limit reaching its successor), and `ω + 1 ≤₁ ω + 2` fails
(successor cannot reach its successor). -/
theorem r1calc_succ_limit_boundary_check :
    intervalCheck ⟨oZero, by decide⟩ ⟨oOne, by decide⟩ = false ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPlusOne, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsSuccInsertInduction

open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms E_dropAt
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms E_lower_roof
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms E_lower_first_fixed
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms E_drop_covBy_head
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms fixed_pred_excludes_succ_moving
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms E_lower_terminal_fixed_of_prev_covBy
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms succInsertAnyLe_of_qFree_reset_keep
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms fixedParam_succ_of_succInsertAtRoof
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms fixedParam_succ_of_qFree_reset_keep
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms not_qFree_reset_keep_of_succ_leastFailParam
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms leastTrap_gt_and_limit
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms incoming_row_iff_at_leastTrap
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms reach_iff_at_leastTrap
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms uniform_trap_on_interval
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms fixedParam_mono_right
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms not_fixedParam_of_le_of_not_fixedParam
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms canSlideUp_of_lowerPin_and_not_fixedParam
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms canSlideUp_stageOne_leastFailParam
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms canSlideUp_stageOne_of_succ_leastFailParam
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction in
#print axioms r1calc_succ_limit_boundary_check
