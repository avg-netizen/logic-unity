import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-!
# The calculus of finite closed structures, by laws

A pattern is a finite structure on the places 0, …, n-1: a relation Q between pairs of places ("i ≤ j is as easy to move as k ≤ l") and a relation d between places ("j is tight
over i"). `Laws`: eight laws for such structures. They speak of the structure only, not of ordinals, names or copies; each is checked by looking at the places.

Write g(s) for the pair s, s+1 (a step). (1) the comparison of steps is transitive and (2) total; (3) each place is tight over the one before it; (4) j is tight over i < j - 1 iff it is tight
over i+1 and the step g(i) is strictly easier than the pair i+1, j; (5), (6) a pair i, i is as easy as every pair, and no pair i < j as easy as k, k;
(7) a step before a strictly larger one can be left out; (8) if the first steps of two pairs are the largest ones, the pairs are compared by the first steps, then by the rest.

* `laws_real`: the points of a finite closed set satisfy the laws. `laws_unique`: two structures with the laws are equal if they agree on the steps.
* `Rank D e`, `exists_rank`: the steps of a structure with the laws can be numbered by their order, without gaps.
* `copy_iff`: a tuple is a copy of D iff its steps are powers ω^(ε s) whose exponents are ordered as D says.
* `copy_least`: **the places `pl e i` are a copy in every world that has a copy, and the least one.**
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc pl plc_succ plc_lt plc_zero cast_strict)

set_option autoImplicit false

universe u v

/-! ### The laws -/

section
variable (n : ℕ) (Q : ℕ → ℕ → ℕ → ℕ → Prop) (d : ℕ → ℕ → Prop)

/-- The laws at the places i, j, k, l. -/
def Law (i j k l : ℕ) : Prop :=
  (i + 1 < n → j + 1 < n → k + 1 < n → Q i (i+1) j (j+1) → Q j (j+1) k (k+1) → Q i (i+1) k (k+1)) ∧
  (i + 1 < n → j + 1 < n → Q i (i+1) j (j+1) ∨ Q j (j+1) i (i+1)) ∧
  (i + 1 < n → d i (i+1)) ∧
  (i + 1 < j → (d i j ↔ d (i+1) j ∧ ¬ Q (i+1) j i (i+1))) ∧
  (k ≤ l → Q i i k l) ∧
  (i < j → ¬ Q i j k k) ∧
  (i < j → k ≤ l → (∃ t < j, i < t ∧ ¬ Q t (t+1) i (i+1)) → (Q i j k l ↔ Q (i+1) j k l) ∧ (Q k l i j ↔ Q k l (i+1) j)) ∧
  (i < j → k < l → (∀ t < j, i < t → Q t (t+1) i (i+1)) → (∀ t < l, k < t → Q t (t+1) k (k+1)) →
    (Q i j k l ↔ Q i (i+1) k (k+1) ∧ (Q k (k+1) i (i+1) → Q (i+1) j (k+1) l)))

/-- **The laws.** -/
def Laws : Prop := ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, Law n Q d i j k l

end

/-- **Two structures with the laws are equal if they agree on the steps.** -/
theorem laws_unique {n : ℕ} {Q Q' : ℕ → ℕ → ℕ → ℕ → Prop} {d d' : ℕ → ℕ → Prop} (A : Laws n Q d) (A' : Laws n Q' d')
    (G : ∀ s t, s + 1 < n → t + 1 < n → (Q s (s+1) t (t+1) ↔ Q' s (s+1) t (t+1))) :
    (∀ i j k l, i ≤ j → k ≤ l → j < n → l < n → (Q i j k l ↔ Q' i j k l)) ∧ ∀ i j, i < j → j < n → (d i j ↔ d' i j) := by
  classical
  have key : ∀ N i j k l, (j - i) + (l - k) ≤ N → i ≤ j → k ≤ l → j < n → l < n → (Q i j k l ↔ Q' i j k l) := by
    intro N
    induction N with
    | zero =>
      intro i j k l h h1 h2 h3 h4
      obtain rfl : i = j := by omega
      exact iff_of_true ((A i h3 i h3 k (by omega) l h4).2.2.2.2.1 h2) ((A' i h3 i h3 k (by omega) l h4).2.2.2.2.1 h2)
    | succ N ih =>
      intro i j k l h h1 h2 h3 h4
      have a := (A i (by omega) j h3 k (by omega) l h4).2.2.2.2
      have a' := (A' i (by omega) j h3 k (by omega) l h4).2.2.2.2
      rcases h1.eq_or_lt with rfl | h1
      · exact iff_of_true (a.1 h2) (a'.1 h2)
      rcases h2.eq_or_lt with rfl | h2
      · exact iff_of_false (a.2.1 h1) (a'.2.1 h1)
      have b := (A k (by omega) l h4 i (by omega) j h3).2.2.2.2
      have b' := (A' k (by omega) l h4 i (by omega) j h3).2.2.2.2
      by_cases c : ∃ t < j, i < t ∧ ¬ Q t (t+1) i (i+1)
      · have c' : ∃ t < j, i < t ∧ ¬ Q' t (t+1) i (i+1) := by
          obtain ⟨t, t1, t2, t3⟩ := c; exact ⟨t, t1, t2, fun q => t3 ((G _ _ (by omega) (by omega)).mpr q)⟩
        rw [(a.2.2.1 h1 h2.le c).1, (a'.2.2.1 h1 h2.le c').1]
        exact ih _ _ _ _ (by omega) h1 h2.le h3 h4
      by_cases e : ∃ t < l, k < t ∧ ¬ Q t (t+1) k (k+1)
      · have e' : ∃ t < l, k < t ∧ ¬ Q' t (t+1) k (k+1) := by
          obtain ⟨t, t1, t2, t3⟩ := e; exact ⟨t, t1, t2, fun q => t3 ((G _ _ (by omega) (by omega)).mpr q)⟩
        rw [(b.2.2.1 h2 h1.le e).2, (b'.2.2.1 h2 h1.le e').2]
        exact ih _ _ _ _ (by omega) h1.le h2 h3 h4
      have c1 : ∀ t < j, i < t → Q t (t+1) i (i+1) := fun t t1 t2 => by by_contra q; exact c ⟨t, t1, t2, q⟩
      have e1 : ∀ t < l, k < t → Q t (t+1) k (k+1) := fun t t1 t2 => by by_contra q; exact e ⟨t, t1, t2, q⟩
      rw [a.2.2.2 h1 h2 c1 e1, a'.2.2.2 h1 h2 (fun t t1 t2 => (G _ _ (by omega) (by omega)).mp (c1 t t1 t2)) (fun t t1 t2 => (G _ _ (by omega) (by omega)).mp (e1 t t1 t2)),
        G i k (by omega) (by omega), G k i (by omega) (by omega), ih (i+1) j (k+1) l (by omega) h1 h2 h3 h4]
  refine ⟨fun i j k l h1 h2 h3 h4 => key _ i j k l le_rfl h1 h2 h3 h4, ?_⟩
  have two : ∀ N i j, j - i ≤ N → i < j → j < n → (d i j ↔ d' i j) := by
    intro N
    induction N with
    | zero => intro i j h h1 _; omega
    | succ N ih =>
      intro i j h h1 h2
      rcases (Nat.succ_le_of_lt h1).eq_or_lt with e | h3
      · obtain rfl : i + 1 = j := e
        exact iff_of_true ((A i (by omega) i (by omega) i (by omega) i (by omega)).2.2.1 h2) ((A' i (by omega) i (by omega) i (by omega) i (by omega)).2.2.1 h2)
      · rw [(A i (by omega) j h2 i (by omega) i (by omega)).2.2.2.1 h3, (A' i (by omega) j h2 i (by omega) i (by omega)).2.2.2.1 h3, ih (i+1) j (by omega) h3 h2,
          key _ (i+1) j i (i+1) le_rfl h3.le (Nat.le_succ i) h2 (by omega)]
  exact fun i j h1 h2 => two _ i j le_rfl h1 h2

/-! ### Closed sets satisfy the laws -/

section
variable {n : ℕ} {X ε : ℕ → Ordinal.{u}} (H : ∀ i, i + 1 < n → X (i+1) = X i + ω ^ ε i)
include H

theorem X_le {i j : ℕ} (h : i ≤ j) (hj : j < n) : X i ≤ X j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (by rw [H j hj]; exact le_self_add)

theorem X_head {i j : ℕ} (h : i < j) (hj : j < n) : X j - X i = ω ^ ε i + (X j - X (i+1)) := by
  have e := Ordinal.add_sub_cancel_of_le (X_le H (Nat.succ_le_of_lt h) hj)
  rw [Nat.succ_eq_add_one, H i (by omega), add_assoc] at e
  conv_lhs => rw [← e, Ordinal.add_sub_cancel]
  rw [H i (by omega)]

theorem X_step {i : ℕ} (hi : i + 1 < n) : X (i+1) - X i = ω ^ ε i := by rw [H i hi, Ordinal.add_sub_cancel]

theorem X_ge {i j t : ℕ} (h : i ≤ t) (h' : t < j) (hj : j < n) : ω ^ ε t ≤ X j - X i := by
  have e := Ordinal.add_sub_cancel_of_le (X_le H (h.trans h'.le) hj)
  rw [← add_le_add_iff_left (X i), e]
  exact (add_le_add_left (X_le H h (by omega)) _).trans (by rw [← H t (by omega)]; exact X_le H h' hj)

theorem X_lt {i j : ℕ} {c : Ordinal.{u}} (h : i ≤ j) (hj : j < n) (B : ∀ t < j, i ≤ t → ε t < c) : X j - X i < ω ^ c := by
  induction hN : j - i generalizing i with
  | zero => obtain rfl : i = j := by omega
            rw [Ordinal.sub_self]; exact pw_pos c
  | succ N ih =>
    rw [X_head H (by omega) hj]
    exact isPrincipal_add_omega0_opow c ((opow_lt_opow_iff_right one_lt_omega0).mpr (B i (by omega) le_rfl)) (ih (by omega) (fun t t1 t2 => B t t1 (by omega)) (by omega))

theorem step_iff {s t : ℕ} (hs : s + 1 < n) (ht : t + 1 < n) : X (s+1) - X s ≤ X (t+1) - X t ↔ ε s ≤ ε t := by
  rw [X_step H hs, X_step H ht, opow_le_opow_iff_right one_lt_omega0]

/-- **The laws hold for points whose steps are powers of ω.** -/
theorem laws_real : Laws n (fun i j k l => X j - X i ≤ X l - X k) (fun i j => ∃ c : Ordinal.{u}, X j = X i + ω ^ c) := by
  intro i hi j hj k hk l hl
  unfold Law
  beta_reduce
  refine ⟨fun _ _ _ h h' => h.trans h', fun _ _ => le_total _ _, fun h => ⟨_, H i h⟩, fun h => ?_, fun _ => (Ordinal.sub_self _).trans_le zero_le, fun h c => ?_,
    fun h _ => ?_, fun h h' c c' => ?_⟩
  · -- tight
    have iff {i : ℕ} (h : i ≤ j) : (∃ c : Ordinal.{u}, X j = X i + ω ^ c) ↔ ∃ c : Ordinal.{u}, X j - X i = ω ^ c :=
      exists_congr fun c => ⟨fun e => by rw [e, Ordinal.add_sub_cancel], fun e => by rw [← e, Ordinal.add_sub_cancel_of_le (X_le H h hj)]⟩
    rw [iff (by omega), iff (Nat.le_of_lt h), X_head H (by omega) hj, X_step H (by omega)]
    set r := X j - X (i+1) with hr
    have pos : 0 < r := (pw_pos _).trans_le (X_ge H (le_refl (i+1)) h hj)
    constructor
    · rintro ⟨c, e⟩
      have l : ω ^ ε i < ω ^ c := by rw [← e]; exact lt_add_of_pos_right _ pos
      have k : r = ω ^ c := by
        rw [← e]
        refine le_antisymm le_add_self (not_lt.mp fun q => ?_)
        rw [e] at q
        exact lt_irrefl _ ((isPrincipal_add_omega0_opow c l q).trans_eq e.symm)
      exact ⟨⟨c, k⟩, not_le.mpr (k ▸ l)⟩
    · rintro ⟨⟨c, e⟩, q⟩
      rw [e] at q ⊢
      exact ⟨c, pw_absorb (not_le.mp q) le_rfl⟩
  · -- a pair of different places
    rw [Ordinal.sub_self] at c
    exact absurd ((pw_pos _).trans_le (X_ge H le_rfl h hj)) (not_lt.mpr c)
  · -- absorption
    rintro ⟨t, t1, t2, t3⟩
    rw [step_iff H (by omega) (by omega), not_le] at t3
    have : X j - X i = X j - X (i+1) := by
      rw [X_head H h hj]
      exact pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr t3) (X_ge H t2 t1 hj)
    simp only [this]; exact ⟨trivial, trivial⟩
  · -- the first steps
    have B {i j : ℕ} (h : i < j) (hj : j < n) (c : ∀ t < j, i < t → X (t+1) - X t ≤ X (i+1) - X i) : ∀ t < j, i ≤ t → ε t ≤ ε i := fun t t1 t2 => by
      rcases t2.eq_or_lt with rfl | t2
      exacts [le_rfl, (step_iff H (by omega) (by omega)).mp (c t t1 t2)]
    have b := B h hj c
    have b' := B h' hl c'
    simp only [step_iff H (show i + 1 < n by omega) (show k + 1 < n by omega), step_iff H (show k + 1 < n by omega) (show i + 1 < n by omega)]
    rcases lt_trichotomy (ε i) (ε k) with q | q | q
    · refine iff_of_true ?_ ⟨q.le, fun r => absurd q (not_lt.mpr r)⟩
      exact (X_lt H h.le hj fun t t1 t2 => (b t t1 t2).trans_lt q).le.trans (X_ge H le_rfl h' hl)
    · rw [X_head H h hj, X_head H h' hl, q, add_le_add_iff_left]
      exact ⟨fun r => ⟨le_rfl, fun _ => r⟩, fun r => r.2 le_rfl⟩
    · refine iff_of_false (not_le.mpr ?_) fun r => absurd q (not_lt.mpr r.1)
      exact (X_lt H h'.le hl fun t t1 t2 => (b' t t1 t2).trans_lt q).trans_le (X_ge H le_rfl h hj)

end

/-! ### Patterns -/

/-- A finite structure: the number of places, the pairs of pairs, the tight pairs. -/
abbrev Dat := ℕ × List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)

/-- The pattern says that the step s is as easy as the step t. -/
def Stp (D : Dat) (s t : ℕ) : Prop := (s, s+1, t, t+1) ∈ D.2.1

/-- **Patterns**: finite structures with the laws. -/
def Good (D : Dat) : Prop := Laws D.1 (fun i j k l => (i, j, k, l) ∈ D.2.1) (fun i j => (i, j) ∈ D.2.2)

/-- **Copies**: increasing tuples for which exactly the facts of D hold. -/
def Copy (D : Dat) {α : Ordinal.{u}} (x : Fin D.1 → Iio α) : Prop := StrictMono x ∧
  (∀ i j k l, i ≤ j → k ≤ l → ((i.val, j.val, k.val, l.val) ∈ D.2.1 ↔ Easier (x i) (x j) (x k) (x l))) ∧ ∀ i j, i < j → ((i.val, j.val) ∈ D.2.2 ↔ Tight (x i) (x j))

/-- The steps are numbered by e in their order, without gaps. -/
def Rank (D : Dat) (e : List ℕ) : Prop := e.length = D.1 - 1 ∧ (∀ s < D.1 - 1, ∀ t < D.1 - 1, (e.getD s 0 ≤ e.getD t 0 ↔ Stp D s t)) ∧
  ∀ t < D.1 - 1, e.getD t 0 = 0 ∨ ∃ s < D.1 - 1, e.getD t 0 = e.getD s 0 + 1

theorem Rank.lt {D : Dat} {e : List ℕ} (h : Rank D e) : ∀ t < D.1 - 1, e.getD t 0 < D.1 := by
  classical
  -- below a number all smaller numbers occur
  have down : ∀ m, ∀ t < D.1 - 1, e.getD t 0 = m → ∀ r ≤ m, ∃ s < D.1 - 1, e.getD s 0 = r := by
    intro m
    induction m with
    | zero => intro t ht h0 r hr; exact ⟨t, ht, by omega⟩
    | succ m ih =>
      intro t ht h1 r hr
      rcases hr.eq_or_lt with rfl | hr
      · exact ⟨t, ht, h1⟩
      · rcases h.2.2 t ht with q | ⟨s, hs, q⟩
        · omega
        · exact ih s hs (by omega) r (by omega)
  intro t ht
  have : Finset.range (e.getD t 0 + 1) ⊆ (Finset.range (D.1 - 1)).image fun s => e.getD s 0 := fun r hr => by
    obtain ⟨s, hs, q⟩ := down _ t ht rfl r (by have := Finset.mem_range.mp hr; omega)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, q⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  simp only [Finset.card_range] at this
  omega

theorem Good.trans {D : Dat} (g : Good D) {r s t : ℕ} (hr : r + 1 < D.1) (hs : s + 1 < D.1) (ht : t + 1 < D.1) (h : Stp D r s) (h' : Stp D s t) : Stp D r t :=
  (g r (by omega) s (by omega) t (by omega) t (by omega)).1 hr hs ht h h'

theorem Good.total {D : Dat} (g : Good D) {s t : ℕ} (hs : s + 1 < D.1) (ht : t + 1 < D.1) : Stp D s t ∨ Stp D t s :=
  (g s (by omega) t (by omega) t (by omega) t (by omega)).2.1 hs ht

/-- **The steps can be numbered.** -/
theorem exists_rank {D : Dat} (g : Good D) : ∃ e, Rank D e := by
  classical
  let m := D.1 - 1
  let c (t : ℕ) : ℕ := ((Finset.range m).filter fun r => Stp D r t).card
  have cm {s t : ℕ} (hs : s < m) (ht : t < m) : c s ≤ c t ↔ Stp D s t := by
    constructor
    · intro h
      by_contra q
      have q' : Stp D t s := (g.total (by omega) (by omega)).resolve_left q
      refine absurd h (not_le.mpr (Finset.card_lt_card ⟨fun r hr => ?_, fun k => q ?_⟩))
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
        have := Finset.mem_range.mp h1
        exact Finset.mem_filter.mpr ⟨h1, g.trans (by omega) (by omega) (by omega) h2 q'⟩
      · have r : Stp D s s := by rcases g.total (D := D) (s := s) (t := s) (by omega) (by omega) with h | h <;> exact h
        exact (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, r⟩))).2
    · intro h
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      have := Finset.mem_range.mp h1
      exact Finset.mem_filter.mpr ⟨h1, g.trans (by omega) (by omega) (by omega) h2 h⟩
  let V := (Finset.range m).image c
  let b (v : ℕ) : ℕ := (V.filter (· < v)).card
  have bm {v w : ℕ} (hv : v ∈ V) (hw : w ∈ V) : b v ≤ b w ↔ v ≤ w := by
    constructor
    · intro h
      by_contra q
      refine absurd h (not_le.mpr (Finset.card_lt_card ⟨fun r hr => ?_, fun k => ?_⟩))
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨h1, by omega⟩
      · have := (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨hw, not_le.mp q⟩))).2
        exact lt_irrefl _ this
    · intro h
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  let e := List.ofFn fun t : Fin m => b (c t)
  have ge {t : ℕ} (ht : t < m) : e.getD t 0 = b (c t) := by
    rw [List.getD_eq_getElem _ _ (by simpa [e] using ht)]; simp [e]
  have mV {t : ℕ} (ht : t < m) : c t ∈ V := Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
  refine ⟨e, by simp [e, m], fun s hs t ht => ?_, fun t ht => ?_⟩
  · rw [ge hs, ge ht, bm (mV hs) (mV ht), cm hs ht]
  · rw [ge ht]
    rcases (V.filter (· < c t)).eq_empty_or_nonempty with z | ne
    · exact .inl (by simp only [b, z, Finset.card_empty])
    · right
      have M := Finset.max'_mem _ ne
      set v := (V.filter (· < c t)).max' ne with hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp M
      obtain ⟨s, hs, es⟩ := Finset.mem_image.mp h1
      refine ⟨s, Finset.mem_range.mp hs, ?_⟩
      rw [ge (Finset.mem_range.mp hs), es]
      have : V.filter (· < c t) = insert v (V.filter (· < v)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨r1, r2⟩
          have := Finset.le_max' (V.filter (· < c t)) r (Finset.mem_filter.mpr ⟨r1, r2⟩)
          rcases (this.trans_eq hv.symm).eq_or_lt with q | q
          exacts [.inl q, .inr ⟨r1, q⟩]
        · rintro (rfl | ⟨r1, r2⟩)
          exacts [⟨h1, h2⟩, ⟨r1, r2.trans h2⟩]
      change (V.filter (· < c t)).card = _
      rw [this, Finset.card_insert_of_notMem (by simp)]

/-- The numbers are the least possible exponents. -/
theorem Rank.least {D : Dat} {e : List ℕ} (h : Rank D e) {ε : ℕ → Ordinal.{u}} (H : ∀ s < D.1 - 1, ∀ t < D.1 - 1, (ε s ≤ ε t ↔ Stp D s t)) :
    ∀ t < D.1 - 1, (e.getD t 0 : Ordinal.{u}) ≤ ε t := by
  have : ∀ m, ∀ t < D.1 - 1, e.getD t 0 = m → (m : Ordinal.{u}) ≤ ε t := by
    intro m
    induction m with
    | zero => intro t _ _; rw [Nat.cast_zero]; exact zero_le
    | succ m ih =>
      intro t ht q
      rcases h.2.2 t ht with z | ⟨s, hs, k⟩
      · omega
      · have l : ε s < ε t := by
          rw [← not_le, H t ht s hs, ← h.2.1 t ht s hs]; omega
        rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt ((ih s hs (by omega)).trans_lt l)
  exact fun t ht => this _ t ht rfl

/-! ### Copies by exponents -/

section
variable {α : Ordinal.{u}}

/-- The tuple on all numbers. -/
noncomputable def ext0 {n : ℕ} (x : Fin n → Iio α) (i : ℕ) : Ordinal.{u} := if h : i < n then x ⟨i, h⟩ else 0

theorem ext0_eq {n : ℕ} (x : Fin n → Iio α) (i : Fin n) : ext0 x i = x i := dif_pos i.2

/-- The steps of the tuple are the powers with the exponents ε. -/
def Steps {n : ℕ} (x : Fin n → Iio α) (ε : ℕ → Ordinal.{u}) : Prop := ∀ i (h : i + 1 < n), (x ⟨i+1, h⟩ : Ordinal.{u}) = x ⟨i, by omega⟩ + ω ^ ε i

theorem Steps.ext0 {n : ℕ} {x : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (H : Steps x ε) : ∀ i, i + 1 < n → ext0 x (i+1) = ext0 x i + ω ^ ε i := fun i h => by
  rw [ext0_eq x ⟨i+1, h⟩, ext0_eq x ⟨i, by omega⟩]; exact H i h

theorem Steps.mono {n : ℕ} {x : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (H : Steps x ε) : StrictMono x := by
  have key : ∀ i j (h : i < j) (hj : j < n), x ⟨i, h.trans hj⟩ < x ⟨j, hj⟩ := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => intro hj; exact Subtype.coe_lt_coe.mp (by rw [H i hj]; exact lt_add_pw _ _)
    | succ j h ih => intro hj; exact (ih (by omega)).trans (Subtype.coe_lt_coe.mp (by rw [H j hj]; exact lt_add_pw _ _))
  exact fun i j l => key i j l j.2

/-- **The copies of a pattern**, by the exponents of the steps. -/
theorem copy_iff {D : Dat} (g : Good D) (x : Fin D.1 → Iio α) :
    Copy D x ↔ ∃ ε : ℕ → Ordinal.{u}, Steps x ε ∧ ∀ s < D.1 - 1, ∀ t < D.1 - 1, (ε s ≤ ε t ↔ Stp D s t) := by
  constructor
  · rintro ⟨hx, h1, h2⟩
    have T : ∀ i, ∃ ε : Ordinal.{u}, ∀ h : i + 1 < D.1, (x ⟨i+1, h⟩ : Ordinal.{u}) = x ⟨i, by omega⟩ + ω ^ ε := fun i => by
      by_cases h : i + 1 < D.1
      · obtain ⟨ε, e⟩ := tight_iff.mp ((h2 ⟨i, by omega⟩ ⟨i+1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).mp ((g i (by omega) i (by omega) i (by omega) i (by omega)).2.2.1 h))
        exact ⟨ε, fun _ => e⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose ε hε using T
    refine ⟨ε, hε, fun s hs t ht => ?_⟩
    have := h1 ⟨s, by omega⟩ ⟨s+1, by omega⟩ ⟨t, by omega⟩ ⟨t+1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ s)) (Fin.mk_le_mk.mpr (Nat.le_succ t))
    rw [easier_iff (hx.monotone (Fin.mk_le_mk.mpr (Nat.le_succ s))) (hx.monotone (Fin.mk_le_mk.mpr (Nat.le_succ t))), hε s (by omega), hε t (by omega), Ordinal.add_sub_cancel,
      Ordinal.add_sub_cancel, opow_le_opow_iff_right one_lt_omega0] at this
    exact this.symm
  · rintro ⟨ε, H, K⟩
    have hx := H.mono
    obtain ⟨U1, U2⟩ := laws_unique g (laws_real H.ext0) fun s t hs ht => by
      rw [step_iff H.ext0 hs ht]; exact (K s (by omega) t (by omega)).symm
    refine ⟨hx, fun i j k l h h' => ?_, fun i j h => ?_⟩
    · rw [easier_iff (hx.monotone h) (hx.monotone h'), ← ext0_eq x i, ← ext0_eq x j, ← ext0_eq x k, ← ext0_eq x l]
      exact U1 i j k l h h' j.2 l.2
    · rw [tight_iff, ← ext0_eq x i, ← ext0_eq x j]
      exact U2 i j h j.2

/-- **The least copy**: in every world with a copy, the places `pl e i` are a copy, and it is the least one. -/
theorem copy_least {D : Dat} (g : Good D) {e : List ℕ} (r : Rank D e) {x : Fin D.1 → Iio α} (h : Copy D x) :
    ∃ b : ∀ i : Fin D.1, pl e i < α, Copy D (fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio α)) ∧ ∀ i : Fin D.1, (⟨pl e i, b i⟩ : Iio α) ≤ x i := by
  obtain ⟨ε, H, K⟩ := (copy_iff g x).mp h
  have le : ∀ i (hi : i < D.1), pl.{u} e i ≤ x ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact zero_le
    | succ i ih =>
      intro hi
      rw [pl, plc_succ _ e (by have := r.1; omega), H i hi]
      exact add_le_add (ih (by omega)) ((opow_le_opow_iff_right one_lt_omega0).mpr (r.least K i (by omega)))
  have b : ∀ i : Fin D.1, pl.{u} e i < α := fun i => (le i i.2).trans_lt (x i).2
  refine ⟨b, (copy_iff g _).mpr ⟨fun s => (e.getD s 0 : Ordinal.{u}), fun i hi => plc_succ _ e (by have := r.1; omega), fun s hs t ht => ?_⟩, fun i => le i i.2⟩
  rw [Nat.cast_le]; exact r.2.1 s hs t ht

/-- **Where a pattern occurs**: exactly where its least copy has room. -/
theorem occurs_iff {D : Dat} (g : Good D) {e : List ℕ} (r : Rank D e) : (∃ x : Fin D.1 → Iio α, Copy D x) ↔ ∀ i < D.1, pl.{u} e i < α := by
  constructor
  · rintro ⟨x, h⟩ i hi
    obtain ⟨b, -⟩ := copy_least g r h; exact b ⟨i, hi⟩
  · intro b
    refine ⟨fun i => ⟨pl e i, b i i.2⟩, (copy_iff g _).mpr ⟨fun s => (e.getD s 0 : Ordinal.{u}), fun i hi => plc_succ _ e (by have := r.1; omega), fun s hs t ht => ?_⟩⟩
    rw [Nat.cast_le]; exact r.2.1 s hs t ht

/-! ### Every finite closed set is a copy -/

open Classical in
/-- The facts of a tuple, as a pattern. -/
noncomputable def diag {n : ℕ} (x : Fin n → Iio α) : Dat :=
  (n, (((List.range n) ×ˢ (List.range n) ×ˢ (List.range n) ×ˢ (List.range n)).filter fun p => decide (ext0 x p.2.1 - ext0 x p.1 ≤ ext0 x p.2.2.2 - ext0 x p.2.2.1)),
    (((List.range n) ×ˢ (List.range n)).filter fun p => decide (∃ c : Ordinal.{u}, ext0 x p.2 = ext0 x p.1 + ω ^ c)))

theorem mem_diag {n : ℕ} (x : Fin n → Iio α) {i j k l : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    ((i, j, k, l) ∈ (diag x).2.1 ↔ ext0 x j - ext0 x i ≤ ext0 x l - ext0 x k) ∧ ((i, j) ∈ (diag x).2.2 ↔ ∃ c : Ordinal.{u}, ext0 x j = ext0 x i + ω ^ c) := by
  classical
  constructor <;> simp [diag, hi, hj, hk, hl, List.mem_filter, List.mem_product]

theorem law_congr {n : ℕ} {Q Q' : ℕ → ℕ → ℕ → ℕ → Prop} {d d' : ℕ → ℕ → Prop} (h : ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, (Q i j k l ↔ Q' i j k l))
    (h' : ∀ i < n, ∀ j < n, (d i j ↔ d' i j)) (A : Laws n Q d) : Laws n Q' d' := by
  intro i hi j hj k hk l hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := A i hi j hj k hk l hl
  refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [← h i hi _ x j hj _ y, ← h j hj _ y k hk _ z, ← h i hi _ x k hk _ z]; exact a1 x y z
  · rw [← h i hi _ x j hj _ y, ← h j hj _ y i hi _ x]; exact a2 x y
  · rw [← h' i hi _ x]; exact a3 x
  · rw [← h' i hi j hj, ← h' _ (by omega) j hj, ← h _ (by omega) j hj i hi _ (by omega)]; exact a4 x
  · rw [← h i hi i hi k hk l hl]; exact a5 x
  · rw [← h i hi j hj k hk k hk]; exact a6 x
  · rintro ⟨t, t1, t2, t3⟩
    rw [← h i hi j hj k hk l hl, ← h _ (by omega) j hj k hk l hl, ← h k hk l hl i hi j hj, ← h k hk l hl _ (by omega) j hj]
    exact a7 x y ⟨t, t1, t2, fun q => t3 ((h t (by omega) _ (by omega) i hi _ (by omega)).mp q)⟩
  · intro c c'
    rw [← h i hi j hj k hk l hl, ← h i hi _ (by omega) k hk _ (by omega), ← h k hk _ (by omega) i hi _ (by omega), ← h _ (by omega) j hj _ (by omega) l hl]
    exact a8 x y (fun t t1 t2 => (h t (by omega) _ (by omega) i hi _ (by omega)).mpr (c t t1 t2)) fun t t1 t2 => (h t (by omega) _ (by omega) k hk _ (by omega)).mpr (c' t t1 t2)

/-- **The facts of a finite closed set are a pattern, and the set is a copy of it.** -/
theorem diag_copy {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (c : Cl (Set.range x)) : Good (diag x) ∧ Copy (diag x) x := by
  have T : ∀ i, ∃ ε : Ordinal.{u}, ∀ h : i + 1 < n, (x ⟨i+1, h⟩ : Ordinal.{u}) = x ⟨i, by omega⟩ + ω ^ ε := fun i => by
    by_cases h : i + 1 < n
    · obtain ⟨ε, e⟩ := tight_iff.mp ((cl_tuple hx).mp c i h); exact ⟨ε, fun _ => e⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ε H using T
  have H : Steps x ε := H
  refine ⟨law_congr (fun i hi j hj k hk l hl => (mem_diag x hi hj hk hl).1.symm) (fun i hi j hj => (mem_diag x hi hj hi hj).2.symm) (laws_real H.ext0), hx,
    fun i j k l h h' => ?_, fun i j h => ?_⟩
  · rw [easier_iff (hx.monotone h) (hx.monotone h'), ← ext0_eq x i, ← ext0_eq x j, ← ext0_eq x k, ← ext0_eq x l]
    exact (mem_diag x i.2 j.2 k.2 l.2).1
  · rw [tight_iff, ← ext0_eq x i, ← ext0_eq x j]
    exact (mem_diag x i.2 j.2 i.2 j.2).2

/-- **The points of a copy are a closed set.** -/
theorem copy_cl {D : Dat} (g : Good D) {x : Fin D.1 → Iio α} (h : Copy D x) : Cl (Set.range x) := by
  obtain ⟨ε, H, -⟩ := (copy_iff g x).mp h
  exact (cl_tuple H.mono).mpr fun i hi => tight_iff.mpr ⟨_, H i hi⟩

end

end LogicUnity.CrossRepo.MainBenchMrp
