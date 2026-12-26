import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

/-!
# Foothills B: how far back may one copy?

Words changed at the end only: the last letter falls away, or a smaller letter `b` takes its place and an end part `t` is copied with
it, any number of times. If `t` contains at most `k` letters that are not above `b`, all runs end (`back_wf`): for every `k` and every
partial order of letters in which each letter has only finitely many below it. Without a bound this is false for two letters
(`no_bound`).

Proof. A run without end leaves an infinite word behind (`run_live`). In it every late place is a copy of an earlier one, and each
place has finitely many copies; so there is an infinite line of copies of copies (`path`). Going along this line the rest of the word
only gets smaller, so it has a limit, and the limit is again a word of this kind. But one letter `b` is new at infinitely many steps
of the line, and the limit has at most `k` letters `≤ b`; so a late part of the limit uses fewer letters (`fewer`).
-/

namespace LogicUnity.CrossRepo.RoadFootBack
open Set

theorem pigeon {α β : Type*} {S : Set α} (hS : S.Infinite) (g : α → β) (fin : (range g).Finite) :
    ∃ b, {s | s ∈ S ∧ g s = b}.Infinite := by
  by_contra h
  push Not at h
  exact hS ((fin.biUnion fun b _ => h b).subset fun s hs => mem_biUnion (mem_range_self s) ⟨hs, rfl⟩)

variable {A : Type*} [PartialOrder A]

/-- `j < j'` are consecutive last visits of the word `x`: `x` goes on after `j` with period `j - r + 1` up to `j'`, where the letter
is smaller; and between `r` and `j` there are at most `k` letters `≤ x j`. -/
structure Q (k : ℕ) (x : ℕ → A) (r j j' : ℕ) : Prop where
  rj : r ≤ j
  jj : j < j'
  few : {q | r ≤ q ∧ q < j ∧ x q ≤ x j}.ncard ≤ k
  per : ∀ p, j < p → p < j' → x p = x (p - (j - r + 1))
  low : x j' < x (j' - (j - r + 1))
/-- An infinite word that a run without end leaves behind. -/
def Live (k : ℕ) (x : ℕ → A) : Prop := ∃ E : Set ℕ, E.Nonempty ∧ ∀ j ∈ E, ∃ j' ∈ E, ∃ r, Q k x r j j'

theorem few_fin (P : ℕ → Prop) (r j) : {q | r ≤ q ∧ q < j ∧ P q}.Finite := (finite_lt_nat j).subset fun _ h => h.2.1

/-- Over finitely many letters, only finitely many places have at most `k` letters `≤` their own since `q`. -/
theorem few_places {k : ℕ} {x : ℕ → A} (fin : (range x).Finite) (q : ℕ) :
    {j | {p | q ≤ p ∧ p < j ∧ x p ≤ x j}.ncard ≤ k}.Finite := by
  by_contra inf
  obtain ⟨b, hb⟩ := pigeon inf x fin
  have h2 := hb.sdiff (finite_lt_nat q)
  obtain ⟨T, hT, Tf, Tc⟩ := h2.exists_subset_ncard_eq (k + 1)
  obtain ⟨N, hN⟩ := Tf.bddAbove
  obtain ⟨j, hj, hjN⟩ := hb.exists_gt N
  have : T ⊆ {p | q ≤ p ∧ p < j ∧ x p ≤ x j} := fun p hp =>
    ⟨not_lt.1 (hT hp).2, (hN hp).trans_lt hjN, by rw [(hT hp).1.2, hj.2]⟩
  have := ncard_le_ncard this (few_fin _ q j)
  have := hj.1
  simp only [mem_setOf_eq] at this
  omega

section
variable {k : ℕ} {x : ℕ → A} {e r : ℕ → ℕ} (H : ∀ m, Q k x (r m) (e m) (e (m + 1)))
include H
theorem e_mono : StrictMono e := strictMono_nat_of_lt_succ fun m => (H m).jj

/-- `p'` is the place from which `p` was copied at the last visit `e m`. -/
structure Par (e r : ℕ → ℕ) (m p' p : ℕ) : Prop where
  rp : r m ≤ p'
  pe : p' ≤ e m
  ep : e m < p
  pe' : p ≤ e (m + 1)

theorem par_ex {p : ℕ} (hp : e 0 < p) : ∃ m p', Par e r m p' p ∧ (∀ u, p + u < e (m + 1) → x (p + u) = x (p' + u)) ∧
    x (e (m + 1)) < x (p' + (e (m + 1) - p)) := by
  obtain ⟨m, h1, h2⟩ : ∃ m, e m < p ∧ p ≤ e (m + 1) := by
    have ex : ∃ m, p ≤ e m := ⟨p, (e_mono H).le_apply⟩
    classical
    have a := Nat.find_spec ex
    have c : Nat.find ex ≠ 0 := by intro h; rw [h] at a; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero c
    refine ⟨m, not_le.1 (Nat.find_min ex (by omega)), ?_⟩
    rw [hm] at a; exact a
  refine ⟨m, ?_⟩
  have hq := H m
  have h0 := hq.rj
  clear hp
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases c : p - (e m - r m + 1) ≤ e m
    · refine ⟨p - (e m - r m + 1), ⟨by omega, c, h1, h2⟩, fun u hu => ?_, ?_⟩
      · rw [hq.per (p + u) (by omega) hu]; congr 1; omega
      · have := hq.low
        convert this using 2; omega
    · obtain ⟨p', a, b, d⟩ := ih (p - (e m - r m + 1)) (by omega) (by omega) (by omega)
      refine ⟨p', ⟨a.rp, a.pe, h1, h2⟩, fun u hu => ?_, ?_⟩
      · rw [← b u (by omega), hq.per (p + u) (by omega) hu]; congr 1; omega
      · have := hq.low
        rw [show e (m + 1) - (e m - r m + 1) = p - (e m - r m + 1) + (e (m + 1) - p) by omega, b _ (by omega)] at this
        exact this

theorem r_far (fin : (range x).Finite) (q : ℕ) : ∃ M, ∀ m, r m ≤ q → m < M := by
  have h : {m | r m ≤ q}.Finite := by
    refine Finite.of_finite_image ((few_places (k := k) fin q).subset ?_) (e_mono H).injective.injOn
    rintro _ ⟨m, hm, rfl⟩
    refine (ncard_le_ncard ?_ (few_fin _ _ _)).trans (H m).few
    exact fun p hp => ⟨le_trans hm hp.1, hp.2⟩
  obtain ⟨M, hM⟩ := h.bddAbove
  exact ⟨M + 1, fun m hm => Nat.lt_succ_of_le (hM hm)⟩

/-- Koenig: an infinite line of copies of copies. -/
theorem path (fin : (range x).Finite) : ∃ (p m : ℕ → ℕ), ∀ i, Par e r (m i) (p i) (p (i + 1)) ∧
    (∀ u, p (i + 1) + u < e (m i + 1) → x (p (i + 1) + u) = x (p i + u)) ∧
    x (e (m i + 1)) < x (p i + (e (m i + 1) - p (i + 1))) := by
  let R : ℕ → ℕ → Prop := fun p' p => ∃ m, Par e r m p' p ∧ (∀ u, p + u < e (m + 1) → x (p + u) = x (p' + u)) ∧
    x (e (m + 1)) < x (p' + (e (m + 1) - p))
  let D : ℕ → Set ℕ := fun q => {p | Relation.ReflTransGen R q p}
  have ch : ∀ q, {p | R q p}.Finite := fun q => by
    obtain ⟨M, hM⟩ := r_far H fin q
    refine (finite_le_nat (e M)).subset ?_
    rintro p ⟨m, h, -⟩
    exact h.pe'.trans ((e_mono H).monotone (hM m h.rp))
  have step : ∀ q, (D q).Infinite → ∃ p, R q p ∧ (D p).Infinite := by
    intro q hq
    by_contra h
    push Not at h
    refine hq (((finite_singleton q).union ((ch q).biUnion fun p hp => h p hp)).subset fun p hp => ?_)
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨c, h1, h2⟩
    · exact .inl rfl
    · exact .inr (mem_biUnion h1 h2)
  have root : ∃ q, (D q).Infinite := by
    by_contra h
    push Not at h
    refine infinite_univ (((finite_le_nat (e 0)).biUnion fun q _ => h q).subset fun p _ => ?_)
    have : ∀ p, ∃ q ≤ e 0, Relation.ReflTransGen R q p := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        by_cases c : p ≤ e 0
        · exact ⟨p, c, .refl⟩
        · obtain ⟨m, p', a, b⟩ := par_ex H (not_le.1 c)
          obtain ⟨q, h1, h2⟩ := ih p' (a.pe.trans_lt a.ep)
          exact ⟨q, h1, h2.tail ⟨m, a, b⟩⟩
    obtain ⟨q, h1, h2⟩ := this p
    exact mem_biUnion h1 h2
  obtain ⟨q, hq⟩ := root
  choose! g g1 g2 using step
  have inf : ∀ i, (D (g^[i] q)).Infinite := fun i => by
    induction i with
    | zero => exact hq
    | succ i ih => rw [Function.iterate_succ_apply']; exact g2 _ ih
  choose m hm using fun i => g1 _ (inf i)
  exact ⟨fun i => g^[i] q, m, fun i => by simpa only [Function.iterate_succ_apply'] using hm i⟩
end

/-- Words that change at ever later places have a limit. -/
theorem limit [WellFoundedLT A] {s : ℕ → ℕ → A} {l : ℕ → ℕ} (h1 : ∀ i u, u < l i → s (i + 1) u = s i u)
    (h2 : ∀ i, s (i + 1) (l i) < s i (l i)) :
    (∀ n, ∃ I, ∀ i ≥ I, n < l i) ∧ ∃ y : ℕ → A, ∀ I n, (∀ i ≥ I, n < l i) → ∀ i ≥ I, ∀ u ≤ n, s i u = y u := by
  have far : ∀ n, ∃ I, ∀ i ≥ I, n < l i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨I, hI⟩ : ∃ I, ∀ i ≥ I, n ≤ l i := by
        rcases n with _ | n
        · exact ⟨0, fun _ _ => Nat.zero_le _⟩
        · obtain ⟨I, h⟩ := ih n (by omega); exact ⟨I, fun i hi => h i hi⟩
      obtain ⟨a, ⟨J, hJ, rfl⟩, ha⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {a | ∃ i ≥ I, s i n = a} ⟨_, I, le_rfl, rfl⟩
      have c : ∀ i ≥ J, s i n = s J n := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => rfl
        | succ i hi im =>
          rcases (hI i (by omega)).lt_or_eq with q | q
          · rw [h1 i n q, im]
          · have := h2 i; rw [← q, im] at this
            exact absurd this (ha _ ⟨i + 1, by omega, rfl⟩)
      refine ⟨J, fun i hi => lt_of_le_of_ne (hI i (by omega)) fun q => ?_⟩
      have := h2 i; rw [← q, c i hi, c (i + 1) (by omega)] at this
      exact lt_irrefl _ this
  refine ⟨far, ?_⟩
  choose F hF using far
  have c : ∀ I n, (∀ i ≥ I, n < l i) → ∀ i ≥ I, ∀ u ≤ n, s i u = s I u := by
    intro I n h i hi u hu
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi im => rw [h1 i u (hu.trans_lt (h i hi)), im]
  refine ⟨fun u => s (F u) u, fun I n h i hi u hu => ?_⟩
  rw [c I n h i hi u hu, ← c I n h (max I (F u)) (le_max_left _ _) u hu, c (F u) u (hF u) _ (le_max_right _ _) u le_rfl]


theorem last_min {l : ℕ → ℕ} (far : ∀ n, ∃ I, ∀ i ≥ I, n < l i) (i : ℕ) :
    ∃ i0 ≥ i, (∀ i' ≥ i, l i0 ≤ l i') ∧ ∀ i' > i0, l i0 < l i' := by
  obtain ⟨a, ⟨i1, h1, rfl⟩, ha⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ)) {a | ∃ i' ≥ i, l i' = a} ⟨_, i, le_rfl, rfl⟩
  have mn : ∀ i' ≥ i, l i1 ≤ l i' := fun i' h => not_lt.1 (ha _ ⟨i', h, rfl⟩)
  obtain ⟨I, hI⟩ := far (l i1)
  let S := {i' | i ≤ i' ∧ l i' = l i1}
  have bd : BddAbove S := ⟨I, fun i' h => by
    by_contra q; have := hI i' (by omega); rw [h.2] at this; exact lt_irrefl _ this⟩
  have mem : sSup S ∈ S := Nat.sSup_mem ⟨i1, h1, rfl⟩ bd
  refine ⟨sSup S, mem.1, fun i' h => mem.2 ▸ mn i' h, fun i' h => ?_⟩
  have h3 : i ≤ i' := mem.1.trans (le_of_lt h)
  rcases (mn i' h3).lt_or_eq with q | q
  · rw [mem.2]; exact q
  · exact absurd (le_csSup bd (show i' ∈ S from ⟨h3, q.symm⟩)) (not_le.2 h)

/-- From one infinite word to another one with fewer letters. -/
theorem fewer [WellFoundedLT A] {k : ℕ} {x : ℕ → A} (fin : (range x).Finite) (h : Live k x) :
    ∃ z, Live k z ∧ range z ⊂ range x := by
  obtain ⟨E0, ⟨j0, hj0⟩, hE⟩ := h
  choose! f f1 g g1 using hE
  have mem : ∀ m, f^[m] j0 ∈ E0 := fun m => by
    induction m with
    | zero => exact hj0
    | succ m ih => rw [Function.iterate_succ_apply']; exact f1 _ ih
  obtain ⟨e, r, H⟩ : ∃ e r : ℕ → ℕ, ∀ m, Q k x (r m) (e m) (e (m + 1)) :=
    ⟨fun m => f^[m] j0, fun m => g (f^[m] j0), fun m => by
      simpa only [Function.iterate_succ_apply'] using g1 _ (mem m)⟩
  obtain ⟨p, m, hp⟩ := path H fin
  have em := e_mono H
  let s : ℕ → ℕ → A := fun i u => x (p i + u)
  let l : ℕ → ℕ := fun i => e (m i + 1) - p (i + 1)
  have hl : ∀ i, p (i + 1) + l i = e (m i + 1) := fun i => Nat.add_sub_cancel' (hp i).1.pe'
  have s1 : ∀ i u, u < l i → s (i + 1) u = s i u := fun i u hu => (hp i).2.1 u (by have := hl i; omega)
  have s2 : ∀ i, s (i + 1) (l i) < s i (l i) := fun i => by
    have := (hp i).2.2
    show x (p (i + 1) + l i) < x (p i + l i)
    rw [hl]; exact this
  obtain ⟨far, y, hy⟩ := limit s1 s2
  -- the letter `b` that is new at infinitely many steps along the line
  obtain ⟨b, hb⟩ := pigeon (infinite_univ (α := ℕ)) (fun i => x (e (m i))) (fin.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  have low : {u | y u ≤ b}.Finite := by
    by_contra inf
    obtain ⟨T, hT, Tf, Tc⟩ := Set.Infinite.exists_subset_ncard_eq inf (k + 1)
    obtain ⟨N, hN⟩ := Tf.bddAbove
    obtain ⟨I, hI⟩ := far N
    obtain ⟨i, ⟨-, hi⟩, hiI⟩ := hb.exists_gt I
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi : x (e (m (i + 1))) = b := hi
    have a1 : m i < m (i + 1) := em.lt_iff_lt.1 ((hp i).1.ep.trans_le (hp (i + 1)).1.pe)
    have a2 : e (m i + 1) ≤ e (m (i + 1)) := em.monotone a1
    have a3 := hl i
    have a4 := hI i (by omega)
    have sub : (fun u => p (i + 1) + u) '' T ⊆ {q | r (m (i + 1)) ≤ q ∧ q < e (m (i + 1)) ∧ x q ≤ x (e (m (i + 1)))} := by
      rintro _ ⟨u, hu, rfl⟩
      have u1 : u ≤ N := hN hu
      refine ⟨(hp (i + 1)).1.rp.trans (Nat.le_add_right _ _), by show p (i + 1) + u < _; omega, ?_⟩
      have := hy I N hI (i + 1) (by omega) u u1
      show s (i + 1) u ≤ _
      rw [this, hi]; exact hT hu
    have c1 := (ncard_le_ncard sub (few_fin _ _ _)).trans (H (m (i + 1))).few
    rw [ncard_image_of_injective _ (add_right_injective _), Tc] at c1
    omega
  obtain ⟨n, hn⟩ : ∃ n, ∀ u ≥ n, ¬ y u ≤ b := by
    obtain ⟨n, hn⟩ := low.bddAbove
    exact ⟨n + 1, fun u hu q => by have := hn q; omega⟩
  let z : ℕ → A := fun u => y (n + u)
  have yx : ∀ u, y u ∈ range x := fun u => by
    obtain ⟨I, hI⟩ := far u
    exact ⟨p I + u, hy I u hI I le_rfl u le_rfl⟩
  have zx : range z ⊆ range x := by rintro _ ⟨u, rfl⟩; exact yx _
  obtain ⟨N, hN⟩ := (few_places (k := k) (fin.subset zx) 0).bddAbove
  refine ⟨z, ⟨{μ | N < μ ∧ ∃ i m', p i + (n + μ) = e m' ∧ ∀ i' ≥ i, n + μ < l i'}, ?_, ?_⟩, zx, fun q => ?_⟩
  · obtain ⟨I, hI⟩ := far (n + N)
    obtain ⟨i0, h0, h1, h2⟩ := last_min far I
    have h3 := hI i0 h0
    refine ⟨l i0 - n, by show N < _; omega, i0 + 1, m i0 + 1, ?_, fun i' hi' => ?_⟩
    · rw [← hl i0]; omega
    · have := h2 i' hi'; omega
  · rintro μ ⟨hμ, i, m', h1, h2⟩
    have hq := H m'
    obtain ⟨i0, h0, h3, h4⟩ := last_min far i
    have h5 := h2 i0 h0
    -- `z` is a part of `x` up to `l i0`
    have zs : ∀ u, n + u < l i0 → x (p i + (n + u)) = z u := fun u hu =>
      hy i (n + u) (fun i' hi' => hu.trans_le (h3 i' hi')) i le_rfl _ le_rfl
    have nc : p i + n ≤ r m' := by
      by_contra q
      have sub : (fun u => p i + (n + u)) '' {u | 0 ≤ u ∧ u < μ ∧ z u ≤ z μ} ⊆ {q | r m' ≤ q ∧ q < e m' ∧ x q ≤ x (e m')} := by
        rintro _ ⟨u, ⟨-, u1, u2⟩, rfl⟩
        refine ⟨by show r m' ≤ p i + (n + u); omega, by show p i + (n + u) < e m'; omega, ?_⟩
        show x (p i + (n + u)) ≤ _
        rw [zs u (by omega), ← h1, zs μ h5]; exact u2
      have c := (ncard_le_ncard sub (few_fin _ _ _)).trans hq.few
      rw [ncard_image_of_injective _ (fun u v h => by simpa using h)] at c
      have := hN c
      omega
    have hrj := hq.rj
    have hjj := hq.jj
    have few : {q | r m' - (p i + n) ≤ q ∧ q < μ ∧ z q ≤ z μ}.ncard ≤ k := by
      have sub : (fun u => p i + (n + u)) '' {q | r m' - (p i + n) ≤ q ∧ q < μ ∧ z q ≤ z μ} ⊆
          {q | r m' ≤ q ∧ q < e m' ∧ x q ≤ x (e m')} := by
        rintro _ ⟨u, ⟨u0, u1, u2⟩, rfl⟩
        refine ⟨by show r m' ≤ p i + (n + u); omega, by show p i + (n + u) < e m'; omega, ?_⟩
        show x (p i + (n + u)) ≤ _
        rw [zs u (by omega), ← h1, zs μ h5]; exact u2
      have c := (ncard_le_ncard sub (few_fin _ _ _)).trans hq.few
      rwa [ncard_image_of_injective _ (fun u v h => by simpa using h)] at c
    have dd : μ - (r m' - (p i + n)) + 1 = e m' - r m' + 1 := by omega
    have per : ∀ q, μ < q → n + q < l i0 → p i + (n + q) < e (m' + 1) → z q = z (q - (μ - (r m' - (p i + n)) + 1)) := by
      intro q q1 q2 q3
      rw [← zs q q2, ← zs _ (by omega), hq.per _ (by omega) q3]; congr 1; omega
    by_cases c : e (m' + 1) < p i + l i0
    · refine ⟨e (m' + 1) - (p i + n), ⟨by omega, i, m' + 1, by omega, fun i' hi' => ?_⟩, r m' - (p i + n),
        by omega, by omega, few, fun q q1 q2 => per q q1 (by omega) (by omega), ?_⟩
      · have := h3 i' hi'; omega
      · rw [← zs _ (by omega), ← zs _ (by omega)]
        have := hq.low
        convert this using 2 <;> omega
    · refine ⟨l i0 - n, ⟨by omega, i0 + 1, m i0 + 1, ?_, fun i' hi' => ?_⟩, r m' - (p i + n),
        by omega, by omega, few, fun q q1 q2 => per q q1 (by omega) (by omega), ?_⟩
      · rw [← hl i0]; omega
      · have := h4 i' hi'; omega
      · have e1 : z (l i0 - n) = s (i0 + 1) (l i0) := by
          have := hy (i0 + 1) (l i0) (fun i' hi' => h4 i' hi') (i0 + 1) le_rfl _ le_rfl
          rw [this]; show y _ = y _; congr 1; omega
        have e2 : ∀ i', i ≤ i' → i' ≤ i0 → s i' (l i0) ≤ s i (l i0) := by
          intro i' hi'
          induction i', hi' using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ i' hi' im =>
            intro q
            refine le_trans ?_ (im (by omega))
            rcases (h3 i' hi').lt_or_eq with w | w
            · rw [s1 i' _ w]
            · rw [w]; exact (s2 i').le
        have e3 : s i (l i0) ≤ x (p i + l i0 - (e m' - r m' + 1)) := by
          show x (p i + l i0) ≤ _
          rcases (not_lt.1 c).lt_or_eq with w | w
          · exact (hq.per _ (by omega) w).le
          · rw [w]; exact hq.low.le
        rw [e1, ← zs _ (by omega)]
        refine (s2 i0).trans_le ((e2 i0 h0 le_rfl).trans (e3.trans (le_of_eq ?_)))
        congr 1; omega
  · obtain ⟨i, -, hi⟩ := hb.nonempty
    obtain ⟨u, hu⟩ := q ⟨e (m i), hi⟩
    exact hn (n + u) (by omega) hu.le

/-- **There is no such word over finitely many letters**, whatever `k` is. -/
theorem no_live [WellFoundedLT A] (k : ℕ) (x : ℕ → A) (fin : (range x).Finite) : ¬ Live k x := by
  induction hn : (range x).ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h
    obtain ⟨z, h1, h2⟩ := fewer fin h
    exact ih _ (hn ▸ ncard_lt_ncard h2 fin) z (fin.subset h2.subset) rfl h1

/-! ### Runs -/
def cp {A : Type*} (v : List A) (n : ℕ) : List A := (List.replicate n v).flatten
theorem cp_len {A : Type*} (v : List A) (n) : (cp v n).length = n * v.length := by simp [cp]
theorem cp_succ' {A : Type*} (v : List A) (n) : cp v (n + 1) = v ++ cp v n := by simp [cp, List.replicate_succ]
theorem cp_succ {A : Type*} (v : List A) (n) : cp v (n + 1) = cp v n ++ v := by simp [cp, List.replicate_succ']

/-- The last letter falls away, or a smaller letter `b` takes its place and an end part `t` with at most `k` letters `≤ b` is copied
with it. -/
inductive Bk [DecidableLE A] (k : ℕ) : List A → List A → Prop
  | del (u a) : Bk k u (u ++ [a])
  | cp (h t a b) (n : ℕ) : b < a → t.countP (· ≤ b) ≤ k → Bk k (h ++ cp (t ++ [b]) (n + 1)) (h ++ t ++ [a])

section
variable [DecidableLE A] {k : ℕ}
theorem Bk.keep {y w : List A} (h : Bk k y w) {p : ℕ} (hp : p + 1 < w.length) : y[p]? = w[p]? := by
  cases h with
  | del u a =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hp
    rw [List.getElem?_append_left (by omega)]
  | cp h t a b n _ _ =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hp
    have e : h ++ RoadFootBack.cp (t ++ [b]) (n + 1) = (h ++ t) ++ ([b] ++ RoadFootBack.cp (t ++ [b]) n) := by rw [cp_succ']; simp
    rw [e, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (l₁ := h ++ t) (l₂ := [a]) (by simp; omega)]
theorem Bk.ne {y w : List A} (h : Bk k y w) : 0 < w.length := by cases h <;> simp
theorem Bk.last {y w : List A} (h : Bk k y w) (hl : w.length ≤ y.length) :
    ∃ h' t a b n, b < a ∧ t.countP (· ≤ b) ≤ k ∧ w = h' ++ t ++ [a] ∧ y = h' ++ RoadFootBack.cp (t ++ [b]) (n + 1) := by
  cases h with
  | del u a => simp at hl
  | cp h t a b n h1 h2 => exact ⟨h, t, a, b, n, h1, h2, rfl, rfl⟩
theorem Bk.fall {y w : List A} (h : Bk k y w) {p : ℕ} (hp : w.length = p + 1) (hl : p < y.length) :
    ∃ b a, y[p]? = some b ∧ w[p]? = some a ∧ b < a := by
  obtain ⟨g, t, a, b, n, h1, -, rfl, rfl⟩ := h.last (by omega)
  simp only [List.length_append, List.length_cons, List.length_nil] at hp
  refine ⟨b, a, ?_, ?_, h1⟩
  · rw [cp_succ', ← List.append_assoc, ← List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [show p - (g.length + t.length) = 0 by omega]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [show p - (g.length + t.length) = 0 by omega]
theorem Bk.letters {y w : List A} (h : Bk k y w) : ∀ c ∈ y, ∃ a ∈ w, c ≤ a := by
  cases h with
  | del u a => intro c hc; exact ⟨c, by simp [hc], le_rfl⟩
  | cp h t a b n h1 _ =>
    intro c hc
    rcases List.mem_append.1 hc with q | q
    · exact ⟨c, by simp [q], le_rfl⟩
    · obtain ⟨l, h2, h3⟩ := List.mem_flatten.1 q
      rw [List.eq_of_mem_replicate h2] at h3
      rcases List.mem_append.1 h3 with q | q
      · exact ⟨c, by simp [q], le_rfl⟩
      · exact ⟨a, by simp, by rw [List.mem_singleton.1 q]; exact h1.le⟩

theorem period {A : Type*} (h v : List A) (n q : ℕ) (h1 : h.length + v.length ≤ q) (h2 : q < (h ++ cp v (n + 1)).length) :
    (h ++ cp v (n + 1))[q]? = (h ++ cp v (n + 1))[q - v.length]? := by
  have e : (cp v (n + 1)).length = v.length + n * v.length := by rw [cp_len]; ring
  rw [List.length_append, e] at h2
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  conv_lhs => rw [cp_succ', List.getElem?_append_right (by omega)]
  conv_rhs => rw [cp_succ, List.getElem?_append_left (by rw [cp_len]; omega)]
  congr 1; omega

theorem count_le (x : ℕ → A) (b : A) (t : List A) : ∀ r, (∀ i, i < t.length → t[i]? = some (x (r + i))) →
    {q | r ≤ q ∧ q < r + t.length ∧ x q ≤ b}.ncard ≤ t.countP (· ≤ b) := by
  induction t with
  | nil => intro r _; have : {q | r ≤ q ∧ q < r + ([] : List A).length ∧ x q ≤ b} = ∅ := by ext q; simp; omega
           rw [this]; simp
  | cons c t ih =>
    intro r h
    have h0 : c = x r := by simpa using h 0 (by simp)
    have h1 := ih (r + 1) fun i hi => by
      have := h (i + 1) (by simp; omega)
      rw [List.getElem?_cons_succ] at this; rw [this]; congr 2; omega
    rw [List.countP_cons]
    by_cases c1 : c ≤ b
    · have : {q | r ≤ q ∧ q < r + (c :: t).length ∧ x q ≤ b} ⊆ insert r {q | r + 1 ≤ q ∧ q < r + 1 + t.length ∧ x q ≤ b} := by
        rintro q ⟨a1, a2, a3⟩
        simp only [List.length_cons] at a2
        by_cases e : q = r
        · exact .inl e
        · exact .inr ⟨by omega, by omega, a3⟩
      have f := few_fin (fun q => x q ≤ b) (r + 1) (r + 1 + t.length)
      have a := (ncard_le_ncard this (f.insert r)).trans (ncard_insert_le _ _)
      simp only [c1, decide_true, if_true]; omega
    · have : {q | r ≤ q ∧ q < r + (c :: t).length ∧ x q ≤ b} ⊆ {q | r + 1 ≤ q ∧ q < r + 1 + t.length ∧ x q ≤ b} := by
        rintro q ⟨a1, a2, a3⟩
        simp only [List.length_cons] at a2
        have : q ≠ r := by rintro rfl; exact c1 (h0 ▸ a3)
        exact ⟨by omega, by omega, a3⟩
      have a := ncard_le_ncard this (few_fin (fun q => x q ≤ b) (r + 1) (r + 1 + t.length))
      simp only [c1, decide_false]; simpa using a.trans h1

variable [WellFoundedLT A] {f : ℕ → List A} (hf : ∀ i, Bk k (f (i + 1)) (f i))
include hf
theorem settle (L : ℕ) : ∃ I, ∃ a : A, ∀ i ≥ I, (f i)[L]? = some a := by
  have one : ∀ L I, (∀ i ≥ I, L < (f i).length) → ∃ I, ∃ a : A, ∀ i ≥ I, (f i)[L]? = some a := by
    intro L I hI
    obtain ⟨a, ⟨J, hJ, ha⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {a | ∃ i ≥ I, (f i)[L]? = some a}
      ⟨_, I, le_rfl, List.getElem?_eq_getElem (hI I le_rfl)⟩
    refine ⟨J, a, fun i hi => ?_⟩
    induction i, hi using Nat.le_induction with
    | base => exact ha
    | succ i hi im =>
      rcases (Nat.succ_le_of_lt (hI i (by omega))).lt_or_eq with q | q
      · rw [(hf i).keep q, im]
      · obtain ⟨b, c, h1, h2, h3⟩ := (hf i).fall q.symm (hI (i + 1) (by omega))
        rw [im] at h2; cases h2
        exact absurd h3 (mn b ⟨i + 1, by omega, h1⟩)
  induction L with
  | zero => exact one 0 0 fun i _ => (hf i).ne
  | succ L ih =>
    obtain ⟨I, a, h⟩ := ih
    have len : ∀ i ≥ I, L < (f i).length := fun i hi => by
      by_contra q
      have := h i hi; rw [List.getElem?_eq_none (not_lt.1 q)] at this; cases this
    refine one (L + 1) I fun i hi => ?_
    refine lt_of_le_of_ne (Nat.succ_le_of_lt (len i hi)) fun q => ?_
    obtain ⟨b, c, h1, h2, h3⟩ := (hf i).fall q.symm (len (i + 1) (by omega))
    rw [h i hi] at h2; rw [h (i + 1) (by omega)] at h1
    cases h1; cases h2; exact lt_irrefl _ h3

/-- The word that a run without end leaves behind. -/
theorem run_live : ∃ x : ℕ → A, Live k x ∧ ∀ q, ∃ i, x q ∈ f i := by
  choose F x hx using settle hf
  have mem : ∀ q, ∃ i, x q ∈ f i := fun q => ⟨F q, List.mem_of_getElem? (hx q _ le_rfl)⟩
  have far : ∀ n, ∃ I, ∀ i ≥ I, n < (f i).length := fun n => ⟨F n, fun i hi => by
    by_contra q
    have := hx n i hi; rw [List.getElem?_eq_none (not_lt.1 q)] at this; cases this⟩
  -- what does not lie at the end any more stays
  have stay : ∀ i p, (∀ i' ≥ i, p + 1 < (f i').length) → ∀ i' ≥ i, (f i')[p]? = some (x p) := by
    intro i p h
    have c : ∀ i' ≥ i, (f i')[p]? = (f i)[p]? := fun i' hi' => by
      induction i', hi' using Nat.le_induction with
      | base => rfl
      | succ i' hi' im => rw [(hf i').keep (h i' hi'), im]
    intro i' hi'
    rw [c i' hi', ← c (max i (F p)) (le_max_left _ _), hx p _ (le_max_right _ _)]
  refine ⟨x, ⟨{j | ∃ i, (f i).length = j + 1 ∧ ∀ i' > i, j + 1 < (f i').length}, ?_, ?_⟩, mem⟩
  · obtain ⟨i0, -, -, h⟩ := last_min far 0
    have := (hf i0).ne
    exact ⟨(f i0).length - 1, i0, by omega, fun i' hi' => by have := h i' hi'; omega⟩
  · rintro j ⟨i, h1, h2⟩
    obtain ⟨g, t, a, b, n, ba, few, e1, e2⟩ := (hf i).last (by have := h2 (i + 1) (by omega); omega)
    have lj : g.length + t.length = j := by rw [e1] at h1; simp at h1; omega
    obtain ⟨i0, h0, h3, h4⟩ := last_min far (i + 1)
    have h5 := h2 i0 (by omega)
    obtain ⟨j', hj'⟩ : ∃ j', (f i0).length = j' + 1 := ⟨(f i0).length - 1, by omega⟩
    rw [hj'] at h3 h4
    have xs : ∀ p < j', (f (i + 1))[p]? = some (x p) := fun p hp =>
      stay (i + 1) p (fun i' hi' => by have := h3 i' hi'; omega) _ le_rfl
    have per : ∀ q, j < q → q ≤ j' → (f (i + 1))[q]? = some (x (q - (j - g.length + 1))) := by
      intro q q1 q2
      have := period g (t ++ [b]) n q (by simp; omega) (by rw [← e2]; have := h3 _ le_rfl; omega)
      rw [e2, this, ← e2, xs _ (by simp; omega)]
      congr 2; simp; omega
    have xg : ∀ q, q < t.length → t[q]? = some (x (g.length + q)) := fun q hq => by
      have e3 : f (i + 1) = g ++ (t ++ ([b] ++ RoadFootBack.cp (t ++ [b]) n)) := by rw [e2, cp_succ']; simp
      have := xs (g.length + q) (by omega)
      rw [e3, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hq] at this
      exact this
    have xj : x j = b := by
      have e3 : f (i + 1) = (g ++ t) ++ ([b] ++ RoadFootBack.cp (t ++ [b]) n) := by rw [e2, cp_succ']; simp
      have := xs j (by omega)
      rw [e3, List.getElem?_append_right (by simp; omega), List.length_append, show j - (g.length + t.length) = 0 by omega] at this
      simpa using this.symm
    refine ⟨j', ⟨i0, hj', h4⟩, g.length, by omega, by omega, ?_, fun q q1 q2 => ?_, ?_⟩
    · have := count_le x b t g.length xg
      rw [lj] at this; rw [xj]; exact this.trans few
    · have := per q q1 q2.le
      rw [xs q q2] at this; exact Option.some.inj this
    · -- the letter at `j'` falls at the last visit
      have down : ∀ i' ≥ i + 1, ∀ c, (f i')[j']? = some c → c ≤ x (j' - (j - g.length + 1)) := by
        intro i' hi'
        induction i', hi' using Nat.le_induction with
        | base => intro c hc; rw [per j' (by omega) le_rfl] at hc; cases hc; exact le_rfl
        | succ i' hi' im =>
          intro c hc
          rcases (h3 i' hi').lt_or_eq with q | q
          · rw [(hf i').keep q] at hc; exact im c hc
          · obtain ⟨b', a', c1, c2, c3⟩ := (hf i').fall q.symm (by have := h3 (i' + 1) (by omega); omega)
            rw [hc] at c1; cases c1; exact c3.le.trans (im a' c2)
      obtain ⟨b', a', c1, c2, c3⟩ := (hf i0).fall hj' (by have := h4 (i0 + 1) (by omega); omega)
      rw [stay (i0 + 1) j' (fun i' hi' => h4 i' (by omega)) _ le_rfl] at c1
      cases c1
      exact c3.trans_le (down i0 h0 a' c2)
end

/-- **If each copy takes in at most `k` letters that are not above the new letter, all runs end**, for every `k` and every partial
order of letters in which each letter has finitely many below it: finite sets of letters, natural numbers. -/
theorem back_wf [WellFoundedLT A] [DecidableLE A] (fin : ∀ a : A, (Iic a).Finite) (k : ℕ) : WellFounded (Bk (A := A) k) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨x, h1, h2⟩ := run_live hf
  have low : ∀ i, ∀ c ∈ f i, ∃ a ∈ f 0, c ≤ a := fun i => by
    induction i with
    | zero => exact fun c hc => ⟨c, hc, le_rfl⟩
    | succ i ih =>
      intro c hc
      obtain ⟨a, ha, h⟩ := (hf i).letters c hc
      obtain ⟨a', ha', h'⟩ := ih a ha
      exact ⟨a', ha', h.trans h'⟩
  refine no_live k x (((f 0).finite_toSet.biUnion fun a _ => fin a).subset ?_) h1
  rintro _ ⟨q, rfl⟩
  obtain ⟨i, hi⟩ := h2 q
  obtain ⟨a, ha, h⟩ := low i _ hi
  exact mem_biUnion ha h

theorem back_wf_nat (k : ℕ) : WellFounded (Bk (A := ℕ) k) := back_wf (fun a => finite_le_nat a) k

/-- Without a bound there are runs that do not end, already with the letters 0 and 1. -/
theorem no_bound : ¬ WellFounded fun y w : List ℕ => (∀ a ∈ w, a ≤ 1) ∧ ∃ k, Bk k y w := by
  intro h
  have zeros : ∀ (n : ℕ) (u : List ℕ), (∀ a ∈ u, a ≤ 1) →
      Relation.ReflTransGen (fun y w : List ℕ => (∀ a ∈ w, a ≤ 1) ∧ ∃ k, Bk k y w) u (u ++ List.replicate n 0) := by
    intro n u hu
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ⟨?_, 0, ?_⟩
      · intro a ha
        rcases List.mem_append.1 ha with q | q
        · exact hu a q
        · rw [List.eq_of_mem_replicate q]; exact zero_le_one
      · rw [List.replicate_succ', ← List.append_assoc]; exact .del _ _
  let w : ℕ → List ℕ := fun n => 1 :: List.replicate n 0 ++ [1]
  have w1 : ∀ n, ∀ a ∈ w n, a ≤ 1 := by
    intro n a ha
    simp only [w, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at ha
    omega
  have st : ∀ n, Relation.TransGen (fun y w : List ℕ => (∀ a ∈ w, a ≤ 1) ∧ ∃ k, Bk k y w) (w (n + 1)) (w n) := by
    intro n
    have a : Bk (List.countP (· ≤ 0) (1 :: List.replicate n 0)) (w (n + 1) ++ List.replicate (n + 1) 0) (w n) := by
      have := Bk.cp [] (1 :: List.replicate n 0) 1 0 1 zero_lt_one le_rfl
      have e : ([] : List ℕ) ++ cp (1 :: List.replicate n 0 ++ [0]) (1 + 1) = w (n + 1) ++ List.replicate (n + 1) 0 := by
        simp [cp, w, List.replicate_succ' (n := n)]
      rw [e] at this; simpa [w] using this
    exact Relation.TransGen.tail' (zeros (n + 1) (w (n + 1)) (w1 _)) ⟨w1 n, _, a⟩
  exact (wellFounded_iff_isEmpty_descending_chain.1 h.transGen).false ⟨w, st⟩

end LogicUnity.CrossRepo.RoadFootBack
