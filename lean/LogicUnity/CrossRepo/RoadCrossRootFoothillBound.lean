import LogicUnity.CrossRepo.RoadCrossRootFoothillTop
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal

/-!
# A direct bound for the ranks of copying systems

One set `P` of permitted parts, closed under parts, for all letters, over finitely many letters
(`FoothillTop.one_iff`: all runs end iff no top word has all its beginnings in `P`).

A finite word is *pre-top* (`Pre`) if it is nowhere smaller than one of its tails, and *top* (`Tp`) if
it is greater than each of its proper tails: these are the beginnings of powers of Lyndon words, and
the Lyndon words, for the reversed order. On the pre-top words that are permitted up to the last
letter take the relation `D`: `v` is below `u` if it is smaller at the first difference, or if it is
longer and a top beginning of it is longer than `u`.

* `wf_R`: if no infinite top word is permitted, `D` is well-founded. Let `κ` be its rank.
* `mu_dec`: the sum of `ω^κ` over all places of a word from which it is pre-top and permitted falls
  from each last visit to the next one.
* `rank_lt`: if all `κ` are below `K`, all ranks of the system are below `ω^(ω^K)`.
-/

namespace LogicUnity.FoothillBound
open Set Ordinal LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit
  LogicUnity.FoothillLyndon LogicUnity.FoothillTop

/-! ### Sums of powers of `ω` -/

noncomputable def su : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | a :: l => ω ^ a + su l

theorem su_lt {z : Ordinal.{0}} {l : List Ordinal.{0}} (h : ∀ a ∈ l, a < z) : su l < ω ^ z := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    exact isPrincipal_add_omega0_opow z ((opow_lt_opow_iff_right one_lt_omega0).2 (h a (by simp)))
      (ih fun b hb => h b (by simp [hb]))

theorem su_cmp {z : Ordinal.{0}} : ∀ (l l' : List Ordinal.{0}), l.Pairwise (· ≥ ·) →
    l'.Pairwise (· ≥ ·) → (∀ w > z, l'.count w = l.count w) → l'.count z < l.count z →
    su l' < su l := by
  intro l
  induction l with
  | nil => intro l' _ _ _ h; simp at h
  | cons a t ih =>
    intro l' p p' h1 h2
    have pa := List.pairwise_cons.1 p
    have za : z ≤ a := by
      have : z ∈ a :: t := List.count_pos_iff.1 (by omega)
      rcases List.mem_cons.1 this with q | q
      · exact q.le
      · exact pa.1 _ q
    have pos : (0 : Ordinal) < ω ^ a := opow_pos _ omega0_pos
    cases l' with
    | nil => exact pos.trans_le le_self_add
    | cons b t' =>
      have pb := List.pairwise_cons.1 p'
      have mb : ∀ w ∈ b :: t', w ≤ b := fun w hw => by
        rcases List.mem_cons.1 hw with q | q
        · exact q.le
        · exact pb.1 _ q
      rcases lt_trichotomy a b with q | q | q
      · have h3 := h1 b (za.trans_lt q)
        have : b ∈ a :: t := List.count_pos_iff.1 (by rw [← h3]; simp)
        rcases List.mem_cons.1 this with w | w
        · exact absurd w.symm q.ne
        · exact absurd (pa.1 _ w) (not_le.2 q)
      · subst q
        refine (add_lt_add_iff_left _).2 (ih t' pa.2 pb.2 (fun w hw => ?_) ?_)
        · have := h1 w hw
          simpa [List.count_cons] using this
        · simpa [List.count_cons] using h2
      · rcases za.lt_or_eq with w | w
        · have h3 := h1 a w
          have : a ∈ b :: t' := List.count_pos_iff.1 (by rw [h3]; simp)
          exact absurd (mb _ this) (not_le.2 q)
        · exact (su_lt fun c hc => (mb c hc).trans_lt q).trans_le le_self_add

/-- The sum of `ω^(c k)` over `k ∈ S`, greatest first. -/
noncomputable def ms (S : Finset ℕ) (c : ℕ → Ordinal.{0}) : Ordinal.{0} :=
  su ((S.val.map c).sort (· ≥ ·))

theorem ms_bound {S : Finset ℕ} {c : ℕ → Ordinal.{0}} {K : Ordinal.{0}} (h : ∀ k ∈ S, c k < K) :
    ms S c < ω ^ K := by
  refine su_lt fun a ha => ?_
  rw [Multiset.mem_sort, Multiset.mem_map] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact h k hk

/-- One summand is replaced by finitely many smaller ones, the others do not rise. -/
theorem ms_lt {S S' : Finset ℕ} {c c' : ℕ → Ordinal.{0}} {s : ℕ} (hs : s ∈ S)
    (h1 : ∀ k ∈ S', (k ∈ S ∧ c' k ≤ c k) ∨ c' k < c s) (h2 : s ∈ S' → c' s < c s) :
    ms S' c' < ms S c := by
  classical
  have hsC : s ∈ S.filter fun k => k ∉ S' ∨ c' k ≠ c k := by
    refine Finset.mem_filter.2 ⟨hs, ?_⟩
    by_cases q : s ∈ S'
    · exact .inr (h2 q).ne
    · exact .inl q
  obtain ⟨k0, hk0, mx⟩ := Finset.exists_max_image _ c ⟨s, hsC⟩
  have sz : c s ≤ c k0 := mx _ hsC
  have hk0' := Finset.mem_filter.1 hk0
  have cnt : ∀ (T : Finset ℕ) (d : ℕ → Ordinal.{0}) w,
      ((T.val.map d).sort (· ≥ ·)).count w = (T.filter fun k => w = d k).card := by
    intro T d w
    rw [← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map]; rfl
  -- what is at least `c k0` in the new sum was there before
  have old : ∀ k ∈ S', c k0 ≤ c' k → k ∈ S ∧ c k = c' k := by
    intro k hk hw
    rcases h1 k hk with ⟨q1, q2⟩ | q
    · refine ⟨q1, ?_⟩
      by_contra q3
      exact absurd (hw.trans_lt (lt_of_le_of_ne q2 (Ne.symm q3)))
        (not_lt.2 (mx k (Finset.mem_filter.2 ⟨q1, .inr (Ne.symm q3)⟩)))
    · exact absurd (q.trans_le sz) (not_lt.2 hw)
  refine su_cmp (z := c k0) _ _ (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
    (fun w hw => ?_) ?_
  · rw [cnt, cnt]
    congr 1; ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨q1, rfl⟩
      obtain ⟨q2, q3⟩ := old k q1 (le_of_lt hw)
      exact ⟨q2, q3.symm⟩
    · rintro ⟨q1, rfl⟩
      by_contra q
      refine absurd (mx k (Finset.mem_filter.2 ⟨q1, ?_⟩)) (not_le.2 hw)
      by_cases q2 : k ∈ S'
      · exact .inr fun q3 => q ⟨q2, q3.symm⟩
      · exact .inl q2
  · rw [cnt, cnt]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun q => ?_⟩)
    · obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hk
      obtain ⟨q3, q4⟩ := old k q1 q2.le
      exact Finset.mem_filter.2 ⟨q3, q2.trans q4.symm⟩
    · have : k0 ∈ S'.filter fun k => c k0 = c' k := by
        rw [q]; exact Finset.mem_filter.2 ⟨hk0'.1, rfl⟩
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 this
      rcases hk0'.2 with q3 | q3
      · exact q3 q1
      · exact q3 q2.symm

/-! ### The order on pre-top words -/

variable {A : Type} [LinearOrder A] {P : List A → Prop}

/-- The first `L` letters of `x` are nowhere smaller than one of their tails. -/
def Pre (x : ℕ → A) (L : ℕ) : Prop :=
  ∀ i n, i + n < L → (∀ m < n, x (i + m) = x m) → x (i + n) ≤ x n

/-- The first `n + 1` letters of `x` are greater than each of their proper tails. -/
def Tp (x : ℕ → A) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → ∃ m, i + m ≤ n ∧ (∀ l < m, x (i + l) = x l) ∧ x (i + m) < x m

variable (P) in
/-- Pre-top, and permitted up to the last letter. A pair `(x, L)` stands for the first `L` letters. -/
def Dom (a : (ℕ → A) × ℕ) : Prop := 0 < a.2 ∧ Pre a.1 a.2 ∧ P (fac a.1 0 (a.2 - 1))

/-- Smaller at the first difference, or longer with a longer top beginning. -/
def D (v u : (ℕ → A) × ℕ) : Prop := ∃ n < v.2, (∀ m < n, m < u.2 → v.1 m = u.1 m) ∧
  ((n < u.2 ∧ v.1 n < u.1 n) ∨ (u.2 ≤ n ∧ Tp v.1 n))

variable (P) in
def R (v u : (ℕ → A) × ℕ) : Prop := Dom P v ∧ Dom P u ∧ D v u

theorem wf_R [WellFoundedLT A] (cl : ∀ u v w, P (u ++ v ++ w) → P v)
    (no : ∀ y : ℕ → A, Top y → ∃ n, ¬ P (fac y 0 n)) : WellFounded (R P) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨a, ha⟩ => ?_⟩
  choose dv du n hn ag cs using ha
  have st : ∀ N, ∃ I, ∀ i ≥ I, N ≤ (a i).2 ∧ ∀ m < N, (a i).1 m = (a I).1 m := by
    intro N
    induction N with
    | zero => exact ⟨0, fun i _ => ⟨Nat.zero_le _, fun m hm => absurd hm (Nat.not_lt_zero _)⟩⟩
    | succ N ih =>
      obtain ⟨I, hI⟩ := ih
      have big : ∀ i ≥ I, N ≤ n i := by
        intro i hi
        by_contra q
        have q := not_le.1 q
        rcases cs i with ⟨-, q2⟩ | ⟨q1, -⟩
        · rw [(hI i hi).2 _ q, (hI (i + 1) (by omega)).2 _ q] at q2
          exact lt_irrefl _ q2
        · have := (hI i hi).1; omega
      have len : ∀ i ≥ I + 1, N + 1 ≤ (a i).2 := by
        intro i hi
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have := big i (by omega); have := hn i; omega
      obtain ⟨c, ⟨J, hJ, rfl⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := A))
        {c | ∃ i ≥ I + 1, (a i).1 N = c} ⟨_, I + 1, le_rfl, rfl⟩
      have con : ∀ i ≥ J, (a i).1 N = (a J).1 N := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => rfl
        | succ i hi im =>
          have h1 := big i (by omega)
          have h2 := len i (by omega)
          rcases h1.lt_or_eq with q | q
          · rw [ag i N q (by omega), im]
          · rcases cs i with ⟨-, q2⟩ | ⟨q1, -⟩
            · rw [← q, im] at q2
              exact absurd q2 (mn _ ⟨i + 1, by omega, rfl⟩)
            · omega
      refine ⟨J, fun i hi => ⟨len i (by omega), fun m hm => ?_⟩⟩
      rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with q | q
      · rw [(hI i (by omega)).2 m q, (hI J (by omega)).2 m q]
      · rw [q]; exact con i hi
  choose I hI using st
  let y : ℕ → A := fun m => (a (I (m + 1))).1 m
  have lim : ∀ N, ∃ I, ∀ i ≥ I, N ≤ (a i).2 ∧ ∀ m < N, (a i).1 m = y m := by
    intro N
    refine ⟨I N, fun i hi => ⟨(hI N i hi).1, fun m hm => ?_⟩⟩
    have h1 := (hI (m + 1) (max i (I (m + 1))) (le_max_right _ _)).2 m (Nat.lt_succ_self m)
    have h2 := (hI N (max i (I (m + 1))) (hi.trans (le_max_left _ _))).2 m hm
    rw [(hI N i hi).2 m hm, ← h2, h1]
  have far : ∀ N, ∃ I, ∀ i ≥ I, N < n i := by
    intro N
    obtain ⟨I, hI⟩ := lim (N + 1)
    refine ⟨I, fun i hi => ?_⟩
    by_contra q
    have q := not_lt.1 q
    rcases cs i with ⟨-, q2⟩ | ⟨q1, -⟩
    · rw [(hI i hi).2 _ (by omega), (hI (i + 1) (by omega)).2 _ (by omega)] at q2
      exact lt_irrefl _ q2
    · have := (hI i hi).1; omega
  have py : ∀ N, P (fac y 0 N) := by
    intro N
    obtain ⟨I, hI⟩ := lim (N + 1)
    obtain ⟨h1, h2⟩ := hI I le_rfl
    have h3 := (du I).2.2
    rw [fac_append _ (Nat.zero_le N) (show N ≤ (a I).2 - 1 by omega)] at h3
    have h4 := cl [] _ _ (by simpa using h3)
    rwa [fac_congr (y := y) (r' := 0) (j' := N) rfl fun u hu => by
      simpa using h2 u (by omega)] at h4
  have pre : ∀ i n, (∀ m < n, y (i + m) = y m) → y (i + n) ≤ y n := by
    intro i n h
    obtain ⟨I, hI⟩ := lim (i + n + 1)
    obtain ⟨h1, h2⟩ := hI I le_rfl
    rw [← h2 _ (by omega), ← h2 n (by omega)]
    refine (du I).2.1 i n (by omega) fun m hm => ?_
    rw [h2 _ (by omega), h2 _ (by omega)]; exact h m hm
  obtain ⟨N, hN⟩ := no y fun k hk => by
    by_contra q
    rcases (not_lt.1 q).lt_or_eq with q | q
    · obtain ⟨n, h1, h2⟩ := tl_lt.1 q
      simp only [Nat.zero_add] at h1 h2
      exact absurd (pre k n fun m hm => (h1 m hm).symm) (not_le.2 h2)
    · have per : ∀ u, y (k + u) = y u := fun u => by
        have := congrFun q u
        change y (0 + u) = y (k + u) at this
        rw [← this, Nat.zero_add]
      obtain ⟨I, hI⟩ := far k
      obtain ⟨i0, h0, h3, h4⟩ := last_min far I
      have hk0 := hI i0 h0
      have L1 : ∀ i > i0, n i0 < (a i).2 := by
        intro i hi
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have := hn i
        rcases (show i0 ≤ i by omega).lt_or_eq with q | q
        · have := h4 i q; omega
        · rw [q]; exact this
      have con : ∀ m ≤ n i0, (a (i0 + 1)).1 m = y m := by
        intro m hm
        obtain ⟨I', hI'⟩ := lim (n i0 + 1)
        have : ∀ i ≥ i0 + 1, (a i).1 m = (a (i0 + 1)).1 m := by
          intro i hi
          induction i, hi using Nat.le_induction with
          | base => rfl
          | succ i hi im =>
            have h5 := h4 i (by omega)
            have h6 := L1 i (by omega)
            rw [ag i m (by omega) (by omega), im]
        rw [← this (max (i0 + 1) I') (le_max_left _ _),
          (hI' _ (le_max_right _ _)).2 m (by omega)]
      rcases cs i0 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have c : ∀ m < n i0, (a i0).1 m = y m := fun m hm => by
          rw [← ag i0 m hm (by omega)]; exact con m hm.le
        have := (du i0).2.1 k (n i0 - k) (by omega) fun m hm => by
          rw [c _ (by omega), c _ (by omega), per]
        rw [show k + (n i0 - k) = n i0 by omega, c (n i0 - k) (by omega), ← per,
          show k + (n i0 - k) = n i0 by omega, ← con _ le_rfl] at this
        exact absurd q2 (not_lt.2 this)
      · obtain ⟨m, h5, -, h6⟩ := q2 k hk hk0.le
        rw [con _ h5, con _ (by omega), per] at h6
        exact lt_irrefl _ h6
  exact hN (py N)

section
variable (wf : WellFounded (R P))

/-- The rank of a well-founded relation. -/
noncomputable def rk {α : Type} {r : α → α → Prop} (w : WellFounded r) (a : α) : Ordinal.{0} :=
  (w.apply a).rank

theorem rk_lt {α : Type} {r : α → α → Prop} (w : WellFounded r) {a b : α} (h : r b a) :
    rk w b < rk w a := Acc.rank_lt_of_rel (w.apply a) h

/-- The rank of a pre-top word. -/
noncomputable def kap (a : (ℕ → A) × ℕ) : Ordinal.{0} := rk wf a

theorem rank_le {α : Type} {r : α → α → Prop} (w : WellFounded r) {a : α} {o : Ordinal.{0}}
    (h : ∀ b, r b a → rk w b < o) : rk w a ≤ o := by
  unfold rk
  rw [Acc.rank_eq]
  exact Ordinal.iSup_le fun b => Order.succ_le_of_lt (h b.1 b.2)

theorem kap_mono {a a' : (ℕ → A) × ℕ} (ha : Dom P a) (hl : a.2 ≤ a'.2)
    (e : ∀ m < a.2, a'.1 m = a.1 m) : kap wf a' ≤ kap wf a := by
  refine rank_le wf fun v ⟨h1, h2, n, hn, ag, cs⟩ => rk_lt wf ⟨h1, ha, n, hn, ?_, ?_⟩
  · intro m hm hm'
    rw [ag m hm (by omega), e m hm']
  · rcases cs with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · by_cases c : n < a.2
      · exact .inl ⟨c, by rw [← e n c]; exact q2⟩
      · -- a beginning of a pre-top word with a smaller last letter is top
        refine .inr ⟨not_lt.1 c, fun i hi hin => ?_⟩
        classical
        by_cases w : ∃ m, i + m < n ∧ v.1 (i + m) ≠ v.1 m
        · obtain ⟨w1, w2⟩ := Nat.find_spec w
          have w3 : ∀ l < Nat.find w, v.1 (i + l) = v.1 l := fun l hl => by
            by_contra q; exact Nat.find_min w hl ⟨by omega, q⟩
          refine ⟨Nat.find w, w1.le, w3, lt_of_le_of_ne ?_ w2⟩
          rw [ag _ w1 (by omega), ag _ (by omega) (by omega)]
          refine h2.2.1 _ _ (by omega) fun m hm => ?_
          rw [← ag _ (by omega) (by omega), ← ag _ (by omega) (by omega)]; exact w3 m hm
        · push Not at w
          refine ⟨n - i, by omega, fun l hl => w l (by omega), ?_⟩
          rw [show i + (n - i) = n by omega]
          refine q2.trans_le ?_
          have := h2.2.1 i (n - i) (by omega) fun m hm => by
            rw [← ag _ (by omega) (by omega), ← ag _ (by omega) (by omega)]; exact w m (by omega)
          rw [show i + (n - i) = n by omega] at this
          rwa [ag (n - i) (by omega) (by omega)]
    · exact .inr ⟨by omega, q2⟩

/-- The word from the place `k` up to and with the place `j`. -/
def seg (x : ℕ → A) (j k : ℕ) : (ℕ → A) × ℕ := (fun u => x (k + u), j + 1 - k)

open Classical in
variable (P) in
/-- The places that can still be beginnings. -/
noncomputable def al (x : ℕ → A) (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).filter fun k => Dom P (seg x j k)

theorem mem_al {x : ℕ → A} {i k : ℕ} : k ∈ al P x i ↔ k ≤ i ∧ Dom P (seg x i k) := by
  unfold al; simp

noncomputable def mu (x : ℕ → A) (j : ℕ) : Ordinal.{0} := ms (al P x j) fun k => kap wf (seg x j k)

omit [LinearOrder A] in
theorem beg (x : ℕ → A) (k n : ℕ) : fac (fun u => x (k + u)) 0 n = fac x k (k + n) :=
  fac_congr (by omega) fun i _ => by simp

theorem dom_mono (cl : ∀ u v w, P (u ++ v ++ w) → P v) {a a' : (ℕ → A) × ℕ} (h : Dom P a')
    (h0 : 0 < a.2) (hl : a.2 ≤ a'.2) (e : ∀ m < a.2, a'.1 m = a.1 m) : Dom P a := by
  refine ⟨h0, fun i n hi hm => ?_, ?_⟩
  · rw [← e _ hi, ← e n (by omega)]
    refine h.2.1 i n (by omega) fun m q => ?_
    rw [e _ (by omega), e _ (by omega)]; exact hm m q
  · have h3 := h.2.2
    rw [fac_append _ (Nat.zero_le (a.2 - 1)) (show a.2 - 1 ≤ a'.2 - 1 by omega)] at h3
    have h4 := cl [] _ _ (by simpa using h3)
    rwa [fac_congr (y := a.1) (r' := 0) (j' := a.2 - 1) rfl fun u hu => by
      simpa using e u (by omega)] at h4

theorem mu_congr (cl : ∀ u v w, P (u ++ v ++ w) → P v) {x x' : ℕ → A} {j : ℕ}
    (h : ∀ p ≤ j, x p = x' p) : mu wf x j = mu wf x' j := by
  have e : ∀ k ≤ j, ∀ m < (seg x j k).2, (seg x j k).1 m = (seg x' j k).1 m := fun k hk m hm =>
    h _ (by simp only [seg] at hm; omega)
  have d : ∀ k ≤ j, (Dom P (seg x j k) ↔ Dom P (seg x' j k)) := fun k hk =>
    ⟨fun q => dom_mono cl q (by simp [seg]; omega) le_rfl (e k hk),
      fun q => dom_mono cl q (by simp [seg]; omega) le_rfl fun m hm => (e k hk m hm).symm⟩
  have s : al P x j = al P x' j :=
    Finset.ext fun k => by rw [mem_al, mem_al]; exact and_congr_right fun hk => d k hk
  unfold mu ms
  rw [s]
  congr 2
  refine Multiset.map_congr rfl fun k hk => ?_
  have hk : k ∈ al P x' j := hk
  obtain ⟨h1, h2⟩ := mem_al.1 hk
  exact le_antisymm (kap_mono wf h2 le_rfl (e k h1))
    (kap_mono wf ((d k h1).2 h2) le_rfl fun m hm => (e k h1 m hm).symm)

/-- **From one last visit to the next the sum falls.** -/
theorem mu_dec (cl : ∀ u v w, P (u ++ v ++ w) → P v) {x : ℕ → A} {r j j' : ℕ}
    (h : Q (fun _ t => P t) x r j j') : mu wf x j' < mu wf x j := by
  obtain ⟨s, s1, s2, C⟩ := great h
  have hjj := h.jj
  have pre : ∀ L, s + L ≤ j' + 1 → Pre (fun u => x (s + u)) L := by
    intro L hL i n hi hm
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    obtain ⟨n0, c1, c2, c3⟩ := C (s + i) (by omega) (by omega)
    show x (s + (i + n)) ≤ x (s + n)
    rcases lt_trichotomy n n0 with q | q | q
    · rw [← Nat.add_assoc, c2 n q]
    · rw [← Nat.add_assoc, q]; exact c3.le
    · have := hm n0 q
      simp only at this
      rw [← Nat.add_assoc] at this
      exact absurd this c3.ne
  have ds : Dom P (seg x j s) := by
    refine ⟨by simp [seg]; omega, pre _ (by show s + (j + 1 - s) ≤ j' + 1; omega), ?_⟩
    show P (fac (fun u => x (s + u)) 0 (j + 1 - s - 1))
    rw [beg]
    have h3 : P (fac x r j) := h.few
    rw [fac_append x s1 s2] at h3
    have := cl _ _ [] (by simpa using h3)
    rwa [show s + (j + 1 - s - 1) = j by omega]
  refine ms_lt (s := s) (mem_al.2 ⟨s2, ds⟩) (fun k hk => ?_) fun hs => ?_
  · obtain ⟨k1, k2⟩ := mem_al.1 hk
    by_cases c : k ≤ j
    · have d := dom_mono (a := seg x j k) cl k2 (by simp [seg]; omega) (by simp [seg]; omega)
        fun m _ => rfl
      exact .inl ⟨mem_al.2 ⟨c, d⟩, kap_mono wf d (by simp [seg]; omega) fun m _ => rfl⟩
    · refine .inr (rk_lt wf ⟨k2, ds, ?_⟩)
      obtain ⟨n, c1, c2, c3⟩ := C k (by omega) k1
      refine ⟨n, by simp [seg]; omega, fun m hm _ => c2 m hm, ?_⟩
      by_cases q : n < (seg x j s).2
      · exact .inl ⟨q, c3⟩
      · refine .inr ⟨not_lt.1 q, fun i hi hin => ?_⟩
        obtain ⟨m0, e1, e2, e3⟩ := C (s + i) (by omega) (by omega)
        show ∃ m, i + m ≤ n ∧ (∀ l < m, x (k + (i + l)) = x (k + l)) ∧ x (k + (i + m)) < x (k + m)
        by_cases w : i + m0 < n
        · refine ⟨m0, w.le, fun l hl => ?_, ?_⟩
          · rw [c2 _ (by omega), c2 _ (by omega), ← Nat.add_assoc]; exact e2 l hl
          · rw [c2 _ w, c2 _ (by omega), ← Nat.add_assoc]; exact e3
        · refine ⟨n - i, by omega, fun l hl => ?_, ?_⟩
          · rw [c2 _ (by omega), c2 _ (by omega), ← Nat.add_assoc]; exact e2 l (by omega)
          · rw [show i + (n - i) = n by omega, c2 (n - i) (by omega)]
            refine c3.trans_le ?_
            have := pre (n + 1) (by omega) i (n - i) (by omega) fun m hm => by
              show x (s + (i + m)) = x (s + m)
              rw [← Nat.add_assoc]; exact e2 m (by omega)
            simp only at this
            rwa [show i + (n - i) = n by omega] at this
  · obtain ⟨k1, k2⟩ := mem_al.1 hs
    refine rk_lt wf ⟨k2, ds, j' - s, by simp [seg]; omega, fun m _ _ => rfl,
      .inr ⟨by simp [seg]; omega, fun i hi hin => ?_⟩⟩
    obtain ⟨m, e1, e2, e3⟩ := C (s + i) (by omega) (by omega)
    refine ⟨m, by omega, fun l hl => ?_, ?_⟩
    · show x (s + (i + l)) = x (s + l)
      rw [← Nat.add_assoc]; exact e2 l hl
    · show x (s + (i + m)) < x (s + m)
      rw [← Nat.add_assoc]; exact e3

/-! ### The ranks of the system -/

section
variable [Finite A] (z0 : A)

/-- A finite word as the beginning of an infinite one. -/
def inf (V : List A) : ℕ → A := fun i => V.getD i z0

noncomputable def muL (V : List A) : Ordinal.{0} := mu wf (inf z0 V) (V.length - 1)

omit [Finite A] in
/-- In the copies, each place that is lowered has a smaller sum than the place where the copying
began. -/
theorem muL_lt (cl : ∀ u v w, P (u ++ v ++ w) → P v) {h t : List A} {b : A} {n : ℕ} (ht : P t)
    {j' : ℕ} (h1 : h.length + t.length < j') {e b' : A}
    (he : (h ++ cp (t ++ [b]) (n + 1))[j']? = some e) (hb : b' < e) :
    muL wf z0 ((h ++ cp (t ++ [b]) (n + 1)).take j' ++ [b']) < muL wf z0 (h ++ t ++ [b]) := by
  set V := h ++ cp (t ++ [b]) (n + 1) with hV
  have hl : j' < V.length := by
    by_contra q; rw [List.getElem?_eq_none (not_lt.1 q)] at he; cases he
  have tl : (V.take j').length = j' := by simp; omega
  set x := inf z0 (V.take j' ++ [b']) with hx
  have x1 : ∀ p < j', V[p]? = some (x p) := by
    intro p hp
    have : (V.take j' ++ [b'])[p]? = V[p]? := by
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hp]
    rw [hx]; unfold inf
    rw [List.getD_eq_getElem?_getD, this, List.getElem?_eq_getElem (by omega)]; rfl
  have x2 : x j' = b' := by
    rw [hx]; unfold inf
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), tl]; simp
  have eV : V = (h ++ t ++ [b]) ++ cp (t ++ [b]) n := by rw [hV, cp_succ']; simp
  have x3 : ∀ p ≤ h.length + t.length, (h ++ t ++ [b])[p]? = some (x p) := by
    intro p hp
    rw [← x1 p (by omega), eV, List.getElem?_append_left (l₁ := h ++ t ++ [b]) (by simp; omega)]
  have q : Q (fun _ t => P t) x h.length (h.length + t.length) j' := by
    refine ⟨by omega, h1, ?_, fun p p1 p2 => ?_, ?_⟩
    · have : fac x h.length (h.length + t.length) = t := by
        refine List.ext_getElem? fun i => ?_
        by_cases c : i < t.length
        · have := x3 (h.length + i) (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_append_left c] at this
          rw [this]; simp [fac, List.getElem?_range c]
        · rw [List.getElem?_eq_none (by simp [fac]; omega), List.getElem?_eq_none (by omega)]
      show P _
      rw [this]; exact ht
    · have := period h (t ++ [b]) n p (by simp; omega) (by rw [← hV]; omega)
      rw [← hV, x1 p p2, x1 _ (by simp; omega)] at this
      have := Option.some.inj this
      rw [this]; congr 1; simp only [List.length_append, List.length_singleton]; omega
    · have := period h (t ++ [b]) n j' (by simp; omega) (by rw [← hV]; omega)
      rw [← hV, he, x1 _ (by simp; omega)] at this
      have := Option.some.inj this
      rw [x2]
      refine hb.trans_eq (this.trans ?_)
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  have := mu_dec wf cl q
  unfold muL
  rw [show (V.take j' ++ [b']).length - 1 = j' by simp; omega,
    show (h ++ t ++ [b]).length - 1 = h.length + t.length by simp]
  refine this.trans_eq (mu_congr wf cl fun p hp => ?_)
  have := x3 p hp
  unfold inf
  rw [List.getD_eq_getElem?_getD, this]; rfl

open Classical in
/-- An exponent for a last letter `a`. -/
noncomputable def ex (W : List A) (a : A) : Ordinal.{0} :=
  letI := Fintype.ofFinite A
  (Finset.univ.filter (· < a)).sup fun b => muL wf z0 (W ++ [b]) + 1

open Classical in
noncomputable def ix (a : A) : ℕ :=
  letI := Fintype.ofFinite A
  (Finset.univ.filter (· < a)).card

theorem le_ex {W : List A} {a b : A} (h : b < a) : muL wf z0 (W ++ [b]) + 1 ≤ ex wf z0 W a := by
  classical
  letI := Fintype.ofFinite A
  exact Finset.le_sup (f := fun b => muL wf z0 (W ++ [b]) + 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
theorem ex_le {W : List A} {a : A} {o : Ordinal.{0}} (h : ∀ b < a, muL wf z0 (W ++ [b]) < o) :
    ex wf z0 W a ≤ o := by
  classical
  letI := Fintype.ofFinite A
  exact Finset.sup_le fun b hb => Order.add_one_le_of_lt (h b (Finset.mem_filter.1 hb).2)
theorem ix_lt {a b : A} (h : b < a) : ix b < ix a := by
  classical
  letI := Fintype.ofFinite A
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun q => ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.trans h⟩
  · have : b ∈ Finset.univ.filter (· < b) := by rw [q]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    exact lt_irrefl _ (Finset.mem_filter.1 this).2

/-- One more letter costs at most `ω^(exponent)`, finitely often. -/
theorem rank_snoc (cl : ∀ u v w, P (u ++ v ++ w) → P v) (w : WellFounded (Cp fun (_ : A) t => P t)) :
    ∀ (U : List A) (W : List A) (a : A), U = W ++ [a] →
      rk w U ≤ rk w W + ω ^ ex wf z0 W a * ((ix a + 1 : ℕ) : Ordinal.{0}) := by
  have dels : ∀ u v : List A, Relation.ReflTransGen (Cp fun (_ : A) t => P t) u (u ++ v) := by
    intro u v
    induction v using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton v _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)
  intro U
  induction U using w.transGen.induction with
  | _ U ih =>
    rintro W a rfl
    refine rank_le w fun u hu => ?_
    have h0 := hu
    generalize hU : W ++ [a] = U at hu
    cases hu with
    | del _ a' =>
      obtain ⟨rfl, -⟩ := List.append_inj' hU rfl
      refine lt_add_of_pos_right _ ?_
      exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos _)
    | cp h t a' b n hb ht =>
      obtain ⟨rfl, e⟩ := List.append_inj' hU rfl
      obtain rfl : a = a' := by simpa using e
      set V := h ++ cp (t ++ [b]) (n + 1) with hV
      have eV : V = (h ++ t ++ [b]) ++ cp (t ++ [b]) n := by rw [hV, cp_succ']; simp
      have below : ∀ i, Relation.TransGen (Cp fun (_ : A) t => P t) (V.take i) (h ++ t ++ [a]) := by
        intro i
        have := dels (V.take i) (V.drop i)
        rw [List.take_append_drop] at this
        exact Relation.TransGen.tail' this h0
      set θ := muL wf z0 (h ++ t ++ [b]) with hθ
      have hθ' : θ < ex wf z0 (h ++ t) a := Order.add_one_le_iff.1 (le_ex wf z0 hb)
      have lV : (h ++ t ++ [b]).length ≤ V.length := by rw [eV]; simp
      have main : ∀ i, (h ++ t ++ [b]).length ≤ i → i ≤ V.length → ∃ m : ℕ,
          rk w (V.take i) ≤ rk w (h ++ t) + ω ^ ex wf z0 (h ++ t) a * ((ix b + 1 : ℕ) : Ordinal.{0}) +
            ω ^ θ * (m : Ordinal.{0}) := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base =>
          intro _
          refine ⟨0, ?_⟩
          have e1 : V.take (h ++ t ++ [b]).length = (h ++ t) ++ [b] := by rw [eV, List.take_left']; rfl
          have := ih _ (below (h ++ t ++ [b]).length) (h ++ t) b e1
          refine this.trans ?_
          rw [Nat.cast_zero, mul_zero, add_zero]
          refine add_le_add_right (mul_le_mul_left (opow_le_opow_right omega0_pos ?_) _) _
          exact ex_le wf z0 fun c hc => Order.add_one_le_iff.1 (le_ex wf z0 (hc.trans hb))
        | succ i hi im =>
          intro hiV
          obtain ⟨m, hm⟩ := im (by omega)
          have e1 : V.take (i + 1) = V.take i ++ [V[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
          have h2 := ih _ (below (i + 1)) (V.take i) V[i] e1
          have h3 : ex wf z0 (V.take i) V[i] ≤ θ := ex_le wf z0 fun b' hb' =>
            muL_lt wf z0 cl ht (by simp at hi; omega)
              (List.getElem?_eq_getElem (l := V) (i := i) (by omega)) hb'
          refine ⟨m + (ix V[i] + 1), (h2.trans (add_le_add hm
            (mul_le_mul_left (opow_le_opow_right omega0_pos h3) _))).trans_eq ?_⟩
          rw [add_assoc (_ + _), ← mul_add, ← Nat.cast_add]
      obtain ⟨m, hm⟩ := main V.length lV le_rfl
      rw [List.take_length] at hm
      refine hm.trans_lt ?_
      have h5 : ω ^ θ * (m : Ordinal.{0}) < ω ^ ex wf z0 (h ++ t) a :=
        opow_mul_lt_opow (natCast_lt_omega0 m) hθ'
      refine ((add_lt_add_iff_left _).2 h5).trans_le ?_
      rw [add_assoc, ← mul_add_one]
      refine add_le_add_right (mul_le_mul_right ?_ _) _
      have := ix_lt hb
      exact_mod_cast (show ix b + 1 + 1 ≤ ix a + 1 by omega)

/-- **The bound.** If all ranks of the order on pre-top permitted words are below `K`, all ranks of
the copying system are below `ω^(ω^K)`. -/
theorem rank_lt (cl : ∀ u v w, P (u ++ v ++ w) → P v) (w : WellFounded (Cp fun (_ : A) t => P t))
    {K : Ordinal.{0}} (hK : 0 < K) (h : ∀ a, kap wf a < K) (U : List A) :
    rk w U < ω ^ ω ^ K := by
  have one : (1 : Ordinal.{0}) < ω ^ K := one_lt_opow.2 ⟨one_lt_omega0, hK.ne'⟩
  have mb : ∀ z0 V, muL wf z0 V < ω ^ K := fun z0 V => ms_bound fun k _ => h _
  induction U using List.reverseRecOn with
  | nil =>
    refine (rank_le w (o := 0) fun u hu => ?_).trans_lt (opow_pos _ omega0_pos)
    have := hu.ne; simp at this
  | append_singleton W a ih =>
    refine (rank_snoc wf a cl w _ W a rfl).trans_lt (isPrincipal_add_omega0_opow _ ih ?_)
    refine opow_mul_lt_opow (natCast_lt_omega0 _) ?_
    classical
    letI := Fintype.ofFinite A
    refine (Finset.sup_lt_iff (opow_pos _ omega0_pos)).2 fun b _ => ?_
    exact isPrincipal_add_omega0_opow K (mb _ _) one
end
end

theorem rk_sub {α : Type} {r r' : α → α → Prop} (w : WellFounded r) (w' : WellFounded r')
    (h : ∀ a b, r a b → r' a b) (a : α) : rk w a ≤ rk w' a := by
  induction a using w.induction with
  | _ a ih => exact rank_le w fun b hb => (ih b hb).trans_lt (rk_lt w' (h _ _ hb))

/-- **Sets that differ from letter to letter.** The bound holds as soon as no top word has all its
beginnings in the union of the sets `F b`. -/
theorem rank_lt_union [Finite A] {F : A → List A → Prop}
    (cl : ∀ b u v w, F b (u ++ v ++ w) → F b v)
    (no : ∀ y : ℕ → A, Top y → ∃ n, ¬ ∃ b, F b (fac y 0 n)) :
    ∃ wf : WellFounded (R fun t => ∃ b, F b t), ∀ K : Ordinal.{0}, 0 < K → (∀ a, kap wf a < K) →
      ∃ w : WellFounded (Cp F), ∀ U, rk w U < ω ^ ω ^ K := by
  have cl' : ∀ u v w, (∃ b, F b (u ++ v ++ w)) → ∃ b, F b v := fun u v w ⟨b, h⟩ => ⟨b, cl b u v w h⟩
  have w' := (one_iff (P := fun t => ∃ b, F b t) cl').2 no
  have sub : ∀ u v, Cp F u v → Cp (fun (_ : A) t => ∃ b, F b t) u v := by
    intro u v h
    cases h with
    | del _ a => exact .del _ a
    | cp h t a b n hb ht => exact .cp h t a b n hb ⟨b, ht⟩
  refine ⟨wf_R (P := fun t => ∃ b, F b t) cl' no, fun K hK h => ⟨Subrelation.wf (fun {u v} q => sub u v q) w', fun U => ?_⟩⟩
  exact (rk_sub _ w' sub U).trans_lt (rank_lt _ cl' w' hK h U)

end LogicUnity.FoothillBound

#print axioms LogicUnity.FoothillBound.wf_R
#print axioms LogicUnity.FoothillBound.mu_dec
#print axioms LogicUnity.FoothillBound.rank_lt
#print axioms LogicUnity.FoothillBound.rank_lt_union
