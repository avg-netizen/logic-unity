import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Hydra
import Mathlib.Tactic

/-!
# Terminating stack systems have small ranks

A configuration is a state and a stack of letters. A step reads the state and the top letter
only, and replaces them by a new state and any word. The set of rules is arbitrary: it may be
infinite and need not be computable, so a configuration may have infinitely many successors.

* `rank_lt`: if the system terminates, with `q` states and `k` letters, then every configuration
  has rank below `ω ^ (q * k)`.
* `top_rank`: for each `k` there is a terminating system with one state and `k` letters in which
  the `i`-th letter has rank `ω ^ i` and `n` copies of it have rank at least `ω ^ i * n`; so for
  one state the bound cannot be lowered.

The reason is `exists_head`: a configuration of rank at least `ω ^ m` leads through a single
letter whose rank lies between `ω ^ m` and the rank of the configuration. So the exponents of the
ranks of single letters have no gaps, and there are only `q * k` of them.
-/

namespace LogicUnity.FoothillStack

open Ordinal

variable {Q A : Type*} (R : Q → A → Q → List A → Prop)

/-- `Step R d c`: one step leads from `c` to `d`. -/
def Step (d c : Q × List A) : Prop :=
  ∃ a u p w, c.2 = a :: u ∧ R c.1 a p w ∧ d = (p, w ++ u)

variable {R}

theorem Step.append {d c : Q × List A} (h : Step R d c) (u : List A) :
    Step R (d.1, d.2 ++ u) (c.1, c.2 ++ u) := by
  obtain ⟨a, v, p, w, h1, h2, rfl⟩ := h
  exact ⟨a, v ++ u, p, w, by simp [h1], h2, by simp⟩

/-- A step from a nonempty stack with something below it does not touch what is below. -/
theorem Step.of_append {d : Q × List A} {p : Q} {a : A} {v u : List A}
    (h : Step R d (p, (a :: v) ++ u)) : ∃ d', Step R d' (p, a :: v) ∧ d = (d'.1, d'.2 ++ u) := by
  obtain ⟨b, x, r, w, h1, h2, rfl⟩ := h
  simp only [List.cons_append, List.cons.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨(r, w ++ v), ⟨a, v, r, w, rfl, h2, rfl⟩, by simp⟩

/-- `c` can empty its stack and end in state `r`. -/
def Exits (R : Q → A → Q → List A → Prop) (c : Q × List A) (r : Q) : Prop :=
  Relation.ReflTransGen (fun c d => Step R d c) c (r, [])

section Rank

variable [hwf : IsWellFounded (Q × List A) (Step R)]

local notation "rk" => IsWellFounded.rank (Step R)

theorem rk_le {c : Q × List A} {α : Ordinal} (h : ∀ d, Step R d c → rk d < α) : rk c ≤ α := by
  rw [IsWellFounded.rank_eq]
  exact Ordinal.iSup_le fun d => Order.succ_le_of_lt (h d.1 d.2)

theorem rk_nil (p : Q) : rk (p, []) = 0 := by
  refine le_antisymm (rk_le fun d hd => ?_) zero_le
  obtain ⟨a, u, r, w, h, -⟩ := hd
  exact absurd h (by simp)

theorem rk_le_append (c : Q × List A) (u : List A) : rk c ≤ rk (c.1, c.2 ++ u) := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    exact rk_le fun d hd => (ih d hd).trans_lt (IsWellFounded.rank_lt_of_rel (hd.append u))

theorem rk_exit_le {c : Q × List A} {r : Q} (h : Exits R c r) (u : List A) :
    rk (r, u) ≤ rk (c.1, c.2 ++ u) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head h _ ih => exact ih.trans (IsWellFounded.rank_lt_of_rel (h.append u)).le

/-- What lies below is inert: it adds at most the ranks with which it can be reached. -/
theorem rk_append_le (c : Q × List A) (u : List A) (β : Ordinal)
    (hβ : ∀ r, Exits R c r → rk (r, u) ≤ β) : rk (c.1, c.2 ++ u) ≤ β + rk c := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    obtain ⟨p, v⟩ := c
    cases v with
    | nil => exact (hβ p .refl).trans (le_add_right le_rfl)
    | cons a v =>
      refine rk_le fun d hd => ?_
      obtain ⟨d', hd', rfl⟩ := hd.of_append
      refine (ih d' hd' fun r hr => hβ r (.head hd' hr)).trans_lt ?_
      gcongr
      exact IsWellFounded.rank_lt_of_rel hd'

/-- A configuration of rank at least `ω ^ m` leads through a single letter of such a rank. -/
theorem exists_head [Finite Q] (m : Ordinal) (p : Q) (w : List A) (h : ω ^ m ≤ rk (p, w)) :
    ∃ r a, ω ^ m ≤ rk (r, [a]) ∧ rk (r, [a]) ≤ rk (p, w) := by
  classical
  induction w generalizing p with
  | nil => rw [rk_nil] at h; exact absurd h (not_le.mpr (opow_pos _ omega0_pos))
  | cons a u ih =>
    by_cases h1 : ω ^ m ≤ rk (p, [a])
    · exact ⟨p, a, h1, rk_le_append (p, [a]) u⟩
    by_cases h2 : ∃ r, Exits R (p, [a]) r ∧ ω ^ m ≤ rk (r, u)
    · obtain ⟨r, hr, h2⟩ := h2
      obtain ⟨s, b, h3, h4⟩ := ih r h2
      exact ⟨s, b, h3, h4.trans (rk_exit_le hr u)⟩
    · exfalso
      push Not at h1 h2
      cases nonempty_fintype Q
      let f : Q → Ordinal := fun r => if Exits R (p, [a]) r then rk (r, u) else 0
      have hf : (Finset.univ.sup f) < ω ^ m := by
        rw [Finset.sup_lt_iff (opow_pos _ omega0_pos)]
        intro r _
        change (if _ then _ else _) < _
        split_ifs with hr
        · exact h2 r hr
        · exact opow_pos _ omega0_pos
      have h3 := rk_append_le (R := R) (p, [a]) u (Finset.univ.sup f) fun r hr => by
        have := Finset.le_sup (f := f) (Finset.mem_univ r)
        simpa [f, hr] using this
      exact absurd h (not_le.mpr (h3.trans_lt (isPrincipal_add_omega0_opow m hf h1)))

/-- The exponents of the ranks of single letters have no gaps. -/
theorem no_gap [Finite Q] {n m : ℕ} (hmn : m < n) (h : ∃ p a, ω ^ (n : Ordinal) ≤ rk (p, [a])) :
    ∃ p a, ω ^ (m : Ordinal) ≤ rk (p, [a]) ∧ rk (p, [a]) < ω ^ ((m + 1 : ℕ) : Ordinal) := by
  by_contra hc
  push Not at hc
  have hne : {α : Ordinal | ω ^ ((m + 1 : ℕ) : Ordinal) ≤ α ∧ ∃ p a, rk (p, [a]) = α}.Nonempty := by
    obtain ⟨p, a, h⟩ := h
    exact ⟨_, le_trans (opow_le_opow_right omega0_pos (by exact_mod_cast hmn)) h, p, a, rfl⟩
  obtain ⟨h1, p, a, h2⟩ := csInf_mem hne
  have h3 : rk (p, [a]) ≤ ω ^ (m : Ordinal) := by
    refine rk_le fun d hd => ?_
    by_contra hd'
    obtain ⟨r, b, h4, h5⟩ := exists_head (m : Ordinal) d.1 d.2 (not_lt.mp hd')
    have h6 := hc r b h4
    have h7 := csInf_le' (s := {α : Ordinal | ω ^ ((m + 1 : ℕ) : Ordinal) ≤ α ∧
      ∃ p a, rk (p, [a]) = α}) ⟨h6, r, b, rfl⟩
    rw [← h2] at h7
    exact absurd (IsWellFounded.rank_lt_of_rel hd) (not_lt.mpr (h7.trans h5))
  rw [h2] at h3
  have h8 : ω ^ (m : Ordinal) < ω ^ ((m + 1 : ℕ) : Ordinal) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Nat.lt_succ_self m)
  exact absurd (h1.trans h3) (not_le.mpr h8)

/-- **A terminating stack system with `q` states and `k` letters has ranks below `ω ^ (q * k)`.** -/
theorem rank_lt [Finite Q] [Finite A] (c : Q × List A) :
    rk c < ω ^ ((Nat.card Q * Nat.card A : ℕ) : Ordinal) := by
  classical
  by_contra h
  obtain ⟨p, a, h1, -⟩ := exists_head _ c.1 c.2 (not_lt.mp h)
  set N := Nat.card Q * Nat.card A with hN
  have hex : ∀ m : Fin (N + 1), ∃ x : Q × A, ω ^ ((m : ℕ) : Ordinal) ≤ rk (x.1, [x.2]) ∧
      ((m : ℕ) < N → rk (x.1, [x.2]) < ω ^ (((m : ℕ) + 1 : ℕ) : Ordinal)) := by
    intro m
    rcases Nat.lt_or_ge m N with hm | hm
    · obtain ⟨r, b, h2, h3⟩ := no_gap hm ⟨p, a, h1⟩
      exact ⟨(r, b), h2, fun _ => h3⟩
    · have : (m : ℕ) = N := by have := m.2; omega
      exact ⟨(p, a), by rw [this]; exact h1, fun h => absurd h (by omega)⟩
  choose f hf using hex
  have key : ∀ m n : Fin (N + 1), (m : ℕ) < n → f m ≠ f n := by
    intro m n hmn he
    have h2 := (hf m).2 (by have := n.2; omega)
    have h3 := (hf n).1
    rw [← he] at h3
    have h4 : ω ^ (((m : ℕ) + 1 : ℕ) : Ordinal) ≤ ω ^ ((n : ℕ) : Ordinal) :=
      opow_le_opow_right omega0_pos (by exact_mod_cast hmn)
    exact absurd (h4.trans h3) (not_le.mpr h2)
  have hinj : Function.Injective f := by
    intro m n he
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact key m n hlt he
    · exact key n m hlt he.symm
  have := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

end Rank

/-! ### The bound is reached with one state -/

/-- One state; a letter may be replaced by any word of smaller letters. -/
def Down (k : ℕ) (_ : Unit) (a : Fin k) (_ : Unit) (w : List (Fin k)) : Prop := ∀ b ∈ w, b < a

theorem down_wf (k : ℕ) : WellFounded (Step (Down k)) := by
  have h : ∀ d c, Step (Down k) d c →
      Relation.TransGen (Relation.CutExpand (· < ·)) (d.2 : Multiset (Fin k)) c.2 := by
    rintro d c ⟨a, u, p, w, h1, h2, rfl⟩
    refine .single ⟨(w : Multiset (Fin k)), a, fun b hb => h2 b (by simpa using hb), ?_⟩
    rw [h1]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  exact Subrelation.wf (h _ _) (InvImage.wf (fun c : Unit × List (Fin k) => (c.2 : Multiset (Fin k)))
    (WellFounded.cutExpand (r := (· < · : Fin k → Fin k → Prop)) wellFounded_lt).transGen)

instance (k : ℕ) : IsWellFounded _ (Step (Down k)) := ⟨down_wf k⟩

theorem down_add_le {k : ℕ} (c : Unit × List (Fin k)) (u : List (Fin k)) :
    IsWellFounded.rank (Step (Down k)) (c.1, u) + IsWellFounded.rank (Step (Down k)) c ≤
      IsWellFounded.rank (Step (Down k)) (c.1, c.2 ++ u) := by
  induction c using (down_wf k).induction with
  | _ c ih =>
    rcases eq_or_ne (IsWellFounded.rank (Step (Down k)) c) 0 with h0 | h0
    · rw [h0, add_zero]
      have hex : ∀ v : List (Fin k), Exits (Down k) ((), v) () := by
        intro v
        induction v with
        | nil => exact .refl
        | cons a v ih => exact .head ⟨a, v, (), [], rfl, by simp [Down], rfl⟩ ih
      exact rk_exit_le (hex c.2) u
    · rw [Ordinal.add_le_iff h0]
      intro β hβ
      rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at hβ
      obtain ⟨⟨d, hd⟩, hβ⟩ := hβ
      calc _ ≤ IsWellFounded.rank (Step (Down k)) (c.1, u) +
            IsWellFounded.rank (Step (Down k)) d := by gcongr; exact Order.lt_succ_iff.1 hβ
        _ ≤ _ := ih d hd
        _ < _ := IsWellFounded.rank_lt_of_rel (hd.append u)

theorem down_mul_le {k : ℕ} (a : Fin k) (n : ℕ) :
    IsWellFounded.rank (Step (Down k)) ((), [a]) * n ≤
      IsWellFounded.rank (Step (Down k)) ((), List.replicate n a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact (by gcongr : _ ≤ _).trans (down_add_le ((), [a]) (List.replicate n a))

/-- The `i`-th letter has rank at least `ω ^ i`; so `n` copies have rank at least `ω ^ i * n`. -/
theorem top_rank {k : ℕ} (i : ℕ) (hi : i < k) :
    ω ^ (i : Ordinal) ≤ IsWellFounded.rank (Step (Down k)) ((), [⟨i, hi⟩]) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, opow_zero, Order.one_le_iff_pos]
    exact zero_le.trans_lt (IsWellFounded.rank_lt_of_rel (r := Step (Down k)) (a := ((), []))
      ⟨⟨0, hi⟩, [], (), [], rfl, by simp [Down], rfl⟩)
  | succ i ih =>
    have h := ih (by omega)
    rw [Nat.cast_succ, opow_add_one, Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro β hβ
    obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
    calc _ ≤ IsWellFounded.rank (Step (Down k)) ((), [⟨i, by omega⟩]) * (n : Ordinal) := by gcongr
      _ ≤ _ := down_mul_le _ n
      _ ≤ _ := (IsWellFounded.rank_lt_of_rel (r := Step (Down k))
          ⟨⟨i + 1, hi⟩, [], (), List.replicate n ⟨i, by omega⟩, rfl, by
            intro b hb
            rw [List.eq_of_mem_replicate hb]
            exact Nat.lt_succ_self i, by simp⟩).le

end LogicUnity.FoothillStack
