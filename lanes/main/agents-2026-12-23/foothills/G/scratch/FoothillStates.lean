import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Copying with several states still bounds the ranks

A configuration is a state and a stack of words. A step reads the state and the first letter `a`
of the top word `a u`, and replaces this word by any number of words `w₁ u, …, wₙ u` and the state
by a new one: the unread part `u` may be copied. An empty word on top is taken away, with a change
of state from the relation `E`. The set of rules is arbitrary, and it is not assumed that letters
can be taken off.

* `rank_lt`: if the system terminates, with `q` states and `k` letters, then every configuration
  has rank below `ω ^ ω ^ (q * (k * 2 ^ (q * q)))`.

So copies cannot be used to compare two unread parts. All that a run can learn about an unread
word `u` is its type `ty E u`: the pairs of states `p, r` such that `u` can be entered in `p` and
left in `r`. There are finitely many types, and a letter above an unread part of a given type
behaves like a letter above an abstract bottom (`rk_under_le`, `rk_le_under`).
`FoothillLevels` shows that the types do count: `q * k` in place of the exponent is wrong.
-/

namespace LogicUnity.FoothillStates

open Ordinal

variable {Q A : Type*} (R : Q → A → Q → List (List A) → Prop) (E : Q → Q → Prop)

/-- Put `u` below every word. -/
def under (u : List A) (S : List (List A)) : List (List A) := S.map (· ++ u)

/-- One step leads from the second argument to the first. -/
inductive Step : Q × List (List A) → Q × List (List A) → Prop
  | pop {p r} (S) (h : E p r) : Step (r, S) (p, [] :: S)
  | rule {p a r L} (u S) (h : R p a r L) : Step (r, under u L ++ S) (p, (a :: u) :: S)

/-- Several steps, forwards. -/
def Leads : Q × List (List A) → Q × List (List A) → Prop :=
  Relation.ReflTransGen (fun c d => Step R E d c)

/-- What a run can learn about the word `u`: in which states it can be entered and left. -/
def ty (u : List A) (p r : Q) : Prop := Leads R E (p, [u]) (r, [])

open Classical in
/-- The rank of a configuration; zero if the system does not terminate. -/
noncomputable def rk (c : Q × List (List A)) : Ordinal :=
  if h : WellFounded (Step R E) then @IsWellFounded.rank _ (Step R E) ⟨h⟩ c else 0

variable {R E}

theorem under_nil (S : List (List A)) : under [] S = S := by simp [under]
theorem under_append (u : List A) (S T : List (List A)) :
    under u (S ++ T) = under u S ++ under u T := by simp [under]
theorem under_under (u v : List A) (S : List (List A)) :
    under u (under v S) = under (v ++ u) S := by simp [under, Function.comp_def]

theorem Step.append {d c : Q × List (List A)} (h : Step R E d c) (S : List (List A)) :
    Step R E (d.1, d.2 ++ S) (c.1, c.2 ++ S) := by
  cases h with
  | pop T h => exact .pop _ h
  | rule u T h =>
    have := Step.rule (E := E) u (T ++ S) h
    rwa [← List.append_assoc] at this

theorem Step.of_append {d : Q × List (List A)} {p : Q} {s : List A} {T S : List (List A)}
    (h : Step R E d (p, (s :: T) ++ S)) :
    ∃ d', Step R E d' (p, s :: T) ∧ d = (d'.1, d'.2 ++ S) := by
  rw [List.cons_append] at h
  cases h with
  | pop _ h => exact ⟨_, .pop T h, rfl⟩
  | rule u _ h => exact ⟨_, .rule u T h, by rw [List.append_assoc]⟩

theorem Leads.append {c d : Q × List (List A)} (h : Leads R E c d) (S : List (List A)) :
    Leads R E (c.1, c.2 ++ S) (d.1, d.2 ++ S) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.append S)

/-- A step above an abstract bottom of the type of `u` is one or more steps above `u`. -/
theorem Step.under {u : List A} {d c : Q × List (List A)} (h : Step R (ty R E u) d c) :
    Relation.TransGen (Step R E) (d.1, under u d.2) (c.1, under u c.2) := by
  cases h with
  | @pop p r T h =>
    have h1 : Leads R E (p, [u] ++ FoothillStates.under u T) (r, [] ++ FoothillStates.under u T) :=
      Leads.append h _
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h2 | h2
    · exact absurd (congrArg (fun c => c.2.length) h2) (by simp)
    · exact Relation.transGen_swap.1 h2
  | rule v T h =>
    refine .single ?_
    change Step R E (_, FoothillStates.under u (_ ++ T)) _
    rw [under_append, under_under]
    exact .rule (v ++ u) (FoothillStates.under u T) h

theorem Leads.under {u : List A} {c d : Q × List (List A)} (h : Leads R (ty R E u) c d) :
    Leads R E (c.1, under u c.2) (d.1, under u d.2) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (Relation.transGen_swap.1 h.under).to_reflTransGen

theorem wf_ty (hE : WellFounded (Step R E)) (u : List A) : WellFounded (Step R (ty R E u)) :=
  Subrelation.wf (fun {_ _} h => Step.under h)
    (InvImage.wf (fun c : Q × List (List A) => (c.1, under u c.2)) hE.transGen)

section Rank

theorem rk_lt (hE : WellFounded (Step R E)) {d c : Q × List (List A)} (h : Step R E d c) :
    rk R E d < rk R E c := by
  simp only [rk, hE, dif_pos]
  haveI : IsWellFounded _ (Step R E) := ⟨hE⟩
  exact IsWellFounded.rank_lt_of_rel h

theorem rk_le {c : Q × List (List A)} {α : Ordinal}
    (h : ∀ d, Step R E d c → rk R E d < α) : rk R E c ≤ α := by
  by_cases hE : WellFounded (Step R E)
  · simp only [rk, hE, dif_pos] at h ⊢
    rw [@IsWellFounded.rank_eq _ (Step R E) ⟨hE⟩]
    exact Ordinal.iSup_le fun d => Order.succ_le_of_lt (h d.1 d.2)
  · simp only [rk, hE, dif_neg, not_false_eq_true]; exact zero_le

theorem rk_nil (p : Q) : rk R E (p, []) = 0 := le_antisymm (rk_le fun _ hd => nomatch hd) zero_le

variable (hE : WellFounded (Step R E))
include hE

theorem rk_trans {d c : Q × List (List A)} (h : Relation.TransGen (Step R E) d c) :
    rk R E d < rk R E c := by
  induction h with
  | single h => exact rk_lt hE h
  | tail _ h ih => exact ih.trans (rk_lt hE h)

theorem rk_leads {c d : Q × List (List A)} (h : Leads R E c d) : rk R E d ≤ rk R E c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (rk_lt hE h).le.trans ih

theorem rk_le_append (c : Q × List (List A)) (S : List (List A)) :
    rk R E c ≤ rk R E (c.1, c.2 ++ S) := by
  induction c using hE.induction with
  | _ c ih => exact rk_le fun d hd => (ih d hd).trans_lt (rk_lt hE (hd.append S))

theorem rk_append_le (c : Q × List (List A)) (S : List (List A)) (β : Ordinal)
    (hβ : ∀ r, Leads R E c (r, []) → rk R E (r, S) ≤ β) :
    rk R E (c.1, c.2 ++ S) ≤ β + rk R E c := by
  induction c using hE.induction with
  | _ c ih =>
    obtain ⟨p, _ | ⟨s, T⟩⟩ := c
    · exact (hβ p .refl).trans (le_add_right le_rfl)
    · refine rk_le fun d hd => ?_
      obtain ⟨d', hd', rfl⟩ := hd.of_append
      refine (ih d' hd' fun r hr => hβ r (.head hd' hr)).trans_lt ?_
      gcongr
      exact rk_lt hE hd'

/-- Ranks above an abstract bottom are at most those above a word of this type. -/
theorem rk_le_under (u : List A) (c : Q × List (List A)) :
    rk R (ty R E u) c ≤ rk R E (c.1, under u c.2) := by
  induction c using (wf_ty hE u).induction with
  | _ c ih => exact rk_le fun d hd => (ih d hd).trans_lt (rk_trans hE hd.under)

/-- Copies of `u` below the words multiply the rank by at most the ranks of `u` in the states in
which it is entered. -/
theorem rk_under_le [Finite Q] (u : List A) (β : Ordinal) (h0 : 0 < β) (c : Q × List (List A))
    (hβ : ∀ r T, Leads R (ty R E u) c (r, [] :: T) → rk R E (r, [u]) ≤ β) :
    rk R E (c.1, under u c.2) ≤ β * (rk R (ty R E u) c + 1) := by
  have hT := wf_ty hE u
  induction c using hT.induction with
  | _ c ih =>
    have ih' : ∀ d, Step R (ty R E u) d c →
        rk R E (d.1, under u d.2) ≤ β * (rk R (ty R E u) d + 1) :=
      fun d hd => ih d hd fun r T h => hβ r T (.head hd h)
    rcases c with ⟨p, _ | ⟨_ | ⟨a, v⟩, T⟩⟩
    · rw [show under u ([] : List (List A)) = [] from rfl, rk_nil]; exact zero_le
    · have h1 : rk R E (p, [u]) ≤ β := hβ p T .refl
      by_cases hex : ∃ r, ty R E u p r
      · haveI : Nonempty {r // ty R E u p r} := ⟨⟨_, hex.choose_spec⟩⟩
        obtain ⟨r, hr⟩ := Finite.exists_max
          (fun r : {r // ty R E u p r} => rk R (ty R E u) (r.1, T))
        have h2 := rk_append_le hE (p, [u]) (under u T) (β * (rk R (ty R E u) (r.1, T) + 1))
          fun s hs => (ih' _ (.pop T hs)).trans (by gcongr; exact hr ⟨s, hs⟩)
        calc rk R E (p, under u ([] :: T)) ≤ β * (rk R (ty R E u) (r.1, T) + 1) + rk R E (p, [u]) := h2
          _ ≤ β * (rk R (ty R E u) (r.1, T) + 1) + β := by gcongr
          _ = β * (rk R (ty R E u) (r.1, T) + 1 + 1) := (mul_add_one _ _).symm
          _ ≤ β * (rk R (ty R E u) (p, [] :: T) + 1) := by
            gcongr
            exact Order.add_one_le_of_lt (rk_lt hT (.pop T r.2))
      · have h2 := rk_append_le hE (p, [u]) (under u T) 0 fun s hs => absurd ⟨s, hs⟩ hex
        rw [zero_add] at h2
        calc rk R E (p, under u ([] :: T)) ≤ β * 1 := by rw [mul_one]; exact h2.trans h1
          _ ≤ _ := by gcongr; exact le_add_left le_rfl
    · refine rk_le fun d hd => ?_
      have hd2 : Step R E d (p, (a :: (v ++ u)) :: under u T) := hd
      cases hd2 with
      | @rule _ _ r L _ _ h =>
        have h1 : under (v ++ u) L ++ under u T = under u (under v L ++ T) := by
          rw [under_append, under_under]
        rw [h1]
        exact (ih' _ (.rule v T h)).trans_lt
          (mul_lt_mul_of_pos_left (Order.lt_add_one_iff.2
            (Order.add_one_le_of_lt (rk_lt hT (Step.rule v T h)))) h0)

/-- If `u` cannot be left, it is entered once at most and copies of it do not multiply. -/
theorem rk_under_dead (u : List A) (hu : ∀ p r, ¬ ty R E u p r) (β : Ordinal)
    (c : Q × List (List A))
    (hβ : ∀ r T, Leads R (ty R E u) c (r, [] :: T) → rk R E (r, [u]) ≤ β) :
    rk R E (c.1, under u c.2) ≤ β + rk R (ty R E u) c := by
  have hT := wf_ty hE u
  induction c using hT.induction with
  | _ c ih =>
    rcases c with ⟨p, _ | ⟨_ | ⟨a, v⟩, T⟩⟩
    · rw [show under u ([] : List (List A)) = [] from rfl, rk_nil]; exact zero_le
    · have h2 := rk_append_le hE (p, [u]) (under u T) 0 fun s hs => absurd hs (hu p s)
      rw [zero_add] at h2
      exact (h2.trans (hβ p T .refl)).trans (le_add_right le_rfl)
    · refine rk_le fun d hd => ?_
      have hd2 : Step R E d (p, (a :: (v ++ u)) :: under u T) := hd
      cases hd2 with
      | @rule _ _ r L _ _ h =>
        have h1 : under (v ++ u) L ++ under u T = under u (under v L ++ T) := by
          rw [under_append, under_under]
        rw [h1]
        refine (ih _ (.rule v T h) fun r T' h' => hβ r T' (.head (.rule v T h) h')).trans_lt ?_
        gcongr
        exact rk_lt hT (Step.rule v T h)

theorem exists_word [Finite Q] (m : Ordinal) (S : List (List A)) (p : Q)
    (h : ω ^ m ≤ rk R E (p, S)) :
    ∃ r s, ω ^ m ≤ rk R E (r, [s]) ∧ rk R E (r, [s]) ≤ rk R E (p, S) := by
  induction S generalizing p with
  | nil => rw [rk_nil] at h; exact absurd h (not_le.mpr (opow_pos _ omega0_pos))
  | cons s S ih =>
    by_cases h1 : ω ^ m ≤ rk R E (p, [s])
    · exact ⟨p, s, h1, rk_le_append hE (p, [s]) S⟩
    by_cases h2 : ∃ r, Leads R E (p, [s]) (r, []) ∧ ω ^ m ≤ rk R E (r, S)
    · obtain ⟨r, hr, h2⟩ := h2
      obtain ⟨r', t, h3, h4⟩ := ih r h2
      exact ⟨r', t, h3, h4.trans (rk_leads hE (hr.append S))⟩
    · push Not at h1 h2
      have hex : ∃ β < ω ^ m, ∀ r, Leads R E (p, [s]) (r, []) → rk R E (r, S) ≤ β := by
        by_cases hr : ∃ r, Leads R E (p, [s]) (r, [])
        · haveI : Nonempty {r // Leads R E (p, [s]) (r, [])} := ⟨⟨_, hr.choose_spec⟩⟩
          obtain ⟨r, hr⟩ := Finite.exists_max
            (fun r : {r // Leads R E (p, [s]) (r, [])} => rk R E (r.1, S))
          exact ⟨_, h2 r.1 r.2, fun r' h => hr ⟨r', h⟩⟩
        · exact ⟨0, opow_pos _ omega0_pos, fun r h => absurd ⟨r, h⟩ hr⟩
      obtain ⟨β, hβ, h3⟩ := hex
      exact absurd h (not_le.mpr ((rk_append_le hE (p, [s]) S β h3).trans_lt
        (isPrincipal_add_omega0_opow m hβ h1)))

theorem exists_letter [Finite Q] (m : Ordinal) (w : List A) (p : Q)
    (h : ω ^ ω ^ m ≤ rk R E (p, [w])) :
    ∃ r a u, ω ^ ω ^ m ≤ rk R (ty R E u) (r, [[a]]) ∧
      rk R (ty R E u) (r, [[a]]) ≤ rk R E (p, [w]) := by
  have hlim : (1 : Ordinal) < ω ^ ω ^ m :=
    one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
  induction w generalizing p with
  | nil =>
    refine absurd h (not_le.mpr (lt_of_le_of_lt (rk_le fun d hd => ?_) hlim))
    cases hd with
    | pop _ => rw [rk_nil]; exact zero_lt_one
  | cons a u ih =>
    by_cases ha : ω ^ ω ^ m ≤ rk R (ty R E u) (p, [[a]])
    · exact ⟨p, a, u, ha, rk_le_under hE u (p, [[a]])⟩
    by_cases hu : ∃ r, (∃ T, Leads R (ty R E u) (p, [[a]]) (r, [] :: T)) ∧
        ω ^ ω ^ m ≤ rk R E (r, [u])
    · obtain ⟨r, ⟨T, hT⟩, hu⟩ := hu
      obtain ⟨r', b, v, h2, h3⟩ := ih r hu
      exact ⟨r', b, v, h2, h3.trans
        ((rk_le_append hE (r, [u]) (under u T)).trans (rk_leads hE hT.under))⟩
    · push Not at ha hu
      have hex : ∃ β < ω ^ ω ^ m, 0 < β ∧ ∀ r T, Leads R (ty R E u) (p, [[a]]) (r, [] :: T) →
          rk R E (r, [u]) ≤ β := by
        by_cases hr : ∃ r T, Leads R (ty R E u) (p, [[a]]) (r, [] :: T)
        · haveI : Nonempty {r // ∃ T, Leads R (ty R E u) (p, [[a]]) (r, [] :: T)} :=
            ⟨⟨_, hr.choose_spec⟩⟩
          obtain ⟨r, hr⟩ := Finite.exists_max
            (fun r : {r // ∃ T, Leads R (ty R E u) (p, [[a]]) (r, [] :: T)} => rk R E (r.1, [u]))
          exact ⟨max 1 (rk R E (r.1, [u])), max_lt hlim (hu r.1 r.2), by simp,
            fun r' T h => (hr ⟨r', T, h⟩).trans (le_max_right _ _)⟩
        · exact ⟨1, hlim, zero_lt_one, fun r T h => absurd ⟨r, T, h⟩ hr⟩
      obtain ⟨β, hβ, h0, h3⟩ := hex
      refine absurd h (not_le.mpr ((rk_under_le hE u β h0 (p, [[a]]) h3).trans_lt
        (isPrincipal_mul_omega0_opow_opow m hβ ?_)))
      exact isPrincipal_add_omega0_opow _ ha hlim

end Rank

/-! ### Counting the letters with their types -/

/-- The rank of a letter in a state above an abstract bottom. -/
noncomputable def lrk (R : Q → A → Q → List (List A) → Prop) (x : Q × A × (Q → Q → Prop)) :
    Ordinal := rk R x.2.2 (x.1, [[x.2.1]])

/-- The double exponents of the ranks of single letters have no gaps. -/
theorem no_gap [Finite Q] {n m : ℕ} (hmn : m < n)
    (h : ∃ x, WellFounded (Step R x.2.2) ∧ ω ^ ω ^ (n : Ordinal) ≤ lrk R x) :
    ∃ x, ω ^ ω ^ (m : Ordinal) ≤ lrk R x ∧ lrk R x < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) := by
  by_contra hc
  push Not at hc
  have hmono : ∀ {i j : ℕ}, i ≤ j → ω ^ ω ^ (i : Ordinal) ≤ ω ^ ω ^ (j : Ordinal) := fun hij =>
    opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (by exact_mod_cast hij))
  set B : Set Ordinal := {α | ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) ≤ α ∧
    ∃ x, WellFounded (Step R x.2.2) ∧ lrk R x = α} with hB
  have hne : B.Nonempty := by
    obtain ⟨x, hx, h⟩ := h
    exact ⟨_, (hmono hmn).trans h, x, hx, rfl⟩
  obtain ⟨h1, x, hx, h2⟩ := csInf_mem hne
  have h3 : lrk R x ≤ ω ^ ω ^ (m : Ordinal) := by
    refine rk_le fun d hd => ?_
    by_contra hd'
    obtain ⟨r, s, h4, h5⟩ := exists_word hx (ω ^ (m : Ordinal)) d.2 d.1 (not_lt.mp hd')
    obtain ⟨r', b, u, h7, h8⟩ := exists_letter hx (m : Ordinal) s r h4
    have h9 : sInf B ≤ lrk R (r', b, ty R x.2.2 u) := csInf_le' ⟨hc _ h7, _, wf_ty hx u, rfl⟩
    rw [← h2] at h9
    exact absurd (rk_lt hx hd) (not_lt.mpr (h9.trans (h8.trans h5)))
  rw [h2] at h3
  have h9 : ω ^ ω ^ (m : Ordinal) < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2
      (by exact_mod_cast Nat.lt_succ_self m))
  exact absurd (h1.trans h3) (not_le.mpr h9)

/-- **With copying of unread parts, `q` states and `k` letters, all ranks of a terminating system
stay below `ω ^ ω ^ (q * (k * 2 ^ (q * q)))`.** -/
theorem rank_lt [Finite Q] [Finite A] (hE : WellFounded (Step R E)) (c : Q × List (List A)) :
    rk R E c < ω ^ ω ^ ((Nat.card Q * (Nat.card A * 2 ^ (Nat.card Q * Nat.card Q)) : ℕ) : Ordinal) := by
  classical
  by_contra h
  obtain ⟨r, s, h0, -⟩ := exists_word hE _ c.2 c.1 (not_lt.mp h)
  obtain ⟨r', a, u, h1, -⟩ := exists_letter hE _ s r h0
  have hcard : Nat.card (Q × A × (Q → Q → Prop)) =
      Nat.card Q * (Nat.card A * 2 ^ (Nat.card Q * Nat.card Q)) := by
    cases nonempty_fintype Q
    cases nonempty_fintype A
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun]
    simp [← pow_mul]
  rw [← hcard] at h1
  set N := Nat.card (Q × A × (Q → Q → Prop)) with hN
  have hex : ∀ m : Fin (N + 1), ∃ x, ω ^ ω ^ ((m : ℕ) : Ordinal) ≤ lrk R x ∧
      ((m : ℕ) < N → lrk R x < ω ^ ω ^ (((m : ℕ) + 1 : ℕ) : Ordinal)) := by
    intro m
    rcases Nat.lt_or_ge m N with hm | hm
    · obtain ⟨b, h2, h3⟩ := no_gap hm ⟨(r', a, ty R E u), wf_ty hE u, h1⟩
      exact ⟨b, h2, fun _ => h3⟩
    · have : (m : ℕ) = N := by have := m.2; omega
      exact ⟨(r', a, ty R E u), by rw [this]; exact h1, fun h => absurd h (by omega)⟩
  choose f hf using hex
  have key : ∀ m n : Fin (N + 1), (m : ℕ) < n → f m ≠ f n := by
    intro m n hmn he
    have h2 := (hf m).2 (by have := n.2; omega)
    have h3 := (hf n).1
    rw [← he] at h3
    have h4 : ω ^ ω ^ (((m : ℕ) + 1 : ℕ) : Ordinal) ≤ ω ^ ω ^ ((n : ℕ) : Ordinal) :=
      opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (by exact_mod_cast hmn))
    exact absurd (h4.trans h3) (not_le.mpr h2)
  have hinj : Function.Injective f := by
    intro m n he
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact key m n hlt he
    · exact key n m hlt he.symm
  have := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

end LogicUnity.FoothillStates

