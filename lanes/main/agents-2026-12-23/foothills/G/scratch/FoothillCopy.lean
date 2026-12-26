import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Hydra
import Mathlib.Tactic

/-!
# Copying what was not read costs one exponential

A configuration is a stack of words. A step reads the first letter `a` of the top word `a u`
only, and replaces this word by any number of words `w₁ u, …, wₙ u`: the unread part `u` may be
copied. An empty word on top is taken away. The set of rules is arbitrary.

* `rank_lt`: if the system terminates, has `k` letters, and every letter can be taken off, then
  every configuration has rank below `ω ^ ω ^ k`.
* `le_rank`: for each `k` there is such a system in which the `i`-th letter has rank at least
  `ω ^ ω ^ i`; so the bound cannot be lowered.

Without copying (`FoothillStack`) the bound is `ω ^ k`; when two unread parts can be compared
(`FoothillTwoStacks`) there is none.
-/

namespace LogicUnity.FoothillCopy

open Ordinal

variable {A : Type*} (R : A → List (List A) → Prop)

/-- Put `u` below every word. -/
def under (u : List A) (S : List (List A)) : List (List A) := S.map (· ++ u)

/-- One step leads from the second argument to the first. -/
inductive Step : List (List A) → List (List A) → Prop
  | pop (S) : Step S ([] :: S)
  | rule {a L} (u S) (h : R a L) : Step (under u L ++ S) ((a :: u) :: S)

/-- Several steps, forwards. -/
def Leads (c d : List (List A)) : Prop := Relation.ReflTransGen (fun c d => Step R d c) c d

/-- Every letter can be taken off: `a` leads to the empty word, hence `a u` to `u`. -/
def Erasable : Prop := ∀ a, Leads R [[a]] [[]]

variable {R}

theorem under_nil (S : List (List A)) : under [] S = S := by simp [under]
theorem under_append (u : List A) (S T : List (List A)) :
    under u (S ++ T) = under u S ++ under u T := by simp [under]
theorem under_under (u v : List A) (S : List (List A)) :
    under u (under v S) = under (v ++ u) S := by simp [under, Function.comp_def]

theorem Step.append {d c : List (List A)} (h : Step R d c) (S : List (List A)) :
    Step R (d ++ S) (c ++ S) := by
  cases h with
  | pop T => exact .pop _
  | rule u T h => rw [List.append_assoc]; exact .rule u (T ++ S) h

theorem Step.of_append {d S c : List (List A)} {s : List A} (h : Step R d ((s :: c) ++ S)) :
    ∃ d', Step R d' (s :: c) ∧ d = d' ++ S := by
  rw [List.cons_append] at h
  cases h with
  | pop _ => exact ⟨c, .pop c, rfl⟩
  | rule u _ h => exact ⟨_, .rule u c h, (List.append_assoc _ _ _).symm⟩

theorem Leads.append {c d : List (List A)} (h : Leads R c d) (S : List (List A)) :
    Leads R (c ++ S) (d ++ S) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.append S)

theorem Leads.under {c d : List (List A)} (h : Leads R c d) {u : List A} (hu : Leads R [u] []) :
    Leads R (under u c) (under u d) := by
  induction h with
  | refl => exact .refl
  | @tail b d _ h ih =>
    refine ih.trans ?_
    cases h with
    | pop _ => exact hu.append (FoothillCopy.under u d)
    | rule v T h =>
      rw [under_append, under_under]
      exact .single (.rule (v ++ u) (FoothillCopy.under u T) h)

theorem Erasable.word (hE : Erasable R) (u : List A) : Leads R [u] [] := by
  induction u with
  | nil => exact .single (.pop [])
  | cons a u ih => exact (Leads.under (hE a) ih).trans ih

section Rank

variable [hwf : IsWellFounded (List (List A)) (Step R)]

local notation "rk" => IsWellFounded.rank (Step R)

theorem rk_le {c : List (List A)} {α : Ordinal} (h : ∀ d, Step R d c → rk d < α) : rk c ≤ α := by
  rw [IsWellFounded.rank_eq]
  exact Ordinal.iSup_le fun d => Order.succ_le_of_lt (h d.1 d.2)

theorem rk_nil : rk ([] : List (List A)) = 0 :=
  le_antisymm (rk_le fun _ hd => nomatch hd) zero_le

theorem rk_leads {c d : List (List A)} (h : Leads R c d) : rk d ≤ rk c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (IsWellFounded.rank_lt_of_rel h).le.trans ih

theorem rk_le_append (c S : List (List A)) : rk c ≤ rk (c ++ S) := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    exact rk_le fun d hd => (ih d hd).trans_lt (IsWellFounded.rank_lt_of_rel (hd.append S))

theorem rk_append_le (c S : List (List A)) : rk (c ++ S) ≤ rk S + rk c := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    cases c with
    | nil => exact le_add_right le_rfl
    | cons s c =>
      refine rk_le fun d hd => ?_
      obtain ⟨d', hd', rfl⟩ := hd.of_append
      refine (ih d' hd').trans_lt ?_
      gcongr
      exact IsWellFounded.rank_lt_of_rel hd'

/-- Copies of `u` below the words multiply the rank by at most the rank of `u`. -/
theorem rk_under_le (u : List A) (β : Ordinal) (h0 : 0 < β) (hβ : rk [u] ≤ β)
    (c : List (List A)) : rk (under u c) ≤ β * rk c := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    rcases c with _ | ⟨_ | ⟨a, v⟩, c⟩
    · rw [show under u ([] : List (List A)) = [] from rfl, rk_nil]; exact zero_le
    · have h1 : under u ([] :: c) = [u] ++ under u c := rfl
      calc rk (under u ([] :: c)) ≤ rk (under u c) + rk [u] := h1 ▸ rk_append_le _ _
        _ ≤ β * rk c + β := add_le_add (ih c (.pop c)) hβ
        _ = β * (rk c + 1) := (mul_add_one _ _).symm
        _ ≤ β * rk ([] :: c) := by
          gcongr
          exact Order.add_one_le_of_lt (IsWellFounded.rank_lt_of_rel (Step.pop c))
    · refine rk_le fun d hd => ?_
      have hd2 : Step R d ((a :: (v ++ u)) :: under u c) := hd
      cases hd2 with
      | rule _ _ h =>
        rename_i L
        have h1 : under (v ++ u) L ++ under u c = under u (under v L ++ c) := by
          rw [under_append, under_under]
        rw [h1]
        refine (ih _ (.rule v c h)).trans_lt ?_
        exact mul_lt_mul_of_pos_left (IsWellFounded.rank_lt_of_rel (Step.rule v c h)) h0

theorem rk_le_under (hE : Erasable R) (u : List A) (c : List (List A)) :
    rk c ≤ rk (under u c) := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    refine rk_le fun d hd => (ih d hd).trans_lt ?_
    cases hd with
    | pop T =>
      have h : Leads R ([u] ++ under u d) ([] ++ under u d) := (hE.word u).append _
      rcases Relation.ReflTransGen.cases_head h with h | ⟨e, h1, h2⟩
      · exact absurd (congrArg List.length h) (by simp)
      · exact (rk_leads h2).trans_lt (IsWellFounded.rank_lt_of_rel h1)
    | rule v T h =>
      rw [under_append, under_under]
      exact IsWellFounded.rank_lt_of_rel (Step.rule (v ++ u) (under u T) h)

theorem exists_word (hE : Erasable R) (m : Ordinal) (S : List (List A)) (h : ω ^ m ≤ rk S) :
    ∃ s, ω ^ m ≤ rk [s] ∧ rk [s] ≤ rk S := by
  induction S with
  | nil => rw [rk_nil] at h; exact absurd h (not_le.mpr (opow_pos _ omega0_pos))
  | cons s S ih =>
    by_cases h1 : ω ^ m ≤ rk [s]
    · exact ⟨s, h1, rk_le_append [s] S⟩
    by_cases h2 : ω ^ m ≤ rk S
    · obtain ⟨t, h3, h4⟩ := ih h2
      exact ⟨t, h3, h4.trans (rk_leads ((hE.word s).append S))⟩
    · exact absurd h (not_le.mpr ((rk_append_le [s] S).trans_lt
        (isPrincipal_add_omega0_opow m (not_le.mp h2) (not_le.mp h1))))

theorem exists_letter (hE : Erasable R) (m : Ordinal) (w : List A) (h : ω ^ ω ^ m ≤ rk [w]) :
    ∃ a, ω ^ ω ^ m ≤ rk [[a]] ∧ rk [[a]] ≤ rk [w] := by
  have h1 : (1 : Ordinal) < ω ^ ω ^ m :=
    one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
  induction w with
  | nil =>
    refine absurd h (not_le.mpr (lt_of_le_of_lt (rk_le fun d hd => ?_) h1))
    cases hd with
    | pop _ => rw [rk_nil]; exact zero_lt_one
  | cons a u ih =>
    by_cases ha : ω ^ ω ^ m ≤ rk [[a]]
    · exact ⟨a, ha, rk_le_under hE u [[a]]⟩
    by_cases hu : ω ^ ω ^ m ≤ rk [u]
    · obtain ⟨b, h3, h4⟩ := ih hu
      exact ⟨b, h3, h4.trans (rk_leads (Leads.under (hE a) (hE.word u)))⟩
    · refine absurd h (not_le.mpr ((rk_under_le u (max 1 (rk [u])) (by simp) (le_max_right _ _)
        [[a]]).trans_lt (isPrincipal_mul_omega0_opow_opow m ?_ (not_le.mp ha))))
      exact max_lt h1 (not_le.mp hu)

/-- The double exponents of the ranks of single letters have no gaps. -/
theorem no_gap (hE : Erasable R) {n m : ℕ} (hmn : m < n)
    (h : ∃ a, ω ^ ω ^ (n : Ordinal) ≤ rk [[a]]) :
    ∃ a, ω ^ ω ^ (m : Ordinal) ≤ rk [[a]] ∧ rk [[a]] < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) := by
  by_contra hc
  push Not at hc
  have hmono : ∀ {i j : ℕ}, i ≤ j → ω ^ ω ^ (i : Ordinal) ≤ ω ^ ω ^ (j : Ordinal) := fun hij =>
    opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (by exact_mod_cast hij))
  have hne : {α : Ordinal | ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) ≤ α ∧ ∃ a, rk [[a]] = α}.Nonempty := by
    obtain ⟨a, h⟩ := h
    exact ⟨_, (hmono hmn).trans h, a, rfl⟩
  obtain ⟨h1, a, h2⟩ := csInf_mem hne
  have h3 : rk [[a]] ≤ ω ^ ω ^ (m : Ordinal) := by
    refine rk_le fun d hd => ?_
    by_contra hd'
    obtain ⟨s, h4, h5⟩ := exists_word hE (ω ^ (m : Ordinal)) d (not_lt.mp hd')
    obtain ⟨b, h6, h7⟩ := exists_letter hE (m : Ordinal) s h4
    have h8 := csInf_le' (s := {α : Ordinal | ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) ≤ α ∧
      ∃ a, rk [[a]] = α}) ⟨hc b h6, b, rfl⟩
    rw [← h2] at h8
    exact absurd (IsWellFounded.rank_lt_of_rel hd) (not_lt.mpr (h8.trans (h7.trans h5)))
  rw [h2] at h3
  have h9 : ω ^ ω ^ (m : Ordinal) < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2
      (by exact_mod_cast Nat.lt_succ_self m))
  exact absurd (h1.trans h3) (not_le.mpr h9)

/-- **With copying of unread parts and `k` letters, ranks stay below `ω ^ ω ^ k`.** -/
theorem rank_lt [Finite A] (hE : Erasable R) (c : List (List A)) :
    rk c < ω ^ ω ^ ((Nat.card A : ℕ) : Ordinal) := by
  classical
  by_contra h
  obtain ⟨s, h0, -⟩ := exists_word hE _ c (not_lt.mp h)
  obtain ⟨a, h1, -⟩ := exists_letter hE _ s h0
  set N := Nat.card A with hN
  have hex : ∀ m : Fin (N + 1), ∃ x : A, ω ^ ω ^ ((m : ℕ) : Ordinal) ≤ rk [[x]] ∧
      ((m : ℕ) < N → rk [[x]] < ω ^ ω ^ (((m : ℕ) + 1 : ℕ) : Ordinal)) := by
    intro m
    rcases Nat.lt_or_ge m N with hm | hm
    · obtain ⟨b, h2, h3⟩ := no_gap hE hm ⟨a, h1⟩
      exact ⟨b, h2, fun _ => h3⟩
    · have : (m : ℕ) = N := by have := m.2; omega
      exact ⟨a, by rw [this]; exact h1, fun h => absurd h (by omega)⟩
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

end Rank

/-! ### The bound is reached -/

/-- A letter may be replaced by any words of smaller letters. -/
def Down (k : ℕ) (a : Fin k) (L : List (List (Fin k))) : Prop := ∀ w ∈ L, ∀ b ∈ w, b < a

theorem down_erasable (k : ℕ) : Erasable (Down k) := fun a =>
  .single (Step.rule (R := Down k) (L := [[]]) [] [] (by simp [Down]))

theorem down_wf (k : ℕ) : WellFounded (Step (Down k)) := by
  let r : Multiset (Fin k) → Multiset (Fin k) → Prop :=
    Relation.TransGen (Relation.CutExpand (· < ·))
  have hr : WellFounded r :=
    (WellFounded.cutExpand (r := (· < · : Fin k → Fin k → Prop)) wellFounded_lt).transGen
  let ml : List (Fin k) → Multiset (Fin k) := fun w => Multiset.ofList w
  let g : List (List (Fin k)) → Multiset (Multiset (Fin k)) := fun S =>
    Multiset.ofList (List.map ml S)
  have gc : ∀ w S, g (w :: S) = {ml w} + g S := fun w S => by
    rw [Multiset.singleton_add]; rfl
  have ga : ∀ S S', g (S ++ S') = g S + g S' := fun S S' => by
    simp only [g, List.map_append, Multiset.coe_add]
  have h : ∀ d c, Step (Down k) d c → Relation.CutExpand r (g d) (g c) := by
    intro d c h
    cases h with
    | pop S =>
      refine ⟨0, ml [], fun _ h => absurd h (by simp), ?_⟩
      rw [gc]; abel
    | @rule a L u S h =>
      refine ⟨g (under u L), ml (a :: u), ?_, ?_⟩
      · intro w hw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hw)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        refine .single ⟨ml v, a, fun b hb => h v hv b (Multiset.mem_coe.1 hb), ?_⟩
        have e1 : ml (v ++ u) = ml v + ml u := (Multiset.coe_add v u).symm
        have e2 : ml (a :: u) = {a} + ml u := by rw [Multiset.singleton_add]; rfl
        rw [e1, e2]; abel
      · rw [ga, gc]; abel
  exact Subrelation.wf (h _ _) (InvImage.wf g (WellFounded.cutExpand hr))

instance (k : ℕ) : IsWellFounded _ (Step (Down k)) := ⟨down_wf k⟩

section Lower

variable {k : ℕ}

local notation "rk" => IsWellFounded.rank (Step (Down k))

theorem down_leads (S : List (List (Fin k))) : Leads (Down k) S [] := by
  induction S with
  | nil => exact .refl
  | cons s S ih => exact (((down_erasable k).word s).append S).trans ih

theorem down_add_le (c S : List (List (Fin k))) : rk S + rk c ≤ rk (c ++ S) := by
  induction c using (down_wf k).induction with
  | _ c ih =>
    rcases eq_or_ne (rk c) 0 with h0 | h0
    · rw [h0, add_zero]
      exact rk_leads ((down_leads c).append S)
    · rw [Ordinal.add_le_iff h0]
      intro β hβ
      rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at hβ
      obtain ⟨⟨d, hd⟩, hβ⟩ := hβ
      calc _ ≤ rk S + rk d := by gcongr; exact Order.lt_succ_iff.1 hβ
        _ ≤ _ := ih d hd
        _ < _ := IsWellFounded.rank_lt_of_rel (hd.append S)

theorem down_mul_le (u : List (Fin k)) (n : ℕ) : rk [u] * n ≤ rk (List.replicate n u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact (by gcongr : _ ≤ _).trans (down_add_le [u] (List.replicate n u))

/-- Putting the `i`-th letter on top of `u` multiplies the rank by at least `ω ^ ω ^ i`. -/
theorem mul_le_rank (i : ℕ) (hi : i < k) (u : List (Fin k)) :
    rk [u] * ω ^ ω ^ (i : Ordinal) ≤ rk [⟨i, hi⟩ :: u] := by
  induction i generalizing u with
  | zero =>
    rw [Nat.cast_zero, opow_zero, opow_one, Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro β hβ
    obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
    refine (down_mul_le u n).trans (IsWellFounded.rank_lt_of_rel ?_).le
    have := Step.rule (R := Down k) (a := ⟨0, hi⟩) (L := List.replicate n []) u []
      (by intro w hw b hb; rw [List.eq_of_mem_replicate hw] at hb; simp at hb)
    simpa [under] using this
  | succ i ih =>
    have hi' : i < k := by omega
    have hpow : ∀ n : ℕ, rk [u] * ω ^ (ω ^ (i : Ordinal) * n) ≤
        rk [List.replicate n ⟨i, hi'⟩ ++ u] := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.cast_succ, mul_add_one, opow_add, ← mul_assoc]
        exact (by gcongr : _ ≤ _).trans (ih hi' (List.replicate n ⟨i, hi'⟩ ++ u))
    rw [Nat.cast_succ, opow_add_one]
    have hl : Order.IsSuccLimit (ω ^ (i : Ordinal) * ω) :=
      isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0
    rw [Ordinal.mul_le_iff_of_isSuccLimit (isSuccLimit_opow one_lt_omega0 hl)]
    intro β hβ
    obtain ⟨γ, hγ, hβ⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1 hβ
    obtain ⟨δ, hδ, hγ⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hγ
    obtain ⟨n, rfl⟩ := lt_omega0.1 hδ
    calc rk [u] * β ≤ rk [u] * ω ^ (ω ^ (i : Ordinal) * n) := by
          gcongr
          exact hβ.le.trans (opow_le_opow_right omega0_pos hγ.le)
      _ ≤ _ := hpow n
      _ ≤ _ := (IsWellFounded.rank_lt_of_rel (by
          have := Step.rule (R := Down k) (a := ⟨i + 1, hi⟩)
            (L := [List.replicate n ⟨i, hi'⟩]) u [] (by
              intro w hw b hb
              rw [List.mem_singleton.1 hw] at hb
              rw [List.eq_of_mem_replicate hb]
              exact Nat.lt_succ_self i)
          simpa [under] using this)).le

/-- The `i`-th letter has rank at least `ω ^ ω ^ i`. -/
theorem le_rank (i : ℕ) (hi : i < k) : ω ^ ω ^ (i : Ordinal) ≤ rk [[⟨i, hi⟩]] := by
  have h1 : (1 : Ordinal) ≤ rk [([] : List (Fin k))] :=
    Order.one_le_iff_pos.2 (zero_le.trans_lt (IsWellFounded.rank_lt_of_rel (Step.pop [])))
  calc _ = 1 * ω ^ ω ^ (i : Ordinal) := (one_mul _).symm
    _ ≤ rk [([] : List (Fin k))] * ω ^ ω ^ (i : Ordinal) := by gcongr
    _ ≤ _ := mul_le_rank i hi []

end Lower

end LogicUnity.FoothillCopy
