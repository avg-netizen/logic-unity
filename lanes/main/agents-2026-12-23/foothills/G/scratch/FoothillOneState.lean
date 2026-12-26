import LogicUnity.CrossRepo.RoadCrossRootFoothillCopy
import LogicUnity.CrossRepo.RoadCrossRootFoothillStates

/-!
# One state: letters that cannot be taken off do not raise the bound

`FoothillCopy.rank_lt` bounds the ranks of a terminating system with copying, one state and `k`
letters by `ω ^ ω ^ k`, if every letter can be taken off. The last hypothesis can be dropped
(`copy_rank_lt`).

With one state an unread word has one of two types: it can be left, or it is dead. A letter could
have a large rank above a dead word and another one above a live word, so there are `2 k` kinds.
But a dead word is entered once at most, its copies do not multiply (`rk_under_dead`), and so a
letter above dead words does not lead from one level `ω ^ ω ^ m` to the next (`live_level`). And if
there are dead words at all, then some letter has no rule, and one letter is lost.
-/

namespace LogicUnity.FoothillOneState

open Ordinal LogicUnity.FoothillStates

variable {A : Type*} {R : Unit → A → Unit → List (List A) → Prop}

/-- The relation with which empty words are always taken away. -/
def Top (_ _ : Unit) : Prop := True

theorem mul_lt_pow {m : Ordinal} (j : ℕ) {β γ : Ordinal} (hβ : β < (ω ^ ω ^ m) ^ (j + 1))
    (hγ : γ < ω ^ ω ^ m) : β * γ < (ω ^ ω ^ m) ^ (j + 1) := by
  induction j generalizing β with
  | zero =>
    rw [zero_add, pow_one] at hβ ⊢
    exact isPrincipal_mul_omega0_opow_opow m hβ hγ
  | succ j _ =>
    set b : Ordinal := ω ^ ω ^ m with hb
    have hb0 : 0 < b := opow_pos _ omega0_pos
    have hb1 : 1 < b := one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
    rw [pow_succ] at hβ ⊢
    have h0 : b ^ (j + 1) ≠ 0 := pow_ne_zero _ hb0.ne'
    have hq : β / b ^ (j + 1) < b := (Ordinal.lt_mul_iff_div_lt h0).1 hβ
    have h1 : β < b ^ (j + 1) * (β / b ^ (j + 1) + 1) := by
      simpa using Ordinal.lt_mul_succ_div β h0
    have h2 : (β / b ^ (j + 1) + 1) * γ < b :=
      isPrincipal_mul_omega0_opow_opow m (isPrincipal_add_omega0_opow _ hq hb1) hγ
    calc β * γ ≤ b ^ (j + 1) * (β / b ^ (j + 1) + 1) * γ := by gcongr
      _ = b ^ (j + 1) * ((β / b ^ (j + 1) + 1) * γ) := mul_assoc _ _ _
      _ < _ := mul_lt_mul_of_pos_left h2 (pos_iff_ne_zero.2 h0)

/-- A letter that counts as large: above a live word from `ω ^ ω ^ m` on, above a dead word from
the power `j + 1` of it on. -/
def Big (R : Unit → A → Unit → List (List A) → Prop) (m : Ordinal) (j : ℕ) (a : A)
    (F : Unit → Unit → Prop) : Prop :=
  WellFounded (Step R F) ∧ (F () () → ω ^ ω ^ m ≤ rk R F ((), [[a]])) ∧
    (¬ F () () → (ω ^ ω ^ m) ^ (j + 1) ≤ rk R F ((), [[a]]))

theorem exists_big {F : Unit → Unit → Prop} (hF : WellFounded (Step R F)) (m : Ordinal) (j : ℕ)
    (w : List A) (h : (ω ^ ω ^ m) ^ (j + 1) ≤ rk R F ((), [w])) :
    ∃ a u, Big R m j a (ty R F u) ∧ rk R (ty R F u) ((), [[a]]) ≤ rk R F ((), [w]) := by
  have hb1 : (1 : Ordinal) < ω ^ ω ^ m :=
    one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
  have hb2 : (1 : Ordinal) < (ω ^ ω ^ m) ^ (j + 1) := one_lt_pow₀ hb1 (by simp)
  have hadd : ∀ {β γ : Ordinal}, β < (ω ^ ω ^ m) ^ (j + 1) → γ < (ω ^ ω ^ m) ^ (j + 1) →
      β + γ < (ω ^ ω ^ m) ^ (j + 1) := by
    intro β γ h1 h2
    rw [← opow_natCast, ← opow_mul] at h1 h2 ⊢
    exact isPrincipal_add_omega0_opow _ h1 h2
  induction w with
  | nil =>
    refine absurd h (not_le.mpr (lt_of_le_of_lt (rk_le fun d hd => ?_) hb2))
    cases hd with
    | pop _ => rw [rk_nil]; exact zero_lt_one
  | cons a u ih =>
    by_cases ha : Big R m j a (ty R F u)
    · exact ⟨a, u, ha, rk_le_under hF u ((), [[a]])⟩
    by_cases hu : (∃ T, Leads R (ty R F u) ((), [[a]]) ((), [] :: T)) ∧
        (ω ^ ω ^ m) ^ (j + 1) ≤ rk R F ((), [u])
    · obtain ⟨⟨T, hT⟩, hu⟩ := hu
      obtain ⟨b, v, h2, h3⟩ := ih hu
      exact ⟨b, v, h2, h3.trans
        ((rk_le_append hF ((), [u]) (under u T)).trans (rk_leads hF hT.under))⟩
    · exfalso
      have hex : ∃ β < (ω ^ ω ^ m) ^ (j + 1), 0 < β ∧
          ∀ r T, Leads R (ty R F u) ((), [[a]]) (r, [] :: T) → rk R F (r, [u]) ≤ β := by
        by_cases hr : ∃ T, Leads R (ty R F u) ((), [[a]]) ((), [] :: T)
        · exact ⟨max 1 (rk R F ((), [u])), max_lt hb2 (not_le.1 fun h => hu ⟨hr, h⟩), by simp,
            fun _ _ _ => le_max_right _ _⟩
        · exact ⟨1, hb2, zero_lt_one, fun _ T h => absurd ⟨T, h⟩ hr⟩
      obtain ⟨β, hβ, h0, h3⟩ := hex
      refine absurd h (not_le.mpr ?_)
      by_cases hl : ty R F u () ()
      · have h4 : rk R (ty R F u) ((), [[a]]) < ω ^ ω ^ m := by
          by_contra hc
          exact ha ⟨wf_ty hF u, fun _ => not_lt.1 hc, fun h => absurd hl h⟩
        exact (rk_under_le hF u β h0 ((), [[a]]) h3).trans_lt
          (mul_lt_pow j hβ (isPrincipal_add_omega0_opow _ h4 hb1))
      · have h4 : rk R (ty R F u) ((), [[a]]) < (ω ^ ω ^ m) ^ (j + 1) := by
          by_contra hc
          exact ha ⟨wf_ty hF u, fun h => absurd h hl, fun _ => not_lt.1 hc⟩
        exact (rk_under_dead hF u (fun _ _ => hl) β ((), [[a]]) h3).trans_lt (hadd hβ h4)

/-- If a letter reaches the level `n`, then for each `m < n` some letter above live words has a
rank of level `m`. -/
theorem live_level [Finite A] {n m : ℕ} (hmn : m < n) {a : A} {F : Unit → Unit → Prop}
    (hF : WellFounded (Step R F)) (h : ω ^ ω ^ (n : Ordinal) ≤ rk R F ((), [[a]])) :
    ∃ b, ω ^ ω ^ (m : Ordinal) ≤ rk R Top ((), [[b]]) ∧
      rk R Top ((), [[b]]) < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) := by
  by_contra hc
  push Not at hc
  have hpow : ∀ j : ℕ, (ω ^ ω ^ (m : Ordinal)) ^ (j + 1) < ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) := by
    intro j
    rw [← opow_natCast, ← opow_mul, Nat.cast_succ m, opow_add_one]
    exact (opow_lt_opow_iff_right one_lt_omega0).2
      (mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos))
  have hle : ω ^ ω ^ ((m + 1 : ℕ) : Ordinal) ≤ ω ^ ω ^ (n : Ordinal) :=
    opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (by exact_mod_cast hmn))
  have hlive : ∀ F : Unit → Unit → Prop, F () () → F = Top := fun F h => by
    funext x y; exact propext ⟨fun _ => trivial, fun _ => h⟩
  have hdead : ∀ F : Unit → Unit → Prop, ¬ F () () → F = fun _ _ => False := fun F h => by
    funext x y; exact propext ⟨fun h' => h h', False.elim⟩
  -- each power is the rank of a letter above a dead word
  have key : ∀ j : ℕ, ∃ b, rk R (fun _ _ => False) ((), [[b]]) =
      (ω ^ ω ^ (m : Ordinal)) ^ (j + 1) := by
    intro j
    set B : Set Ordinal := {α | ∃ b F, Big R m j b F ∧ rk R F ((), [[b]]) = α} with hB
    have hne : B.Nonempty := by
      refine ⟨_, a, F, ⟨hF, fun _ => ?_, fun _ => ((hpow j).le.trans hle).trans h⟩, rfl⟩
      exact ((opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos
        (by exact_mod_cast Nat.le_succ m))).trans hle).trans h
    obtain ⟨b, G, hG, h2⟩ := csInf_mem hne
    have h3 : rk R G ((), [[b]]) ≤ (ω ^ ω ^ (m : Ordinal)) ^ (j + 1) := by
      refine rk_le fun d hd => ?_
      by_contra hd'
      rw [not_lt, ← opow_natCast, ← opow_mul] at hd'
      obtain ⟨r, s, h4, h5⟩ := exists_word hG.1 _ d.2 d.1 hd'
      rw [opow_mul, opow_natCast] at h4
      obtain ⟨b', u, h7, h8⟩ := exists_big hG.1 _ j s h4
      have h9 : sInf B ≤ _ := csInf_le' ⟨b', _, h7, rfl⟩
      rw [← h2] at h9
      exact absurd (rk_lt hG.1 hd) (not_lt.mpr (h9.trans (h8.trans h5)))
    by_cases hl : G () ()
    · have h4 := hG.2.1 hl
      rw [hlive G hl] at h3 h4
      exact absurd (h3.trans_lt (hpow j)) (not_lt.mpr (hc b h4))
    · have h4 := hG.2.2 hl
      rw [hdead G hl] at h3 h4
      exact ⟨b, le_antisymm h3 h4⟩
  choose f hf using key
  refine not_injective_infinite_finite f fun i j hij => ?_
  have h1 : (ω ^ ω ^ (m : Ordinal)) ^ (i + 1) = (ω ^ ω ^ (m : Ordinal)) ^ (j + 1) := by
    rw [← hf i, ← hf j, hij]
  have hb1 : (1 : Ordinal) < ω ^ ω ^ (m : Ordinal) :=
    one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
  simpa using (pow_right_injective₀ (zero_lt_one.trans hb1) hb1.ne') h1

/-- **One state, `k` letters, copying: all ranks of a terminating system are below `ω ^ ω ^ k`.**
It is not assumed that letters can be taken off. -/
theorem rank_lt [Finite A] (hE : WellFounded (Step R Top)) (c : Unit × List (List A)) :
    rk R Top c < ω ^ ω ^ ((Nat.card A : ℕ) : Ordinal) := by
  by_contra h
  obtain ⟨⟨⟩, s, h0, -⟩ := exists_word hE _ c.2 c.1 (not_lt.mp h)
  obtain ⟨⟨⟩, a, u, h1, -⟩ := exists_letter hE _ s () h0
  have hex : ∀ m : Fin (Nat.card A), _ := fun m => live_level m.2 (wf_ty hE u) h1
  choose f hf1 hf2 using hex
  have hmono : ∀ {i j : ℕ}, i ≤ j → ω ^ ω ^ (i : Ordinal) ≤ ω ^ ω ^ (j : Ordinal) := fun hij =>
    opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (by exact_mod_cast hij))
  have key : ∀ m n : Fin (Nat.card A), (m : ℕ) < n → f m ≠ f n := by
    intro m n hmn he
    have h3 := hf1 n
    rw [← he] at h3
    exact absurd ((hmono hmn).trans h3) (not_le.mpr (hf2 m))
  have hinj : Function.Injective f := by
    intro m n he
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact key m n hlt he
    · exact key n m hlt he.symm
  have hsurj : Function.Surjective f := by
    cases nonempty_fintype A
    exact ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simp [Nat.card_eq_fintype_card]⟩).2
  -- so every letter has a rule, and every word can be left
  have hrule : ∀ b : A, ∃ L, R () b () L := by
    intro b
    obtain ⟨m, rfl⟩ := hsurj b
    by_contra hno
    have h2 : rk R Top ((), [[f m]]) ≤ 0 := rk_le fun d hd => by
      cases hd with
      | rule _ _ hr => exact absurd ⟨_, hr⟩ hno
    exact absurd ((hf1 m).trans h2) (not_le.mpr (opow_pos _ omega0_pos))
  have hlive : ∀ c : Unit × List (List A), Leads R Top c ((), []) := by
    intro c
    induction c using hE.induction with
    | _ c ih =>
      rcases c with ⟨⟨⟩, _ | ⟨_ | ⟨b, v⟩, T⟩⟩
      · exact .refl
      · exact .head (Step.pop (r := ()) T trivial) (ih _ (.pop T trivial))
      · obtain ⟨L, hL⟩ := hrule b
        exact .head (Step.rule v T hL) (ih _ (.rule v T hL))
  have hty : ty R Top u = Top := by
    funext x y; exact propext ⟨fun _ => trivial, fun _ => hlive _⟩
  rw [hty] at h1
  obtain ⟨m, rfl⟩ := hsurj a
  exact absurd ((hmono m.2).trans h1) (not_le.mpr (hf2 m))

/-- **`FoothillCopy.rank_lt` without the hypothesis that letters can be taken off.** -/
theorem copy_rank_lt [Finite A] {R : A → List (List A) → Prop}
    [hwf : IsWellFounded (List (List A)) (FoothillCopy.Step R)] (c : List (List A)) :
    IsWellFounded.rank (FoothillCopy.Step R) c < ω ^ ω ^ ((Nat.card A : ℕ) : Ordinal) := by
  set R' : Unit → A → Unit → List (List A) → Prop := fun _ a _ L => R a L with hR'
  have h1 : ∀ d c, Step R' Top d c → FoothillCopy.Step R d.2 c.2 := by
    intro d c h
    cases h with
    | pop S _ => exact .pop _
    | rule u _ h => exact .rule u _ h
  have h2 : ∀ d c, FoothillCopy.Step R d c → Step R' Top ((), d) ((), c) := by
    intro d c h
    cases h with
    | pop => exact .pop _ trivial
    | rule u S h => exact .rule (R := R') (p := ()) (r := ()) u S h
  have hE : WellFounded (Step R' Top) :=
    Subrelation.wf (h1 _ _) (InvImage.wf Prod.snd hwf.wf)
  refine lt_of_le_of_lt ?_ (rank_lt hE ((), c))
  induction c using hwf.wf.induction with
  | _ c ih =>
    exact FoothillCopy.rk_le fun d hd => (ih d hd).trans_lt (rk_lt hE (h2 d c hd))

end LogicUnity.FoothillOneState

