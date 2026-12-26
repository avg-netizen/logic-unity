import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic

/-!
# Foothills B: copying by comparing letters

Words over a well-ordered set of letters, changed at the end only. The last letter `a` falls away if it is the least one; otherwise
a smaller letter `b` takes its place, and an end part `t` is copied with it, `n` free. The place where `t` begins may depend on the
word in any way, as long as `t` takes in all the last letters `≥ a` and contains only letters above `b` (`Rule`).

* `Rule.wf`, `Rule.rank_eq`: all these rules end, and all give the same ranks: the value `O` of the word. `O` is given by
  `O (u 0 y) = O u + 1 + O y` and `O (l + w) = E l (O w)`, where `l + w` is `w` with all letters raised by `l`. This is the known order
  of worms with ordinal letters (Beklemishev; Fernández-Duque and Joosten, arXiv 1212.3468); `E` is their hyperexponential.
* `E_add`, `E_one`, `E_veblen`: `E (l+m) = E l ∘ E m`, `E 1 x = ω^x`, `E (ω^d) (1+x) = φ_d(x)`. So names for the letters give names
  for the ranks.
* `Rule.height`, `height_pow`, `height_gamma`: letters of type `l` give ranks exactly up to `E l 1`; for `l = ω^d` this is `φ_d(0)`,
  and for `l = Γ₀` it is `Γ₀` again.
-/

namespace LogicUnity.CrossRepo.RoadFootLetters
open Ordinal Order

abbrev Wd := List Ordinal.{0}
def cp (v : Wd) (n : ℕ) : Wd := (List.replicate n v).flatten
theorem cp_succ' (v n) : cp v (n + 1) = v ++ cp v n := by simp [cp, List.replicate_succ]
theorem cp_succ (v n) : cp v (n + 1) = cp v n ++ v := by simp [cp, List.replicate_succ']
theorem cp_map (f : Ordinal.{0} → Ordinal.{0}) (v n) : (cp v n).map f = cp (v.map f) n := by simp [cp, List.map_flatten]

/-- `E l x`: the least value above all `E b ((E (l-b) y + 1)·n)` with `b < l`, `y < x`. -/
noncomputable def E (l x : Ordinal.{0}) : Ordinal.{0} :=
  if l = 0 then x else sInf {z | ∀ b, ∀ _ : b < l, ∀ y, ∀ _ : y < x, ∀ n : ℕ, E b ((E (l - b) y + 1) * n) < z}
termination_by (l, x)
decreasing_by
  · rcases (Ordinal.sub_le_self l b).lt_or_eq with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ (by assumption)
  · exact Prod.Lex.left _ _ (by assumption)

theorem E_zero (x) : E 0 x = x := by rw [E]; simp
theorem E_ne (l x : Ordinal.{0}) : {z | ∀ b, ∀ _ : b < l, ∀ y, ∀ _ : y < x, ∀ n : ℕ, E b ((E (l - b) y + 1) * n) < z}.Nonempty := by
  let f : (Set.Iio l × Set.Iio x × ℕ) → Ordinal.{0} := fun p => E p.1.1 ((E (l - p.1.1) p.2.1.1 + 1) * p.2.2)
  obtain ⟨c, hc⟩ := Ordinal.bddAbove_of_small (s := Set.range f)
  exact ⟨succ c, fun b hb y hy n => lt_succ_of_le (hc ⟨(⟨b, hb⟩, ⟨y, hy⟩, n), rfl⟩)⟩
theorem E_lt {l b x y : Ordinal.{0}} (hb : b < l) (hy : y < x) (n : ℕ) : E b ((E (l - b) y + 1) * n) < E l x := by
  conv_rhs => rw [E]
  rw [if_neg (ne_of_gt (lt_of_le_of_lt (zero_le) hb))]
  exact csInf_mem (E_ne l x) b hb y hy n
theorem E_le {l x z : Ordinal.{0}} (hl : 0 < l) (h : ∀ b < l, ∀ y < x, ∀ n : ℕ, E b ((E (l - b) y + 1) * n) < z) : E l x ≤ z := by
  rw [E, if_neg hl.ne']
  exact csInf_le' fun b hb y hy n => h b hb y hy n
theorem E_mono (l) : StrictMono (E l) := by
  intro y x h
  rcases eq_or_ne l 0 with rfl | hl
  · simpa [E_zero] using h
  · have := E_lt (pos_iff_ne_zero.2 hl) h 1
    rw [E_zero, Ordinal.sub_zero] at this
    exact (lt_add_one _).trans (by simpa using this)

/-- The value of a word, as a relation: the least letter splits it, and raising all letters by `l` is `E l`. -/
inductive O : Wd → Ordinal.{0} → Prop
  | nil : O [] 0
  | cut {u y a b} : O u a → O y b → O (u ++ 0 :: y) (a + 1 + b)
  | up (l) {w x} : O w x → O (w.map (l + ·)) (E l x)

theorem lower (l : Ordinal.{0}) (w : Wd) (h : ∀ a ∈ w, l ≤ a) : ∃ v : Wd, w = v.map (l + ·) :=
  ⟨w.map (· - l), by
    rw [List.map_map]; symm
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun a ha => by simpa using Ordinal.add_sub_cancel_of_le (h a ha)⟩

theorem E_nil (l) : E l 0 = 0 := by
  rcases eq_or_ne l 0 with rfl | h
  · exact E_zero 0
  · exact nonpos_iff_eq_zero.1 (le_of_forall_gt fun z hz =>
      lt_of_le_of_lt (E_le (z := 0) (pos_iff_ne_zero.2 h) fun b _ y hy => absurd hy not_lt_zero) hz)
theorem O_nil {w x} (H : O w x) : w = [] → x = 0 := by
  induction H with
  | nil => intro _; rfl
  | cut => intro h; simp at h
  | up l _ ih => intro h; rw [ih (by simpa using h), E_nil]

theorem O_total (w : Wd) : ∃ x, O w x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    have z : ∀ v : Wd, v.length = n → 0 ∈ v → ∃ x, O v x := by
      intro v hv h0
      obtain ⟨p, q, rfl⟩ := List.append_of_mem h0
      simp only [List.length_append, List.length_cons] at hv
      obtain ⟨a, ha⟩ := ih p.length (by omega) p rfl
      obtain ⟨b, hb⟩ := ih q.length (by omega) q rfl
      exact ⟨_, .cut ha hb⟩
    by_cases w0 : w = []
    · subst w0; exact ⟨0, .nil⟩
    obtain ⟨m, hm, mm⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{0})) {a | a ∈ w} (List.exists_mem_of_ne_nil w w0)
    obtain ⟨v, rfl⟩ := lower m w fun a ha => not_lt.1 (mm a ha)
    obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
    have : c = 0 := by simpa using e
    subst this
    obtain ⟨x, hx⟩ := z v (by simpa using hn) hc
    exact ⟨_, .up m hx⟩

/-- Free rule: the last letter falls away, or it is replaced by a smaller `b`, and any end part `t` with letters above `b` is
copied with it. -/
inductive L : Wd → Wd → Prop
  | del (u a) : L u (u ++ [a])
  | cp (h t a b) (n : ℕ) : b < a → (∀ x ∈ t, b < x) → L (h ++ cp (t ++ [b]) (n + 1)) (h ++ t ++ [a])

theorem O_suffix {w x} (H : O w x) : ∀ h t, w = h ++ t → ∃ y ≤ x, O t y := by
  induction H with
  | nil => intro h t e; obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact ⟨0, le_rfl, .nil⟩
  | @cut u y a b hu hy iu iy =>
    intro h t e
    rcases List.append_eq_append_iff.1 e with ⟨c, e1, e2⟩ | ⟨c, e1, e2⟩
    · cases c with
      | nil =>
        have : t = 0 :: y := by simpa using e2.symm
        subst this; exact ⟨0 + 1 + b, by gcongr; exact zero_le, .cut .nil hy⟩
      | cons d c =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨y', h1, h2⟩ := iy c t e2.2
        exact ⟨y', h1.trans le_add_self, h2⟩
    · obtain ⟨a', h1, h2⟩ := iu h c e1
      subst e2
      exact ⟨_, by gcongr, .cut h2 hy⟩
  | @up l w x _ ih =>
    intro h t e
    obtain ⟨h', t', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨y, h1, h2⟩ := ih h' t' rfl
    exact ⟨_, (E_mono l).monotone h1, .up l h2⟩

theorem O_cp {t : Wd} {y e : Ordinal.{0}} (h : O t y) (le : y ≤ e) (n : ℕ) : ∃ v ≤ (e + 1) * n, O (cp (t ++ [0]) n) v := by
  induction n with
  | zero => exact ⟨0, by simp, .nil⟩
  | succ n ih =>
    obtain ⟨v, h1, h2⟩ := ih
    refine ⟨y + 1 + v, ?_, ?_⟩
    · have : ((n + 1 : ℕ) : Ordinal.{0}) = 1 + n := by rw [add_comm n 1]; push_cast; rfl
      rw [this, mul_add, mul_one]; gcongr
    · have : cp (t ++ [0]) (n + 1) = t ++ 0 :: cp (t ++ [0]) n := by rw [cp_succ']; simp
      rw [this]; exact .cut h h2

/-- **Each step makes the value smaller.** -/
theorem O_down {w x} (H : O w x) : ∀ y, L y w → ∃ z < x, O y z := by
  induction H with
  | nil => intro y h; cases h' : ([] : Wd) <;> generalize e : ([] : Wd) = w at h <;> cases h <;> simp at e
  | @cut u y a b hu hy iu iy =>
    intro w' h
    rcases List.eq_nil_or_concat y with rfl | ⟨y', c, rfl⟩
    · generalize e : u ++ [0] = w at h
      cases h with
      | del u' a' =>
        obtain ⟨rfl, -⟩ := List.append_inj' e rfl
        exact ⟨a, lt_of_lt_of_le (lt_add_one a) le_self_add, hu⟩
      | cp h t a' b' n hb ht =>
        obtain ⟨-, e2⟩ := List.append_inj' e rfl
        simp only [List.cons.injEq, and_true] at e2
        subst e2; exact absurd hb not_lt_zero
    · rw [List.concat_eq_append] at *
      generalize e : u ++ 0 :: (y' ++ [c]) = w at h
      have e' : (u ++ 0 :: y') ++ [c] = w := by rw [← e]; simp
      cases h with
      | del u' a' =>
        obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
        obtain ⟨z, h1, h2⟩ := iy y' (.del _ _)
        exact ⟨a + 1 + z, by gcongr, .cut hu h2⟩
      | cp h t a' b' n hb ht =>
        obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
        simp only [List.cons.injEq, and_true] at e2
        subst e2
        have : ∃ h', y' = h' ++ t ∧ h = u ++ 0 :: h' := by
          rcases List.append_eq_append_iff.1 e1 with ⟨d, d1, d2⟩ | ⟨d, d1, d2⟩
          · cases d with
            | nil =>
              simp at d2; subst d2
              exact absurd (ht 0 (by simp)) not_lt_zero
            | cons d0 d =>
              simp only [List.cons_append, List.cons.injEq] at d2
              exact ⟨d, d2.2, by rw [d1, ← d2.1]⟩
          · subst d2; exact absurd (ht 0 (by simp)) not_lt_zero
        obtain ⟨h', rfl, rfl⟩ := this
        obtain ⟨z, h1, h2⟩ := iy _ (.cp h' t c b' n hb ht)
        exact ⟨a + 1 + z, by gcongr, by simpa using O.cut hu h2⟩
  | @up l w x hw ih =>
    intro w' h
    generalize e : w.map (l + ·) = W at h
    cases h with
    | del u a =>
      obtain ⟨u1, a1, rfl, rfl, e2⟩ := List.map_eq_append_iff.1 e
      obtain ⟨a0, rfl⟩ : ∃ a0, a1 = [a0] := by
        cases a1 with
        | nil => simp at e2
        | cons a0 r => simp at e2; exact ⟨a0, by rw [e2.2]⟩
      obtain ⟨z, h1, h2⟩ := ih _ (.del u1 a0)
      exact ⟨_, E_mono l h1, .up l h2⟩
    | cp h t a b n hb ht =>
      obtain ⟨u1, a1, rfl, e1, e2⟩ := List.map_eq_append_iff.1 e
      obtain ⟨h1, t1, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e1
      obtain ⟨a0, rfl, rfl⟩ : ∃ a0, a1 = [a0] ∧ a = l + a0 := by
        cases a1 with
        | nil => simp at e2
        | cons a0 r => simp at e2; exact ⟨a0, by rw [e2.2], e2.1.symm⟩
      rcases lt_or_ge b l with bl | bl
      · obtain ⟨y, y1, y2⟩ := ih _ (.del (h1 ++ t1) a0)
        obtain ⟨y', y3, y4⟩ := O_suffix y2 h1 t1 rfl
        obtain ⟨v, v1, v2⟩ := O_cp (O.up (l - b) y4) ((E_mono (l - b)).monotone y3) n
        have key := O.up b (O.cut (O.up (l - b) y2) v2)
        refine ⟨E b (E (l - b) y + 1 + v), ?_, ?_⟩
        rotate_left
        · convert key using 1
          have lb : ∀ s : Wd, (s.map (l - b + ·)).map (b + ·) = s.map (l + ·) := fun s => by
            rw [List.map_map]; refine List.map_congr_left fun q _ => ?_
            simp [← add_assoc, Ordinal.add_sub_cancel_of_le bl.le]
          rw [cp_succ']
          simp [cp_map, lb]
        · refine lt_of_le_of_lt ((E_mono b).monotone ?_) (E_lt bl y1 (n + 1))
          have : ((n + 1 : ℕ) : Ordinal.{0}) = 1 + n := by rw [add_comm n 1]; push_cast; rfl
          rw [this, mul_add, mul_one]; gcongr
      · obtain ⟨b', rfl⟩ := exists_add_of_le bl
        obtain ⟨z, z1, z2⟩ := ih _ (.cp h1 t1 a0 b' n ((add_lt_add_iff_left l).1 hb)
          fun q hq => (add_lt_add_iff_left l).1 (ht _ (List.mem_map_of_mem hq)))
        refine ⟨_, E_mono l z1, ?_⟩
        convert O.up l z2 using 1
        simp [cp_map]

theorem L_wf : WellFounded L := by
  have : ∀ x : Ordinal.{0}, ∀ w, O w x → Acc L w := by
    intro x; induction x using WellFoundedLT.induction with
    | _ x ih => intro w h; exact ⟨w, fun y hy => by obtain ⟨z, z1, z2⟩ := O_down h y hy; exact ih z z1 y z2⟩
  exact ⟨fun w => by obtain ⟨x, h⟩ := O_total w; exact this x w h⟩

theorem O_lt_of_ne {w x} (H : O w x) (h : w ≠ []) : 0 < x := by
  obtain ⟨u, a, rfl⟩ : ∃ u a, w = u ++ [a] := ⟨w.dropLast, w.getLast h, (List.dropLast_append_getLast h).symm⟩
  obtain ⟨z, h1, -⟩ := O_down H u (.del u a)
  exact lt_of_le_of_lt zero_le h1

theorem snoc (w : Wd) (h : w ≠ []) : ∃ u a, w = u ++ [a] := ⟨w.dropLast, w.getLast h, (List.dropLast_append_getLast h).symm⟩

theorem lt_E {l x y : Ordinal.{0}} (hl : 0 < l) (h : y < E l x) :
    ∃ b < l, ∃ z < x, ∃ n : ℕ, y ≤ E b ((E (l - b) z + 1) * n) := by
  by_contra q; push Not at q
  exact absurd h (not_lt.2 (E_le hl q))

/-- After a last letter above 0 the value is a limit. -/
theorem O_lim {w x} (H : O w x) : ∀ u a, w = u ++ [a] → 0 < a → ∀ y < x, y + 1 < x := by
  induction H with
  | nil => intro u a e; simp at e
  | @cut u y a b hu hy iu iy =>
    intro u' c e hc z hz
    rcases eq_or_ne y [] with rfl | y0
    · obtain ⟨-, e2⟩ := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at e2
      subst e2; exact absurd hc (lt_irrefl _)
    · obtain ⟨y', d, rfl⟩ := snoc y y0
      have e' : (u ++ 0 :: y') ++ [d] = u' ++ [c] := by rw [← e]; simp
      obtain ⟨-, e2⟩ := List.append_inj' e' rfl
      simp only [List.cons.injEq, and_true] at e2
      subst e2
      have b0 := O_lt_of_ne hy (by simp)
      have b1 : 1 < b := by simpa using iy y' d rfl hc 0 b0
      rcases lt_or_ge z (a + 1) with q | q
      · calc z + 1 ≤ a + 1 := add_one_le_of_lt q
          _ < a + 1 + b := lt_add_of_pos_right _ b0
      · obtain ⟨k, rfl⟩ := exists_add_of_le q
        rw [add_assoc]
        exact (add_lt_add_iff_left _).2 (iy y' d rfl hc k ((add_lt_add_iff_left _).1 hz))
  | @up l w x hw ih =>
    intro u a e ha z hz
    rcases eq_or_ne l 0 with rfl | l0
    · rw [E_zero] at *
      exact ih u a (by simpa using e) ha z hz
    · obtain ⟨b, hb, y, hy, n, h⟩ := lt_E (pos_iff_ne_zero.2 l0) hz
      refine lt_of_le_of_lt (add_one_le_of_lt (lt_of_le_of_lt h ?_)) (E_lt hb hy (n + 1))
      refine E_mono b ?_
      push_cast; rw [mul_add, mul_one]
      exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_add_self)

/-- **The values of the calls come arbitrarily near**, wherever the copied part begins, as long as it takes in the last letters
`≥ a` and stays above `b`. -/
theorem O_cof {w x} (H : O w x) : ∀ u a, w = u ++ [a] → ∀ y < x, (∃ z, y ≤ z ∧ O u z) ∨
    ∃ b < a, ∃ n : ℕ, ∀ h t, u = h ++ t → (∀ c ∈ t, b < c) → (∀ k c, h = k ++ [c] → c < a) →
      ∃ z, y ≤ z ∧ O (h ++ cp (t ++ [b]) (n + 1)) z := by
  induction H with
  | nil => intro u a e; simp at e
  | @cut u y a b hu hy iu iy =>
    intro u' c e z hz
    rcases eq_or_ne y [] with rfl | y0
    · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
      have b0 : b = 0 := by
        by_contra q
        have := IsWellFounded.wf (r := ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
        generalize e' : ([] : Wd) = v at hy
        exact q (O_nil hy e'.symm)
      subst b0
      left; exact ⟨a, le_of_lt_add_one (by simpa using hz), hu⟩
    · obtain ⟨y', d, rfl⟩ := snoc y y0
      have e' : (u ++ 0 :: y') ++ [d] = u' ++ [c] := by rw [← e]; simp
      obtain ⟨rfl, e2⟩ := List.append_inj' e' rfl
      simp only [List.cons.injEq, and_true] at e2
      subst e2
      have b0 := O_lt_of_ne hy (by simp)
      obtain ⟨k, hk, zk⟩ : ∃ k < b, z ≤ a + 1 + k := by
        rcases lt_or_ge z (a + 1) with q | q
        · exact ⟨0, b0, by simpa using q.le⟩
        · obtain ⟨k, rfl⟩ := exists_add_of_le q
          exact ⟨k, (add_lt_add_iff_left _).1 hz, le_rfl⟩
      rcases iy y' d rfl k hk with ⟨v, v1, v2⟩ | ⟨g, hg, n, H⟩
      · left; exact ⟨a + 1 + v, zk.trans (by gcongr), .cut hu v2⟩
      · right; refine ⟨g, hg, n, fun h t e1 ht hh => ?_⟩
        have : ∃ h', y' = h' ++ t ∧ h = u ++ 0 :: h' := by
          rcases List.append_eq_append_iff.1 e1 with ⟨d, d1, d2⟩ | ⟨d, d1, d2⟩
          · cases d with
            | nil => simp at d2; subst d2; exact absurd (ht 0 (by simp)) not_lt_zero
            | cons d0 d =>
              simp only [List.cons_append, List.cons.injEq] at d2
              exact ⟨d, d2.2, by rw [d1, ← d2.1]⟩
          · subst d2; exact absurd (ht 0 (by simp)) not_lt_zero
        obtain ⟨h', rfl, rfl⟩ := this
        obtain ⟨v, v1, v2⟩ := H h' t rfl ht fun k c e => hh (u ++ 0 :: k) c (by rw [e]; simp)
        exact ⟨a + 1 + v, zk.trans (by gcongr), by simpa using O.cut hu v2⟩
  | @up l w x hw ih =>
    intro u a e y hy
    obtain ⟨u1, a1, rfl, rfl, e2⟩ := List.map_eq_append_iff.1 e
    obtain ⟨a0, rfl, rfl⟩ : ∃ a0, a1 = [a0] ∧ a = l + a0 := by
      cases a1 with
      | nil => simp at e2
      | cons a0 r => simp at e2; exact ⟨a0, by rw [e2.2], e2.1.symm⟩
    -- it is enough to come near for the word below
    have back : ∀ y', y ≤ E l y' → y' < x → (∃ z, y ≤ z ∧ O (u1.map (l + ·)) z) ∨
        ∃ b < l + a0, ∃ n : ℕ, ∀ h t, u1.map (l + ·) = h ++ t → (∀ c ∈ t, b < c) → (∀ k c, h = k ++ [c] → c < l + a0) →
        ∃ z, y ≤ z ∧ O (h ++ cp (t ++ [b]) (n + 1)) z := by
      intro y' h1 h2
      rcases ih u1 a0 rfl y' h2 with ⟨v, v1, v2⟩ | ⟨g, hg, n, H⟩
      · left; exact ⟨_, h1.trans ((E_mono l).monotone v1), .up l v2⟩
      · right; refine ⟨l + g, by gcongr, n, fun h t e1 ht hh => ?_⟩
        obtain ⟨h1', t1, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e1
        obtain ⟨v, v1, v2⟩ := H h1' t1 rfl (fun c hc => (add_lt_add_iff_left l).1 (ht _ (List.mem_map_of_mem hc)))
          fun k c e => (add_lt_add_iff_left l).1 (hh (k.map (l + ·)) (l + c) (by rw [e]; simp))
        refine ⟨_, h1.trans ((E_mono l).monotone v1), ?_⟩
        convert O.up l v2 using 1
        simp [cp_map]
    rcases eq_or_ne l 0 with rfl | l0
    · exact back y (by rw [E_zero]) (by simpa [E_zero] using hy)
    obtain ⟨b, hb, y', hy', n, h⟩ := lt_E (pos_iff_ne_zero.2 l0) hy
    rcases eq_or_ne a0 0 with rfl | a00
    · right; refine ⟨b, by simpa using hb, n, fun h' t e1 ht hh => ?_⟩
      have : h' = [] := by
        by_contra q
        obtain ⟨k, c, rfl⟩ := snoc h' q
        have c1 := hh k c rfl
        have : c ∈ u1.map (l + ·) := by rw [e1]; simp
        obtain ⟨c0, -, rfl⟩ := List.mem_map.1 this
        exact absurd c1 (not_lt.2 (by simp))
      subst this
      simp only [List.nil_append] at e1 ⊢
      subst e1
      obtain ⟨v, v1, v2⟩ : ∃ v ≥ y', O u1 v := by
        rcases ih u1 0 rfl y' hy' with ⟨v, v1, v2⟩ | ⟨g, hg, _⟩
        · exact ⟨v, v1, v2⟩
        · exact absurd hg not_lt_zero
      have cpv : ∀ m : ℕ, O (cp (u1.map (l - b + ·) ++ [0]) m) ((E (l - b) v + 1) * m) := by
        intro m; induction m with
        | zero => simpa [cp] using O.nil
        | succ m im =>
          have : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + m := by rw [add_comm m 1]; push_cast; rfl
          rw [this, mul_add, mul_one, cp_succ']
          simpa using O.cut (O.up (l - b) v2) im
      refine ⟨E b ((E (l - b) v + 1) * (n + 1 : ℕ)), h.trans ((E_mono b).monotone ?_), ?_⟩
      · have := (E_mono (l - b)).monotone v1
        gcongr; simp
      · convert O.up b (cpv (n + 1)) using 1
        have lb : ∀ s : Wd, (s.map (l - b + ·)).map (b + ·) = s.map (l + ·) := fun s => by
          rw [List.map_map]; refine List.map_congr_left fun q _ => ?_
          simp [← add_assoc, Ordinal.add_sub_cancel_of_le hb.le]
        rw [cp_map, List.map_append, lb]; simp
    · refine back (y' + 1) (h.trans (E_lt hb (lt_add_one y') n).le) ?_
      exact O_lim hw u1 a0 rfl (pos_iff_ne_zero.2 a00) y' hy'


theorem split {A : Type*} [LinearOrder A] (u : List A) (a : A) :
    ∃ h t, u = h ++ t ∧ (∀ c ∈ t, a ≤ c) ∧ ∀ k c, h = k ++ [c] → c < a := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | append_singleton u d ih =>
    rcases lt_or_ge d a with q | q
    · exact ⟨u ++ [d], [], by simp, by simp, fun k c e => by
        obtain ⟨-, e2⟩ := List.append_inj' e rfl
        simp only [List.cons.injEq, and_true] at e2
        exact e2 ▸ q⟩
    · obtain ⟨h, t, rfl, h1, h2⟩ := ih
      exact ⟨h, t ++ [d], by simp, by simpa [or_imp, forall_and] using ⟨h1, q⟩, h2⟩

/-- Every value below that of `w` is reached or passed by one step from `w`. -/
theorem O_step {w x y} (H : O w x) (h : y < x) : ∃ v z, L v w ∧ y ≤ z ∧ O v z := by
  rcases eq_or_ne w [] with rfl | w0
  · rw [O_nil H rfl] at h; exact absurd h not_lt_zero
  obtain ⟨u, a, rfl⟩ := snoc w w0
  rcases O_cof H u a rfl y h with ⟨z, z1, z2⟩ | ⟨b, hb, n, K⟩
  · exact ⟨u, z, .del u a, z1, z2⟩
  · obtain ⟨g, t, rfl, e1, e2⟩ := split u a
    obtain ⟨z, z1, z2⟩ := K g t rfl (fun c hc => hb.trans_le (e1 c hc)) e2
    exact ⟨_, z, .cp g t a b n hb fun c hc => hb.trans_le (e1 c hc), z1, z2⟩

theorem O_le : ∀ x' x w, O w x → O w x' → x ≤ x' := by
  intro x'
  induction x' using WellFoundedLT.induction with
  | _ x' ih =>
    intro x w h h'
    refine le_of_forall_lt fun y hy => ?_
    obtain ⟨v, z, h1, h2, h3⟩ := O_step h hy
    obtain ⟨z', h4, h5⟩ := O_down h' v h1
    exact h2.trans_lt ((ih z' h4 z v h3 h5).trans_lt h4)
theorem O_unique {w x x'} (h : O w x) (h' : O w x') : x = x' := le_antisymm (O_le _ _ _ h h') (O_le _ _ _ h' h)

theorem O_prefix (p q : Wd) {x z} (h : O p z) (h' : O (p ++ q) x) : z ≤ x := by
  induction q using List.reverseRecOn generalizing x with
  | nil => rw [List.append_nil] at h'; exact (O_unique h h').le
  | append_singleton q a ih =>
    rw [← List.append_assoc] at h'
    obtain ⟨v, h1, h2⟩ := O_down h' _ (.del _ a)
    exact (ih h2).trans h1.le

/-- A greater new letter with any number of copies, or the same letter with more copies, gives no smaller value. -/
theorem O_later {h t : Wd} {b b' : Ordinal.{0}} {n n' : ℕ} (hb : b < b' ∨ b = b' ∧ n ≤ n') (ht : ∀ c ∈ t, b' < c) {z x}
    (hz : O (h ++ cp (t ++ [b]) (n + 1)) z) (hx : O (h ++ cp (t ++ [b']) (n' + 1)) x) : z ≤ x := by
  rcases hb with hb | ⟨rfl, hn⟩
  · obtain ⟨v, hv⟩ := O_total (h ++ t ++ [b'])
    obtain ⟨z', h1, h2⟩ := O_down hv _ (.cp h t b' b n hb fun c hc => hb.trans (ht c hc))
    rw [← O_unique hz h2] at h1
    exact h1.le.trans (O_prefix _ (cp (t ++ [b']) n') hv (by rw [cp_succ'] at hx; simpa using hx))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : ∀ v : Wd, cp v (n + k + 1) = cp v (n + 1) ++ cp v k := fun v => by
      rw [show n + k + 1 = (n + 1) + k by omega]; simp only [cp, List.replicate_add, List.flatten_append]
    exact O_prefix _ (cp (t ++ [b]) k) hz (by rw [e] at hx; simpa using hx)

theorem O_one (l) : O [l] (E l 1) := by simpa using O.up l (O.cut .nil .nil)
theorem E_one_mono : StrictMono (E · 1) := fun b l h => by simpa [E_nil] using E_lt h zero_lt_one 1
theorem O_onto (x) : ∃ w, O w x := by
  have : ∀ z w, O w z → ∀ y ≤ z, ∃ v, O v y := by
    intro z; induction z using WellFoundedLT.induction with
    | _ z ih =>
      intro w h y hy
      rcases hy.eq_or_lt with rfl | hy
      · exact ⟨w, h⟩
      · obtain ⟨v, z', h1, h2, h3⟩ := O_step h hy
        obtain ⟨z'', h4, h5⟩ := O_down h v h1
        rw [← O_unique h3 h5] at h4
        exact ih z' h4 v h3 y h2
  exact this _ _ (O_one x) x E_one_mono.le_apply

/-- Raising by `m` and then by `l` is raising by `l + m`. -/
theorem E_add (l m x) : E (l + m) x = E l (E m x) := by
  obtain ⟨w, h⟩ := O_onto x
  refine O_unique (.up (l + m) h) ?_
  convert O.up l (.up m h) using 1
  simp [add_assoc]

/-! ### Rules over a well-ordered set of letters -/
section
variable {A : Type} [LinearOrder A] [WellFoundedLT A]
/-- The place of a letter. -/
noncomputable def pl (a : A) : Ordinal.{0} := Ordinal.typein (α := A) (· < ·) a
theorem pl_lt {a b : A} : pl a < pl b ↔ a < b := Ordinal.typein_lt_typein _
theorem pl_onto {b : Ordinal.{0}} {a : A} (h : b < pl a) : ∃ c : A, pl c = b :=
  Ordinal.typein_surj _ (h.trans (Ordinal.typein_lt_type _ a))
def cpA (v : List A) (n : ℕ) : List A := (List.replicate n v).flatten
theorem cpA_map (v : List A) (n) : (cpA v n).map pl = cp (v.map pl) n := by simp [cp, cpA, List.map_flatten]

/-- A rule of the kind in question: the last letter `a` falls away, or a smaller letter `b` takes its place and an end part `t` is
copied with it. Where `t` begins may depend on the word in any way, as long as `t` takes in all the last letters `≥ a` and contains
only letters above `b`. Not all `b` and all numbers of copies have to be there, only arbitrarily late ones. So at a letter `c+1`
it is enough to have `b = c` and all numbers of copies, at a limit letter enough to have a sequence of `b`, with one copy. -/
structure Rule (R : List A → List A → Prop) : Prop where
  sub : ∀ y w, R y w → (∃ a, w = y ++ [a]) ∨
    ∃ h t a b, ∃ n : ℕ, b < a ∧ (∀ c ∈ t, b < c) ∧ w = h ++ t ++ [a] ∧ y = h ++ cpA (t ++ [b]) (n + 1)
  del : ∀ u a, (∀ b, a ≤ b) → R u (u ++ [a])
  cop : ∀ u a b, b < a → ∀ n : ℕ, ∃ b' n', b' < a ∧ (b < b' ∨ b = b' ∧ n ≤ n') ∧ ∃ h t, u = h ++ t ∧ (∀ c ∈ t, b' < c) ∧
    (∀ k c, h = k ++ [c] → c < a) ∧ R (h ++ cpA (t ++ [b']) (n' + 1)) (u ++ [a])

variable {R : List A → List A → Prop}
theorem Rule.toL (r : Rule R) {y w} (h : R y w) : L (y.map pl) (w.map pl) := by
  rcases r.sub y w h with ⟨a, rfl⟩ | ⟨g, t, a, b, n, h1, h2, rfl, rfl⟩
  · simpa using L.del (y.map pl) (pl a)
  · have := L.cp (g.map pl) (t.map pl) (pl a) (pl b) n (pl_lt.2 h1) (by simpa [pl_lt] using h2)
    simpa [cpA_map] using this

theorem Rule.wf (r : Rule R) : WellFounded R := Subrelation.wf (fun h => r.toL h) (InvImage.wf (List.map pl) L_wf)

/-- **All these rules end, and all give the same ranks**: the value `O` of the word. -/
theorem Rule.rank_eq (r : Rule R) [I : IsWellFounded (List A) R] {w x} (h : O (w.map pl) x) : IsWellFounded.rank R w = x := by
  induction w using I.wf.induction generalizing x with
  | _ w ih =>
    apply le_antisymm
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le fun ⟨y, hy⟩ => succ_le_of_lt ?_
      obtain ⟨z, h1, h2⟩ := O_down h _ (r.toL hy)
      rw [ih y hy h2]; exact h1
    · refine le_of_forall_lt fun y hy => ?_
      rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
      · rw [O_nil h rfl] at hy; exact absurd hy not_lt_zero
      rw [List.concat_eq_append] at *
      have go : ∀ b, b < a → ∀ n : ℕ, (∀ g t, u.map pl = g ++ t → (∀ c ∈ t, pl b < c) → (∀ k c, g = k ++ [c] → c < pl a) →
          ∃ z, y ≤ z ∧ O (g ++ cp (t ++ [pl b]) (n + 1)) z) → y < IsWellFounded.rank R (u ++ [a]) := by
        intro b hb n H
        obtain ⟨b', n', hb', hn, g, t, rfl, e1, e2, e3⟩ := r.cop u a b hb n
        have e4 : ∀ c ∈ t.map pl, pl b' < c := by simpa [pl_lt] using e1
        have bb : pl b < pl b' ∨ pl b = pl b' ∧ n ≤ n' := hn.imp pl_lt.2 fun q => ⟨by rw [q.1], q.2⟩
        have le : pl b ≤ pl b' := bb.elim le_of_lt fun q => q.1.le
        obtain ⟨z, z1, z2⟩ := H (g.map pl) (t.map pl) (by simp) (fun c hc => le.trans_lt (e4 c hc)) (by
          intro k c e
          obtain ⟨k', c', rfl, rfl, e4⟩ := List.map_eq_append_iff.1 e
          cases c' with
          | nil => simp at e4
          | cons d r => simp at e4; obtain ⟨rfl, rfl⟩ := e4; exact pl_lt.2 (e2 k' d rfl))
        obtain ⟨x', hx'⟩ := O_total (g.map pl ++ cp (t.map pl ++ [pl b']) (n' + 1))
        have := IsWellFounded.rank_lt_of_rel e3
        rw [ih _ e3 (x := x') (by simpa [cpA_map] using hx')] at this
        exact (z1.trans (O_later bb e4 z2 hx')).trans_lt this
      rcases O_cof h (u.map pl) (pl a) (by simp) y hy with ⟨z, z1, z2⟩ | ⟨b, hb, n, H⟩
      · by_cases q : ∀ b, a ≤ b
        · have := IsWellFounded.rank_lt_of_rel (r.del u a q)
          rw [ih u (r.del u a q) z2] at this
          exact z1.trans_lt this
        · push Not at q
          obtain ⟨b, hb⟩ := q
          refine go b hb 0 fun g t e _ _ => ?_
          obtain ⟨x', hx'⟩ := O_total (g ++ cp (t ++ [pl b]) (0 + 1))
          refine ⟨x', z1.trans (O_prefix _ [pl b] z2 ?_), hx'⟩
          rw [e]; simpa [cp] using hx'
      · obtain ⟨b, rfl⟩ := pl_onto hb
        exact go b (pl_lt.1 hb) n H

omit [WellFoundedLT A] in
/-- The rule that copies the last letters `≥ a`, and nothing else, is one of them. -/
theorem least_rule : Rule (A := A) fun y w => (∃ a, w = y ++ [a]) ∨ ∃ h t a b, ∃ n : ℕ, b < a ∧ (∀ c ∈ t, a ≤ c) ∧
    (∀ k c, h = k ++ [c] → c < a) ∧ w = h ++ t ++ [a] ∧ y = h ++ cpA (t ++ [b]) (n + 1) where
  sub := by
    rintro y w (h | ⟨h, t, a, b, n, h1, h2, h3, h4, h5⟩)
    · exact .inl h
    · exact .inr ⟨h, t, a, b, n, h1, fun c hc => h1.trans_le (h2 c hc), h4, h5⟩
  del := fun u a _ => .inl ⟨a, rfl⟩
  cop := by
    intro u a b hb n
    obtain ⟨h, t, rfl, h1, h2⟩ := split u a
    exact ⟨b, n, hb, .inr ⟨rfl, le_rfl⟩, h, t, rfl, fun c hc => hb.trans_le (h1 c hc), h2, .inr ⟨h, t, a, b, n, hb, h1, h2, rfl, rfl⟩⟩
end

/-! ### How high -/
theorem mul_nat_lt {c x : Ordinal.{0}} (h : c < ω ^ x) (n : ℕ) : c * n < ω ^ x := by
  induction n with
  | zero => simpa using Ordinal.opow_pos x omega0_pos
  | succ n ih => push_cast; rw [mul_add, mul_one]; exact Ordinal.isPrincipal_add_omega0_opow x ih h
theorem E_one {x : Ordinal.{0}} (hx : x ≠ 0) : E 1 x = ω ^ x := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    have le : ∀ y < x, E 1 y ≤ ω ^ y ∧ ω ^ y ≤ E 1 y + 1 := by
      intro y hy
      rcases eq_or_ne y 0 with rfl | y0
      · simp [E_nil]
      · rw [ih y hy y0]; exact ⟨le_rfl, le_self_add⟩
    have x1 : (1 : Ordinal.{0}) < ω ^ x := Ordinal.one_lt_opow.2 ⟨one_lt_omega0, hx⟩
    apply le_antisymm
    · refine E_le zero_lt_one fun b hb y hy n => ?_
      obtain rfl : b = 0 := Order.lt_one_iff.1 hb
      rw [E_zero, Ordinal.sub_zero]
      refine mul_nat_lt (Ordinal.isPrincipal_add_omega0_opow x ?_ x1) n
      exact (le y hy).1.trans_lt ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hy)
    · refine le_of_forall_lt fun z hz => ?_
      obtain ⟨y, hy, n, h⟩ := (Ordinal.lt_omega0_opow hx).1 hz
      refine h.trans_le (le_trans ?_ (E_lt zero_lt_one hy n).le)
      rw [E_zero, Ordinal.sub_zero]
      have := (le y hy).2
      gcongr
theorem E_pos {l x : Ordinal.{0}} (hx : x ≠ 0) : E l x ≠ 0 := by
  have := E_mono l (pos_iff_ne_zero.2 hx); rw [E_nil] at this; exact this.ne'
theorem E_pow {l x : Ordinal.{0}} (hl : l ≠ 0) (hx : x ≠ 0) : ∃ e : Ordinal.{0}, E l x = ω ^ e := by
  refine ⟨E (l - 1) x, ?_⟩
  rw [← E_one (E_pos hx), ← E_add, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 hl)]

/-- **`E` at the powers of `ω` is the Veblen function.** With `E_add` and `E_one` this names all values. -/
theorem E_veblen {d : Ordinal.{0}} (hd : d ≠ 0) (x) : E (ω ^ d) (1 + x) = veblen d x := by
  induction d using WellFoundedLT.induction generalizing x with
  | _ d ih =>
    have big : ∀ a : Ordinal.{0}, ω ^ a = a → 1 + a = a ∧ a ≠ 0 := by
      intro a ha
      have a0 : a ≠ 0 := by rintro rfl; simp at ha
      refine ⟨?_, a0⟩
      conv_lhs => rw [← ha]
      rw [Ordinal.add_omega0_opow (Ordinal.one_lt_opow.2 ⟨one_lt_omega0, a0⟩), ha]
    have low : ∀ b < d, ∀ a : Ordinal.{0}, ω ^ a = a → E (ω ^ b) a = veblen b a := by
      intro b hb a ha
      obtain ⟨h1, h0⟩ := big a ha
      rcases eq_or_ne b 0 with rfl | b0
      · rw [Ordinal.opow_zero, E_one h0, veblen_zero_apply]
      · rw [← ih b hb b0, h1]
    have mono : StrictMono fun x => E (ω ^ d) (1 + x) := fun x y h => E_mono _ (by gcongr)
    refine congrFun ((mono.range_inj (veblen_right_strictMono d)).1 ?_) x
    ext a
    rw [mem_range_veblen hd]
    constructor
    · rintro ⟨x, rfl⟩ b hb
      have fx : ∀ b < d, E (ω ^ b) (E (ω ^ d) (1 + x)) = E (ω ^ d) (1 + x) := fun b hb => by
        rw [← E_add, Ordinal.add_omega0_opow ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hb)]
      have e0 := fx 0 (pos_iff_ne_zero.2 hd)
      rw [Ordinal.opow_zero, E_one (E_pos (by simp))] at e0
      show veblen b (E (ω ^ d) (1 + x)) = E (ω ^ d) (1 + x)
      rw [← low b hb _ e0, fx b hb]
    · intro h
      have e0 : ω ^ a = a := by simpa [veblen_zero_apply] using h 0 (pos_iff_ne_zero.2 hd)
      obtain ⟨-, a0⟩ := big a e0
      have fix : ∀ c < ω ^ d, E c a = a := by
        intro c; induction c using WellFoundedLT.induction with
        | _ c ic =>
          intro hc
          rcases eq_or_ne c 0 with rfl | c0
          · exact E_zero a
          have l1 : ω ^ Ordinal.log ω c ≤ c := Ordinal.opow_log_le_self _ c0
          have l2 : Ordinal.log ω c < d := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (l1.trans_lt hc)
          have l3 : c - ω ^ Ordinal.log ω c < c := Ordinal.sub_omega0_opow_log_lt c0
          rw [← Ordinal.add_sub_cancel_of_le l1, E_add, ic _ l3 (l3.trans hc), low _ l2 a e0, h _ l2]
      obtain ⟨y, hy, my⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{0})) {y | a ≤ E (ω ^ d) y} ⟨a, (E_mono _).le_apply⟩
      have pw : (0 : Ordinal.{0}) < ω ^ d := Ordinal.opow_pos _ omega0_pos
      have eq : E (ω ^ d) y = a := by
        refine le_antisymm (not_lt.1 fun q => ?_) hy
        obtain ⟨b, hb, z, hz, n, H⟩ := lt_E pw q
        have sb : ω ^ d - b = ω ^ d := by
          conv_lhs => rw [← Ordinal.add_omega0_opow hb]
          exact Ordinal.add_sub_cancel _ _
        have za : E (ω ^ d) z < a := not_le.1 fun q => my z q hz
        rw [sb] at H
        have : (E (ω ^ d) z + 1) * n < a := by
          rw [← e0] at za ⊢
          exact mul_nat_lt (Ordinal.isPrincipal_add_omega0_opow a za (Ordinal.one_lt_opow.2 ⟨one_lt_omega0, a0⟩)) n
        have := E_mono b this
        rw [fix b hb] at this
        exact absurd H (not_le.2 this)
      have y0 : y ≠ 0 := by rintro rfl; rw [E_nil] at eq; exact a0 eq.symm
      exact ⟨y - 1, by simpa [Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 y0)] using eq⟩

/-- Letters below `l` give values below `E l 1`. -/
theorem O_height {w x} (H : O w x) : ∀ l : Ordinal.{0}, l ≠ 0 → (∀ a ∈ w, a < l) → x < E l 1 := by
  induction H with
  | nil => intro l _ _; exact pos_iff_ne_zero.2 (E_pos one_ne_zero)
  | cut _ _ iu iy =>
    intro l hl h
    have a1 := iu l hl fun a ha => h a (by simp [ha])
    have a2 := iy l hl fun a ha => h a (by simp [ha])
    have a3 : 1 < E l 1 := by simpa [E_zero] using E_one_mono (pos_iff_ne_zero.2 hl)
    obtain ⟨e, he⟩ := E_pow hl one_ne_zero
    rw [he] at a1 a2 a3 ⊢
    exact Ordinal.isPrincipal_add_omega0_opow e (Ordinal.isPrincipal_add_omega0_opow e a1 a3) a2
  | @up m w x hw ih =>
    intro l hl h
    rcases eq_or_ne w [] with rfl | w0
    · rw [O_nil hw rfl, E_nil]; exact pos_iff_ne_zero.2 (E_pos one_ne_zero)
    have hm : ∀ a ∈ w, m + a < l := fun a ha => h _ (List.mem_map_of_mem ha)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w w0
    have ml : m < l := le_self_add.trans_lt (hm a ha)
    have e := Ordinal.add_sub_cancel_of_le ml.le
    rw [← e, E_add]
    refine E_mono m (ih (l - m) (fun q => ?_) fun a ha => ?_)
    · rw [q, add_zero] at e; exact absurd e ml.ne
    · exact (add_lt_add_iff_left m).1 (by rw [e]; exact hm a ha)

section
variable {A : Type} [LinearOrder A] [WellFoundedLT A] {R : List A → List A → Prop}
/-- **The ranks over a set of letters of type `l` go exactly up to `E l 1`.** -/
theorem Rule.height (r : Rule R) [I : IsWellFounded (List A) R] [Nonempty A] :
    (∀ w, IsWellFounded.rank R w < E (Ordinal.type (α := A) (· < ·)) 1) ∧
    ∀ z, (∀ w, IsWellFounded.rank R w < z) → E (Ordinal.type (α := A) (· < ·)) 1 ≤ z := by
  constructor
  · intro w
    obtain ⟨x, h⟩ := O_total (w.map pl)
    rw [r.rank_eq h]
    refine O_height h _ (Ordinal.type_ne_zero_of_nonempty _) fun a ha => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
    exact Ordinal.typein_lt_type _ c
  · intro z hz
    refine E_le (pos_iff_ne_zero.2 (Ordinal.type_ne_zero_of_nonempty _)) fun b hb y hy n => ?_
    obtain rfl : y = 0 := Order.lt_one_iff.1 hy
    obtain ⟨c, rfl⟩ : ∃ c : A, pl c = b := Ordinal.typein_surj _ hb
    rw [E_nil, zero_add, one_mul]
    have : O ((cpA [c] n).map pl) (E (pl c) n) := by
      have k : ∀ n : ℕ, O (cp [0] n) n := by
        intro n; induction n with
        | zero => simpa [cp] using O.nil
        | succ n ih =>
          have e : ((n + 1 : ℕ) : Ordinal.{0}) = 0 + 1 + n := by rw [add_comm n 1]; push_cast; simp
          rw [e, cp_succ']; exact .cut .nil ih
      convert O.up (pl c) (k n) using 1
      simp [cpA_map, cp_map]
    rw [← r.rank_eq this]; exact hz _

/-- Letters of type `ω^d`, `d > 0`: the ranks go exactly up to `φ_d(0)`. -/
theorem height_pow {d : Ordinal.{0}} (hd : d ≠ 0) : E (ω ^ d) 1 = veblen d 0 := by simpa using E_veblen hd 0
/-- `Γ₀` letters give ranks up to `Γ₀` only: from here on the ranks are not longer than the letters. -/
theorem height_gamma : E Γ₀ 1 = Γ₀ := by
  have h : ω ^ Γ₀ = Γ₀ := by
    have := veblen_veblen_of_lt (gamma_pos (o := 0)) 0
    rwa [veblen_gamma_zero, veblen_zero_apply] at this
  have := height_pow (gamma_ne_zero (o := 0))
  rwa [h, veblen_gamma_zero] at this
theorem height_lt_gamma {l : Ordinal.{0}} (h : l < Γ₀) : E l 1 < Γ₀ := by
  exact (E_one_mono h).trans_le height_gamma.le
end

end LogicUnity.CrossRepo.RoadFootLetters
