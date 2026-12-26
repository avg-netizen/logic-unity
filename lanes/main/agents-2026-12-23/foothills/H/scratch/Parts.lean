import LogicUnity.CrossRepo.RoadFoothillsExp
import LogicUnity.CrossRepo.RoadFoothillsVeb

/-!
# Sets closed under operations and parts of normal forms, with marks

`mark_fixed`: in a set closed under parts, a point that no operation reaches from below is a
common fixed point. `extend`: an increasing map of the common fixed points extends to
everything built from them. `wild_mark`: without closure under parts one mark is enough to
write any set of numbers, although `0` is a member and the set is closed under sums and `ω ^ x`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsParts

open Ordinal RoadFoothillsTerms

/-- Closed under the parts of normal forms for sums and the functions `veblen a`, `a < m`. -/
def PartsClosed (m : Ordinal.{0}) (M : Set Ordinal.{0}) : Prop :=
  ∀ x ∈ M, x ≠ 0 → ω ^ log ω x ∈ M ∧ x % ω ^ log ω x ∈ M ∧
    (invVeblen₁ (log ω x) < m → invVeblen₂ (log ω x) ∈ M)

/-- A common fixed point of the functions `veblen a`, `a < m`. -/
def Atom (m x : Ordinal.{0}) : Prop := x ≠ 0 ∧ ∀ a < m, veblen a x = x

theorem atom_opow {m e : Ordinal.{0}} (h : m ≤ invVeblen₁ e) : Atom m (ω ^ e) := by
  refine ⟨(opow_pos _ omega0_pos).ne', fun a ha => ?_⟩
  rw [← veblen_invVeblen₁_invVeblen₂ e]
  exact veblen_veblen_of_lt (ha.trans_le h) _

section
variable {m : Ordinal.{0}} {h : Ordinal.{0} → Ordinal.{0}} {M : Set Ordinal.{0}}

open Classical in
/-- Put `h w` for every common fixed point `w`, at every depth. -/
noncomputable def S (m : Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) :
    Ordinal.{0} :=
  if _h : x ≠ 0 then
    (if invVeblen₁ (log ω x) < m then veblen (invVeblen₁ (log ω x)) (S m h (invVeblen₂ (log ω x)))
      else h (ω ^ log ω x)) * (x / ω ^ log ω x) + S m h (x % ω ^ log ω x)
  else 0
termination_by x
decreasing_by
  · exact (invVeblen₂_lt _).trans_le (opow_log_le_self ω _h)
  · exact mod_opow_log_lt_self ω _h

open Classical in
/-- The new value of `ω ^ e`. -/
noncomputable def A (m : Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) (e : Ordinal.{0}) :
    Ordinal.{0} :=
  if invVeblen₁ e < m then veblen (invVeblen₁ e) (S m h (invVeblen₂ e)) else h (ω ^ e)

theorem S_eq (x : Ordinal.{0}) : S m h x = T (A m h) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, S, dif_neg (by simp)]
    · rw [S, dif_pos h0, ih _ (mod_opow_log_lt_self ω h0)]
      conv_rhs => unfold T
      rw [CNF.ne_zero h0]
      rfl

theorem S_zero : S m h 0 = 0 := by rw [S_eq, T_zero]

theorem S_opow (e : Ordinal.{0}) : S m h (ω ^ e) = A m h e := by
  have h1 : ω ^ e = ω ^ e * ((1 : ℕ) : Ordinal.{0}) + 0 := by simp
  rw [S_eq]
  conv_lhs => rw [h1]
  rw [T_form _ Nat.one_pos (opow_pos _ omega0_pos), T_zero]; simp

/-- The new fixed points are fixed points, in the same order. -/
def Good (m : Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) (M : Set Ordinal.{0}) : Prop :=
  (∀ w ∈ M, Atom m w → Atom m (h w)) ∧
    ∀ w ∈ M, ∀ w' ∈ M, Atom m w → Atom m w' → w < w' → h w < h w'

theorem A_opow (hm : 0 < m) (hg : Good m h M) {e : Ordinal.{0}} (he : ω ^ e ∈ M) :
    ∃ i : Ordinal.{0}, A m h e = ω ^ i := by
  unfold A
  split_ifs with h1
  · obtain ⟨i, hi⟩ := veblen_mem_range_opow (invVeblen₁ e) (S m h (invVeblen₂ e))
    exact ⟨i, hi.symm⟩
  · refine ⟨h (ω ^ e), ?_⟩
    have h2 := (hg.1 _ he (atom_opow (not_lt.1 h1))).2 0 hm
    rw [veblen_zero_apply] at h2
    exact h2.symm

theorem absorb (hm : 0 < m) (hg : Good m h M) {a e : Ordinal.{0}} (ha : ω ^ a ∈ M)
    (he : ω ^ e ∈ M) (hae : A m h a < A m h e) (n : ℕ) : A m h a * n + A m h e = A m h e := by
  obtain ⟨i, hi⟩ := A_opow hm hg ha
  obtain ⟨j, hj⟩ := A_opow hm hg he
  rw [hi, hj] at hae ⊢
  refine finite_mul_absorb (opow_pos _ omega0_pos).ne' ?_ n
  rw [log_opow one_lt_omega0, log_opow one_lt_omega0]
  exact (opow_lt_opow_iff_right one_lt_omega0).1 hae

theorem steep (hm : 0 < m) (hg : Good m h M) {E : Set Ordinal.{0}} (hE : ∀ e ∈ E, ω ^ e ∈ M)
    (hh : ∀ a ∈ E, ∀ e ∈ E, a < e → A m h a < A m h e) : Steep (A m h) E ω := by
  refine ⟨fun e he => ?_, fun a ha e he hae n _ => ?_⟩
  · obtain ⟨i, hi⟩ := A_opow hm hg (hE e he)
    rw [hi]; exact opow_pos _ omega0_pos
  · rw [← absorb hm hg (hE a ha) (hE e he) (hh a ha e he hae) (n + 1)]
    exact le_add_of_nonneg_right zero_le

theorem P_mem (hp : PartsClosed m M) {F : Set Ordinal.{0}} (x : Ordinal.{0}) (hx : x ∈ M)
    (hF : ∀ e ≤ log ω x, ω ^ e ∈ M → e ∈ F) : P F ω x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · intro p hpp; simp at hpp
    · obtain ⟨h1, h2, -⟩ := hp x hx h0
      have h3 := mod_opow_log_lt_self ω h0
      have h4 := ih _ h3 h2 fun e he => hF e (he.trans (log_mono_right _ h3.le))
      intro p hpp
      rw [CNF.ne_zero h0] at hpp
      rcases List.mem_cons.1 hpp with rfl | hpp
      · exact ⟨hF _ le_rfl h1, div_opow_log_lt x one_lt_omega0⟩
      · exact h4 p hpp

theorem S_lt (hm : 0 < m) (hp : PartsClosed m M) (hg : Good m h M) (y : Ordinal.{0}) :
    y ∈ M → ∀ x ∈ M, x < y → S m h x < S m h y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy x hx hxy
    have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hxy).ne'
    set d := log ω y with hd
    have hdy : ω ^ d ≤ y := opow_log_le_self ω hy0
    obtain ⟨hdM, -, hzM⟩ := hp y hy hy0
    rw [← hd] at hdM hzM
    have low : ∀ a e, ω ^ a ∈ M → ω ^ e ∈ M → a < e → e < d → A m h a < A m h e := by
      intro a e ha he hae hed
      rw [← S_opow, ← S_opow]
      exact ih _ (((opow_lt_opow_iff_right one_lt_omega0).2 hed).trans_le hdy) he _ ha
        ((opow_lt_opow_iff_right one_lt_omega0).2 hae)
    have hz : invVeblen₂ d < y := (invVeblen₂_lt d).trans_le hdy
    have top : ∀ e, ω ^ e ∈ M → e < d → A m h e < A m h d := by
      intro e
      induction e using WellFoundedLT.induction with
      | ind e ihe =>
      intro heM hed
      have hlt : ω ^ e < ω ^ d := (opow_lt_opow_iff_right one_lt_omega0).2 hed
      have hpow0 : ω ^ e ≠ 0 := (opow_pos _ omega0_pos).ne'
      have hbM : invVeblen₁ e < m → invVeblen₂ e ∈ M := by
        have := (hp _ heM hpow0).2.2
        rwa [log_opow one_lt_omega0] at this
      -- the old argument stays below the new value
      have key : invVeblen₁ e < m → invVeblen₂ e < ω ^ d → S m h (invVeblen₂ e) < A m h d := by
        intro h1 h3
        rcases eq_or_ne (invVeblen₂ e) 0 with hb | hb
        · rw [hb, S_zero]
          obtain ⟨i, hi⟩ := A_opow hm hg hdM
          rw [hi]; exact opow_pos _ omega0_pos
        rw [S_eq]
        refine T_bound (E := {f | ω ^ f ∈ M ∧ (f < e ∨ f = d)}) (N := ω)
          (steep hm hg (fun f hf => hf.1) ?_) ⟨hdM, Or.inr rfl⟩ _
          (P_mem hp _ (hbM h1) fun f hf hfM => ⟨hfM, Or.inl ?_⟩) h3
        · rintro a ⟨haM, ha | rfl⟩ f ⟨hfM, hf | rfl⟩ haf
          · exact low a f haM hfM haf (hf.trans hed)
          · exact ihe a ha haM haf
          · exact absurd (haf.trans (hf.trans hed)) (lt_irrefl _)
          · exact absurd haf (lt_irrefl _)
        · exact hf.trans_lt ((lt_opow_iff_log_lt one_lt_omega0 hb).1 (invVeblen₂_lt e))
      by_cases h1 : invVeblen₁ e < m
      · by_cases h2 : invVeblen₁ d < m
        · have h3 : veblen (invVeblen₁ e) (invVeblen₂ e) < veblen (invVeblen₁ d) (invVeblen₂ d) := by
            rw [veblen_invVeblen₁_invVeblen₂, veblen_invVeblen₁_invVeblen₂]; exact hlt
          rcases veblen_lt_veblen_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
          · have := ih _ hz (hzM h2) _ (hbM h1) h5
            unfold A; rw [if_pos h1, if_pos h2, h4]
            exact veblen_right_strictMono _ this
          · rw [veblen_invVeblen₁_invVeblen₂] at h5
            have := key h1 h5
            unfold A at this ⊢; rw [if_pos h2] at this; rw [if_pos h1, if_pos h2]
            exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨h4, this⟩))
          · rw [veblen_invVeblen₁_invVeblen₂] at h5
            have := ih _ hz (hzM h2) _ heM h5
            rw [S_opow] at this
            unfold A at this ⊢; rw [if_pos h1] at this; rw [if_pos h1, if_pos h2]
            exact veblen_lt_veblen_iff.2 (Or.inr (Or.inr ⟨h4, this⟩))
        · have h3 : invVeblen₂ e < ω ^ d := (invVeblen₂_lt e).trans hlt
          have h4 := key h1 h3
          have h5 := (hg.1 _ hdM (atom_opow (not_lt.1 h2))).2 _ h1
          unfold A at h4 ⊢; rw [if_neg h2] at h4; rw [if_pos h1, if_neg h2, ← h5]
          exact veblen_right_strictMono _ h4
      · have hw := atom_opow (not_lt.1 h1)
        have hw' := hg.1 _ heM hw
        by_cases h2 : invVeblen₁ d < m
        · have h3 : ω ^ e < invVeblen₂ d := by
            rw [← veblen_invVeblen₁_invVeblen₂ d, ← hw.2 _ h2] at hlt
            exact (veblen_right_strictMono _).lt_iff_lt.1 hlt
          have h4 := ih _ hz (hzM h2) _ heM h3
          rw [S_opow] at h4
          unfold A at h4 ⊢; rw [if_neg h1] at h4; rw [if_neg h1, if_pos h2]
          exact h4.trans_le (right_le_veblen _ _)
        · unfold A; rw [if_neg h1, if_neg h2]
          exact hg.2 _ heM _ hdM hw (atom_opow (not_lt.1 h2)) hlt
    rw [S_eq x, S_eq y]
    refine T_lt (E := {e | ω ^ e ∈ M ∧ e ≤ d}) (N := ω) (steep hm hg (fun e he => he.1) ?_)
      (P_mem hp x hx fun e he heM => ⟨heM, he.trans (log_mono_right _ hxy.le)⟩)
      (P_mem hp y hy fun e he heM => ⟨heM, he⟩) hxy
    rintro a ⟨haM, -⟩ e ⟨heM, he⟩ hae
    rcases he.lt_or_eq with h1 | rfl
    · exact low a e haM heM hae h1
    · exact top a haM hae

theorem S_add (hm : 0 < m) (hp : PartsClosed m M) (hg : Good m h M) {x y : Ordinal.{0}}
    (hx : x ∈ M) (hy : y ∈ M) : S m h (x + y) = S m h x + S m h y := by
  rcases eq_or_ne y 0 with rfl | h0
  · rw [S_zero, add_zero, add_zero]
  obtain ⟨hdM, -, -⟩ := hp y hy h0
  rw [S_eq (x + y), S_eq x, S_eq y]
  refine T_add (E := {e | ω ^ e ∈ M}) (N := ω) h0 (P_mem hp x hx fun e _ he => he)
    fun a haM ha n => absorb hm hg haM hdM ?_ n
  rw [← S_opow, ← S_opow]
  exact S_lt hm hp hg _ hdM _ haM ((opow_lt_opow_iff_right one_lt_omega0).2 ha)

theorem S_atom {w : Ordinal.{0}} (hm : 0 < m) (hw : Atom m w) : S m h w = h w := by
  have h1 : ω ^ w = w := by rw [← veblen_zero_apply]; exact hw.2 0 hm
  have h2 : ¬ invVeblen₁ w < m := by
    intro h2
    have := lt_veblen_invVeblen₁ w
    rw [hw.2 _ h2] at this
    exact lt_irrefl _ this
  conv_lhs => rw [← h1]
  rw [S_opow, A, if_neg h2, h1]

theorem S_veblen (hm : 0 < m) (hg : Good m h M) {a x : Ordinal.{0}} (ha : a < m) (hx : x ∈ M) :
    S m h (veblen a x) = veblen a (S m h x) := by
  rcases (right_le_veblen a x).lt_or_eq with h1 | h1
  · obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have he' : veblen a x = ω ^ e := he.symm
    obtain ⟨h2, h3⟩ := (veblen_eq_opow_iff h1).1 he'
    rw [he', S_opow, A, h2, if_pos ha, h3]
  · rw [← h1]
    obtain ⟨e, he⟩ := veblen_mem_range_opow a x
    have hxe : x = ω ^ e := h1.trans he.symm
    have h2 : a < invVeblen₁ e := by
      by_contra hc
      have h3 : veblen a (veblen (invVeblen₁ e) (invVeblen₂ e)) =
          veblen (invVeblen₁ e) (invVeblen₂ e) := by
        rw [veblen_invVeblen₁_invVeblen₂, ← hxe]; exact h1.symm
      have h4 := (veblen_veblen_eq_veblen_iff (not_lt.1 hc)).1 h3
      have h5 := veblen_eq_self_of_le (not_lt.1 hc) h4
      have h6 := invVeblen₂_lt e
      rw [← veblen_invVeblen₁_invVeblen₂, h5] at h6
      exact lt_irrefl _ h6
    by_cases h3 : invVeblen₁ e < m
    · rw [hxe, S_opow, A, if_pos h3, veblen_veblen_of_lt h2]
    · have hw : Atom m x := hxe ▸ atom_opow (not_lt.1 h3)
      rw [S_atom hm hw]
      exact ((hg.1 x hx hw).2 a ha).symm

/-- **An increasing map of the common fixed points of `M` extends to `M`**, with order, sums and
the functions `veblen a`, `a < m`, if `M` is closed under parts. The values lie in every set `M'`
that contains `0` and the new fixed points and is closed under the operations. Fixed points, and
only they, go to fixed points; so marks that are fixed points are kept as well. -/
theorem extend (hm : 0 < m) (hp : PartsClosed m M) (hg : Good m h M) :
    ∃ f : Ordinal.{0} → Ordinal.{0}, f 0 = 0 ∧ (∀ w, Atom m w → f w = h w) ∧
      (∀ x ∈ M, ∀ y ∈ M, x < y → f x < f y) ∧ (∀ x ∈ M, ∀ y ∈ M, f (x + y) = f x + f y) ∧
      (∀ a < m, ∀ x ∈ M, f (veblen a x) = veblen a (f x)) ∧
      ((∀ a < m, ∀ x ∈ M, veblen a x ∈ M) → ∀ x ∈ M, Atom m (f x) → Atom m x) ∧
      ∀ M' : Set Ordinal.{0}, 0 ∈ M' → (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M') →
        (∀ a < m, ∀ x ∈ M', veblen a x ∈ M') → (∀ w ∈ M, Atom m w → h w ∈ M') →
        ∀ x ∈ M, f x ∈ M' := by
  have hlt := S_lt hm hp hg
  refine ⟨S m h, S_zero, fun w => S_atom hm, fun x hx y hy => hlt y hy x hx,
    fun x hx y hy => S_add hm hp hg hx hy, fun a ha x hx => S_veblen hm hg ha hx, ?_, ?_⟩
  · intro hcl x hx hf
    refine ⟨fun h0 => hf.1 (by rw [h0, S_zero]), fun a ha => ?_⟩
    have h1 := hf.2 a ha
    rw [← S_veblen hm hg ha hx] at h1
    rcases lt_trichotomy (veblen a x) x with h2 | h2 | h2
    · exact absurd (hlt x hx _ (hcl a ha x hx) h2) (h1 ▸ lt_irrefl _)
    · exact h2
    · exact absurd (hlt _ (hcl a ha x hx) x hx h2) (h1 ▸ lt_irrefl _)
  · intro M' h0' hadd hv hh x
    have hmul : ∀ a ∈ M', ∀ n : ℕ, a * (n : Ordinal.{0}) ∈ M' := fun a ha n => by
      induction n with
      | zero => simpa using h0'
      | succ n ih => rw [cast_succ, mul_add, mul_one]; exact hadd _ ih _ ha
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [S_zero]; exact h0'
      obtain ⟨h1, h2, h3⟩ := hp x hx hx0
      obtain ⟨c, hc⟩ := lt_omega0.1 (div_opow_log_lt x one_lt_omega0)
      have hA : A m h (log ω x) ∈ M' := by
        unfold A
        split_ifs with h4
        · exact hv _ h4 _ (ih _ ((invVeblen₂_lt _).trans_le (opow_log_le_self ω hx0)) (h3 h4))
        · exact hh _ h1 (atom_opow (not_lt.1 h4))
      have h5 : S m h x = A m h (log ω x) * (x / ω ^ log ω x) + S m h (x % ω ^ log ω x) := by
        conv_lhs => rw [S, dif_pos hx0]
        rfl
      rw [h5, hc]
      exact hadd _ (hmul _ hA c) _ (ih _ (mod_opow_log_lt_self ω hx0) h2)

/-- **Marks are common fixed points** if the set is closed under parts: a nonzero member that is
no sum of smaller members and no value `veblen a b` at a smaller member `b`. -/
theorem mark_fixed (hp : PartsClosed m M) {x : Ordinal.{0}} (hx : x ∈ M) (h0 : x ≠ 0)
    (h1 : ∀ a ∈ M, ∀ b ∈ M, a < x → b < x → a + b ≠ x)
    (h2 : ∀ a < m, ∀ b ∈ M, b < x → veblen a b ≠ x) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) :
    Atom m x := by
  have key : ∀ (n : ℕ), ∀ r ∈ M, r < ω ^ log ω x → 0 < n →
      x = ω ^ log ω x * n + r → x = ω ^ log ω x := by
    intro n r hr hrl hn hxn
    obtain ⟨hpM, -, -⟩ := hp x hx h0
    by_contra hne
    have hlt : ω ^ log ω x < x := lt_of_le_of_ne (opow_log_le_self ω h0) (Ne.symm hne)
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hpow : (0 : Ordinal.{0}) < ω ^ log ω x := opow_pos _ omega0_pos
      have hmem : ∀ k : ℕ, ω ^ log ω x * (k + 1 : ℕ) ∈ M := fun k => by
        induction k with
        | zero => simpa using hpM
        | succ k ih => rw [cast_succ (k + 1), mul_add, mul_one]; exact hadd _ ih _ hpM
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · apply hne; simpa using hxn
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [add_zero, cast_succ (j + 1), mul_add, mul_one] at hxn
        refine h1 _ (hmem j) _ hpM ?_ hlt hxn.symm
        conv_rhs => rw [hxn]
        exact lt_add_of_pos_right _ hpow
    · have hmem : ω ^ log ω x * n ∈ M := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        clear hxn hn
        induction k with
        | zero => simpa using hpM
        | succ k ih => rw [cast_succ (k + 1), mul_add, mul_one]; exact hadd _ ih _ hpM
      refine h1 _ hmem r hr ?_ (hrl.trans hlt) hxn.symm
      conv_rhs => rw [hxn]
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr0)
  obtain ⟨c, hc⟩ := lt_omega0.1 (div_opow_log_lt x one_lt_omega0)
  have hcpos : 0 < c := by
    have := div_opow_log_pos ω h0
    rw [hc] at this; exact_mod_cast this
  have hxe := key c _ (hp x hx h0).2.1 (mod_lt _ (opow_ne_zero _ omega0_ne_zero)) hcpos
    (by rw [← hc, div_add_mod])
  by_cases h3 : invVeblen₁ (log ω x) < m
  · exfalso
    refine h2 _ h3 _ ((hp x hx h0).2.2 h3) ?_ ?_
    · conv_rhs => rw [hxe]
      exact invVeblen₂_lt _
    · rw [veblen_invVeblen₁_invVeblen₂]; exact hxe.symm
  · rw [hxe]; exact atom_opow (not_lt.1 h3)

end

/-! ### Without the parts: one mark, `0` a member, sums and `ω ^ x` -/

section

open RoadFoothillsExp RoadFoothillsSums

/-- `ε₀ * q + r` is a member if `q = 0`, or `r ≠ 0`, or `q` is a limit, or `q = ω * p + a`
with `p ≠ 0` and `a ∈ D`. -/
def Mem (D : Set ℕ) (x : Ordinal.{0}) : Prop :=
  ∃ q r : Ordinal.{0}, r < ε₀ ∧ x = ε₀ * q + r ∧
    (q = 0 ∨ r ≠ 0 ∨ ∃ (p : Ordinal.{0}) (a : ℕ), p ≠ 0 ∧ q = ω * p + a ∧ (a = 0 ∨ a ∈ D))

theorem mem_zero (D : Set ℕ) : Mem D 0 := ⟨0, 0, epsilon_pos 0, by simp, Or.inl rfl⟩

theorem eps_absorb' {t : Ordinal.{0}} (ht : t < ε₀) {q : Ordinal.{0}} (hq : q ≠ 0)
    (r : Ordinal.{0}) : t + (ε₀ * q + r) = ε₀ * q + r := by
  have h1 : t < ω ^ ε₀ := by rw [omega0_opow_epsilon]; exact ht
  refine add_of_omega0_opow_le h1 ?_
  rw [omega0_opow_epsilon]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le)
  calc ε₀ = ε₀ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hq)) _

theorem lt_eps_add {x y : Ordinal.{0}} (hx : x < ε₀) (hy : y < ε₀) : x + y < ε₀ := by
  have h := isPrincipal_add_omega0_opow ε₀
  rw [omega0_opow_epsilon] at h
  exact h hx hy

theorem ne_zero_add {q q' : Ordinal.{0}} (h : q' ≠ 0) : q + q' ≠ 0 :=
  (lt_of_lt_of_le (pos_iff_ne_zero.2 h) le_add_self).ne'

/-- Closed under sums. -/
theorem mem_add' {D : Set ℕ} {x y : Ordinal.{0}} (hx : Mem D x) (hy : Mem D y) :
    Mem D (x + y) := by
  obtain ⟨q, r, hr, rfl, h⟩ := hx
  obtain ⟨q', r', hr', rfl, h'⟩ := hy
  rcases eq_or_ne q' 0 with rfl | hq'
  · refine ⟨q, r + r', lt_eps_add hr hr', by rw [mul_zero, zero_add, add_assoc], ?_⟩
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (lt_of_lt_of_le (pos_iff_ne_zero.2 h)
        (le_add_of_nonneg_right zero_le)).ne')
    · rcases eq_or_ne r' 0 with rfl | h0
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (ne_zero_add h0))
  · refine ⟨q + q', r', hr', by rw [add_assoc, eps_absorb' hr hq', mul_add, add_assoc], ?_⟩
    rcases h' with h' | h' | ⟨p, a, hp, rfl, ha⟩
    · exact absurd h' hq'
    · exact Or.inr (Or.inl h')
    · obtain ⟨b, hb⟩ := lt_omega0.1 (mod_lt q omega0_ne_zero)
      refine Or.inr (Or.inr ⟨q / ω + p, a, ne_zero_add hp, ?_, ha⟩)
      have h2 : (b : Ordinal.{0}) + ω * p = ω * p := by
        have h3 : (b : Ordinal.{0}) < ω ^ (1 : Ordinal.{0}) := by
          rw [opow_one]; exact natCast_lt_omega0 b
        refine add_of_omega0_opow_le h3 ?_
        rw [opow_one]
        calc ω = ω * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hp)) _
      conv_lhs => rw [← div_add_mod q ω, hb]
      rw [add_assoc, ← add_assoc (b : Ordinal.{0}), h2, mul_add, add_assoc]

/-- The mark. -/
noncomputable def y : Ordinal.{0} := ε₀ * 1 + 1

theorem one_lt_eps : (1 : Ordinal.{0}) < ε₀ := by exact_mod_cast natCast_lt_epsilon 1 0

theorem y_mem (D : Set ℕ) : Mem D y := ⟨1, 1, one_lt_eps, rfl, Or.inr (Or.inl one_ne_zero)⟩

theorem lt_of_q {q q' r r' : Ordinal.{0}} (hr : r < ε₀) (h : q < q') :
    ε₀ * q + r < ε₀ * q' + r' := by
  refine lt_of_lt_of_le ((add_lt_add_iff_left _).2 hr) (le_trans ?_ (le_add_of_nonneg_right zero_le))
  calc ε₀ * q + ε₀ = ε₀ * (q + 1) := by rw [mul_add, mul_one]
    _ ≤ _ := mul_le_mul_right (Order.add_one_le_of_lt h) _

/-- Every member below the mark lies below `ε₀`. -/
theorem below_y {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) (h : x < y) : x < ε₀ := by
  obtain ⟨q, r, hr, rfl, hc⟩ := hx
  have hq : q ≤ 1 := by
    by_contra hq
    exact absurd h (lt_of_q one_lt_eps (not_le.1 hq)).not_gt
  rcases hq.lt_or_eq with hq | rfl
  · rw [Order.lt_one_iff.1 hq, mul_zero, zero_add]; exact hr
  · exfalso
    have h1 : r < 1 := (add_lt_add_iff_left _).1 h
    have h2 : r = 0 := Order.lt_one_iff.1 h1
    rcases hc with h3 | h3 | ⟨p, a, hp, h3, -⟩
    · exact one_ne_zero h3
    · exact h3 h2
    · have h4 : (1 : Ordinal.{0}) < ω * p + a := by
        refine lt_of_lt_of_le one_lt_omega0 (le_trans ?_ (le_add_of_nonneg_right zero_le))
        calc ω = ω * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hp)) _
      exact absurd h3 h4.ne

/-- The mark looks like a fixed point from below, for sums and for `ω ^ x`. -/
theorem below {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) (h : x < y) :
    x + y = y ∧ ω ^ x < y := by
  have h1 := below_y hx h
  refine ⟨eps_absorb' h1 one_ne_zero 1, ?_⟩
  have h2 : ω ^ x < ε₀ := by
    rw [← omega0_opow_epsilon 0]; exact (opow_lt_opow_iff_right one_lt_omega0).2 h1
  refine h2.trans_le ?_
  unfold y; rw [mul_one]; exact le_add_of_nonneg_right zero_le

/-- Closed under `ω ^ x`. -/
theorem mem_exp' {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) : Mem D (ω ^ x) := by
  rcases lt_or_ge x y with h | h
  · refine ⟨0, ω ^ x, ?_, by simp, Or.inl rfl⟩
    rw [← omega0_opow_epsilon 0]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (below_y hx h)
  · obtain ⟨z, rfl⟩ := exists_add_of_le h
    refine ⟨ω * ω ^ z, 0, epsilon_pos 0, ?_, Or.inr (Or.inr ⟨ω ^ z, 0,
      (opow_pos _ omega0_pos).ne', by simp, Or.inl rfl⟩)⟩
    unfold y
    rw [mul_one, opow_add, opow_add, omega0_opow_epsilon, opow_one, mul_assoc, add_zero]

def Small (M : Ordinal.{0} → Prop) (x : Ordinal.{0}) : Prop :=
  ∃ u, M u ∧ x < u + y ∧ x + y = u + y + y

/-- An existential statement about order, sums and the mark. -/
def Shows (M : Ordinal.{0} → Prop) (j : ℕ) : Prop :=
  ∃ x z, M x ∧ M z ∧ y + x = x ∧ Small M x ∧ Small M z ∧ z + y = x + (j + 1) • y

theorem add_y {q r : Ordinal.{0}} (hr : r < ε₀) : ε₀ * q + r + y = ε₀ * (q + 1) + 1 := by
  unfold y; rw [add_assoc, eps_absorb' hr one_ne_zero, mul_add, add_assoc]

theorem smul_y' (j : ℕ) : (j + 1) • y = ε₀ * ((j + 1 : ℕ) : Ordinal.{0}) + 1 := by
  induction j with
  | zero => simp [y]
  | succ j ih => rw [succ_nsmul, ih, add_y one_lt_eps, ← cast_succ]

theorem cast_ne (j : ℕ) : ((j + 1 : ℕ) : Ordinal.{0}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j

/-- What a small member looks like. -/
theorem small_form {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) (hs : Small (Mem D) x) :
    ∃ q u : Ordinal.{0}, x = ε₀ * q + 0 ∧ q = u + 1 ∧
      ∃ (p : Ordinal.{0}) (a : ℕ), p ≠ 0 ∧ q = ω * p + a ∧ (a = 0 ∨ a ∈ D) := by
  obtain ⟨q, r, hr, rfl, hc⟩ := hx
  obtain ⟨_, ⟨q', r', hr', rfl, -⟩, h1, h2⟩ := hs
  rw [add_y hr'] at h1 h2
  rw [add_y hr, add_y one_lt_eps] at h2
  have h3 := (uniq one_lt_eps one_lt_eps h2).1
  have h4 : q = q' + 1 := by simpa using h3
  subst h4
  have h5 : r = 0 := Order.lt_one_iff.1 ((add_lt_add_iff_left _).1 h1)
  refine ⟨q' + 1, q', by rw [h5], rfl, ?_⟩
  rcases hc with h | h | h
  · exact absurd h (ne_zero_add one_ne_zero)
  · exact absurd h5 h
  · exact h

theorem shows_iff' {D : Set ℕ} (hD : ∀ a ∈ D, 1 ≤ a) (j : ℕ) :
    Shows (Mem D) j ↔ ∃ a ∈ D, a + j ∈ D := by
  have limit : ∀ {u p : Ordinal.{0}} {a : ℕ}, u + 1 = ω * p + a → a ≠ 0 := by
    rintro u p a h rfl
    obtain ⟨b, hb⟩ := lt_omega0.1 (mod_lt u omega0_ne_zero)
    have h1 : u + 1 = ω * (u / ω) + ((b + 1 : ℕ) : Ordinal.{0}) := by
      conv_lhs => rw [← div_add_mod u ω, hb]
      rw [add_assoc, ← cast_succ]
    rw [h1] at h
    have := (uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) h).2
    exact absurd (by exact_mod_cast this) (Nat.succ_ne_zero b)
  constructor
  · rintro ⟨x, z, hx, hz, -, h1, h2, h3⟩
    obtain ⟨q, u, rfl, rfl, p, a, -, hq, ha⟩ := small_form hx h1
    obtain ⟨q', u', rfl, rfl, p', b, -, hq', hb⟩ := small_form hz h2
    have ha' := ha.resolve_left (limit hq)
    have hb' := hb.resolve_left (limit hq')
    rw [add_y (epsilon_pos 0), smul_y', add_zero, ← add_assoc, ← mul_add, hq, hq'] at h3
    have h4 := (uniq one_lt_eps one_lt_eps h3).1
    rw [add_assoc, add_assoc, ← cast_succ, ← Nat.cast_add] at h4
    have h5 := (uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) h4).2
    have h6 : b + 1 = a + (j + 1) := by exact_mod_cast h5
    have : b = a + j := by omega
    exact ⟨a, ha', this ▸ hb'⟩
  · rintro ⟨a, ha, hb⟩
    have hsmall : ∀ b ∈ D, Small (Mem D) (ε₀ * (ω * 1 + (b : Ordinal.{0})) + 0) := by
      intro b hb
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by have := hD b hb; omega⟩
      refine ⟨ε₀ * (ω * 1 + (c : Ordinal.{0})) + 1, ⟨_, 1, one_lt_eps, rfl, Or.inr (Or.inl one_ne_zero)⟩,
        ?_, ?_⟩
      · rw [add_y one_lt_eps, add_assoc, ← cast_succ]
        exact (add_lt_add_iff_left _).2 zero_lt_one
      · rw [add_y one_lt_eps, add_y one_lt_eps, add_y (epsilon_pos 0), add_assoc (ω * 1) (c : Ordinal.{0}) 1,
          ← cast_succ]
    have hmem : ∀ b ∈ D, Mem D (ε₀ * (ω * 1 + (b : Ordinal.{0})) + 0) := fun b hb =>
      ⟨_, 0, epsilon_pos 0, rfl, Or.inr (Or.inr ⟨1, b, one_ne_zero, rfl, Or.inr hb⟩)⟩
    refine ⟨_, _, hmem a ha, hmem _ hb, ?_, hsmall a ha, hsmall _ hb, ?_⟩
    · have h1 : (1 : Ordinal.{0}) + (ω * 1 + a) = ω * 1 + a := by
        rw [← add_assoc, mul_one, one_add_omega0]
      unfold y
      have h2 : ω * 1 + (a : Ordinal.{0}) ≠ 0 :=
        (lt_of_lt_of_le (mul_pos omega0_pos one_pos) (le_add_of_nonneg_right zero_le)).ne'
      rw [add_assoc, eps_absorb' one_lt_eps h2, ← add_assoc, ← mul_add, h1]
    · rw [add_y (epsilon_pos 0), smul_y', add_zero, ← add_assoc, ← mul_add]
      congr 2
      rw [add_assoc, add_assoc, ← cast_succ, ← Nat.cast_add]
      congr 2

/-- Continuum many kinds, with one mark that looks like a fixed point from below. -/
theorem wild_mark (Q : Set ℕ) (l : ℕ) : Shows (Mem (pairs Q id)) (K l) ↔ l ∈ Q := by
  refine (shows_iff' ?_ _).trans ((pairs_iff (fun _ => le_rfl) l).trans (by simp))
  rintro a ⟨i, -, h⟩
  have := N_pos i
  omega

end

end LogicUnity.CrossRepo.RoadFoothillsParts

#print axioms LogicUnity.CrossRepo.RoadFoothillsParts.extend
#print axioms LogicUnity.CrossRepo.RoadFoothillsParts.mark_fixed
#print axioms LogicUnity.CrossRepo.RoadFoothillsParts.wild_mark
