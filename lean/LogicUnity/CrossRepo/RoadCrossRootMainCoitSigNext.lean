import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigClosure

/-!
# The definable subsets of a closed level appear before the next closed level

`T N` is the hierarchy of `pairRule` over the predicate N. `good`: the rule computes the enumeration g of pairs.
`next_level`: let δ < δ' be closed. Every subset of δ that is definable over the level at δ, by a formula in order,
membership and N with parameters below δ, is a set of the hierarchy with a number b, δ ≤ b < δ'.
`level_definable`: each set of the hierarchy is definable over the level at its number, by the rule and without parameters.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Values
variable {N : Set (Set Ordinal.{u})}

/-- Membership in the hierarchy. -/
abbrev In (N : Set (Set Ordinal.{u})) (x y : Ordinal.{u}) : Prop := x ∈ T N y

theorem ent_iff {i : ℕ} {m p x w : Ordinal.{u}} (hT : Lim p → T N (p + i) = Iio w) (hm : p + i < m) (hw : w < m)
    (hx : x < m) : Ent (In N) i m p x ↔ (Lim p ∧ x = w) ∨ (¬ Lim p ∧ x = 0) := by
  unfold Ent
  refine or_congr (and_congr_right fun l => ?_) (and_congr_right fun _ => ?_)
  · constructor
    · rintro ⟨s, -, a, all⟩
      rw [aft_iff] at a
      rw [a] at all
      simp only [In, hT l, mem_Iio] at all
      rcases lt_trichotomy x w with c | c | c
      · exact absurd ((all x hx).mpr c) (lt_irrefl _)
      · exact c
      · exact absurd ((all w hw).mp c) (lt_irrefl _)
    · rintro rfl
      refine ⟨_, hm, (aft_iff _ _ _).mpr rfl, fun y _ => ?_⟩
      simp only [In, hT l, mem_Iio]
  · constructor
    · intro no
      by_contra c
      exact no ⟨0, lt_of_le_of_lt zero_le hx, pos_iff_ne_zero.mpr c⟩
    · rintro rfl ⟨y, -, h⟩
      exact not_lt_zero h

/-- The rule computes the pair with the number p. -/
def Good (N : Set (Set Ordinal.{u})) (p : Ordinal.{u}) : Prop :=
  T N (p + (2 : ℕ)) = Iio (g p).1 ∧ T N (p + (3 : ℕ)) = Iio (g p).2

theorem shift {p m : Ordinal.{u}} (h : p + (3 : ℕ) < m) : p + (2 : ℕ) < m ∧ p < m :=
  ⟨lt_of_le_of_lt (by gcongr; norm_num) h, lt_of_le_of_lt le_self_add h⟩

theorem ent1 {m p x : Ordinal.{u}} (hg : Lim p → Good N p) (hm : p + (3 : ℕ) < m) (hx : x < m) :
    Ent (In N) 2 m p x ↔ x = pi1 p := by
  rw [ent_iff (fun l => (hg l).1) (shift hm).1 (lt_of_le_of_lt (g_le p).1 (shift hm).2) hx, pi1]
  split <;> simp [*]

theorem ent2 {m p x : Ordinal.{u}} (hg : Lim p → Good N p) (hm : p + (3 : ℕ) < m) (hx : x < m) :
    Ent (In N) 3 m p x ↔ x = pi2 p := by
  rw [ent_iff (fun l => (hg l).2) hm (lt_of_le_of_lt (g_le p).2 (shift hm).2) hx, pi2]
  split <;> simp [*]

theorem enum_iff {m l a b : Ordinal.{u}} (hl : Lim l) (hm : l ≤ m) (hg : ∀ p < l, Lim p → Good N p) (ha : a < m)
    (hb : b < m) : Enum (In N) m l a b ↔ ∃ p < l, Lim p ∧ g p = (a, b) := by
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun lp => ?_
  have h3 := (lim_add hl hp 3).trans_le hm
  rw [ent1 (hg p hp) h3 ha, ent2 (hg p hp) h3 hb, pi1, pi2, if_pos lp, if_pos lp, Prod.ext_iff]
  exact and_congr eq_comm eq_comm

theorem least_iff {m l a b : Ordinal.{u}} (hl : Lim l) (hm : l ≤ m) (hg : ∀ p < l, Lim p → Good N p) (ha : a < m)
    (hb : b < m) : Least (In N) m l a b ↔ g l = (a, b) := by
  rw [Least, enum_iff hl hm hg ha hb]
  constructor
  · rintro ⟨no, all⟩
    rcases lt_trichotomy (key (g l)) (key (a, b)) with c | c | c
    · have hle := (g_le l)
      by_cases e : l < m
      · have := (enum_iff hl hm hg (hle.1.trans_lt e) (hle.2.trans_lt e)).mp
          (all _ (hle.1.trans_lt e) _ (hle.2.trans_lt e) ((key_lt _ _).mp c))
        obtain ⟨p, hp, lp, h⟩ := this
        exact absurd h (g_mem l p hp lp)
      · obtain rfl := le_antisymm hm (not_lt.mp e)
        have mx : max (g l).1 (g l).2 ≤ max a b := by
          by_contra d
          have := (key_lt (a, b) (g l)).mpr (.inl ((ml_iff _ _ _ _).mpr (not_le.mp d)))
          exact lt_asymm c this
        have h1 := lt_of_le_of_lt mx (max_lt ha hb)
        have := (enum_iff hl hm hg ((le_max_left _ _).trans_lt h1) ((le_max_right _ _).trans_lt h1)).mp
          (all _ ((le_max_left _ _).trans_lt h1) _ ((le_max_right _ _).trans_lt h1) ((key_lt _ _).mp c))
        obtain ⟨p, hp, lp, h⟩ := this
        exact absurd h (g_mem l p hp lp)
    · exact key_inj c
    · exact absurd (g_min c) no
  · intro e
    refine ⟨fun ⟨p, hp, lp, h⟩ => g_mem l p hp lp (h.trans e.symm), fun c hc d hd k => ?_⟩
    rw [enum_iff hl hm hg hc hd]
    refine g_min ?_
    rw [e]; exact (key_lt _ _).mpr k

/-- **The rule computes the enumeration of pairs.** -/
theorem good : ∀ l : Ordinal.{u}, Lim l → Good N l := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    have lt (j : ℕ) (hj : 1 ≤ j) : l < l + j := lt_add_of_pos_right _ (by exact_mod_cast hj)
    have hle := g_le l
    constructor
    · ext x
      refine (T_op hl (j := 1) le_rfl (by norm_num) x).trans ?_
      simp only [Op, mem_Iio]
      constructor
      · rintro ⟨-, a, ha, b, hb, le, hx⟩
        rw [least_iff hl le_self_add ih ha hb] at le
        rw [le]; exact hx
      · intro hx
        have h1 := hle.1.trans_lt (lt 1 le_rfl)
        have h2 := hle.2.trans_lt (lt 1 le_rfl)
        exact ⟨(hx.trans_le hle.1).trans (lt 2 (by norm_num)), _, h1, _, h2,
          (least_iff hl le_self_add ih h1 h2).mpr rfl, hx⟩
    · ext x
      refine (T_op hl (j := 2) (by norm_num) (by norm_num) x).trans ?_
      simp only [Op, mem_Iio]
      constructor
      · rintro ⟨-, a, ha, b, hb, le, hx⟩
        rw [least_iff hl le_self_add ih ha hb] at le
        rw [le]; exact hx
      · intro hx
        have h1 := hle.1.trans_lt (lt 2 (by norm_num))
        have h2 := hle.2.trans_lt (lt 2 (by norm_num))
        exact ⟨(hx.trans_le hle.2).trans (lt 3 (by norm_num)), _, h1, _, h2,
          (least_iff hl le_self_add ih h1 h2).mpr rfl, hx⟩

theorem two_iff {m x : Ordinal.{u}} (hx : x + (3 : ℕ) < m) (F : Ordinal.{u} → Ordinal.{u} → Prop) :
    Two (In N) m x F ↔ F (pi1 x) (pi2 x) := by
  have h1 := (pi1_le x).trans_lt (shift hx).2
  have h2 := (pi2_le x).trans_lt (shift hx).2
  constructor
  · rintro ⟨a, ha, b, hb, ea, eb, f⟩
    rw [ent1 (good x) hx ha] at ea
    rw [ent2 (good x) hx hb] at eb
    rw [← ea, ← eb]; exact f
  · exact fun f => ⟨_, h1, _, h2, (ent1 (good x) hx h1).mpr rfl, (ent2 (good x) hx h2).mpr rfl, f⟩

/-- c and y are related by the set X. -/
def Re (X : Set Ordinal.{u}) (c y : Ordinal.{u}) : Prop := ∃ p ∈ X, pi1 p = c ∧ pi2 p = y

theorem rel_iff {m l c y w : Ordinal.{u}} (hl : Lim l) (hm : l ≤ m) (hc : c < m) (hy : y < m) :
    Rel' (In N) m l c y w ↔ Re (T N w ∩ Iio l) c y := by
  refine exists_congr fun p => ?_
  constructor
  · rintro ⟨hp, a, b, h⟩
    have h3 := (lim_add hl hp 3).trans_le hm
    exact ⟨⟨h, hp⟩, ((ent1 (good p) h3 hc).mp a).symm, ((ent2 (good p) h3 hy).mp b).symm⟩
  · rintro ⟨⟨h, hp⟩, a, b⟩
    have h3 := (lim_add hl hp 3).trans_le hm
    exact ⟨hp, (ent1 (good p) h3 hc).mpr a.symm, (ent2 (good p) h3 hy).mpr b.symm, h⟩

end Values

/-! ### Sets between two closed ordinals -/

section Between
variable {N : Set (Set Ordinal.{u})} {d d' : Ordinal.{u}}

variable (N d d') in
/-- X is a set of the hierarchy with a number from δ on and below δ'. -/
def Num (X : Set Ordinal.{u}) : Prop := ∃ b, d ≤ b ∧ b < d' ∧ T N b = X

variable (hd : Closed d) (hd' : Closed d') (h : d < d')
include hd'

/-- Two numbers below δ', one of them from δ on, are the entries of a limit between δ and δ'. -/
theorem args {a b : Ordinal.{u}} (ha : a < d') (hb : b < d') (l : d ≤ a ∨ d ≤ b) :
    ∃ l, d ≤ l ∧ l < d' ∧ Lim l ∧ pi1 l = a ∧ pi2 l = b := by
  obtain ⟨p, hp, lp, e1, e2⟩ := hd'.pair ha hb
  refine ⟨p, ?_, hp, lp, e1, e2⟩
  rcases l with l | l
  · exact l.trans (e1 ▸ pi1_le p)
  · exact l.trans (e2 ▸ pi2_le p)

/-- One of the operations, applied after a limit. -/
theorem apply {l : Ordinal.{u}} (h1 : d ≤ l) (h2 : l < d') (hl : Lim l) {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ 14) :
    Num N d d' {x | x < l + (j+1 : ℕ) ∧ Op (In N) (fun x => T N x ∈ N) j x (l + j) l} :=
  ⟨_, h1.trans le_self_add, lim_add hd'.1 h2 _, by ext x; exact T_op hl j1 j2 x⟩

theorem three {l x : Ordinal.{u}} {j : ℕ} (j4 : 4 ≤ j) (hx : x ≤ l) : x + (3 : ℕ) < l + j := by
  refine lt_of_le_of_lt (add_le_add_left hx _) ?_
  rw [add_lt_add_iff_left]; exact_mod_cast j4

theorem Num.diff {X Y : Set Ordinal.{u}} (hX : Num N d d' X) (hY : Num N d d' Y) : Num N d d' (X \ Y) := by
  obtain ⟨a, a1, a2, rfl⟩ := hX
  obtain ⟨b, b1, b2, rfl⟩ := hY
  obtain ⟨l, l1, l2, hl, rfl, rfl⟩ := args hd' a2 b2 (.inl a1)
  convert apply (N := N) hd' l1 l2 hl (j := 4) (by norm_num) (by norm_num) using 1
  ext x
  simp only [Op, mem_setOf_eq, two_iff (three hd' (le_refl 4) (le_refl l))]
  exact ⟨fun m => ⟨((T_sub _ m.1).trans_le (pi1_le l)).trans_le le_self_add, m⟩, fun m => m.2⟩

theorem Num.inter {X Y : Set Ordinal.{u}} (hX : Num N d d' X) (hY : Num N d d' Y) : Num N d d' (X ∩ Y) := by
  rw [← sdiff_sdiff_right_self]
  exact hX.diff hd' (hX.diff hd' hY)

include hd h

theorem num_all : Num N d d' (Iio d) := ⟨d, le_rfl, h, T_lim hd.1⟩

/-- The set given by an operation without arguments, over δ itself. -/
theorem num_base {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ 14) {Q : Ordinal.{u} → Prop}
    (hQ : ∀ x < d, Op (In N) (fun x => T N x ∈ N) j x (d + j) d ↔ Q x) : Num N d d' {x | x < d ∧ Q x} := by
  convert (apply (N := N) hd' le_rfl h hd.1 j1 j2).inter hd' (num_all hd hd' h) using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.trans_le le_self_add, (hQ x h1).mpr h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨h1, (hQ x h1).mp h2⟩

/-- The set given by an operation with two arguments, cut at δ. -/
theorem num_app {a b : Ordinal.{u}} (ha : a < d') (hb : b < d') (l : d ≤ a ∨ d ≤ b) {j : ℕ} (j1 : 1 ≤ j)
    (j2 : j ≤ 14) {Q : Ordinal.{u} → Prop} (hQ : ∀ l, d ≤ l → Lim l → pi1 l = a → pi2 l = b → ∀ x < d,
      Op (In N) (fun x => T N x ∈ N) j x (l + j) l ↔ Q x) : Num N d d' {x | x < d ∧ Q x} := by
  obtain ⟨l, l1, l2, hl, e1, e2⟩ := args hd' ha hb l
  convert (apply (N := N) hd' l1 l2 hl j1 j2).inter hd' (num_all hd hd' h) using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(h1.trans_le l1).trans_le le_self_add, (hQ l l1 hl e1 e2 x h1).mpr h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨h1, (hQ l l1 hl e1 e2 x h1).mp h2⟩

omit hd h in
theorem four {l x : Ordinal.{u}} {j : ℕ} (j4 : 4 ≤ j) (hx : x < d) (hl : d ≤ l) : x + (3 : ℕ) < l + j :=
  three hd' j4 (hx.le.trans hl)

theorem num_lt : Num N d d' {x | x < d ∧ pi1 x < pi2 x} := by
  refine num_base hd hd' h (j := 5) (by norm_num) (by norm_num) fun x hx => ?_
  simp only [Op, two_iff (four hd' (show 4 ≤ 5 by norm_num) hx le_rfl), hx, true_and]

theorem num_mem : Num N d d' {x | x < d ∧ pi1 x ∈ T N (pi2 x)} := by
  refine num_base hd hd' h (j := 6) (by norm_num) (by norm_num) fun x hx => ?_
  simp only [Op, two_iff (four hd' (show 4 ≤ 6 by norm_num) hx le_rfl), hx, true_and]

theorem num_big : Num N d d' {x | x < d ∧ T N x ∈ N} := by
  refine num_base hd hd' h (j := 7) (by norm_num) (by norm_num) fun x hx => ?_
  simp only [Op, hx, true_and]

theorem num_fst : Num N d d' {x | x < d ∧ pi2 x = pi1 (pi1 x)} := by
  refine num_base hd hd' h (j := 8) (by norm_num) (by norm_num) fun x hx => ?_
  have k := four hd' (show 4 ≤ 8 by norm_num) hx le_rfl
  simp only [Op, two_iff k, hx, true_and]
  exact ent1 (good _) (four hd' (by norm_num) ((pi1_le x).trans_lt hx) le_rfl)
    ((pi2_le x).trans_lt (shift k).2)

theorem num_snd : Num N d d' {x | x < d ∧ pi2 x = pi2 (pi1 x)} := by
  refine num_base hd hd' h (j := 9) (by norm_num) (by norm_num) fun x hx => ?_
  have k := four hd' (show 4 ≤ 9 by norm_num) hx le_rfl
  simp only [Op, two_iff k, hx, true_and]
  exact ent2 (good _) (four hd' (by norm_num) ((pi1_le x).trans_lt hx) le_rfl)
    ((pi2_le x).trans_lt (shift k).2)

omit hd hd' h in
theorem re_cut {X : Set Ordinal.{u}} (hX : X ⊆ Iio d) {l : Ordinal.{u}} (hl : d ≤ l) : X ∩ Iio l = X :=
  inter_eq_left.mpr fun _ m => (hX m).trans_le hl

omit hd hd' h in
theorem re_lt {X : Set Ordinal.{u}} (hX : X ⊆ Iio d) {c y : Ordinal.{u}} (r : Re X c y) : c < d ∧ y < d := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨(pi1_le p).trans_lt (hX hp), (pi2_le p).trans_lt (hX hp)⟩

theorem Num.comp {X Y : Set Ordinal.{u}} (hX : Num N d d' X) (hY : Num N d d' Y) (sX : X ⊆ Iio d) (sY : Y ⊆ Iio d) :
    Num N d d' {x | x < d ∧ ∃ y, Re X (pi1 x) y ∧ Re Y y (pi2 x)} := by
  obtain ⟨a, a1, a2, rfl⟩ := hX
  obtain ⟨b, b1, b2, rfl⟩ := hY
  refine num_app hd hd' h a2 b2 (.inl a1) (j := 10) (by norm_num) (by norm_num) fun l l1 hl e1 e2 x hx => ?_
  have k := four hd' (show 4 ≤ 10 by norm_num) hx l1
  have k' := three hd' (show 4 ≤ 10 by norm_num) (le_refl l)
  have x1 := (pi1_le x).trans_lt (shift k).2
  have x2 := (pi2_le x).trans_lt (shift k).2
  simp only [Op, two_iff k, two_iff k', hx.trans_le l1, true_and, e1, e2]
  refine exists_congr fun y => ?_
  constructor
  · rintro ⟨hy, r1, r2⟩
    have hy := hy.trans (shift k').2
    rw [rel_iff hl le_self_add x1 hy, re_cut sX l1] at r1
    rw [rel_iff hl le_self_add hy x2, re_cut sY l1] at r2
    exact ⟨r1, r2⟩
  · rintro ⟨r1, r2⟩
    have hy := (re_lt sX r1).2.trans_le l1
    refine ⟨hy, ?_, ?_⟩
    · rw [rel_iff hl le_self_add x1 (hy.trans (shift k').2), re_cut sX l1]; exact r1
    · rw [rel_iff hl le_self_add (hy.trans (shift k').2) x2, re_cut sY l1]; exact r2

theorem Num.fork {X Y : Set Ordinal.{u}} (hX : Num N d d' X) (hY : Num N d d' Y) (sX : X ⊆ Iio d) (sY : Y ⊆ Iio d) :
    Num N d d' {x | x < d ∧ Re X (pi1 x) (pi1 (pi2 x)) ∧ Re Y (pi1 x) (pi2 (pi2 x))} := by
  obtain ⟨a, a1, a2, rfl⟩ := hX
  obtain ⟨b, b1, b2, rfl⟩ := hY
  refine num_app hd hd' h a2 b2 (.inl a1) (j := 11) (by norm_num) (by norm_num) fun l l1 hl e1 e2 x hx => ?_
  have k := four hd' (show 4 ≤ 11 by norm_num) hx l1
  have k' := three hd' (show 4 ≤ 11 by norm_num) (le_refl l)
  have k2 := four hd' (show 4 ≤ 11 by norm_num) ((pi2_le x).trans_lt hx) l1
  have x1 := (pi1_le x).trans_lt (shift k).2
  simp only [Op, two_iff k, two_iff k', two_iff k2, hx.trans_le l1, true_and, e1, e2]
  rw [rel_iff hl le_self_add x1 ((pi1_le _).trans_lt (shift k2).2), re_cut sX l1,
    rel_iff hl le_self_add x1 ((pi2_le _).trans_lt (shift k2).2), re_cut sY l1]

theorem Num.pre {X Y : Set Ordinal.{u}} (hX : Num N d d' X) (hY : Num N d d' Y) (sX : X ⊆ Iio d) :
    Num N d d' {x | x < d ∧ ∃ w ∈ Y, Re X x w} := by
  obtain ⟨a, a1, a2, rfl⟩ := hX
  obtain ⟨b, b1, b2, rfl⟩ := hY
  refine num_app hd hd' h a2 b2 (.inl a1) (j := 12) (by norm_num) (by norm_num) fun l l1 hl e1 e2 x hx => ?_
  have k' := three hd' (show 4 ≤ 12 by norm_num) (le_refl l)
  have hx' := (hx.trans_le l1).trans (shift k').2
  simp only [Op, two_iff k', hx.trans_le l1, true_and, e1, e2]
  refine exists_congr fun w => ?_
  constructor
  · rintro ⟨hw, r, m⟩
    rw [rel_iff hl le_self_add hx' (hw.trans (shift k').2), re_cut sX l1] at r
    exact ⟨m, r⟩
  · rintro ⟨m, r⟩
    have hw := (re_lt sX r).2.trans_le l1
    refine ⟨hw, ?_, m⟩
    rw [rel_iff hl le_self_add hx' (hw.trans (shift k').2), re_cut sX l1]; exact r

theorem Num.dom {X : Set Ordinal.{u}} (hX : Num N d d' X) (sX : X ⊆ Iio d) :
    Num N d d' {x | x < d ∧ ∃ p ∈ X, pi1 p = x} := by
  obtain ⟨a, a1, a2, rfl⟩ := hX
  refine num_app hd hd' h a2 a2 (.inl a1) (j := 13) (by norm_num) (by norm_num) fun l l1 hl e1 e2 x hx => ?_
  have k' := three hd' (show 4 ≤ 13 by norm_num) (le_refl l)
  have hx' := (hx.trans_le l1).trans (shift k').2
  simp only [Op, two_iff k', hx.trans_le l1, true_and, e1]
  refine exists_congr fun p => ?_
  constructor
  · rintro ⟨hp, e, m⟩
    rw [ent1 (good p) ((lim_add hl hp 3).trans_le le_self_add) hx'] at e
    exact ⟨m, e.symm⟩
  · rintro ⟨m, e⟩
    have hp := (sX m).trans_le l1
    exact ⟨hp, (ent1 (good p) ((lim_add hl hp 3).trans_le le_self_add) hx').mpr e.symm, m⟩

theorem Num.sect {Y : Set Ordinal.{u}} (hY : Num N d d' Y) (sY : Y ⊆ Iio d) {c : Ordinal.{u}} (hc : c < d) :
    Num N d d' {x | x < d ∧ Re Y c x} := by
  obtain ⟨b, b1, b2, rfl⟩ := hY
  refine num_app hd hd' h (hc.trans h) b2 (.inr b1) (j := 14) (by norm_num) (by norm_num)
    fun l l1 hl e1 e2 x hx => ?_
  have k' := three hd' (show 4 ≤ 14 by norm_num) (le_refl l)
  simp only [Op, two_iff k', hx.trans_le l1, true_and, e1, e2]
  rw [rel_iff hl le_self_add ((hc.trans_le l1).trans (shift k').2) ((hx.trans_le l1).trans (shift k').2), re_cut sY l1]

/-! ### Tuples -/

omit hd hd' h

/-- The tuple with the code c. -/
noncomputable def dec : ∀ n : ℕ, Ordinal.{u} → Fin n → Ordinal.{u}
  | 0, _ => Fin.elim0
  | n+1, c => Fin.snoc (dec n (pi1 c)) (pi2 c)

theorem dec_le : ∀ (n : ℕ) (c : Ordinal.{u}) (i : Fin n), dec n c i ≤ c
  | 0, _, i => i.elim0
  | n+1, c, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [dec] using pi2_le c
    · simpa [dec] using (dec_le n (pi1 c) j).trans (pi1_le c)

/-- The tuple in the structure of the ordinals below δ. -/
noncomputable def tup' (n : ℕ) (c : Iio d) : Fin n → Iio d := fun i => ⟨dec n c.1 i, (dec_le n c.1 i).trans_lt c.2⟩

theorem tup_succ (n : ℕ) (c : Iio d) : tup' (n+1) c =
    (Fin.snoc (tup' n ⟨pi1 c.1, (pi1_le _).trans_lt c.2⟩) ⟨pi2 c.1, (pi2_le _).trans_lt c.2⟩ : Fin (n+1) → Iio d) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; exact Subtype.ext (by simp [tup', dec])
  · rw [Fin.snoc_castSucc]; exact Subtype.ext (by simp [tup', dec])

include hd

/-- Every tuple has a code. -/
theorem code : ∀ (n : ℕ) (v : Fin n → Iio d), ∃ c : Iio d, tup' n c = v
  | 0, v => ⟨⟨0, pos_iff_ne_zero.mpr ((lim_iff d).mp hd.1).1⟩, funext fun i => i.elim0⟩
  | n+1, v => by
    obtain ⟨c, hc⟩ := code n (Fin.init v)
    obtain ⟨p, hp, -, e1, e2⟩ := hd.pair c.2 (v (Fin.last n)).2
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [tup_succ]
    have a : (⟨pi1 p, (pi1_le _).trans_lt hp⟩ : Iio d) = c := Subtype.ext e1
    have b : (⟨pi2 p, (pi2_le _).trans_lt hp⟩ : Iio d) = v (Fin.last n) := Subtype.ext e2
    rw [a, b, hc]
    exact Fin.snoc_init_self v

/-- The graph of the i-th entry. -/
def Graph (d : Ordinal.{u}) (n : ℕ) (i : Fin n) : Set Ordinal.{u} := {x | x < d ∧ pi2 x = dec n (pi1 x) i}

theorem graph_iff {n : ℕ} (i : Fin n) {c y : Ordinal.{u}} (hc : c < d) : Re (Graph d n i) c y ↔ y = dec n c i := by
  constructor
  · rintro ⟨p, ⟨-, e⟩, rfl, rfl⟩; exact e
  · rintro rfl
    obtain ⟨p, hp, -, e1, e2⟩ := hd.pair hc ((dec_le n c i).trans_lt hc)
    exact ⟨p, ⟨hp, by rw [e1, e2]⟩, e1, e2⟩

omit hd in
theorem graph_sub (n : ℕ) (i : Fin n) : Graph d n i ⊆ Iio d := fun _ m => m.1

include hd' h

theorem num_graph : ∀ (n : ℕ) (i : Fin n), Num N d d' (Graph d n i)
  | 0, i => i.elim0
  | n+1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · convert num_snd (N := N) hd hd' h using 1
      ext x; simp [Graph, dec]
    · convert (num_fst (N := N) hd hd' h).comp hd hd' h (num_graph n j) (fun _ m => m.1) (graph_sub n j) using 1
      ext x
      refine and_congr_right fun hx => ?_
      have h1 := (pi1_le x).trans_lt hx
      have h11 := (pi1_le (pi1 x)).trans_lt h1
      simp only [dec, Fin.snoc_castSucc]
      constructor
      · intro e
        obtain ⟨p, hp, -, e1, e2⟩ := hd.pair h1 h11
        exact ⟨_, ⟨p, ⟨hp, by rw [e1, e2]⟩, e1, e2⟩, (graph_iff hd j h11).mpr e⟩
      · rintro ⟨y, ⟨p, ⟨hp, e⟩, e1, rfl⟩, r⟩
        rw [e1] at e
        rw [e] at r
        exact (graph_iff hd j h11).mp r

/-- The codes of the tuples that satisfy φ. -/
def Codes (N : Set (Set Ordinal.{u})) (d : Ordinal.{u}) {n : ℕ} (φ : Lset.BoundedFormula Empty n) : Set Ordinal.{u} :=
  {c | ∃ hc : c < d, SatBelow (In N) (fun x => T N x ∈ N) d φ (tup' n ⟨c, hc⟩)}

/-- An atomic relation between two entries. -/
theorem num_atom {n : ℕ} (i j : Fin n) {Q : Ordinal.{u} → Ordinal.{u} → Prop}
    (hQ : Num N d d' {x | x < d ∧ Q (pi1 x) (pi2 x)}) :
    Num N d d' {c | c < d ∧ Q (dec n c i) (dec n c j)} := by
  convert ((num_graph (N := N) hd hd' h n i).fork hd hd' h (num_graph hd hd' h n j) (graph_sub n i)
    (graph_sub n j)).pre hd hd' h hQ (fun _ m => m.1) using 1
  ext c
  refine and_congr_right fun hc => ?_
  have li := (dec_le n c i).trans_lt hc
  have lj := (dec_le n c j).trans_lt hc
  constructor
  · intro q
    obtain ⟨w, hw, -, e1, e2⟩ := hd.pair li lj
    obtain ⟨p, hp, -, f1, f2⟩ := hd.pair hc hw
    refine ⟨w, ⟨hw, by rw [e1, e2]; exact q⟩, p, ⟨hp, ?_, ?_⟩, f1, f2⟩
    · rw [f1, f2]; exact (graph_iff hd i hc).mpr e1
    · rw [f1, f2]; exact (graph_iff hd j hc).mpr e2
  · rintro ⟨w, ⟨hw, q⟩, p, ⟨hp, r1, r2⟩, rfl, rfl⟩
    rw [← (graph_iff hd i hc).mp r1, ← (graph_iff hd j hc).mp r2]
    exact q

/-- **Every formula defines a set of the hierarchy.** -/
theorem num_codes : ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n), Num N d d' (Codes N d φ) := by
  have all := num_all (N := N) hd hd' h
  have lt {n : ℕ} (i j : Fin n) := num_atom (N := N) hd hd' h i j (num_lt hd hd' h)
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    convert all.diff hd' all using 1
    ext c; exact ⟨fun ⟨_, f⟩ => f.elim, fun m => absurd m.1 m.2⟩
  · intro n i j
    convert (all.diff hd' (lt i j)).diff hd' (lt j i) using 1
    ext c
    constructor
    · rintro ⟨hc, e⟩
      have e : dec n c i = dec n c j := congrArg Subtype.val e
      exact ⟨⟨hc, fun m => absurd m.2 (e ▸ lt_irrefl _)⟩, fun m => absurd m.2 (e ▸ lt_irrefl _)⟩
    · rintro ⟨⟨hc, a⟩, b⟩
      refine ⟨hc, Subtype.ext (le_antisymm (not_lt.mp fun l => b ⟨hc, l⟩) (not_lt.mp fun l => a ⟨hc, l⟩))⟩
  · intro n i j
    convert lt i j using 1
    ext c; exact ⟨fun ⟨hc, l⟩ => ⟨hc, l⟩, fun ⟨hc, l⟩ => ⟨hc, l⟩⟩
  · intro n i j
    convert num_atom (N := N) hd hd' h i j (Q := fun x y => x ∈ T N y) (num_mem hd hd' h) using 1
    ext c; exact ⟨fun ⟨hc, l⟩ => ⟨hc, l⟩, fun ⟨hc, l⟩ => ⟨hc, l⟩⟩
  · intro n i
    convert (num_graph (N := N) hd hd' h n i).pre hd hd' h (num_big hd hd' h) (graph_sub n i) using 1
    ext c
    constructor
    · rintro ⟨hc, l⟩
      exact ⟨hc, _, ⟨(dec_le n c i).trans_lt hc, l⟩, (graph_iff hd i hc).mpr rfl⟩
    · rintro ⟨hc, w, ⟨-, l⟩, r⟩
      rw [(graph_iff hd i hc).mp r] at l
      exact ⟨hc, l⟩
  · intro n φ ψ a b
    convert all.diff hd' (a.diff hd' b) using 1
    ext c
    constructor
    · rintro ⟨hc, i⟩
      exact ⟨hc, fun ⟨⟨_, x⟩, y⟩ => y ⟨hc, i x⟩⟩
    · rintro ⟨hc, no⟩
      refine ⟨hc, fun x => ?_⟩
      by_contra y
      exact no ⟨⟨hc, x⟩, fun ⟨_, y'⟩ => y y'⟩
  · intro n φ a
    convert all.diff hd' ((all.diff hd' a).dom hd hd' h fun _ m => m.1) using 1
    ext c
    constructor
    · rintro ⟨hc, i⟩
      refine ⟨hc, ?_⟩
      rintro ⟨-, p, ⟨hp, no⟩, rfl⟩
      refine no ⟨hp, ?_⟩
      have := i ⟨pi2 p, (pi2_le p).trans_lt hp⟩
      rw [tup_succ]; exact this
    · rintro ⟨hc, no⟩
      refine ⟨hc, fun x => ?_⟩
      by_contra f
      obtain ⟨p, hp, -, e1, e2⟩ := hd.pair (show c < d from hc) x.2
      refine no ⟨hc, p, ⟨hp, fun ⟨_, s⟩ => f ?_⟩, e1⟩
      rw [tup_succ] at s
      have a : (⟨pi1 p, (pi1_le _).trans_lt hp⟩ : Iio d) = ⟨c, hc⟩ := Subtype.ext e1
      have b : (⟨pi2 p, (pi2_le _).trans_lt hp⟩ : Iio d) = x := Subtype.ext e2
      simp only [a, b] at s
      exact s

/-- **The definable subsets of a closed level appear before the next closed level**, with parameters. -/
theorem next_level {n : ℕ} (φ : Lset.BoundedFormula Empty (n+1)) (v : Fin n → Iio d) :
    ∃ b, d ≤ b ∧ b < d' ∧ T N b =
      {x | ∃ hx : x < d, SatBelow (In N) (fun x => T N x ∈ N) d φ (Fin.snoc v ⟨x, hx⟩)} := by
  obtain ⟨c, rfl⟩ := code hd n v
  change Num N d d' _
  convert (num_codes (N := N) hd hd' h _ φ).sect hd hd' h (fun _ m => m.1) c.2 using 1
  ext x
  constructor
  · rintro ⟨hx, s⟩
    obtain ⟨p, hp, -, e1, e2⟩ := hd.pair c.2 hx
    refine ⟨hx, p, ⟨hp, ?_⟩, e1, e2⟩
    rw [tup_succ]
    have a : (⟨pi1 p, (pi1_le _).trans_lt hp⟩ : Iio d) = c := Subtype.ext e1
    have b : (⟨pi2 p, (pi2_le _).trans_lt hp⟩ : Iio d) = ⟨x, hx⟩ := Subtype.ext e2
    simp only [a, b]; exact s
  · rintro ⟨hx, p, ⟨hp, s⟩, e1, e2⟩
    refine ⟨hx, ?_⟩
    rw [tup_succ] at s
    have a : (⟨pi1 p, (pi1_le _).trans_lt hp⟩ : Iio d) = c := Subtype.ext e1
    have b : (⟨pi2 p, (pi2_le _).trans_lt hp⟩ : Iio d) = ⟨x, hx⟩ := Subtype.ext e2
    simp only [a, b] at s; exact s

end Between

/-- Each set is definable over the level at its number, by the rule and without parameters. -/
theorem level_definable (N : Set (Set Ordinal.{u})) (b : Ordinal.{u}) :
    T N b = {x | ∃ hx : x < b, SatBelow (In N) (fun x => T N x ∈ N) b pairRule fun _ => ⟨x, hx⟩} := by
  ext x; exact hier_eq pairRule N x b

end LogicUnity.CrossRepo.MainCoitPart
