import LogicUnity.CrossRepo.RoadNamesInfo
/-!
# A hydra whose copies go two levels up

Ordered trees, the head farthest to the right is cut. If it has height 1 it falls away; at height 2 its parent is copied beside itself, as usual; at height ≥ 3 the tree above its *grandparent* is copied (after the cut), beside the grandparent.
Forests are built from `o` (empty) by `c T v`: one more tree v at the right end; a tree is the forest of its subtrees.

* **`rank_eq`**: the rank is `R`, found with two auxiliary values `d` and `h`:
  - R(T,v) = R(T) + ω^d(v),
  - d(V,u) = d(V) + 1 + h(u),
  - h(U,y) = (h(U) + 1)·ω^h(y), and all three are 0 for the empty forest.
* **`not_one_value`**: the rank of (T,v) is not a function of the ranks of T and v; `not_finite_cases`: not even with finitely many cases, however chosen.
The formula was found by a program that sees only the steps (`foothills/Q/findvalues.py`).
-/
namespace LogicUnity.CrossRepo.RoadFootUpTwo
open Ordinal Order
open scoped Ordinal

inductive F | o | c (T v : F)
open F

noncomputable def h : F → Ordinal.{0} | o => 0 | c U y => (h U + 1) * ω ^ h y
noncomputable def d : F → Ordinal.{0} | o => 0 | c V u => d V + (1 + h u)
noncomputable def R : F → Ordinal.{0} | o => 0 | c T v => R T + ω ^ d v

/-- n copies of v to the right of T -/
def cp (T v : F) : ℕ → F | 0 => T | n + 1 => c (cp T v n) v

def step (n : ℕ) : F → F
  | o => o
  | c T o => T
  | c T (c X o) => cp T X (n + 1)
  | c T (c V (c U o)) => cp T (c V U) (n + 1)
  | c T (c V (c U (c X y))) => c T (step n (c V (c U (c X y))))

def Rel (y x : F) : Prop := x ≠ o ∧ ∃ n, y = step n x

/-- the values of f at the steps of t lie below f t and come arbitrarily near -/
def Lim (f : F → Ordinal.{0}) (t : F) : Prop := (∀ n, f (step n t) < f t) ∧ ∀ a < f t, ∃ n, a < f (step n t)

theorem Lim.isLimit {f : F → Ordinal.{0}} {t : F} (H : Lim f t) : IsSuccLimit (f t) := by
  refine isSuccLimit_iff.2 ⟨fun hm => ?_, isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
  · have := H.1 0; rw [show f t = 0 by simpa using hm] at this; exact absurd this (by simp)
  · obtain ⟨n, hn⟩ := H.2 a ha
    exact (succ_le_of_lt hn).trans_lt (H.1 n)

theorem Lim.comp {f f' : F → Ordinal.{0}} {t t' : F} {g : Ordinal.{0} → Ordinal.{0}} (hg : IsNormal g) (H : Lim f t)
    (h1 : f' t' = g (f t)) (h2 : ∀ n, f' (step n t') = g (f (step n t))) : Lim f' t' := by
  refine ⟨fun n => by rw [h1, h2]; exact hg.strictMono (H.1 n), fun a ha => ?_⟩
  rw [h1] at ha
  obtain ⟨b, hb, hab⟩ := (hg.lt_iff_exists_lt H.isLimit).1 ha
  obtain ⟨n, hn⟩ := H.2 b hb
  exact ⟨n, by rw [h2]; exact hab.trans (hg.strictMono hn)⟩

theorem nR (a : Ordinal.{0}) : IsNormal fun x : Ordinal.{0} => a + ω ^ x := (isNormal_add_right a).comp (isNormal_opow one_lt_omega0)
theorem nd (a : Ordinal.{0}) : IsNormal fun x : Ordinal.{0} => a + (1 + x) := (isNormal_add_right a).comp (isNormal_add_right 1)
theorem nh (a : Ordinal.{0}) : IsNormal fun x : Ordinal.{0} => (a + 1) * ω ^ x :=
  (isNormal_mul_right (by simp)).comp (isNormal_opow one_lt_omega0)

theorem R_cp (T v : F) (n : ℕ) : R (cp T v n) = R T + ω ^ d v * n := by
  induction n with
  | zero => simp [cp]
  | succ n ih => rw [cp, R, ih, add_assoc, Nat.cast_succ, mul_add_one]
theorem d_cp (T v : F) (n : ℕ) : d (cp T v n) = d T + (1 + h v) * n := by
  induction n with
  | zero => simp [cp]
  | succ n ih => rw [cp, d, ih, add_assoc, Nat.cast_succ, mul_add_one]

/-- copies: from a·n to a·ω behind a fixed beginning -/
theorem near (a b : Ordinal.{0}) (hb : 0 < b) : (∀ n : ℕ, a + b * n < a + b * ω) ∧ ∀ x < a + b * ω, ∃ n : ℕ, x < a + b * n := by
  refine ⟨fun n => by gcongr; exact natCast_lt_omega0 n, fun x hx => ?_⟩
  have hn : IsNormal fun y : Ordinal.{0} => a + b * y := (isNormal_add_right a).comp (isNormal_mul_right hb)
  obtain ⟨y, hy, hxy⟩ := (hn.lt_iff_exists_lt isSuccLimit_omega0).1 hx
  obtain ⟨n, rfl⟩ := lt_omega0.1 hy
  exact ⟨n, hxy⟩

theorem R_base (T v v' : F) (hs : d v = d v' + 1) (st : ∀ n, step n (c T v) = cp T v' (n + 1)) : Lim R (c T v) := by
  obtain ⟨h1, h2⟩ := near (R T) (ω ^ d v') (opow_pos _ omega0_pos)
  have e : R (c T v) = R T + ω ^ d v' * ω := by rw [R, hs, opow_add, opow_one]
  refine ⟨fun n => by rw [st, R_cp, e]; exact h1 _, fun a ha => ?_⟩
  rw [e] at ha; obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨n, ?_⟩
  rw [st, R_cp]; refine hn.trans_le ?_
  gcongr; exact Nat.le_succ n

/-- the same for h, where copies multiply: p ↦ (p+1)·ω^a -/
theorem h_cp (A y : F) (hy : 1 ≤ h y) : (∀ n, h (cp A y n) < (h A + 1) * ω ^ (h y * ω)) ∧ ∀ n : ℕ, (h A + 1) * ω ^ (h y * n) ≤ h (cp A y n) + 1 := by
  have hp : 0 < h y := lt_of_lt_of_le one_pos hy
  have hn : IsNormal fun x : Ordinal.{0} => (h A + 1) * ω ^ (h y * x) := (nh (h A)).comp (isNormal_mul_right hp)
  have hl : IsSuccLimit ((h A + 1) * ω ^ (h y * ω)) := hn.map_isSuccLimit isSuccLimit_omega0
  constructor
  · intro n
    induction n with
    | zero =>
      show h A < _
      calc h A < h A + 1 := lt_add_one _
        _ = (h A + 1) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr; exact one_le_iff_pos.2 (opow_pos _ omega0_pos)
    | succ n ih =>
      have := hl.succ_lt ih
      rw [succ_eq_add_one] at this
      obtain ⟨z, hz, hlt⟩ := (hn.lt_iff_exists_lt isSuccLimit_omega0).1 this
      show (h (cp A y n) + 1) * ω ^ h y < _
      calc (h (cp A y n) + 1) * ω ^ h y ≤ (h A + 1) * ω ^ (h y * z) * ω ^ h y := by gcongr
        _ = (h A + 1) * ω ^ (h y * (z + 1)) := by rw [mul_assoc, ← opow_add, mul_add_one]
        _ < _ := hn.strictMono (show z + 1 < ω from by simpa using isSuccLimit_omega0.succ_lt hz)
  · intro n
    induction n with
    | zero => simp [cp]
    | succ n ih =>
      show _ ≤ (h (cp A y n) + 1) * ω ^ h y + 1
      calc (h A + 1) * ω ^ (h y * ((n + 1 : ℕ) : Ordinal)) = (h A + 1) * ω ^ (h y * n) * ω ^ h y := by
            rw [Nat.cast_succ, mul_add_one, opow_add, mul_assoc]
        _ ≤ (h (cp A y n) + 1) * ω ^ h y := by gcongr
        _ ≤ _ := le_self_add

theorem h_pos (V U : F) : 1 ≤ h (c V U) := by
  rw [h]
  calc (1 : Ordinal) = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := mul_le_mul' le_add_self (one_le_iff_pos.2 (opow_pos _ omega0_pos))
theorem h_leaf (V U : F) : h (c V (c U o)) = h (c V U) * ω := by simp only [h, opow_zero, mul_one, opow_add, opow_one, mul_assoc]

theorem h_base (A V U : F) : Lim h (c A (c V (c U o))) := by
  obtain ⟨h1, h2⟩ := h_cp A (c V U) (h_pos V U)
  have e : h (c A (c V (c U o))) = (h A + 1) * ω ^ (h (c V U) * ω) := by rw [h, h_leaf]
  have hp : 0 < h (c V U) := lt_of_lt_of_le one_pos (h_pos V U)
  have hn : IsNormal fun x : Ordinal.{0} => (h A + 1) * ω ^ (h (c V U) * x) := (nh (h A)).comp (isNormal_mul_right hp)
  have hl : IsSuccLimit ((h A + 1) * ω ^ (h (c V U) * ω)) := hn.map_isSuccLimit isSuccLimit_omega0
  refine ⟨fun n => by rw [e]; exact h1 _, fun a ha => ?_⟩
  rw [e] at ha
  have := hl.succ_lt ha
  obtain ⟨z, hz, hlt⟩ := (hn.lt_iff_exists_lt isSuccLimit_omega0).1 this
  obtain ⟨n, rfl⟩ := lt_omega0.1 hz
  refine ⟨n, ?_⟩
  have h3 : succ a < h (cp A (c V U) (n + 1)) + 1 := hlt.trans_le (((hn.strictMono.monotone (by exact_mod_cast Nat.le_succ n))).trans (h2 (n + 1)))
  rw [succ_eq_add_one] at h3
  exact lt_of_add_lt_add_right h3

theorem one_add_mul_omega {a : Ordinal.{0}} (ha : 1 ≤ a) : (1 + a) * ω = 1 + a * ω := by
  apply le_antisymm
  · have : (1 + a) * ω ≤ a * 2 * ω := by
      gcongr
      calc 1 + a ≤ a + a := by gcongr
        _ = a * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
    refine this.trans ?_
    rw [mul_assoc, show (2 : Ordinal) * ω = ω from by exact_mod_cast natCast_mul_omega0 (n := 2) (by norm_num)]
    exact le_add_self
  · have h1 : (1 : Ordinal) + (1 + a) * ω = (1 + a) * ω := by
      apply one_add_of_omega0_le
      calc ω = 1 * ω := (one_mul _).symm
        _ ≤ _ := by gcongr; exact le_self_add
    calc 1 + a * ω ≤ 1 + (1 + a) * ω := by gcongr; exact le_add_self
      _ = _ := h1

theorem d_base (A V U : F) : Lim d (c A (c V (c U o))) := by
  obtain ⟨h1, h2⟩ := near (d A) (1 + h (c V U)) (lt_of_lt_of_le one_pos le_self_add)
  have e : d (c A (c V (c U o))) = d A + (1 + h (c V U)) * ω := by rw [d, h_leaf, one_add_mul_omega (h_pos V U)]
  refine ⟨fun n => by rw [e]; show d (cp A (c V U) (n + 1)) < _; rw [d_cp]; exact h1 _, fun a ha => ?_⟩
  rw [e] at ha; obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨n, ?_⟩
  show _ < d (cp A (c V U) (n + 1))
  rw [d_cp]; refine hn.trans_le ?_
  gcongr; exact Nat.le_succ n

/-- from height 3 on, all three values are limits of their values at the steps -/
theorem lim3 : ∀ (y T V U : F), Lim h (c T (c V (c U y))) ∧ Lim d (c T (c V (c U y))) ∧ Lim R (c T (c V (c U y)))
  | o, T, V, U => ⟨h_base T V U, d_base T V U, R_base T _ (c V U) (by simp only [d, h, opow_zero, mul_one, add_assoc]) fun _ => rfl⟩
  | c X y, T, V, U => by
    obtain ⟨i, j, _⟩ := lim3 y V U X
    exact ⟨i.comp (nh (h T)) rfl fun _ => rfl, i.comp (nd (d T)) rfl fun _ => rfl, j.comp (nR (R T)) rfl fun _ => rfl⟩

theorem R_step : ∀ t, t ≠ o → (∀ n, R (step n t) < R t) ∧ ∀ a < R t, ∃ n, a ≤ R (step n t)
  | o, ht => absurd rfl ht
  | c T o, _ => by
    have e : R (c T o) = R T + 1 := by simp [R, d]
    refine ⟨fun n => ?_, fun a ha => ⟨0, ?_⟩⟩
    · rw [e]; exact lt_add_one _
    · rw [e] at ha; show a ≤ R T; exact lt_succ_iff.1 (by simpa using ha)
  | c T (c X o), _ => by
    have := R_base T (c X o) X (by simp [d, h]) fun _ => rfl
    exact ⟨this.1, fun a ha => (this.2 a ha).imp fun _ => le_of_lt⟩
  | c T (c V (c U y)), _ => by
    have := (lim3 y T V U).2.2
    exact ⟨this.1, fun a ha => (this.2 a ha).imp fun _ => le_of_lt⟩

theorem rel_lt {y x : F} (H : Rel y x) : R y < R x := by
  obtain ⟨hx, n, rfl⟩ := H; exact (R_step x hx).1 n
instance : IsWellFounded F Rel := ⟨Subrelation.wf (fun H => rel_lt H) (InvImage.wf R lt_wf)⟩

/-- **The rank.** In particular all runs end. -/
theorem rank_eq (x : F) : IsWellFounded.rank Rel x = R x := by
  induction x using IsWellFounded.induction Rel with
  | _ x ih =>
    rw [IsWellFounded.rank_eq]
    apply le_antisymm
    · refine Ordinal.iSup_le fun y => ?_
      rw [ih y y.2]; exact succ_le_of_lt (rel_lt y.2)
    · refine le_of_forall_lt fun a ha => ?_
      have hx : x ≠ o := by rintro rfl; exact absurd ha (by simp [R])
      obtain ⟨n, hn⟩ := (R_step x hx).2 a ha
      have hr : Rel (step n x) x := ⟨hx, n, rfl⟩
      have := Ordinal.le_iSup (fun y : {y // Rel y x} => succ (IsWellFounded.rank Rel y)) ⟨_, hr⟩
      refine lt_of_lt_of_le ?_ this
      rw [ih _ hr]; exact lt_succ_of_le hn

/-! ## One value is not enough -/
def l1 : F := c o o
def l2 : F := c l1 o
/-- j subtrees with one point above, then one with two -/
def w (j : ℕ) : F := c (cp o l1 j) l2

theorem R_w (j : ℕ) : R (w j) = ω ^ (2 : Ordinal) := by
  have h1 : d l1 = 1 := by simp [l1, d, h]
  have h2 : d l2 = 2 := by simp only [l2, l1, d, h]; norm_num [one_add_one_eq_two]
  rw [w, R, R_cp, h1, h2, R, zero_add, opow_one]
  refine add_of_omega0_opow_le ?_ le_rfl
  rw [show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm, opow_add, opow_one]
  exact (mul_lt_mul_iff_right₀ omega0_pos).2 (natCast_lt_omega0 j)
theorem d_w (j : ℕ) : d (w j) = ((2 * j + 3 : ℕ) : Ordinal) := by
  have h1 : h l1 = 1 := by simp [l1, h]
  have h2 : h l2 = 2 := by simp only [l2, l1, h]; norm_num [one_add_one_eq_two]
  rw [w, d, d_cp, h1, h2, d, zero_add, one_add_one_eq_two]
  push_cast; rw [show (1 : Ordinal) + 2 = 3 from by exact_mod_cast rfl]
theorem R_top (j : ℕ) : R (c o (w j)) = ω ^ ((2 * j + 3 : ℕ) : Ordinal) := by rw [R, d_w, R, zero_add]

theorem R_top_inj : Function.Injective fun j => R (c o (w j)) := by
  intro i j hij
  simp only [R_top] at hij
  have := (opow_right_inj one_lt_omega0).1 hij
  have := Nat.cast_injective this; omega

/-- finitely many cases, chosen in any way, and any function for each case: impossible -/
theorem not_finite_cases {κ : Type} [Finite κ] (k : F → κ) (G : κ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) :
    ¬ ∀ T v, IsWellFounded.rank Rel (c T v) = G (k (c T v)) (IsWellFounded.rank Rel T) (IsWellFounded.rank Rel v) := by
  intro H
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ => k (c o (w j))
  apply hne; apply R_top_inj
  have hi := H o (w i); have hj := H o (w j)
  simp only [rank_eq, R_w] at hi hj
  show R _ = R _
  rw [hi, hj, hij]
theorem not_one_value (G : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) :
    ¬ ∀ T v, IsWellFounded.rank Rel (c T v) = G (IsWellFounded.rank Rel T) (IsWellFounded.rank Rel v) :=
  not_finite_cases (κ := Unit) (fun _ => ()) fun _ => G

#print axioms rank_eq
#print axioms not_finite_cases
end LogicUnity.CrossRepo.RoadFootUpTwo
