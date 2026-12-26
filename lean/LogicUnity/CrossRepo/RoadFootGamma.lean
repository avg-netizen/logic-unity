import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic

/-!
# Copies raised by at most two, passing over at most one point: the ranks end exactly at `Γ₀`

A general system, one row of letters, changed at the end only. Words are written as ordered forests: a letter stands above the
last smaller letter before it, its jump is the difference; the letters 0 at the bottom count as jump 1. Here all jumps are 1 or 2. A call takes the last leaf. Jump 1: the leaf
goes and the point below it is copied beside itself. Jump 2: the leaf is replaced by a copy of what is around it, from the next
point below, or from one point further down if the point below the leaf has itself jump 2.

* `V`, `V_c`: ordinals below `Γ₀` that fall with every call.
* `G_self`: a lower estimate; the contents of a point of jump 2 act with their whole value as index of a Veblen function.
* `rank_top`: the word `0 3`, whose calls are `0 2 4 … 2k`, has rank exactly `Γ₀`.

That the calls `c` are those of the words was checked by program, not proved here.
-/

namespace LogicUnity.CrossRepo.RoadFootGamma
open Ordinal Order

/-- Ordered forests with two kinds of points: `n S X` is `S` and then a point of jump 1 with `X` above it, `d S X` the same with
jump 2. -/
inductive F | nil | n (S X : F) | d (S X : F)
open F
def repn (S X : F) : ℕ → F | 0 => S | k + 1 => n (repn S X k) X
def repd (S X : F) : ℕ → F | 0 => S | k + 1 => d (repd S X k) X
def tow (S : F) : ℕ → F | 0 => S | k + 1 => n S (tow S k)
def tw (S R : F) : ℕ → F | 0 => d S R | k + 1 => d S (n R (tw S R k))
/-- The `k`-th call. -/
def c : F → ℕ → F
  | nil, _ => nil
  | n S nil, _ => S
  | n S (n X nil), k => repn S X (k + 1)
  | n S X, k => n S (c X k)
  | d S nil, k => tow S k
  | d S (n R nil), k => repd S R (k + 1)
  | d S (d R nil), k => tw S R k
  | d S R, k => d S (c R k)

/-! ### Upper bound -/
noncomputable def idx (e t : Ordinal.{0}) : Ordinal.{0} := sInf {g | t < veblen e g}
/-- The value of `φ_e` that comes `g` places after the first one above `t`. -/
noncomputable def nx (e t g : Ordinal.{0}) : Ordinal.{0} := veblen e (idx e t + g)
theorem lt_idx (e t) : t < veblen e (idx e t) :=
  csInf_mem (s := {g | t < veblen e g}) ⟨t + 1, (lt_add_one t).trans_le (right_le_veblen _ _)⟩
theorem idx_le (e t) : idx e t ≤ t + 1 := csInf_le' ((lt_add_one t).trans_le (right_le_veblen _ _))
theorem lt_nx (e t g) : t < nx e t g := (lt_idx e t).trans_le ((veblen_right_strictMono e).monotone le_self_add)
theorem idx_veblen (e g) : idx e (veblen e g) = g + 1 := by
  apply le_antisymm
  · exact csInf_le' (veblen_right_strictMono e (lt_add_one g))
  · exact add_one_le_of_lt ((veblen_right_strictMono e).lt_iff_lt.1 (lt_idx e _))
theorem prin (e g : Ordinal.{0}) {x y} (hx : x < veblen e g) (hy : y < veblen e g) : x + y < veblen e g := by
  obtain ⟨a, ha⟩ := veblen_mem_range_opow e g
  simp only at ha; rw [← ha] at hx hy ⊢; exact isPrincipal_add_omega0_opow a hx hy
theorem fix {b e : Ordinal.{0}} (h : b < e) {g x} (hx : x < veblen e g) : veblen b x < veblen e g := by
  rw [← veblen_veblen_of_lt h g]; exact veblen_right_strictMono b hx
theorem one_lt {e g : Ordinal.{0}} (h : 0 < e) : 1 < veblen e g := by
  have := fix h (g := g) (x := 0) veblen_pos
  simpa [veblen_zero_apply] using this
theorem nx_lt {e' e t g' g : Ordinal.{0}} (h : e' < e) (hg : g' < nx e t g) : nx e' t g' < nx e t g := by
  refine fix h (prin _ _ ((idx_le _ _).trans_lt (prin _ _ (lt_nx e t g) (one_lt ((zero_le).trans_lt h)))) hg)

noncomputable def Ve : F → Ordinal.{0} × Ordinal.{0}
  | nil => (0, 1)
  | n S X => ((Ve S).1 + ω ^ (Ve X).1, (Ve S).2)
  | d S X => (nx (Ve X).2 (Ve S).1 (ω ^ (Ve X).1), (Ve S).2 + nx (Ve X).2 (Ve S).1 (ω ^ (Ve X).1))
noncomputable def V (Z : F) := (Ve Z).1
noncomputable def e (Z : F) := (Ve Z).2
theorem V_nil : V nil = 0 := rfl
theorem V_n (S X) : V (n S X) = V S + ω ^ V X := rfl
theorem V_d (S X) : V (d S X) = nx (e X) (V S) (ω ^ V X) := rfl
theorem e_nil : e nil = 1 := rfl
theorem e_n (S X) : e (n S X) = e S := rfl
theorem e_d (S X) : e (d S X) = e S + V (d S X) := rfl
theorem e_pos (Z) : 0 < e Z := by
  induction Z with
  | nil => rw [e_nil]; exact zero_lt_one
  | n S X ih _ => exact ih
  | d S X ih _ => rw [e_d]; exact ih.trans_le le_self_add

theorem V_repn (S X k) : V (repn S X k) = V S + ω ^ V X * k ∧ e (repn S X k) = e S := by
  induction k with
  | zero => simp [repn]
  | succ k ih => rw [repn, V_n, e_n, ih.1, ih.2, add_assoc]; push_cast; rw [mul_add, mul_one]; exact ⟨rfl, rfl⟩
theorem opow_mul_lt {v g : Ordinal.{0}} (h : v < g) (k : ℕ) : ω ^ v * k < ω ^ g := opow_mul_lt_opow (natCast_lt_omega0 k) h

theorem V_repd (S R k) : V (repd S R k) < nx (e R) (V S) (ω ^ (V R + 1)) ∧
    e (repd S R k) ≤ e S + nx (e R) (V S) (ω ^ (V R + 1)) := by
  set B := nx (e R) (V S) (ω ^ (V R + 1)) with hB
  have pr := isPrincipal_add_omega0_opow (V R + 1)
  have o1 : (1 : Ordinal.{0}) < ω ^ (V R + 1) := Ordinal.one_lt_opow.2 ⟨one_lt_omega0, by simp⟩
  have o2 : ω ^ V R < ω ^ (V R + 1) := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  have a : ∀ k, (idx (e R) (V (repd S R k)) < idx (e R) (V S) + ω ^ (V R + 1)) := by
    intro k
    induction k with
    | zero => exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    | succ k ih =>
      rw [repd, V_d, nx, idx_veblen]
      rcases lt_or_ge (idx (e R) (V (repd S R k))) (idx (e R) (V S)) with q | q
      · calc _ ≤ idx (e R) (V S) + ω ^ V R + 1 := by gcongr
          _ < _ := by rw [add_assoc]; exact (add_lt_add_iff_left _).2 (pr o2 o1)
      · obtain ⟨h, hh⟩ := exists_add_of_le q
        rw [hh] at ih ⊢
        rw [add_assoc, add_assoc]
        exact (add_lt_add_iff_left _).2 (pr ((add_lt_add_iff_left _).1 ih) (pr o2 o1))
  have b : ∀ k, V (repd S R k) < B := by
    intro k
    cases k with
    | zero => exact lt_nx _ _ _
    | succ k =>
      rw [repd, V_d]
      refine veblen_right_strictMono _ ?_
      have := a (k + 1)
      rw [repd, V_d, nx, idx_veblen] at this
      exact (lt_add_one _).trans this
  have c : ∀ k, ∃ s < B, e (repd S R k) = e S + s := by
    intro k
    induction k with
    | zero => exact ⟨0, (zero_le).trans_lt (b 0), by simp [repd]⟩
    | succ k ih =>
      obtain ⟨s, h1, h2⟩ := ih
      exact ⟨s + V (repd S R (k + 1)), prin _ _ h1 (b _), by rw [repd, e_d, h2, add_assoc]⟩
  obtain ⟨s, h1, h2⟩ := c k
  exact ⟨b k, by rw [h2]; gcongr⟩

theorem V_tow (S k) : V (tow S k) < V (d S nil) := by
  rw [V_d, e_nil]
  induction k with
  | zero => exact lt_nx _ _ _
  | succ k ih =>
    rw [tow, V_n]
    have := fix zero_lt_one ih
    rw [veblen_zero_apply] at this
    exact prin _ _ (lt_nx _ _ _) this
theorem V_tw (S R k) : V (tw S R k) < V (d S (d R nil)) := by
  have h0 : e R < e (d R nil) := by rw [e_d]; exact lt_add_of_pos_right _ ((zero_le).trans_lt (lt_nx _ _ _))
  have h1 : V R < V (d S (d R nil)) := by
    rw [V_d S]
    exact (lt_nx _ _ _).trans_le ((right_le_opow _ one_lt_omega0).trans (le_add_self.trans (right_le_veblen _ _)))
  have po : ∀ x, x < V (d S (d R nil)) → ω ^ x < V (d S (d R nil)) := fun x hx => by
    have := fix (e_pos (d R nil)) hx; rwa [veblen_zero_apply] at this
  rw [V_d S (d R nil)] at *
  induction k with
  | zero => rw [tw, V_d]; exact nx_lt h0 (po _ h1)
  | succ k ih =>
    rw [tw, V_d, e_n, V_n]
    exact nx_lt h0 (po _ (prin _ _ h1 (po _ ih)))

/-- **The value falls with every call.** -/
theorem V_c (Z : F) (h : Z ≠ nil) (k : ℕ) : V (c Z k) < V Z ∧ ((∀ S, Z ≠ d S nil) → e (c Z k) ≤ e Z) := by
  have nn : ∀ S X Y, V Y < V X → V (n S Y) < V (n S X) := fun S X Y h => by
    rw [V_n, V_n]; exact (add_lt_add_iff_left _).2 ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 h)
  have dd : ∀ S X Y, V Y < V X → e Y ≤ e X → V (d S Y) < V (d S X) := fun S X Y h h' => by
    have o := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 h
    rw [V_d, V_d]
    rcases h'.lt_or_eq with q | q
    · exact nx_lt q (o.trans_le (le_add_self.trans (right_le_veblen _ _)))
    · rw [q]; exact veblen_right_strictMono _ ((add_lt_add_iff_left _).2 o)
  induction Z, k using c.induct with
  | case1 => exact absurd rfl h
  | case2 S _ =>
    rw [c, V_n, V_nil, e_n]; exact ⟨lt_add_of_pos_right _ (by simp), fun _ => le_rfl⟩
  | case3 S X _ =>
    rw [c, (V_repn _ _ _).1, (V_repn _ _ _).2, V_n, V_n, V_nil, e_n]
    exact ⟨(add_lt_add_iff_left _).2 (opow_mul_lt (lt_add_of_pos_right _ (by simp)) _), fun _ => le_rfl⟩
  | case4 S X _ h1 h2 ih =>
    rw [c.eq_4 _ _ _ h1 h2]; exact ⟨nn _ _ _ (ih h1).1, fun _ => le_rfl⟩
  | case5 S _ => rw [c]; exact ⟨V_tow S _, fun q => absurd rfl (q S)⟩
  | case6 S R _ =>
    have := V_repd S R
    rw [c, V_d, e_d, V_d, V_n, V_nil, opow_zero, e_n]
    exact ⟨(this _).1, fun _ => (this _).2⟩
  | case7 S R k =>
    refine ⟨V_tw S R _, fun _ => ?_⟩
    have := (V_tw S R k).le
    rw [c, e_d S]
    cases k <;> · rw [tw, e_d]; exact (add_le_add_iff_left _).2 this
  | case8 S R k h1 h2 h3 ih =>
    rw [c.eq_8 _ _ _ h1 h2 h3]
    have := dd S _ _ (ih h1).1 ((ih h1).2 h3)
    exact ⟨this, fun _ => by rw [e_d, e_d]; exact (add_le_add_iff_left _).2 this.le⟩

theorem lt_G {x y : Ordinal.{0}} (hx : x < Γ_ 0) (hy : y < Γ_ 0) : veblen x y < Γ_ 0 := by
  have := fix (g := 0) hx (x := y); rw [veblen_gamma_zero] at this; exact this hy
theorem add_G {x y : Ordinal.{0}} (hx : x < Γ_ 0) (hy : y < Γ_ 0) : x + y < Γ_ 0 := by
  have := prin (Γ_ 0) 0 (x := x) (y := y); rw [veblen_gamma_zero] at this; exact this hx hy
theorem one_G : 1 < Γ_ 0 := by exact_mod_cast natCast_lt_gamma (o := 0) 1
/-- **All values lie below `Γ₀`.** -/
theorem Ve_G (Z : F) : V Z < Γ_ 0 ∧ e Z < Γ_ 0 := by
  have po : ∀ x < Γ_ 0, ω ^ x < Γ_ 0 := fun x hx => by have := lt_G gamma_pos hx; rwa [veblen_zero_apply] at this
  induction Z with
  | nil => exact ⟨gamma_pos, one_G⟩
  | n S X i j => exact ⟨add_G i.1 (po _ j.1), i.2⟩
  | d S X i j =>
    have : V (d S X) < Γ_ 0 := lt_G j.2 (add_G ((idx_le _ _).trans_lt (add_G i.1 one_G)) (po _ j.1))
    exact ⟨this, add_G i.2 this⟩

/-! ### Lower bound -/
def Gen (Z : F) : Prop := Z ≠ nil ∧ ∀ S, Z ≠ n S nil
theorem gen_d (S X) : Gen (d S X) := ⟨by simp, by simp⟩
theorem c_one (S k) : c (n S nil) k = S := by simp [c]
theorem c_nn (S X k) : c (n S (n X nil)) k = repn S X (k + 1) := by simp [c]
theorem c_n (S k) {X} (h : Gen X) : c (n S X) k = n S (c X k) := c.eq_4 _ _ _ h.1 h.2
theorem c_dnil (S k) : c (d S nil) k = tow S k := by simp [c]
theorem c_dn (S R k) : c (d S (n R nil)) k = repd S R (k + 1) := by simp [c]
theorem c_dd (S R k) : c (d S (d R nil)) k = tw S R k := by simp [c]
theorem c_d (S k) {X} (h : Gen X) (h' : ∀ S, X ≠ d S nil) : c (d S X) k = d S (c X k) := c.eq_8 _ _ _ h.1 h.2 h'
theorem gen_n (S) {X} (h : X ≠ nil) : Gen (n S X) := ⟨by simp, by simp [h]⟩
theorem c_dn' (S R k) {Y} (h : Gen Y) : c (d S (n R Y)) k = d S (n R (c Y k)) := by
  rw [c_d _ _ (gen_n _ h.1) (by simp), c_n _ _ h]
theorem c_ddx (S R k) {X} (h : X ≠ nil) : c (d S (d R X)) k = d S (c (d R X) k) := c_d _ _ (gen_d _ _) (by simp [h])

theorem ind {P : F → Prop} (h0 : P nil) (h1 : ∀ X, P X → P (n X nil)) (h2 : ∀ X, Gen X → (∀ k, P (c X k)) → P X) : ∀ X, P X := by
  intro X
  induction X using (InvImage.wf V Ordinal.lt_wf).induction with
  | _ X ih =>
    by_cases a : X = nil
    · rw [a]; exact h0
    · have : ∀ k, P (c X k) := fun k => ih _ (V_c X a k).1
      by_cases b : ∃ S, X = n S nil
      · obtain ⟨S, rfl⟩ := b
        have := this 0; rw [c_one] at this; exact h1 _ this
      · exact h2 X ⟨a, fun S h => b ⟨S, h⟩⟩ this
theorem ind' {P : F → Prop} (h0 : P nil) (h1 : ∀ X, P X → P (n X nil)) (h2 : ∀ X, P X → P (d X nil))
    (h3 : ∀ X, Gen X → (∀ S, X ≠ d S nil) → (∀ k, P (c X k)) → P X) : ∀ X, P X := by
  refine ind h0 h1 fun X h i => ?_
  by_cases b : ∃ S, X = d S nil
  · obtain ⟨S, rfl⟩ := b
    have := i 0; rw [c_dnil] at this; exact h2 _ this
  · exact h3 X h (fun S h => b ⟨S, h⟩) i

open Classical in
/-- A lower estimate of the rank: a point of jump 1 without anything above it counts one, all others pass to the supremum. -/
noncomputable def q (Z : F) : Ordinal.{0} :=
  ⨆ k : ℕ, if h : Z = nil then 0 else q (c Z k) + if ∃ S, Z = n S nil then 1 else 0
termination_by V Z
decreasing_by exact (V_c Z h k).1
theorem q_nil : q nil = 0 := by rw [q]; simp
theorem q_one (S) : q (n S nil) = q S + 1 := by rw [q]; simp [c_one]
theorem q_gen {Z} (h : Gen Z) : q Z = ⨆ k, q (c Z k) := by
  rw [q]; congr 1; ext k; rw [dif_neg h.1, if_neg (by rintro ⟨S, hS⟩; exact h.2 S hS), add_zero]
theorem q_c {Z} (h : Gen Z) (k) : q (c Z k) ≤ q Z := by rw [q_gen h]; exact Ordinal.le_iSup (fun k => q (c Z k)) k
theorem lt_q {Z} (h : Gen Z) {y} : y < q Z ↔ ∃ k, y < q (c Z k) := by rw [q_gen h]; exact Ordinal.lt_iSup_iff

theorem reach_opow {a x y : Ordinal.{0}} (h : y < a + ω ^ (x + 1)) : ∃ k : ℕ, y < a + ω ^ x * k := by
  rcases lt_or_ge y a with l | l
  · exact ⟨0, by simpa using l⟩
  · obtain ⟨z, rfl⟩ := exists_add_of_le l
    have h := (add_lt_add_iff_left a).1 h
    rw [opow_add, opow_one] at h
    obtain ⟨m, hm, h⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 h
    obtain ⟨k, rfl⟩ := lt_omega0.1 hm
    exact ⟨k, (add_lt_add_iff_left a).2 h⟩
theorem nor (a) : IsNormal fun x : Ordinal.{0} => a + ω ^ x := (isNormal_add_right a).comp (isNormal_opow one_lt_omega0)
theorem sup {f : Ordinal.{0} → Ordinal.{0}} (h : IsNormal f) {Z} (g : Gen Z) : f (q Z) = ⨆ k, f (q (c Z k)) := by
  rw [q_gen g]; exact h.map_iSup (Ordinal.bddAbove_of_small)

theorem q_repn (S X) (h : ∀ S, q (n S X) = q S + ω ^ q X) (k : ℕ) : q (repn S X k) = q S + ω ^ q X * k := by
  induction k with
  | zero => simp [repn]
  | succ k ih => rw [repn, h, ih, add_assoc]; push_cast; rw [mul_add, mul_one]
theorem q_n (X) : ∀ S, q (n S X) = q S + ω ^ q X := by
  induction X using ind with
  | h0 => intro S; rw [q_one, q_nil, opow_zero]
  | h1 X ih =>
    intro S
    rw [q_gen (gen_n _ (by simp)), q_one]
    simp only [c_nn, q_repn S X ih]
    apply le_antisymm
    · exact Ordinal.iSup_le fun k => (add_le_add_iff_left _).2 (opow_mul_lt (lt_add_one _) _).le
    · refine le_of_forall_lt fun y hy => ?_
      obtain ⟨k, hk⟩ := reach_opow hy
      refine Ordinal.lt_iSup_iff.2 ⟨k, hk.trans_le ?_⟩
      gcongr; exact_mod_cast Nat.le_succ k
  | h2 X g ih =>
    intro S
    rw [q_gen (gen_n _ g.1), sup (nor (q S)) g]
    simp only [c_n _ _ g, ih]

theorem gen_or {X : F} : X = nil ∨ (∃ Y, X = n Y nil) ∨ Gen X := by
  by_cases a : X = nil
  · exact .inl a
  · by_cases b : ∃ S, X = n S nil
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨a, fun S h => b ⟨S, h⟩⟩)
theorem c1 {Z} (h : Gen Z) : c Z 1 ≠ nil := by
  cases Z with
  | nil => exact absurd rfl h.1
  | n S X =>
    rcases gen_or (X := X) with rfl | ⟨Y, rfl⟩ | g
    · exact absurd rfl (h.2 S)
    · rw [c_nn]; simp [repn]
    · rw [c_n _ _ g]; simp
  | d S X =>
    rcases gen_or (X := X) with rfl | ⟨Y, rfl⟩ | g
    · rw [c_dnil]; simp [tow]
    · rw [c_dn]; simp [repd]
    · by_cases b : ∃ S, X = d S nil
      · obtain ⟨Y, rfl⟩ := b
        rw [c_dd]; simp [tw]
      · rw [c_d _ _ g fun S h => b ⟨S, h⟩]; simp
theorem q_pos {Z} (h : Z ≠ nil) : 0 < q Z := by
  induction Z using (InvImage.wf V Ordinal.lt_wf).induction with
  | _ Z ih =>
    rcases gen_or (X := Z) with rfl | ⟨Y, rfl⟩ | g
    · exact absurd rfl h
    · rw [q_one]; exact lt_of_lt_of_le zero_lt_one le_add_self
    · exact (ih _ (V_c Z h 1).1 (c1 g)).trans_le (q_c g 1)

def Lim (s : Ordinal.{0}) : Prop := ∀ y < s, y + 1 < s
theorem lim_n (S) {X} (h : X ≠ nil) : Lim (q (n S X)) := by
  have : IsSuccLimit (q (n S X)) := by
    rw [q_n]
    exact (isNormal_add_right _).map_isSuccLimit (isSuccLimit_opow_left isSuccLimit_omega0 (q_pos h).ne')
  intro y hy; exact this.add_one_lt hy
theorem tow_lt (S k) : q (tow S k) < q (tow S (k + 1)) := by
  induction k with
  | zero => simp only [tow]; rw [q_n]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  | succ k ih =>
    rw [tow, tow, q_n, q_n]
    exact (add_lt_add_iff_left _).2 ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 ih)
theorem lim {Z} (g : Gen Z) : Lim (q Z) := by
  induction Z using (InvImage.wf V Ordinal.lt_wf).induction with
  | _ Z ih =>
    have key : (∀ k, Gen (c Z k)) → Lim (q Z) := fun h y hy => by
      obtain ⟨k, hk⟩ := (lt_q g).1 hy
      exact (ih _ (V_c Z g.1 k).1 (h k) y hk).trans_le (q_c g k)
    cases Z with
    | nil => exact absurd rfl g.1
    | n S X => exact lim_n _ fun h => g.2 S (by rw [h])
    | d S X =>
      rcases gen_or (X := X) with rfl | ⟨Y, rfl⟩ | g'
      · intro y hy
        obtain ⟨k, hk⟩ := (lt_q g).1 hy
        rw [c_dnil] at hk
        have := q_c g (k + 1)
        rw [c_dnil] at this
        exact ((add_one_le_of_lt hk).trans_lt (tow_lt S k)).trans_le this
      · exact key fun k => by rw [c_dn]; exact gen_d _ _
      · by_cases b : ∃ S, X = d S nil
        · obtain ⟨Y, rfl⟩ := b
          exact key fun k => by rw [c_dd]; cases k <;> exact gen_d _ _
        · exact key fun k => by rw [c_d _ _ g' fun S h => b ⟨S, h⟩]; exact gen_d _ _

/-- The first value of `φ_e` above `t`. -/
noncomputable def N (e t : Ordinal.{0}) := veblen e (idx e t)
theorem lt_N (e t) : t < N e t := lt_idx e t
theorem N_le {e t g : Ordinal.{0}} (h : t < veblen e g) : N e t ≤ veblen e g :=
  (veblen_right_strictMono e).monotone (csInf_le' h)
theorem N_mono {e' e : Ordinal.{0}} (h : e' ≤ e) (t) : N e' t ≤ N e t := by
  rcases h.lt_or_eq with h | rfl
  · have := lt_N e t
    rw [N, ← veblen_veblen_of_lt h] at this
    exact (N_le this).trans (veblen_veblen_of_lt h _).le
  · exact le_rfl
theorem N_clo {e t s : Ordinal.{0}} (he : 0 < e) (l : Lim s) (ht : t < s)
    (h : ∀ b < e, ∀ y < s, veblen b y ≤ s) : N e t ≤ s := by
  have l' : IsSuccLimit s := ⟨fun m => ((zero_le).trans_lt ht).ne' (isMin_iff_eq_bot.1 m), isSuccPrelimit_of_succ_lt l⟩
  obtain ⟨i, rfl⟩ := (mem_range_veblen he.ne').2 fun b hb =>
    le_antisymm (((isNormal_veblen b).le_iff_forall_le l').2 (h b hb)) (right_le_veblen _ _)
  exact N_le ht
theorem N_sup {e t s : Ordinal.{0}} (he : 0 < e) (h : ∀ b < e, ∃ z, b < z ∧ N z t ≤ s) : N e t ≤ s := by
  let A : Set Ordinal.{0} := {x | ∃ z, x = N z t ∧ N z t ≤ s}
  have bd : BddAbove A := ⟨s, by rintro x ⟨z, rfl, h⟩; exact h⟩
  have ex : ∀ b < e, ∀ y < sSup A, ∃ z, b < z ∧ y < N z t ∧ N z t ≤ sSup A := fun b hb y hy => by
    obtain ⟨z, h1, h2⟩ := h b hb
    obtain ⟨_, ⟨z', rfl, h3⟩, h4⟩ := exists_lt_of_lt_csSup (s := A) ⟨_, z, rfl, h2⟩ hy
    rcases le_total z z' with a | a
    · exact ⟨z', h1.trans_le a, h4, le_csSup bd ⟨z', rfl, h3⟩⟩
    · exact ⟨z, h1, h4.trans_le (N_mono a t), le_csSup bd ⟨z, rfl, h2⟩⟩
  have ne : A.Nonempty := by obtain ⟨z, _, h2⟩ := h 0 he; exact ⟨_, z, rfl, h2⟩
  refine (N_clo he ?_ ?_ ?_ : N e t ≤ sSup A).trans (csSup_le ne ?_)
  · intro y hy
    obtain ⟨z, h1, h2, h3⟩ := ex 0 he y hy
    exact (prin _ _ h2 (one_lt h1)).trans_le h3
  · obtain ⟨z, _, h2⟩ := h 0 he
    exact (lt_N z t).trans_le (le_csSup bd ⟨z, rfl, h2⟩)
  · intro b hb y hy
    obtain ⟨z, h1, h2, h3⟩ := ex b hb y hy
    exact (fix h1 h2).le.trans h3
  · rintro x ⟨z, rfl, h⟩; exact h

/-- The contents `R` bring the point of jump 2 at least to the `a`-th value of `φ_e` after what stands before it. -/
def G' (e a : Ordinal.{0}) (R : F) : Prop := ∀ S, veblen e (idx e (q S) + a) ≤ q (d S R)
def G (e : Ordinal.{0}) (R : F) : Prop := ∀ S, N e (q S) ≤ q (d S R)
theorem G_G' {e R} (h : G e R) : G' e 0 R := fun S => by rw [add_zero]; exact h S
theorem G_mono {e' e R} (h : e' ≤ e) (g : G e R) : G e' R := fun S => (N_mono h _).trans (g S)

theorem idx_mono {e x y : Ordinal.{0}} (h : x ≤ y) : idx e x ≤ idx e y := csInf_le' (h.trans_lt (lt_idx e y))
theorem G'_n (e : Ordinal.{0}) (Y : F) : ∀ R a, G' e a R → G' e (a + ω ^ q Y) (n R Y) := by
  induction Y using ind with
  | h0 =>
    intro R a h S
    have h1 := q_c (gen_d S (n R nil)) 1
    rw [c_dn] at h1
    refine le_trans ?_ ((h (d S R)).trans h1)
    refine (veblen_right_strictMono e).monotone ?_
    have := idx_mono (e := e) (h S)
    rw [idx_veblen] at this
    rw [q_nil, opow_zero, ← add_assoc]
    exact this.trans le_self_add
  | h1 Y ih =>
    intro R a h S
    have r : ∀ k : ℕ, G' e (a + ω ^ q Y * k) (repn R Y k) := by
      intro k
      induction k with
      | zero => simpa [repn] using h
      | succ k i => rw [repn]; have := ih _ _ i; push_cast; rwa [mul_add, mul_one, ← add_assoc]
    rw [q_one, ← add_assoc]
    refine le_of_forall_lt fun y hy => ?_
    have l : IsSuccLimit (idx e (q S) + a + ω ^ (q Y + 1)) :=
      (isNormal_add_right _).map_isSuccLimit (isSuccLimit_opow_left isSuccLimit_omega0 (by simp))
    obtain ⟨m, hm, h2⟩ := ((isNormal_veblen e).lt_iff_exists_lt l).1 hy
    obtain ⟨k, hk⟩ := reach_opow hm
    have h3 := q_c (gen_d S (n R (n Y nil))) k
    rw [c_d _ _ (gen_n _ (by simp)) (by simp), c_nn] at h3
    refine h2.trans_le (le_trans ?_ ((r (k + 1) S).trans h3))
    refine (veblen_right_strictMono e).monotone (hk.le.trans ?_)
    rw [add_assoc]; gcongr; exact_mod_cast Nat.le_succ k
  | h2 Y g ih =>
    intro R a h S
    have f : IsNormal fun x : Ordinal.{0} => veblen e (idx e (q S) + (a + ω ^ x)) :=
      (isNormal_veblen e).comp ((isNormal_add_right _).comp (nor a))
    rw [show veblen e (idx e (q S) + (a + ω ^ q Y)) = _ from sup f g]
    refine Ordinal.iSup_le fun k => (ih k R a h S).trans ?_
    have := q_c (gen_d S (n R Y)) k
    rwa [c_dn' _ _ _ g] at this

theorem G_d (X : F) : ∀ R e, 0 < e → G e R → G (e + 1) (d R X) := by
  have pass : ∀ X Y, X ≠ nil → (∀ R, ∃ k, c (d R X) k = d R Y) → (∀ R e, 0 < e → G e R → G (e + 1) (d R Y)) →
      ∀ R e, 0 < e → G e R → G (e + 1) (d R X) := fun X Y h h' i R e he g S => by
    obtain ⟨k, hk⟩ := h' R
    have := q_c (gen_d S (d R X)) k
    rw [c_ddx _ _ _ h, hk] at this
    exact (i R e he g S).trans this
  induction X using ind' with
  | h0 =>
    intro R e he g S
    have g0 := gen_d S (d R nil)
    have st : ∀ k, veblen e (q (tw S R k)) ≤ q (tw S R (k + 1)) := fun k => by
      rw [tw]
      refine le_trans ((veblen_right_strictMono e).monotone ?_) (G'_n e (tw S R k) R 0 (G_G' g) S)
      rw [zero_add]
      exact (right_le_opow _ one_lt_omega0).trans le_add_self
    refine N_clo (he.trans_le le_self_add) (lim g0) ?_ ?_
    · have := q_c g0 0
      rw [c_dd] at this
      exact ((lt_N e _).trans_le (g S)).trans_le this
    · intro b hb y hy
      obtain ⟨k, hk⟩ := (lt_q g0).1 hy
      rw [c_dd] at hk
      have := q_c g0 (k + 1)
      rw [c_dd] at this
      exact ((veblen_left_monotone y (Order.lt_add_one_iff.1 hb)).trans
        ((veblen_right_strictMono e).monotone hk.le)).trans ((st k).trans this)
  | h1 X ih => exact pass _ X (by simp) (fun R => ⟨0, by rw [c_dn]; rfl⟩) ih
  | h2 X ih => exact pass _ X (by simp) (fun R => ⟨0, by rw [c_dd]; rfl⟩) ih
  | h3 X g h ih => exact pass _ _ g.1 (fun R => ⟨0, c_d _ _ g h⟩) (ih 0)

theorem G_one (R : F) : G 1 R := by
  have pass : ∀ X Y, (∀ S, ∃ k, c (d S X) k = d S Y) → G 1 Y → G 1 X := fun X Y h' i S => by
    obtain ⟨k, hk⟩ := h' S
    have := q_c (gen_d S X) k
    rw [hk] at this
    exact (i S).trans this
  induction R using ind' with
  | h0 =>
    intro S
    have g0 := gen_d S nil
    have t : ∀ k, q (tow S k) ≤ q (d S nil) := fun k => by have := q_c g0 k; rwa [c_dnil] at this
    refine N_clo zero_lt_one (lim g0) ((tow_lt S 0).trans_le (t 1)) ?_
    intro b hb y hy
    obtain ⟨k, hk⟩ := (lt_q g0).1 hy
    rw [c_dnil] at hk
    rw [Order.lt_one_iff.1 hb, veblen_zero_apply]
    refine le_trans ?_ (t (k + 1))
    rw [tow, q_n]
    exact ((Ordinal.opow_le_opow_iff_right one_lt_omega0).2 hk.le).trans le_add_self
  | h1 X ih => exact pass _ X (fun R => ⟨0, by rw [c_dn]; rfl⟩) ih
  | h2 X ih => exact pass _ X (fun R => ⟨0, by rw [c_dd]; rfl⟩) ih
  | h3 X g h ih => exact pass _ _ (fun R => ⟨0, c_d _ _ g h⟩) (ih 0)

/-- `X` above a point of jump 2 raises the index by at least `b`. -/
def P (b : Ordinal.{0}) (X : F) : Prop := ∀ R e, 0 < e → G e R → G (e + b) (d R X)
theorem P_n (Y : F) : ∀ X b, 1 ≤ b → P b X → P (b + (1 + q Y)) (n X Y) := by
  induction Y using ind with
  | h0 =>
    intro X b hb h R e he g S
    have h1 := q_c (gen_d S (d R (n X nil))) 1
    rw [c_ddx _ _ _ (by simp), c_dn] at h1
    have := h _ _ (he.trans_le le_self_add) (h R e he g)
    refine (G_mono ?_ this S).trans h1
    rw [q_nil, add_zero, ← add_assoc]
    gcongr
  | h1 Y ih =>
    intro X b hb h R e he g S
    have h1 := q_c (gen_d S (d R (n X (n Y nil)))) 1
    rw [c_ddx _ _ _ (by simp), c_d _ _ (gen_n _ (by simp)) (by simp), c_nn] at h1
    have := ih _ _ (hb.trans le_self_add) (ih X b hb h) R e he g
    refine (G_mono ?_ this S).trans h1
    rw [q_one, ← add_assoc 1, ← add_assoc b]
    gcongr
    exact le_self_add
  | h2 Y g' ih =>
    intro X b hb h R e he g S
    refine N_sup (he.trans_le le_self_add) fun z hz => ?_
    have f : IsNormal fun x : Ordinal.{0} => e + (b + (1 + x)) :=
      (isNormal_add_right _).comp ((isNormal_add_right _).comp (isNormal_add_right _))
    rw [show e + (b + (1 + q Y)) = _ from sup f g', Ordinal.lt_iSup_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨_, hk, (ih k X b hb h R e he g S).trans ?_⟩
    have := q_c (gen_d S (d R (n X Y))) k
    rwa [c_ddx _ _ _ (by simp), c_dn' _ _ _ g'] at this

/-- `X` has a point of jump 2 at its lowest level. -/
def Has : F → Prop | nil => False | n S _ => Has S | d _ _ => True
theorem has_repn {S X} (h : Has S) (k) : Has (repn S X k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih
theorem has_c {X} (g : Gen X) (h' : ∀ S, X ≠ d S nil) (h : Has X) (k) : Has (c X k) := by
  cases X with
  | nil => exact h
  | n S X =>
    rcases gen_or (X := X) with rfl | ⟨Y, rfl⟩ | g'
    · exact absurd rfl (g.2 S)
    · rw [c_nn]; exact has_repn (show Has S from h) _
    · rw [c_n _ _ g']; exact h
  | d S X =>
    rcases gen_or (X := X) with rfl | ⟨Y, rfl⟩ | g'
    · exact absurd rfl (h' S)
    · rw [c_dn]; trivial
    · by_cases b : ∃ S, X = d S nil
      · obtain ⟨Y, rfl⟩ := b
        rw [c_dd]; cases k <;> trivial
      · rw [c_d _ _ g' fun S h => b ⟨S, h⟩]; trivial

/-- **The index grows to the whole value of the contents.** -/
theorem G_self (X : F) : Has X → ∀ R, G (q (d R X)) (d R X) := by
  have fin : ∀ R X, X ≠ nil → (∀ k, ∃ j z, q (c (d R X) k) ≤ z ∧ G z (c (d R X) j)) → G (q (d R X)) (d R X) := by
    intro R X hX h S
    refine N_sup (q_pos (by simp)) fun b hb => ?_
    obtain ⟨k, hk⟩ := (lt_q (gen_d R X)).1 hb
    obtain ⟨j, z, h1, h2⟩ := h k
    refine ⟨z, hk.trans_le h1, (h2 S).trans ?_⟩
    have := q_c (gen_d S (d R X)) j
    rwa [c_ddx _ _ _ hX] at this
  induction X using ind' with
  | h0 => exact fun h => h.elim
  | h1 X ih =>
    intro h R
    refine fin _ _ (by simp) fun k => ⟨k, _, le_rfl, ?_⟩
    rw [c_dn]; exact ih h _
  | h2 X _ =>
    intro _ R
    refine fin _ _ (by simp) fun k => ⟨k + 1, 1 + (1 + (1 + q (tw R X k))), ?_, ?_⟩
    · rw [c_dd]; exact (le_add_self.trans le_add_self).trans le_add_self
    · rw [c_dd]
      exact P_n (tw R X k) X 1 le_rfl (fun R e he g => G_d X R e he g) R 1 zero_lt_one (G_one R)
  | h3 X g h' ih =>
    intro h R
    refine fin _ _ g.1 fun k => ⟨k, _, le_rfl, ?_⟩
    rw [c_d _ _ g h']; exact ih k (has_c g h' h k) R

/-- The letters `2 4 … 2k` above a letter `0`; the word `0 2 4 … 2k` is `n nil (zig k)`, letters `0` count as points of jump 1. -/
def zig : ℕ → F | 0 => nil | k + 1 => d nil (zig k)
theorem zig_q (k : ℕ) : (fun a : Ordinal.{0} => veblen a 0)^[k] 0 ≤ q (zig (k + 2)) := by
  induction k with
  | zero => exact zero_le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := G_self (zig (k + 1)) trivial nil nil
    exact ((veblen_left_monotone 0 ih).trans ((veblen_right_strictMono _).monotone zero_le)).trans this

/-! ### Ranks -/
def Call (Y X : F) : Prop := X ≠ nil ∧ ∃ k, Y = c X k
theorem call_wf : WellFounded Call :=
  Subrelation.wf (fun {_ _} h => by obtain ⟨h, k, rfl⟩ := h; exact (V_c _ h k).1) (InvImage.wf V Ordinal.lt_wf)
noncomputable def rk (X : F) : Ordinal.{0} := (call_wf.apply X).rank
theorem rk_lt {X} (h : X ≠ nil) (k) : rk (c X k) < rk X := Acc.rank_lt_of_rel (call_wf.apply X) ⟨h, k, rfl⟩
theorem rk_le (X : F) : rk X ≤ V X := by
  induction X using call_wf.induction with
  | _ X ih =>
    rw [rk, Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨Y, h⟩ => ?_
    refine Order.succ_le_of_lt ((ih Y h).trans_lt ?_)
    obtain ⟨h, k, rfl⟩ := h; exact (V_c _ h k).1
theorem q_le (X : F) : q X ≤ rk X := by
  induction X using ind with
  | h0 => rw [q_nil]; exact zero_le
  | h1 X ih =>
    have := rk_lt (X := n X nil) (by simp) 0
    rw [c_one] at this; rw [q_one]; exact add_one_le_of_lt (ih.trans_lt this)
  | h2 X g ih => rw [q_gen g]; exact Ordinal.iSup_le fun k => (ih k).trans (rk_lt g.1 k).le
theorem rk_lt_gamma (X : F) : rk X < Γ_ 0 := (rk_le X).trans_lt (Ve_G X).1
theorem rk_cofinal {a : Ordinal.{0}} (h : a < Γ_ 0) : ∃ k, a < rk (n nil (zig k)) := by
  obtain ⟨k, hk⟩ := lt_gamma_zero.1 h
  refine ⟨k + 2, hk.trans_le ((zig_q k).trans (le_trans ?_ (q_le _)))⟩
  rw [q_n]; exact (right_le_opow _ one_lt_omega0).trans le_add_self

/-- The forests together with one more word, `0 3`, whose calls are the words `0 2 4 … 2k`. -/
def Call3 : Option F → Option F → Prop
  | some Y, some X => Call Y X
  | some Y, none => ∃ k, Y = n nil (zig k)
  | none, _ => False
theorem acc_some (X : F) : Acc Call3 (some X) := by
  induction X using call_wf.induction with
  | _ X ih => exact ⟨_, fun Y h => by cases Y with | none => exact h.elim | some Y => exact ih Y h⟩
theorem call3_wf : WellFounded Call3 := ⟨fun X => by
  cases X with
  | some X => exact acc_some X
  | none => exact ⟨_, fun Y h => by cases Y with | none => exact h.elim | some Y => exact acc_some Y⟩⟩
theorem rk_some (X : F) : (call3_wf.apply (some X)).rank = rk X := by
  induction X using call_wf.induction with
  | _ X ih =>
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨Y, h⟩ => ?_
      cases Y with
      | none => exact h.elim
      | some Y => exact Order.succ_le_of_lt ((ih Y h).trans_lt (Acc.rank_lt_of_rel (call_wf.apply X) h))
    · rw [rk, Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨Y, h⟩ => ?_
      exact Order.succ_le_of_lt ((ih Y h).symm.trans_lt (Acc.rank_lt_of_rel (call3_wf.apply (some X)) (a := some Y) h))

/-- **The rank of `0 3` is exactly `Γ₀`.** -/
theorem rank_top : (call3_wf.apply none).rank = Γ_ 0 := by
  apply le_antisymm
  · rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨Y, h⟩ => ?_
    cases Y with
    | none => exact h.elim
    | some Y => exact Order.succ_le_of_lt ((rk_some Y).trans_lt (rk_lt_gamma Y))
  · refine le_of_forall_lt fun a h => ?_
    obtain ⟨k, hk⟩ := rk_cofinal h
    rw [← rk_some] at hk
    exact hk.trans (Acc.rank_lt_of_rel (call3_wf.apply none) (a := some (n nil (zig k))) ⟨k, rfl⟩)
end LogicUnity.CrossRepo.RoadFootGamma
