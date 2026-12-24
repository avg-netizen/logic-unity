import LogicUnity.CrossRepo.RoadWeakBaseRcmLink

/-!
# WEAK BASE, covering by the rows, part 4: copies of rows, and the rows of L, in every model of RCA₀

* `Im G r r'`: the entries of r' are those of r changed by G. `St T X m G`: the rows of X, changed by G, stand in T from the place m on.
* `Cp W T d G`: the rows of W stand in T, moved by d, and G is the move on the places ≥ 4; then shapes and names move too (`Cp.sh`, `Cp.nm`, …), and `Cp.reg` gives a region.
* **`IsL`**: the rows of L(m), as far as the pointers see them, and `isL`: they are so wherever L stands, moved or not.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k m n o p q r r' r'' s t e f h x y z a b c d w T W A X Y P Q : 𝔐.N} {G H : 𝔐.N → 𝔐.N}

/-! ### Copies -/

structure Im (G : 𝔐.N → 𝔐.N) (r r' : 𝔐.N) : Prop where
  z : r' = 0 ↔ r = 0
  l : leng (hd r') = leng (hd r)
  f : fe r' = G (fe r)
  g : e2 r' = G (e2 r)
  h : e3 r' = G (e3 r)
  k : ff r' = G (ff r)
theorem Im.id (r : 𝔐.N) : Im (fun x => x) r r := ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Im.comp (h : Im G r r') (h' : Im H r' r'') : Im (fun x => H (G x)) r r'' := ⟨h'.z.trans h.z, h'.l.trans h.l, by rw [h'.f, h.f], by rw [h'.g, h.g], by rw [h'.h, h.h], by rw [h'.k, h.k]⟩
theorem leng_ract (p w : 𝔐.N) : leng (ract p w) = leng w := by
  refine strong1 (R := fun w => leng (ract p w) = leng w) (by rdd [fn_leng.app1, fn_ract.app2]) (fun w ih => ?_) w
  by_cases h : w = 0
  · rw [h, ract_nil]
  · rw [ract_w p h, leng_cons, ih _ (tl_lt h), leng_ne h]
theorem im_rrow (e : eact p 0 = 0) (r : 𝔐.N) : Im (eact p) r (rrow p r) where
  z := by
    rw [rrow]; split_ifs with h
    · simp [h]
    · simp [h]
  l := by rw [hd_rrow, leng_ract]
  f := fe_rrow e r
  g := by rw [e2, hd_rrow, tl_ract, hd_ract e]; rfl
  h := by rw [e3, hd_rrow, tl_ract, tl_ract, hd_ract e]; rfl
  k := ff_rrow e r

/-- The rows of X, changed by G, stand in T from the place m on. -/
def St (T X m : 𝔐.N) (G : 𝔐.N → 𝔐.N) : Prop := ∀ i, i < leng X → Im G (nth X i) (pl T (m + i))
theorem St.app (h : St T (app X Y) m G) : St T X m G ∧ St T Y (m + leng X) G := by
  constructor
  · intro i l
    have := h i (by rw [Skl.leng_app]; exact l.trans_le le_self_add)
    rwa [nth_app1 l] at this
  · intro i l
    have := h (leng X + i) (by rw [Skl.leng_app]; exact add_lt_add_right l _)
    rwa [nth_app2, ← add_assoc] at this
theorem St.act (h : St T (act p X) m G) (e : eact p 0 = 0) : St T X m (fun x => G (eact p x)) := fun i l => by
  have := h i (by rwa [leng_act])
  rw [nth_act] at this
  exact (im_rrow e _).comp this
theorem slo_app (A X : 𝔐.N) : slo (app A X) = slo A + leng X := by rw [slo, slo, Skl.leng_app]; ring
theorem pl_ge (h : nu 4 ≤ y) : pl T y = nth T (mns y (nu 4)) := by rw [pl, if_neg (not_lt.mpr h)]
theorem pl_add (T i : 𝔐.N) : pl T (nu 4 + i) = nth T i := by rw [pl_ge le_self_add, add_comm, mns_ad]
theorem pl_low (h : y < nu 4) : pl T y = 0 := by rw [pl, if_pos h]
/-- The rows of a tape in front, and those that follow. -/
theorem pl_app1 (h : y < slo A) (X : 𝔐.N) : pl (app A X) y = pl A y := by
  rcases lt_or_ge y (nu 4) with k | k
  · rw [pl_low k, pl_low k]
  · obtain ⟨i, rfl⟩ := exists_add_of_le k
    rw [pl_add, pl_add, nth_app1]
    rw [slo] at h; mo
theorem st_app (A X : 𝔐.N) : St (app A X) X (slo A) (fun x => x) := fun i _ => by
  rw [show slo A + i = nu 4 + (leng A + i) by rw [slo]; ring, pl_add, nth_app2]; exact Im.id _
theorem st_self (A X : 𝔐.N) : St (app A X) A (nu 4) (fun x => x) := fun i l => by rw [pl_add, nth_app1 l]; exact Im.id _

/-- The change G is the move by d from the place 4 on. -/
structure Gm (G : 𝔐.N → 𝔐.N) (d : 𝔐.N) : Prop where
  z : G 0 = 0
  p : ∀ x, x ≠ 0 → G x ≠ 0
  l : ∀ x, x < nu 4 → G x < nu 4 + d
  h : ∀ x, nu 4 ≤ x → G x = x + d
/-- The rows of W stand in T, moved by d. -/
structure Cp (W T d : 𝔐.N) (G : 𝔐.N → 𝔐.N) : Prop extends Gm G d where
  im : ∀ y, nu 4 ≤ y → y < slo W → Im G (pl W y) (pl T (y + d))
theorem St.cp (h : St T W (nu 4 + d) G) (g : Gm G d) : Cp W T d G := ⟨g, fun y a b => by
  obtain ⟨i, rfl⟩ := exists_add_of_le a
  have := h i (by rw [slo] at b; mo)
  rwa [pl_add, add_right_comm]⟩
namespace Cp
variable (g : Cp W T d G)
include g
theorem f0 (a : nu 4 ≤ y) (b : y < slo W) : fe (pl T (y + d)) = 0 ↔ fe (pl W y) = 0 := by
  rw [(g.im y a b).f]
  exact ⟨fun e => by by_contra k; exact g.p _ k e, fun e => by rw [e, g.z]⟩
theorem sh (a : nu 4 ≤ y) (b : y < slo W) : Sh T (y + d) = Sh W y := by
  classical
  have := g.im y a b
  unfold Sh shp
  simp only [this.z, g.f0 a b, this.l]
theorem nm (a : nu 4 ≤ y) (b : y < slo W) (c : nu 4 ≤ Nm W y) : Nm T (y + d) = Nm W y + d := by
  have I := g.im y a b
  unfold Nm nmd at c ⊢
  simp only [g.f0 a b]
  split_ifs at c ⊢ with h1 h2 h3 h3
  · rw [I.k, g.h _ c]
  · rw [I.h, g.h _ c]
  · exfalso; have k := not_lt.mp h3; rw [I.h, g.h _ (a.trans k)] at h2; exact h3 (lt_of_add_lt_add_right h2)
  · exfalso; apply h2; rw [I.h, g.h _ c]; exact add_lt_add_left h3 d
  · rw [I.g, g.h _ c]
theorem nz (z : Sh W (nu 4) = 0) (b : nu 4 < slo W) : Nm T (nu 4 + d) = G (Nm W (nu 4)) := by
  have f : fe (pl W (nu 4)) = 0 := by
    by_contra k
    unfold Sh shp at z
    rw [if_neg k] at z
    split_ifs at z
    · exact nu4_ne.1 z
    · exact one_ne z
    · exact two_ne.1 z
    · exact three_ne.1 z
  unfold Nm nmd
  rw [if_pos f, if_pos ((g.f0 le_rfl b).mpr f), (g.im _ le_rfl b).k]
theorem fe (a : nu 4 ≤ y) (b : y < slo W) : Fe T (y + d) = G (Fe W y) := (g.im y a b).f
/-- A copy into which no other row points is a region. -/
theorem reg (w : Wf W) (le : slo W + d ≤ slo T) (on : ∀ y, y < slo T → y < nu 4 + d ∨ slo W + d ≤ y → Nm T y < nu 4 + d ∨ slo W + d ≤ Nm T y ∨ Nm T y = nu 4 + d ∧ slo W + d ≤ y)
    (oe : ∀ y, y < slo T → y < nu 4 + d ∨ slo W + d ≤ y → Fe T y ≤ nu 4 + d ∨ slo W + d ≤ Fe T y)
    (cl : ∀ y, y < slo T → slo W + d ≤ y → It T y → Nm T y = nu 4 + d → ∃ y', y' ≤ y ∧ slo W + d ≤ y' ∧ It T y' ∧ Nm T y' = nu 4 + d ∧ ¬ Kd T y') : Reg W T d where
  wf := w
  le := le
  sh := fun _ a b => g.sh a b
  nm := fun y a b => g.nm ((nu_lt (by decide)).le.trans a) b (w.nm y a b).1
  nz := by rw [g.nz w.z ((nu_lt (by decide)).trans_le w.ge)]; exact g.l _ w.z'
  fe := fun y a b c => by rw [g.fe a b, g.h _ c]
  fl := fun y a b c => by rw [g.fe a b]; exact g.l _ c
  on := on
  oe := oe
  cl := cl
end Cp

/-! ### Fixed rows -/

section
variable (l : List 𝔐.N)
theorem row_ne : row l m ≠ 0 := cons_ne _ _
theorem e2_row (a b : 𝔐.N) : e2 (row (a :: b :: l) m) = b := by simp only [e2, row, li, hd_cons, tl_cons]
theorem e3_row (a b c : 𝔐.N) : e3 (row (a :: b :: c :: l) m) = c := by simp only [e3, row, li, hd_cons, tl_cons]
theorem ff_row (a b c x : 𝔐.N) : ff (row (a :: b :: c :: x :: l) m) = x := by simp only [ff, row, li, hd_cons, tl_cons]
theorem hd_row : hd (row l m) = li l := by simp only [row, hd_cons]
end
theorem nod_eq (j k : 𝔐.N) : nod j k = row [0, 1, nu 2, j, k, k + 1] (nu 3) := by rw [nod]
theorem nu3_ne : (nu 3 : 𝔐.N) ≠ 0 := nu_ne (j := 0) (by decide)
/-- A row that names the place o by its form. -/
def Pad (o r : 𝔐.N) : Prop := r ≠ 0 ∧ (fe r = 0 ∧ ff r = o ∨ fe r = nu 3 ∧ e3 r = o)
theorem sig_Pad : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Pad (v 0) (v 1) := by unfold Pad fe ff e3; simp only [ne_eq]; tdd
theorem pad_nod (o k : 𝔐.N) : Pad o (nod o k) := by rw [nod_eq]; exact ⟨row_ne _, .inl ⟨fe_row _ _ _, ff_row _ _ _ _ _⟩⟩
theorem pad_row (o a m : 𝔐.N) (l : List 𝔐.N) : Pad o (row (nu 3 :: a :: o :: l) m) := ⟨row_ne _, .inr ⟨fe_row _ _ _, e3_row _ _ _ _⟩⟩
theorem li4 (a b c d z : 𝔐.N) : nth (app (li [a, b, c, d]) z) 0 = a ∧ nth (app (li [a, b, c, d]) z) 1 = b ∧ nth (app (li [a, b, c, d]) z) (nu 2) = c ∧ nth (app (li [a, b, c, d]) z) (nu 3) = d := by
  simp only [li, app_cons, nu]
  refine ⟨nth_zero _ _, ?_, ?_, ?_⟩
  · conv_lhs => rw [← _root_.zero_add (1 : 𝔐.N)]
    rw [nth_succ, nth_zero]
  · rw [nth_succ, nth_succ, nth_zero]
  · rw [nth_succ, nth_succ, nth_succ, nth_zero]
theorem lt4 (h : i < nu 4) : i = 0 ∨ i = 1 ∨ i = nu 2 ∨ i = nu 3 := by
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact .inl rfl
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact .inr (.inl (_root_.zero_add _))
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact .inr (.inr (.inl rfl))
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact .inr (.inr (.inr rfl))
  · exfalso; mo
theorem T0_rows (ho : nu 5 ≤ o) : T0 o = li [row [nu 3, nu 4, o, o + 1] 1, nod o (o + 1)] := by
  have e : nu 5 + mns o (nu 5) = o := mns_add ho
  have l0 : (0 : 𝔐.N) < nu 5 := nu_lt (i := 0) (by decide)
  have l1 : (1 : 𝔐.N) < nu 5 := by have := nu_lt (𝔐 := 𝔐) (i := 1) (j := 5) (by decide); rwa [show (nu 1 : 𝔐.N) = 1 by simp [nu]] at this
  have l2 : (nu 2 : 𝔐.N) < nu 5 := nu_lt (by decide)
  have l3 : (nu 3 : 𝔐.N) < nu 5 := nu_lt (by decide)
  have l4 : (nu 4 : 𝔐.N) < nu 5 := nu_lt (by decide)
  have l6 : ¬ (nu 6 : 𝔐.N) < nu 5 := not_lt.mpr (nu_lt (by decide)).le
  have l7 : ¬ (nu 6 + 1 : 𝔐.N) < nu 5 := not_lt.mpr ((nu_lt (by decide)).le.trans le_self_add)
  have e6 : (nu 6 : 𝔐.N) + mns o (nu 5) = o + 1 := by conv_rhs => rw [← e]
                                                      simp only [nu]; ring
  have e7 : (nu 6 : 𝔐.N) + 1 + mns o (nu 5) = o + 1 + 1 := by rw [add_right_comm, e6]
  rw [T0, tup]
  simp only [li, nod_eq, row, act_cons, ract_cons, ract_nil, act_nil, eact_up, if_pos l0, if_pos l1, if_pos l2, if_pos l3, if_pos l4, if_neg l6, if_neg l7, if_neg (lt_irrefl _), e, e6, e7]
theorem Tn_eq (j A : 𝔐.N) : Tn j A = app A (app (Bl 0 j (j + leng A)) (li [row [nu 3, nu 4, j, j + leng A + nu 2, j + leng A + nu 4, j + leng A + nu 5] (nu 3), nod j (j + leng A + nu 5)])) := by rw [Tn]
theorem Bl_eq (P j k : 𝔐.N) : Bl P j k = app (li [row [nu 3, nu 4, j, k, k + 1] (nu 2), nod j (k + 1), row [nu 3, nu 4, j, k, k + nu 2, k + nu 3] (nu 3), nod j (k + nu 3)]) (trel (mns k 1) k P) := by rw [Bl]
theorem Lb_eq (k P Q j : 𝔐.N) : Lb k P Q j = app (Tb k j) (app (Bl P j (j + tbl k)) (trel (mns (j + tbl k) (nu 3)) (mns (j + tbl k) (nu 4) + (nu 4 + leng P)) Q)) := by rw [Lb, dbl, leng_Tb, leng_Bl]
theorem tbl2 (k : 𝔐.N) : nu 2 ≤ tbl k := by unfold tbl; exact le_add_self
/-- The rows of a base: the first two, and all are pads after the first one. -/
theorem Tb_rows (ho : nu 5 ≤ o) (k i : 𝔐.N) : nth (Tb k o) 0 = row [nu 3, nu 4, o, o + 1] 1 ∧ nth (Tb k o) 1 = nod o (o + 1) ∧ (i ≠ 0 → i < tbl k → Pad o (nth (Tb k o) i)) := by
  refine strong2 (R := fun k i => nth (Tb k o) 0 = row [nu 3, nu 4, o, o + 1] 1 ∧ nth (Tb k o) 1 = nod o (o + 1) ∧ (i ≠ 0 → i < tbl k → Pad o (nth (Tb k o) i))) (by simp only [ne_eq]; rdd [sig_Pad.ap2, fn_nth.app2, fn_Tb.app2, fn_tbl.app1]) (fun k ih i => ?_) k i
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · have e1 : nth (Tb 0 o) 1 = nod o (o + 1) := by
      have h := nth_succ (row [nu 3, nu 4, o, o + 1] 1) (li [nod o (o + 1)]) 0
      rw [_root_.zero_add] at h
      rw [Tb_zero, T0_rows ho, li, h, li, nth_zero]
    refine ⟨by rw [Tb_zero, T0_rows ho, li, nth_zero], e1, fun i0 l => ?_⟩
    have : i = 1 := by rw [tbl_zero] at l; have := pos_iff_ne_zero.mpr i0; mo
    rw [this, e1]; exact pad_nod _ _
  · obtain ⟨a, b, -⟩ := ih k (lt_succ_self k) 0
    have l0 : 0 < leng (Tb k o) := by rw [leng_Tb]; exact (nu_lt (i := 0) (by decide)).trans_le (tbl2 k)
    have l1 : 1 < leng (Tb k o) := by rw [leng_Tb]; have := tbl2 k; mo
    refine ⟨by rw [Tb_succ, Tn_eq, nth_app1 l0, a], by rw [Tb_succ, Tn_eq, nth_app1 l1, b], fun i0 l => ?_⟩
    rw [Tb_succ, Tn_eq]
    rcases lt_or_ge i (leng (Tb k o)) with c | c
    · rw [nth_app1 c]; exact (ih k (lt_succ_self k) i).2.2 i0 (by rwa [leng_Tb] at c)
    · obtain ⟨i, rfl⟩ := exists_add_of_le c
      have l : i < nu 4 + nu 2 := by rw [tbl_succ, leng_Tb] at l; mo
      rw [nth_app2, Bl_eq, trel, act_nil]
      obtain ⟨r0, r1, r2, r3⟩ := li4 (row [nu 3, nu 4, o, o + leng (Tb k o), o + leng (Tb k o) + 1] (nu 2)) (nod o (o + leng (Tb k o) + 1)) (row [nu 3, nu 4, o, o + leng (Tb k o), o + leng (Tb k o) + nu 2, o + leng (Tb k o) + nu 3] (nu 3)) (nod o (o + leng (Tb k o) + nu 3)) 0
      rcases lt_or_ge i (nu 4) with c | c
      · rw [nth_app1 (by rwa [Skl.leng_app, leng_li4, leng_nil, RCA0.add_zero])]
        rcases lt4 c with rfl | rfl | rfl | rfl
        · rw [r0]; exact pad_row _ _ _ _
        · rw [r1]; exact pad_nod _ _
        · rw [r2]; exact pad_row _ _ _ _
        · rw [r3]; exact pad_nod _ _
      · obtain ⟨i, rfl⟩ := exists_add_of_le c
        rw [show nu 4 + i = leng (app (li [row [nu 3, nu 4, o, o + leng (Tb k o), o + leng (Tb k o) + 1] (nu 2), nod o (o + leng (Tb k o) + 1), row [nu 3, nu 4, o, o + leng (Tb k o), o + leng (Tb k o) + nu 2, o + leng (Tb k o) + nu 3] (nu 3), nod o (o + leng (Tb k o) + nu 3)]) 0) + i by
          rw [Skl.leng_app, leng_li4, leng_nil, RCA0.add_zero], nth_app2]
        rcases zero_or_succ i with rfl | ⟨i, rfl⟩
        · rw [li, nth_zero]; exact pad_row _ _ _ _
        rcases zero_or_succ i with rfl | ⟨i, rfl⟩
        · rw [li, nth_succ, li, nth_zero]; exact pad_nod _ _
        · exfalso; mo

/-! ### The rows of L -/

open Classical in
/-- Entries ≥ o are raised by w. -/
noncomputable def up (o w x : 𝔐.N) : 𝔐.N := if x < o then x else x + w
/-- **The rows of a piece at the place m**, b = 6k+2: the item, the pads, the last row b of shape 2, the last row b+2 of shape 3 among them, the copy of P, the copy of Q. -/
structure IsL (T k P Q m : 𝔐.N) : Prop where
  sh : Sh T m = 1
  nm : Nm T m = nu 4
  fe : Fe T m = nu 3
  s1 : Sh T (m + 1) = 0
  pad : ∀ y, m < y → y < m + (tbl k + nu 4) → Nm T y = m ∧ Fe T y < nu 4 ∧ Sh T y ≠ nu 4
  sb : Sh T (m + tbl k) = 1 + 1
  sc : Sh T (m + (tbl k + nu 2)) = 1 + 1 + 1
  sd : Sh T (m + (tbl k + nu 3)) = 0
  cp : ∃ G, Cp P T (m + tbl k) G ∧ G (nu 3) = m + (tbl k + nu 2)
  cq : ∃ G, Cp Q T (m + (tbl k + leng P)) G ∧ G (nu 3) = m + tbl k
theorem shp_row (h : fe r ≠ 0) (r0 : r ≠ 0) : (leng (hd r) ≤ nu 4 → shp r = 1) ∧ (leng (hd r) = nu 5 → shp r = 1 + 1) ∧ (leng (hd r) = nu 6 → shp r = 1 + 1 + 1) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [shp, if_neg r0, if_neg h, if_pos e]
  · rw [shp, if_neg r0, if_neg h, if_neg (by rw [e]; exact not_le.mpr (nu_lt (by decide))), if_pos e]
  · rw [shp, if_neg r0, if_neg h, if_neg (by rw [e]; exact not_le.mpr (nu_lt (by decide))), if_neg (by rw [e]; exact nu_ne (by decide))]
theorem shp0 (h : fe r = 0) (r0 : r ≠ 0) : shp r = 0 := by rw [shp, if_neg r0, if_pos h]
theorem rel_gm {c : 𝔐.N} (hc : nu 3 + min c d < nu 4 + d) : Gm (eact (pair 0 (pair c d))) d ∧ eact (pair 0 (pair c d)) (nu 3 : 𝔐.N) = nu 3 + min c d := by
  have e3 : eact (pair 0 (pair c d)) (nu 3 : 𝔐.N) = nu 3 + min c d := by rw [eact_rel, thr_nu, if_neg (lt_irrefl _), if_pos rfl]
  refine ⟨⟨rel_zero _ _, fun x h e => h (rel_eq0.mp e), fun x h => ?_, fun x h => ?_⟩, e3⟩
  · rcases lt_or_ge x (nu 3) with l | l
    · rw [eact_rel, thr_nu, if_pos l]; exact h.trans_le le_self_add
    · rw [le_antisymm ((lt_succ_le _ _).mp h) l, e3]; exact hc
  · have : nu 3 < x := (nu_lt (by decide)).trans_le h
    rw [eact_rel, thr_nu, if_neg this.not_gt, if_neg this.ne']
theorem up_gm {o w : 𝔐.N} (g : Gm G d) (o0 : 0 < o) (ho : o ≤ nu 4 + d) : Gm (fun x => up o w (G x)) (d + w) := by
  refine ⟨?_, fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [g.z, up, if_pos o0]
  · have := g.p x h
    rw [up]; split_ifs
    · exact this
    · exact fun e => this (le_antisymm (le_self_add.trans e.le) _root_.zero_le)
  · have := g.l x h
    rw [up]; split_ifs
    · exact this.trans_le (by rw [← add_assoc]; exact le_self_add)
    · rw [← add_assoc]; exact add_lt_add_left this w
  · rw [g.h x h, up, if_neg (not_lt.mpr (ho.trans (by rw [add_comm x d, add_comm _ d]; exact add_le_add_right h d))), add_assoc]
theorem up_pad (ho : nu 5 ≤ o) (h : Pad o r) (H : Im (up o w) r r') (l : o + w < y) : nmd y r' = o + w ∧ fe r' < nu 4 ∧ shp r' ≠ nu 4 := by
  have l0 : 0 < o := (nu_lt (i := 0) (by decide)).trans_le ho
  have l3 : nu 3 < o := (nu_lt (by decide)).trans_le ho
  obtain ⟨r0, h⟩ := h
  have r0' : r' ≠ 0 := fun e => r0 (H.z.mp e)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have a' : fe r' = 0 := by rw [H.f, a, up, if_pos l0]
    exact ⟨by rw [nmd, if_pos a', H.k, b, up, if_neg (lt_irrefl _)], by rw [a']; exact nu_lt (i := 0) (by decide), by rw [shp0 a' r0']; exact nu4_ne.1.symm⟩
  · have a' : fe r' = nu 3 := by rw [H.f, a, up, if_pos l3]
    have b' : e3 r' = o + w := by rw [H.h, b, up, if_neg (lt_irrefl _)]
    have n : fe r' ≠ 0 := by rw [a']; exact nu3_ne
    refine ⟨by rw [nmd, if_neg n, if_pos (by rwa [b']), b'], by rw [a']; exact nu_lt (by decide), ?_⟩
    rw [shp, if_neg r0', if_neg n]; split_ifs
    exacts [nu4_ne.2.1.symm, nu4_ne.2.2.1.symm, nu4_ne.2.2.2.symm]
theorem up_shp (ho : nu 5 ≤ o) (H : Im (up o w) r r') : shp r' = shp r := by
  have l0 : 0 < o := (nu_lt (i := 0) (by decide)).trans_le ho
  have : fe r' = 0 ↔ fe r = 0 := by
    rw [H.f, up]; split_ifs with c
    · rfl
    · exact iff_of_false (fun e => c (by rw [le_antisymm (le_self_add.trans e.le) _root_.zero_le]; exact l0)) (fun e => c (by rw [e]; exact l0))
  unfold shp; simp only [H.z, this, H.l]
/-- **Wherever L stands, moved or not, its rows are as in `IsL`.** -/
theorem isL (ho : nu 5 ≤ o) (H : St T (Lb k P Q o) (o + w) (up o w)) : IsL T k P Q (o + w) := by
  have l0 : 0 < o := (nu_lt (i := 0) (by decide)).trans_le ho
  have l4 : nu 4 < o := (nu_lt (by decide)).trans_le ho
  have l3 : nu 3 < o := (nu_lt (by decide)).trans_le ho
  have b2 := tbl2 k
  rw [Lb_eq] at H
  obtain ⟨H1, H2⟩ := H.app
  obtain ⟨H2, H3⟩ := H2.app
  rw [leng_Tb] at H2
  rw [leng_Tb, leng_Bl] at H3
  have tb := Tb_rows ho k
  have h0 := H1 0 (by rw [leng_Tb]; mo)
  have h1 := H1 1 (by rw [leng_Tb]; mo)
  rw [(tb 0).1, RCA0.add_zero] at h0
  rw [(tb 0).2.1] at h1
  rw [Bl_eq] at H2
  obtain ⟨r0, r1, r2, r3⟩ := li4 (row [nu 3, nu 4, o, o + tbl k, o + tbl k + 1] (nu 2)) (nod o (o + tbl k + 1)) (row [nu 3, nu 4, o, o + tbl k, o + tbl k + nu 2, o + tbl k + nu 3] (nu 3)) (nod o (o + tbl k + nu 3)) (trel (mns (o + tbl k) 1) (o + tbl k) P)
  obtain ⟨H2, H4⟩ := H2.app
  have L4 (i : 𝔐.N) (l : i < nu 4) : Im (up o w) (nth (app (li [row [nu 3, nu 4, o, o + tbl k, o + tbl k + 1] (nu 2), nod o (o + tbl k + 1), row [nu 3, nu 4, o, o + tbl k, o + tbl k + nu 2, o + tbl k + nu 3] (nu 3), nod o (o + tbl k + nu 3)]) (trel (mns (o + tbl k) 1) (o + tbl k) P)) i) (pl T (o + w + tbl k + i)) := by
    have := H2 i (by rwa [leng_li4])
    rwa [← nth_app1 (by rwa [leng_li4]) (trel (mns (o + tbl k) 1) (o + tbl k) P)] at this
  have q0 := L4 0 (by mo); have q1 := L4 1 (by mo); have q2 := L4 (nu 2) (nu_lt (by decide)); have q3 := L4 (nu 3) (nu_lt (by decide))
  rw [r0, RCA0.add_zero] at q0; rw [r1] at q1; rw [r2] at q2; rw [r3] at q3
  have f0 : fe (pl T (o + w)) = nu 3 := by rw [h0.f, fe_row, up, if_pos l3]
  have pads (y : 𝔐.N) (a : o + w < y) (b : y < o + w + (tbl k + nu 4)) : ∃ r, Pad o r ∧ Im (up o w) r (pl T y) := by
    obtain ⟨i, rfl⟩ := exists_add_of_le a.le
    rcases lt_or_ge i (tbl k) with c | c
    · exact ⟨_, (tb i).2.2 (fun e => by rw [e, RCA0.add_zero] at a; exact lt_irrefl _ a) c, H1 i (by rwa [leng_Tb])⟩
    · obtain ⟨i, rfl⟩ := exists_add_of_le c
      have l : i < nu 4 := by clear * - b; mo
      rw [← add_assoc]
      rcases lt4 l with rfl | rfl | rfl | rfl
      · rw [RCA0.add_zero]; exact ⟨_, pad_row _ _ _ _, q0⟩
      · exact ⟨_, pad_nod _ _, q1⟩
      · exact ⟨_, pad_row _ _ _ _, q2⟩
      · exact ⟨_, pad_nod _ _, q3⟩
  refine ⟨?_, ?_, f0, ?_, fun y a b => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Sh, up_shp ho h0]
    exact (shp_row (by rw [fe_row]; exact nu3_ne) (row_ne _)).1 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu]; exact le_rfl)
  · rw [Nm, nmd, if_neg (by rw [f0]; exact nu3_ne), h0.h, h0.g, e3_row, e2_row, up, if_neg (lt_irrefl _), if_neg (lt_irrefl _), up, if_pos l4]
  · rw [Sh, up_shp ho h1, nod_eq]; exact shp0 (fe_row _ _ _) (row_ne _)
  · obtain ⟨r, p, i⟩ := pads y a b
    exact up_pad ho p i a
  · rw [Sh, up_shp ho q0]
    exact (shp_row (by rw [fe_row]; exact nu3_ne) (row_ne _)).2.1 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu])
  · rw [← add_assoc, Sh, up_shp ho q2]
    exact (shp_row (by rw [fe_row]; exact nu3_ne) (row_ne _)).2.2 (by rw [hd_row]; simp only [li, leng_cons, leng_nil, nu])
  · rw [← add_assoc, Sh, up_shp ho q3, nod_eq]; exact shp0 (fe_row _ _ _) (row_ne _)
  · have e : mns (o + tbl k) 1 + 1 = o + tbl k := by rw [add_comm]; exact mns_add (by mo)
    have mi : min (mns (o + tbl k) 1) (o + tbl k) = mns (o + tbl k) 1 := min_eq_left (mns_le _ _)
    obtain ⟨g1, g2⟩ := rel_gm (c := mns (o + tbl k) 1) (d := o + tbl k) (by rw [mi]; mo)
    have g3 := up_gm (w := w) g1 l0 (by mo)
    refine ⟨fun x => up o w (eact (pair 0 (pair (mns (o + tbl k) 1) (o + tbl k))) x), St.cp (d := o + w + tbl k) ?_ ?_, ?_⟩
    · have := H4; rw [trel] at this
      have := this.act (rel_zero _ _)
      rwa [leng_li4, show o + w + tbl k + nu 4 = nu 4 + (o + w + tbl k) by ring] at this
    · rwa [show o + tbl k + w = o + w + tbl k by ring] at g3
    · beta_reduce; rw [g2, mi, up, if_neg (by mo)]; mo
  · have e : nu 3 + mns (o + tbl k) (nu 3) = o + tbl k := mns_add (by mo)
    have e' : nu 4 + mns (o + tbl k) (nu 4) = o + tbl k := mns_add (by mo)
    have mi : min (mns (o + tbl k) (nu 3)) (mns (o + tbl k) (nu 4) + (nu 4 + leng P)) = mns (o + tbl k) (nu 3) := min_eq_left (by mo)
    obtain ⟨g1, g2⟩ := rel_gm (c := mns (o + tbl k) (nu 3)) (d := mns (o + tbl k) (nu 4) + (nu 4 + leng P)) (by rw [mi]; mo)
    have g3 := up_gm (w := w) g1 l0 (by mo)
    refine ⟨fun x => up o w (eact (pair 0 (pair (mns (o + tbl k) (nu 3)) (mns (o + tbl k) (nu 4) + (nu 4 + leng P)))) x), St.cp (d := o + w + (tbl k + leng P)) ?_ ?_, ?_⟩
    · have := H3; rw [trel] at this
      have := this.act (rel_zero _ _)
      rwa [show o + w + tbl k + (nu 4 + leng P) = nu 4 + (o + w + (tbl k + leng P)) by ring] at this
    · rwa [show mns (o + tbl k) (nu 4) + (nu 4 + leng P) + w = o + w + (tbl k + leng P) by clear * - e'; mo] at g3
    · beta_reduce; rw [g2, mi, up, if_neg (by mo)]; mo
end

end LogicUnity.CrossRepo.WeakBase.Rcm
