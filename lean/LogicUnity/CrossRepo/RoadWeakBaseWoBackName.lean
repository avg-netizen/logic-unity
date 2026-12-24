import LogicUnity.CrossRepo.RoadWeakBaseWoBackOrd
import LogicUnity.CrossRepo.RoadWeakBaseKcnSrc

/-!
# WEAK BASE, from the canonical codes back to Kruskal's theorem, part 2: names for sets of terms

In every model of RCA₀. A *name* W is a list of boxes; a box is a tree `node j p q r`, j a symbol; each place is 0 (free) or p + 1 (it holds the name p). The set S(W) of terms: c is in it; `node j x y z` is in it iff W has a box with the symbol j whose places contain x, y, z; a free place contains the terms of S(W) itself. A symbol with fewer places has the constant in the others.
* `Q t W`: one function for membership and quotient: 0 if t is not in S(W), 1 if t = c, and otherwise the quotient W/t, plus 2. `qq t W` is W/t: the first box with t is replaced by one box for each place i with t_i ≠ c, and there the place holds the quotient by t_i. `Tail`: the same along the list W, with its clauses.
* **`quo_mem`**: if t and s are in S(W) and t is not embedded in s, then t ≠ c and s is in S(W/t).
* `mem_top`: S(`top`) contains all terms over c, g, f.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Wob
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b p q r s t v w x y z j R W : 𝔐.N}
open RCA0 Ktc Kcn

set_option autoImplicit false

/-! ### Members of a list -/

/-- b is a member of the list l. -/
def Mb (b l : 𝔐.N) : Prop := ∃ i, i < leng l ∧ nth l i = b
theorem sig_mb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Mb (v 0) (v 1) := by unfold Mb; rdd [fn_leng.app1, fn_nth.app2]
theorem mb_nil : ¬ Mb b 0 := fun ⟨i, h, _⟩ => not_lt_zero i (by rwa [leng_nil] at h)
theorem mb_ne (h : r ≠ 0) : Mb b r ↔ b = hd r ∨ Mb b (tl r) := by
  constructor
  · rintro ⟨i, l, e⟩
    rcases zero_or_succ i with rfl | ⟨k, rfl⟩
    · left; rw [← e, nth_def, if_neg h, if_pos rfl]
    · right; rw [leng_ne h] at l; exact ⟨k, lt_of_add_lt_add_right l, by rwa [nth_ne h] at e⟩
  · rintro (rfl | ⟨i, l, e⟩)
    · exact ⟨0, by rw [leng_ne h]; exact _root_.zero_le.trans_lt (lt_succ_self _), by rw [nth_def, if_neg h, if_pos rfl]⟩
    · exact ⟨i + 1, by rw [leng_ne h]; exact add_lt_add_left l 1, by rwa [nth_ne h]⟩
theorem mb_cons : Mb b (cons a r) ↔ b = a ∨ Mb b r := by rw [mb_ne (cons_ne _ _), hd_cons, tl_cons]
theorem mb_le (h : Mb b r) : b ≤ r := by obtain ⟨i, -, rfl⟩ := h; exact nth_le _ _

/-! ### Membership and quotient -/

open Classical in
/-- The name that a place stands for, in the name W. -/
noncomputable def pl (W a : 𝔐.N) : 𝔐.N := if a = 0 then W else pd a
theorem fn_pl : Fn fun v : Fin 2 → 𝔐.N => pl (v 0) (v 1) := by unfold pl; tdd
@[simp] theorem pl_zero (W : 𝔐.N) : pl W 0 = W := if_pos rfl
theorem pl_ne (h : a ≠ 0) : pl W a = pd a := if_neg h
@[simp] theorem pl_succ (W p : 𝔐.N) : pl W (p + 1) = p := by rw [pl_ne (succ_ne_zero _), pd_succ]
theorem pl_le (h : a ≤ W) : pl W a ≤ W := by unfold pl; split_ifs; exacts [le_rfl, (pd_le _).trans h]
theorem t1_le (t : 𝔐.N) : t1 t ≤ t := (hd_le _).trans (tl_le _)
theorem t2_le (t : 𝔐.N) : t2 t ≤ t := (hd_le _).trans ((tl_le _).trans (tl_le _))
theorem t3_le (t : 𝔐.N) : t3 t ≤ t := (tl_le _).trans ((tl_le _).trans (tl_le _))

open Classical in
/-- A box is put in front of r, unless its value is 1. -/
noncomputable def put (v b r : 𝔐.N) : 𝔐.N := if v = 1 then r else cons b r
section
variable (q : 𝔐.N → 𝔐.N → 𝔐.N)
/-- The box b of W contains t. -/
def ht (t W b : 𝔐.N) : Prop := lb b = lb t ∧ q (t1 t) (pl W (t1 b)) ≠ 0 ∧ q (t2 t) (pl W (t2 b)) ≠ 0 ∧ q (t3 t) (pl W (t3 b)) ≠ 0
/-- The three new boxes. -/
noncomputable def u1 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (pd (q (t1 t) (pl W (t1 b)))) (t2 b) (t3 b)
noncomputable def u2 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (t1 b) (pd (q (t2 t) (pl W (t2 b)))) (t3 b)
noncomputable def u3 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (t1 b) (t2 b) (pd (q (t3 t) (pl W (t3 b))))
/-- The new boxes in front of r. -/
noncomputable def nx (t W b r : 𝔐.N) : 𝔐.N :=
  put (q (t1 t) (pl W (t1 b))) (u1 q t W b) (put (q (t2 t) (pl W (t2 b))) (u2 q t W b) (put (q (t3 t) (pl W (t3 b))) (u3 q t W b) r))
end
open Classical in
/-- One step along the list. -/
noncomputable def stp (q : 𝔐.N → 𝔐.N → 𝔐.N) (t W R f : 𝔐.N) : 𝔐.N :=
  if R = 0 then 0 else if ht q t W (hd R) then nx q t W (hd R) (tl R) + 1 else if f = 0 then 0 else cons (hd R) (pd f) + 1

open Classical in
theorem rp_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ c R, F c R = stp (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (F c (tl R)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c R w => stp (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (ent w (pair c (tl R))))
    (by simp only [stp, ht, nx, put, u1, u2, u3]; tdd [fn_pl.app2])
  refine ⟨F, hF, fun c R => ?_⟩
  obtain ⟨w, h, val⟩ := e c R
  rw [h]
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  · rw [val _ _ (add_lt_add_right (tl_lt R0) c)]
noncomputable def rp (c R : 𝔐.N) : 𝔐.N := rp_ex.choose c R
theorem fn_rp : Fn fun v : Fin 2 → 𝔐.N => rp (v 0) (v 1) := rp_ex.choose_spec.1
theorem rp_def (c R : 𝔐.N) : rp c R = stp (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (rp c (tl R)) := rp_ex.choose_spec.2 c R

theorem stp_congr {q q' : 𝔐.N → 𝔐.N → 𝔐.N} (t0 : t ≠ 0) (h : ∀ a b, a < t → b ≤ W → q a b = q' a b) (l : R ≤ W) (f : 𝔐.N) : stp q t W R f = stp q' t W R f := by
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  have k : hd R ≤ W := (hd_le R).trans l
  simp only [stp, ht, nx, u1, u2, u3, h _ _ (t1_lt t0) (pl_le ((t1_le _).trans k)), h _ _ (t2_lt t0) (pl_le ((t2_le _).trans k)), h _ _ (t3_lt t0) (pl_le ((t3_le _).trans k))]

open Classical in
theorem Q_ex : ∃ Q : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧ ∀ t W, t ≠ 0 → ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    Q t W = (if t = cc then 1 else if F W = 0 then 0 else F W + 1) ∧ ∀ R, R ≤ W → F R = stp Q t W R (F (tl R)) := by
  obtain ⟨Q, hQ, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t W w => if t = cc then 1 else if rp (pair t (pair W w)) W = 0 then 0 else rp (pair t (pair W w)) W + 1) (by unfold cc; tdd [fn_rp.app2])
  refine ⟨Q, hQ, fun t W t0 => ?_⟩
  obtain ⟨w, h, val⟩ := e t W
  refine ⟨rp (pair t (pair W w)), fn_rp.app2 (.const _) (.var 0), h, fun R l => ?_⟩
  rw [rp_def]; simp only [fst_pair, snd_pair]
  exact stp_congr t0 (fun a b ha hb => val _ _ (add_lt_add_of_lt_of_le ha hb)) l _
/-- **Membership and quotient.** -/
noncomputable def Q (t W : 𝔐.N) : 𝔐.N := Q_ex.choose t W
theorem fn_Q : Fn fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := Q_ex.choose_spec.1
/-- The quotient W/t. -/
noncomputable def qq (t W : 𝔐.N) : 𝔐.N := pd (pd (Q t W))
theorem fn_qq : Fn fun v : Fin 2 → 𝔐.N => qq (v 0) (v 1) := by unfold qq; tdd [fn_Q.app2]
/-- F is the quotient along the tails of W. -/
structure Tail (F : 𝔐.N → 𝔐.N) (t W : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => F (v 0)
  mem : Q t W ≠ 0 ↔ F W ≠ 0
  quo : qq t W = pd (F W)
  nil : F 0 = 0
  hit : ∀ R, R ≤ W → R ≠ 0 → ht Q t W (hd R) → F R = nx Q t W (hd R) (tl R) + 1
  miss : ∀ R, R ≤ W → R ≠ 0 → ¬ ht Q t W (hd R) → F R ≠ 0 → F (tl R) ≠ 0 ∧ F R = cons (hd R) (pd (F (tl R))) + 1
  go : ∀ R, R ≤ W → R ≠ 0 → F (tl R) ≠ 0 → F R ≠ 0
theorem tail_ex (t0 : t ≠ 0) (tc : t ≠ cc) (W : 𝔐.N) : ∃ F, Tail F t W := by
  obtain ⟨F, hF, e, c⟩ := Q_ex.choose_spec.2 t W t0
  change Q t W = _ at e
  change ∀ R, R ≤ W → F R = stp Q t W R (F (tl R)) at c
  rw [if_neg tc] at e
  refine ⟨F, hF, ?_, ?_, ?_, fun R l R0 h => ?_, fun R l R0 h k => ?_, fun R l R0 h => ?_⟩
  · rw [e]; split_ifs with h
    · simp [h]
    · simp [h, one_ne]
  · rw [qq, e]; split_ifs with h
    · rw [h, pd_zero, pd_zero]
    · rw [pd_succ]
  · rw [c 0 _root_.zero_le, stp, if_pos rfl]
  · rw [c R l, stp, if_neg R0, if_pos h]
  · rw [c R l, stp, if_neg R0, if_neg h] at k ⊢
    split_ifs with g
    · rw [if_pos g] at k; exact absurd rfl k
    · exact ⟨g, rfl⟩
  · rw [c R l, stp, if_neg R0, if_neg h]; split_ifs <;> exact succ_ne_zero _
theorem cc_ne : (cc : 𝔐.N) ≠ 0 := cons_ne _ _
@[simp] theorem Q_cc (W : 𝔐.N) : Q cc W = 1 := by obtain ⟨F, -, e, -⟩ := Q_ex.choose_spec.2 cc W cc_ne; rw [if_pos rfl] at e; exact e
theorem Q_one (t0 : t ≠ 0) : Q t W = 1 ↔ t = cc := by
  refine ⟨fun h => ?_, fun h => by rw [h, Q_cc]⟩
  by_contra k
  obtain ⟨F, -, e, -⟩ := Q_ex.choose_spec.2 t W t0
  change Q t W = _ at e
  rw [if_neg k, h] at e
  split_ifs at e with g
  · exact one_ne e
  · exact g (succ_inj _ _ (by rw [← e, _root_.zero_add])).symm
/-- The place that holds the quotient. -/
theorem pd_Q (t0 : t ≠ 0) (tc : t ≠ cc) (h : Q t W ≠ 0) : pd (Q t W) = qq t W + 1 := by
  refine (pd_add fun k => ?_).symm
  exact tc ((Q_one t0).mp (by rw [← pd_add h, k, _root_.zero_add]))

/-! ### The boxes of the quotient -/

theorem fn_u1 : Fn fun v : Fin 3 → 𝔐.N => u1 Q (v 0) (v 1) (v 2) := by unfold u1; tdd [fn_Q.app2, fn_pl.app2]
theorem fn_u2 : Fn fun v : Fin 3 → 𝔐.N => u2 Q (v 0) (v 1) (v 2) := by unfold u2; tdd [fn_Q.app2, fn_pl.app2]
theorem fn_u3 : Fn fun v : Fin 3 → 𝔐.N => u3 Q (v 0) (v 1) (v 2) := by unfold u3; tdd [fn_Q.app2, fn_pl.app2]
theorem sig_ht : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => ht Q (v 0) (v 1) (v 2) := by unfold ht; tdd [fn_Q.app2, fn_pl.app2]

theorem mb_put : Mb x (put v b r) ↔ (v ≠ 1 ∧ x = b) ∨ Mb x r := by unfold put; split_ifs with h <;> simp [h, mb_cons]

section
variable {F : 𝔐.N → 𝔐.N} (T : Tail F t W)
include T
theorem Tail.of_mb (l : R ≤ W) (m : Mb b R) (h : ht Q t W b) : F R ≠ 0 := by
  revert l m
  refine strong1 (R := fun R => R ≤ W → Mb b R → F R ≠ 0) (by rdd [sig_mb.ap2, T.fn.app1]) (fun R ih l m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  rcases (mb_ne R0).mp m with rfl | m
  · rw [T.hit R l R0 h]; exact succ_ne_zero _
  · exact T.go R l R0 (ih _ (tl_lt R0) ((tl_le R).trans l) m)
theorem Tail.box (l : R ≤ W) (h : F R ≠ 0) : ∃ b, b < R + 1 ∧ Mb b R ∧ ht Q t W b := by
  revert l h
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ b, b < R + 1 ∧ Mb b R ∧ ht Q t W b) (by rdd [sig_mb.ap2, T.fn.app1, sig_ht.ap3]) (fun R ih l h => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  by_cases g : ht Q t W (hd R)
  · exact ⟨_, (hd_le R).trans_lt (lt_succ_self R), (mb_ne R0).mpr (.inl rfl), g⟩
  · obtain ⟨b, k, m, g⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) (T.miss R l R0 g h).1
    exact ⟨b, k.trans_le (add_le_add_left (tl_le R) 1), (mb_ne R0).mpr (.inr m), g⟩
/-- A box stays, or it contains t and its new boxes are there. -/
theorem Tail.keep (l : R ≤ W) (h : F R ≠ 0) (m : Mb b R) : Mb b (pd (F R)) ∨ (ht Q t W b ∧ (Q (t1 t) (pl W (t1 b)) ≠ 1 → Mb (u1 Q t W b) (pd (F R))) ∧
    (Q (t2 t) (pl W (t2 b)) ≠ 1 → Mb (u2 Q t W b) (pd (F R))) ∧ (Q (t3 t) (pl W (t3 b)) ≠ 1 → Mb (u3 Q t W b) (pd (F R)))) := by
  revert l h m
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → Mb b R → Mb b (pd (F R)) ∨ (ht Q t W b ∧ (Q (t1 t) (pl W (t1 b)) ≠ 1 → Mb (u1 Q t W b) (pd (F R))) ∧
    (Q (t2 t) (pl W (t2 b)) ≠ 1 → Mb (u2 Q t W b) (pd (F R))) ∧ (Q (t3 t) (pl W (t3 b)) ≠ 1 → Mb (u3 Q t W b) (pd (F R))))) (by tdd [sig_mb.ap2, T.fn.app1]) (fun R ih l h m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  by_cases g : ht Q t W (hd R)
  · rw [T.hit R l R0 g, pd_succ]
    simp only [nx, mb_put]
    rcases (mb_ne R0).mp m with rfl | m
    · right; exact ⟨g, fun h => .inl ⟨h, rfl⟩, fun h => .inr (.inl ⟨h, rfl⟩), fun h => .inr (.inr (.inl ⟨h, rfl⟩))⟩
    · left; exact .inr (.inr (.inr m))
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    rw [e, pd_succ]
    simp only [mb_cons]
    rcases (mb_ne R0).mp m with rfl | m
    · exact .inl (.inl rfl)
    · rcases ih _ (tl_lt R0) ((tl_le R).trans l) a m with k | ⟨k0, k1, k2, k3⟩
      · exact .inl (.inr k)
      · exact .inr ⟨k0, fun h => .inr (k1 h), fun h => .inr (k2 h), fun h => .inr (k3 h)⟩
end
/-- **t is in S(W) iff it is c or some box contains it.** -/
theorem Q_mem (t0 : t ≠ 0) (tc : t ≠ cc) : Q t W ≠ 0 ↔ ∃ b, Mb b W ∧ ht Q t W b := by
  obtain ⟨F, T⟩ := tail_ex t0 tc W
  rw [T.mem]
  exact ⟨fun h => (T.box le_rfl h).imp fun _ h => h.2, fun ⟨_, m, h⟩ => T.of_mb le_rfl m h⟩

/-! ### Lemma A -/

theorem tgf_cases (h : Tgf t) : t = cc ∨ ∃ j x y z, t = node j x y z ∧ Tgf x ∧ Tgf y ∧ Tgf z := by
  have c : Tgf (cc : 𝔐.N) := cx_cc sig_gf sig_all
  rcases tgf_iff.mp h with h | ⟨x, h, k⟩ | ⟨x, y, z, h, k⟩
  · exact .inl h
  · exact .inr ⟨_, _, _, _, h, c, c, k⟩
  · exact .inr ⟨_, _, _, _, h, k⟩
theorem tgf_ne (h : Tgf t) : t ≠ 0 := by rcases tgf_cases h with rfl | ⟨_, _, _, _, rfl, -⟩ <;> exact cons_ne _ _
theorem node_cc : node j x y z ≠ (cc : 𝔐.N) := node_ne_atom _ _ _ _ _
theorem pl_step {W' : 𝔐.N} (h : Q x W ≠ 0 → Q x W' ≠ 0) (k : Q x (pl W a) ≠ 0) : Q x (pl W' a) ≠ 0 := by
  by_cases a0 : a = 0
  · subst a0; rw [pl_zero] at k ⊢; exact h k
  · rw [pl_ne a0] at k ⊢; exact k

/-- **If t and s are in S(W) and t is not embedded in s, then t ≠ c and s is in S(W/t).** -/
theorem quo_mem (ht' : Tgf t) (hs : Tgf s) (m : Q t W ≠ 0) (n : Q s W ≠ 0) (e : ¬ Emb t s) : t ≠ cc ∧ Q s (qq t W) ≠ 0 := by
  revert ht' hs m n e
  refine strong3 (R := fun t W s => Tgf t → Tgf s → Q t W ≠ 0 → Q s W ≠ 0 → ¬ Emb t s → t ≠ cc ∧ Q s (qq t W) ≠ 0)
    (by unfold cc; tdd [sig_tgf.ap1, fn_Q.app2, fn_qq.app2, sig_emb.ap2]) (fun t ih W s ht' hs m n e => ?_) t W s
  have tc : t ≠ cc := by rintro rfl; exact e (c_emb sig_gf sig_all hs)
  refine ⟨tc, ?_⟩
  have t0 := tgf_ne ht'
  obtain ⟨F, T⟩ := tail_ex t0 tc W
  revert hs n e
  refine strong1 (R := fun s => Tgf s → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0) (by rdd [sig_tgf.ap1, fn_Q.app2, sig_emb.ap2]) (fun s is hs n e => ?_) s
  rcases tgf_cases hs with rfl | ⟨j, x, y, z, rfl, hx, hy, hz⟩
  · rw [Q_cc]; exact one_ne
  have s0 := node_ne j x y z
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  -- the parts of s in free places
  have S1 := is x l1 hx; have S2 := is y l2 hy; have S3 := is z l3 hz
  have E1 : ¬ Emb t x := fun k => e (emb_in (.inl k))
  have E2 : ¬ Emb t y := fun k => e (emb_in (.inr (.inl k)))
  have E3 : ¬ Emb t z := fun k => e (emb_in (.inr (.inr k)))
  obtain ⟨b, mb, g0, g1, g2, g3⟩ := (Q_mem s0 node_cc).mp n
  rw [t1_node] at g1; rw [t2_node] at g2; rw [t3_node] at g3; rw [lb_node] at g0
  have G1 := pl_step (fun k => S1 k E1) g1; have G2 := pl_step (fun k => S2 k E2) g2; have G3 := pl_step (fun k => S3 k E3) g3
  refine (Q_mem s0 node_cc).mpr ?_
  rcases T.keep le_rfl (T.mem.mp m) mb with k | ⟨⟨a0, a1, a2, a3⟩, k1, k2, k3⟩
  · exact ⟨b, by rwa [T.quo], by rwa [lb_node], by rwa [t1_node], by rwa [t2_node], by rwa [t3_node]⟩
  rw [← T.quo] at k1 k2 k3
  rcases tgf_cases ht' with rfl | ⟨j', x', y', z', rfl, hx', hy', hz'⟩
  · exact absurd rfl tc
  obtain ⟨m1, m2, m3⟩ := lt_node j' x' y' z'
  have t0' := t0
  rw [t1_node] at a1 k1; rw [t2_node] at a2 k2; rw [t3_node] at a3 k3; rw [lb_node] at a0
  have ne : ¬ (Emb x' x ∧ Emb y' y ∧ Emb z' z) := fun h => e (emb_nn.mpr (.inr ⟨a0.symm.trans g0, h⟩))
  by_cases c1 : Emb x' x
  · by_cases c2 : Emb y' y
    · have c3 : ¬ Emb z' z := fun h => ne ⟨c1, c2, h⟩
      obtain ⟨i1, i2⟩ := ih z' m3 _ z hz' hz a3 g3 c3
      refine ⟨_, k3 ((Q_one (tgf_ne hz')).not.mpr i1), ?_⟩
      simp only [ht, u3, lb_node, t1_node, t2_node, t3_node, pd_Q (tgf_ne hz') i1 a3, pl_succ]
      exact ⟨g0, G1, G2, i2⟩
    · obtain ⟨i1, i2⟩ := ih y' m2 _ y hy' hy a2 g2 c2
      refine ⟨_, k2 ((Q_one (tgf_ne hy')).not.mpr i1), ?_⟩
      simp only [ht, u2, lb_node, t1_node, t2_node, t3_node, pd_Q (tgf_ne hy') i1 a2, pl_succ]
      exact ⟨g0, G1, i2, G3⟩
  · obtain ⟨i1, i2⟩ := ih x' m1 _ x hx' hx a1 g1 c1
    refine ⟨_, k1 ((Q_one (tgf_ne hx')).not.mpr i1), ?_⟩
    simp only [ht, u1, lb_node, t1_node, t2_node, t3_node, pd_Q (tgf_ne hx') i1 a1, pl_succ]
    exact ⟨g0, i2, G2, G3⟩

/-! ### The name of all terms -/

/-- The boxes g[free] and f[free, free, free]; the two places that g does not use hold the empty name, whose only term is c. -/
def bg : 𝔐.N := node (1 + 1 + 1) 1 1 0
def bf : 𝔐.N := node (1 + 1) 0 0 0
def top : 𝔐.N := cons bg (cons bf 0)
theorem mem_top (h : Tgf t) : Q t top ≠ 0 := by
  revert h
  refine strong1 (R := fun t => Tgf t → Q t top ≠ 0) (by rdd [sig_tgf.ap1, fn_Q.app2]) (fun t ih h => ?_) t
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩
  · rw [Q_cc]; exact one_ne
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bg, mb_cons.mpr (.inl rfl), ?_⟩
    simp only [ht, bg, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
    exact ⟨trivial, one_ne, one_ne, ih _ (lt_node _ _ _ _).2.2 k⟩
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bf, mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl))), ?_⟩
    simp only [ht, bf, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, ih _ (lt_node _ _ _ _).2.2 k3⟩

end LogicUnity.CrossRepo.WeakBase.Wob
