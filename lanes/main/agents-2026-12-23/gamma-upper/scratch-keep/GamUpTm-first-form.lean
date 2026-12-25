import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdName
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys

/-!
# WEAK BASE, the well-order for the covering of all recognized tapes, upper side: names for sets of terms over c, g, h, k, f with sets of labels

After `nt-order/PROOF.md`, section 4. In every model of RCA₀. The terms are those of `ntSent` (`Ktc.Nt`: the second place of k holds a label, a term over c, h, k). The names are those of `RoadWeakBaseWoBackName` with one more kind of box; the text follows that module.
* `LS`: what is used of the sets of labels: membership, quotient, and that nothing is lost. The values are not in it. The name 0 is the set of all labels.
* **Names** W are lists of boxes. A box is `node j p q r` with places (0: free; p + 1: the name p), or `kb p L` = **k[p; L]**, a tree with the symbol 1: one place p, and the set of labels L. The constant c is in each name, also in the empty one.
* `Q S t W`: 0 if t is not in S(W), 1 if t = c, and otherwise W/t, plus 2. `qq S t W` is W/t. The first box that contains t is replaced, the others stay: k[p; L] by k[p; L/b] and k[p/x; L] for t = k(x, b), the second one only if x ≠ c. `Tail`: the same along the list W.
* `Ok S W`: each set of labels in W, at any depth, is one of `S.ok`.
* `Q_node`, `Q_kk`: what is in S(W).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W W' X : 𝔐.N}
open RCA0 Ktc Kcn
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le put u1 u2 u3 cc_ne node_cc mb_put bg bf)
open Swo (bh)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### What is used of the sets of labels -/

/-- **Sets of labels.** The name 0 is the set of all labels. -/
structure LS (𝔐 : Model.{0}) [RCA0 𝔐] where
  mem : 𝔐.N → 𝔐.N → Prop
  quo : 𝔐.N → 𝔐.N → 𝔐.N
  ok : 𝔐.N → Prop
  sig_mem : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => mem (v 0) (v 1)
  fn_quo : Fn fun v : Fin 2 → 𝔐.N => quo (v 0) (v 1)
  sig_ok : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => ok (v 0)
  ok_zero : ok 0
  mem_zero : ∀ b, Lab b → mem b 0
  ok_quo : ∀ b L, Lab b → ok L → mem b L → ok (quo b L)
  /-- The quotient L/b loses no label in which b is not embedded. -/
  quo_mem : ∀ b a L, Lab b → Lab a → ok L → mem b L → mem a L → ¬ Emb b a → mem a (quo b L)

/-! ### Boxes, membership and quotient -/

/-- **The box k[p; L].** -/
def kb (p L : 𝔐.N) : 𝔐.N := node 1 p L 1
theorem fn_kb : Fn fun v : Fin 2 → 𝔐.N => kb (v 0) (v 1) := by unfold kb; tdd
theorem lb_kb (p L : 𝔐.N) : lb (kb p L) = 1 := by rw [kb, lb_node]
/-- **The name W₀ of all terms.** -/
def top : 𝔐.N := cons bg (cons bh (cons bf (cons (kb 0 0) 0)))

section
variable (S : LS 𝔐) (q : 𝔐.N → 𝔐.N → 𝔐.N)
/-- The box b of W contains t. -/
def ht (t W b : 𝔐.N) : Prop := lb b = lb t ∧ q (t1 t) (pl W (t1 b)) ≠ 0 ∧ (lb t = 1 ∧ S.mem (t2 t) (t2 b) ∨ ¬ lb t = 1 ∧ q (t2 t) (pl W (t2 b)) ≠ 0 ∧ q (t3 t) (pl W (t3 b)) ≠ 0)
/-- The box with L/b for L. -/
noncomputable def uL (t b : 𝔐.N) : 𝔐.N := node (lb b) (t1 b) (S.quo (t2 t) (t2 b)) (t3 b)
open Classical in
/-- **The new boxes in front of r.** -/
noncomputable def nx (t W b r : 𝔐.N) : 𝔐.N :=
  if lb t = 1 then cons (uL S t b) (put (q (t1 t) (pl W (t1 b))) (u1 q t W b) r)
  else put (q (t1 t) (pl W (t1 b))) (u1 q t W b) (put (q (t2 t) (pl W (t2 b))) (u2 q t W b) (put (q (t3 t) (pl W (t3 b))) (u3 q t W b) r))
open Classical in
/-- One step along the list. -/
noncomputable def stp (t W R f : 𝔐.N) : 𝔐.N :=
  if R = 0 then 0 else if ht S q t W (hd R) then nx S q t W (hd R) (tl R) + 1 else if f = 0 then 0 else cons (hd R) (pd f) + 1
end
variable (S : LS 𝔐)

open Classical in
theorem rp_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ c R, F c R = stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (F c (tl R)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c R w => stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (ent w (pair c (tl R))))
    (by simp only [stp, ht, nx, put, uL, u1, u2, u3]; tdd [fn_pl.app2, S.sig_mem.ap2, S.fn_quo.app2])
  refine ⟨F, hF, fun c R => ?_⟩
  obtain ⟨w, h, val⟩ := e c R
  rw [h]
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  · rw [val _ _ (add_lt_add_right (tl_lt R0) c)]
noncomputable def rp (c R : 𝔐.N) : 𝔐.N := (rp_ex S).choose c R
theorem fn_rp : Fn fun v : Fin 2 → 𝔐.N => rp S (v 0) (v 1) := (rp_ex S).choose_spec.1
theorem rp_def (c R : 𝔐.N) : rp S c R = stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (rp S c (tl R)) := (rp_ex S).choose_spec.2 c R

theorem stp_congr {q q' : 𝔐.N → 𝔐.N → 𝔐.N} (t0 : t ≠ 0) (h : ∀ a b, a < t → b ≤ W → q a b = q' a b) (l : R ≤ W) (f : 𝔐.N) : stp S q t W R f = stp S q' t W R f := by
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  have k : hd R ≤ W := (hd_le R).trans l
  simp only [stp, ht, nx, u1, u2, u3, h _ _ (t1_lt t0) (pl_le ((t1_le _).trans k)), h _ _ (t2_lt t0) (pl_le ((t2_le _).trans k)), h _ _ (t3_lt t0) (pl_le ((t3_le _).trans k))]

open Classical in
theorem Q_ex : ∃ Q : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧ ∀ t W, t ≠ 0 → ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    Q t W = (if t = cc then 1 else if F W = 0 then 0 else F W + 1) ∧ ∀ R, R ≤ W → F R = stp S Q t W R (F (tl R)) := by
  obtain ⟨Q, hQ, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t W w => if t = cc then 1 else if rp S (pair t (pair W w)) W = 0 then 0 else rp S (pair t (pair W w)) W + 1) (by unfold cc; tdd [(fn_rp S).app2])
  refine ⟨Q, hQ, fun t W t0 => ?_⟩
  obtain ⟨w, h, val⟩ := e t W
  refine ⟨rp S (pair t (pair W w)), (fn_rp S).app2 (.const _) (.var 0), h, fun R l => ?_⟩
  rw [rp_def]; simp only [fst_pair, snd_pair]
  exact stp_congr S t0 (fun a b ha hb => val _ _ (add_lt_add_of_lt_of_le ha hb)) l _
/-- **Membership and quotient.** -/
noncomputable def Q (t W : 𝔐.N) : 𝔐.N := (Q_ex S).choose t W
theorem fn_Q : Fn fun v : Fin 2 → 𝔐.N => Q S (v 0) (v 1) := (Q_ex S).choose_spec.1
/-- The quotient W/t. -/
noncomputable def qq (t W : 𝔐.N) : 𝔐.N := pd (pd (Q S t W))
theorem fn_qq : Fn fun v : Fin 2 → 𝔐.N => qq S (v 0) (v 1) := by unfold qq; tdd [(fn_Q S).app2]
/-- F is the quotient along the tails of W. -/
structure Tail (F : 𝔐.N → 𝔐.N) (t W : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => F (v 0)
  mem : Q S t W ≠ 0 ↔ F W ≠ 0
  quo : qq S t W = pd (F W)
  nil : F 0 = 0
  hit : ∀ R, R ≤ W → R ≠ 0 → ht S (Q S) t W (hd R) → F R = nx S (Q S) t W (hd R) (tl R) + 1
  miss : ∀ R, R ≤ W → R ≠ 0 → ¬ ht S (Q S) t W (hd R) → F R ≠ 0 → F (tl R) ≠ 0 ∧ F R = cons (hd R) (pd (F (tl R))) + 1
  go : ∀ R, R ≤ W → R ≠ 0 → F (tl R) ≠ 0 → F R ≠ 0
theorem tail_ex (t0 : t ≠ 0) (tc : t ≠ cc) (W : 𝔐.N) : ∃ F, Tail S F t W := by
  obtain ⟨F, hF, e, c⟩ := (Q_ex S).choose_spec.2 t W t0
  change Q S t W = _ at e
  change ∀ R, R ≤ W → F R = stp S (Q S) t W R (F (tl R)) at c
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
@[simp] theorem Q_cc (W : 𝔐.N) : Q S cc W = 1 := by obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 cc W cc_ne; rw [if_pos rfl] at e; exact e
theorem Q_one (t0 : t ≠ 0) : Q S t W = 1 ↔ t = cc := by
  refine ⟨fun h => ?_, fun h => by rw [h, Q_cc]⟩
  by_contra k
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 t W t0
  change Q S t W = _ at e
  rw [if_neg k, h] at e
  split_ifs at e with g
  · exact one_ne e
  · exact g (succ_inj _ _ (by rw [← e, _root_.zero_add])).symm
/-- The place that holds the quotient. -/
theorem pd_Q (t0 : t ≠ 0) (tc : t ≠ cc) (h : Q S t W ≠ 0) : pd (Q S t W) = qq S t W + 1 := by
  refine (pd_add fun k => ?_).symm
  exact tc ((Q_one S t0).mp (by rw [← pd_add h, k, _root_.zero_add]))

/-! ### The boxes of the quotient -/

theorem fn_u1 : Fn fun v : Fin 3 → 𝔐.N => u1 (Q S) (v 0) (v 1) (v 2) := by unfold u1; tdd [(fn_Q S).app2, fn_pl.app2]
theorem fn_u2 : Fn fun v : Fin 3 → 𝔐.N => u2 (Q S) (v 0) (v 1) (v 2) := by unfold u2; tdd [(fn_Q S).app2, fn_pl.app2]
theorem fn_u3 : Fn fun v : Fin 3 → 𝔐.N => u3 (Q S) (v 0) (v 1) (v 2) := by unfold u3; tdd [(fn_Q S).app2, fn_pl.app2]
theorem fn_uL : Fn fun v : Fin 2 → 𝔐.N => uL S (v 0) (v 1) := by unfold uL; tdd [S.fn_quo.app2]
theorem sig_ht : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => ht S (Q S) (v 0) (v 1) (v 2) := by unfold ht; tdd [(fn_Q S).app2, fn_pl.app2, S.sig_mem.ap2]
theorem mb_nx (t W b r u : 𝔐.N) : Mb u (nx S (Q S) t W b r) ↔ Mb u (nx S (Q S) t W b 0) ∨ Mb u r := by
  unfold nx; split_ifs <;> simp only [mb_cons, mb_put, mb_nil, or_false] <;> tauto

section
variable {S} {F : 𝔐.N → 𝔐.N} (T : Tail S F t W)
include T
theorem Tail.of_mb (l : R ≤ W) (m : Mb b R) (h : ht S (Q S) t W b) : F R ≠ 0 := by
  revert l m
  refine strong1 (R := fun R => R ≤ W → Mb b R → F R ≠ 0) (by rdd [sig_mb.ap2, T.fn.app1]) (fun R ih l m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  rcases (mb_ne R0).mp m with rfl | m
  · rw [T.hit R l R0 h]; exact succ_ne_zero _
  · exact T.go R l R0 (ih _ (tl_lt R0) ((tl_le R).trans l) m)
theorem Tail.box (l : R ≤ W) (h : F R ≠ 0) : ∃ b, b < R + 1 ∧ Mb b R ∧ ht S (Q S) t W b := by
  revert l h
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ b, b < R + 1 ∧ Mb b R ∧ ht S (Q S) t W b) (by have := sig_ht S; rdd [sig_mb.ap2, T.fn.app1, this.ap3]) (fun R ih l h => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  by_cases g : ht S (Q S) t W (hd R)
  · exact ⟨_, (hd_le R).trans_lt (lt_succ_self R), (mb_ne R0).mpr (.inl rfl), g⟩
  · obtain ⟨b, k, m, g⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) (T.miss R l R0 g h).1
    exact ⟨b, k.trans_le (add_le_add_left (tl_le R) 1), (mb_ne R0).mpr (.inr m), g⟩
theorem Tail.keep1 (h : F W ≠ 0) (m : Mb b W) (u : 𝔐.N) : Mb b (pd (F W)) ∨ (ht S (Q S) t W b ∧ (Mb u (nx S (Q S) t W b 0) → Mb u (pd (F W)))) := by
  have key : ∀ R, R ≤ W → F R ≠ 0 → Mb b R → Mb b (pd (F R)) ∨ (ht S (Q S) t W b ∧ (Mb u (nx S (Q S) t W b 0) → Mb u (pd (F R)))) := by
    refine strong1 ?_ fun R ih l h m => ?_
    · have o1 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => ht S (Q S) t W b := Wob.sig_out _
      have o2 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => Mb u (nx S (Q S) t W b 0) := Wob.sig_out _
      have o3 (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb c (pd (F (v 0))) := by tdd [sig_mb.ap2, T.fn.app1]
      refine Sig0.imp (by rdd) (Sig0.imp (by rdd [T.fn.app1]) (Sig0.imp (by rdd [sig_mb.ap2]) ((o3 b).or (o1.and (o2.imp (o3 u))))))
    by_cases R0 : R = 0
    · rw [R0] at m; exact absurd m mb_nil
    by_cases g : ht S (Q S) t W (hd R)
    · rw [T.hit R l R0 g, pd_succ, mb_nx S t W (hd R) (tl R) b, mb_nx S t W (hd R) (tl R) u]
      rcases (mb_ne R0).mp m with rfl | m
      · right; exact ⟨g, .inl⟩
      · left; exact .inr m
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ, mb_cons, mb_cons]
      rcases (mb_ne R0).mp m with rfl | m
      · exact .inl (.inl rfl)
      · rcases ih _ (tl_lt R0) ((tl_le R).trans l) a m with k | ⟨k0, k1⟩
        · exact .inl (.inr k)
        · exact .inr ⟨k0, fun h => .inr (k1 h)⟩
  exact key W le_rfl h m
/-- **A box stays, or it contains t and its new boxes are there.** -/
theorem Tail.keep (h : Q S t W ≠ 0) (m : Mb b W) : Mb b (qq S t W) ∨ (ht S (Q S) t W b ∧ ∀ u, Mb u (nx S (Q S) t W b 0) → Mb u (qq S t W)) := by
  rw [T.quo]
  by_cases k : Mb b (pd (F W))
  · exact .inl k
  · exact .inr ⟨((T.keep1 (T.mem.mp h) m 0).resolve_left k).1, fun u => ((T.keep1 (T.mem.mp h) m u).resolve_left k).2⟩
end
/-- **t is in S(W) iff it is c or some box contains it.** -/
theorem Q_mem (t0 : t ≠ 0) (tc : t ≠ cc) : Q S t W ≠ 0 ↔ ∃ b, Mb b W ∧ ht S (Q S) t W b := by
  obtain ⟨F, T⟩ := tail_ex S t0 tc W
  rw [T.mem]
  exact ⟨fun h => (T.box le_rfl h).imp fun _ h => h.2, fun ⟨_, m, h⟩ => T.of_mb le_rfl m h⟩
theorem Q_kk (x b W : 𝔐.N) : Q S (kk x b) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = 1 ∧ Q S x (pl W (t1 c)) ≠ 0 ∧ S.mem b (t2 c) := by
  rw [kk, Q_mem S (node_ne _ _ _ _) node_cc]
  simp only [ht, lb_node, t1_node, t2_node, true_and, not_true_eq_false, false_and, or_false]
theorem Q_node (h : j ≠ 1) (x y z W : 𝔐.N) : Q S (node j x y z) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = j ∧ Q S x (pl W (t1 c)) ≠ 0 ∧ Q S y (pl W (t2 c)) ≠ 0 ∧ Q S z (pl W (t3 c)) ≠ 0 := by
  rw [Q_mem S (node_ne _ _ _ _) node_cc]
  simp only [ht, lb_node, t1_node, t2_node, t3_node, h, not_false_eq_true, false_and, false_or, true_and]
/-- A term in a place stays if it stays in the whole name. -/
theorem pl_step (h : Q S x W ≠ 0 → Q S x W' ≠ 0) (g : Q S x (pl W a) ≠ 0) : Q S x (pl W' a) ≠ 0 := by
  by_cases a0 : a = 0
  · rw [a0, pl_zero] at g ⊢; exact h g
  · rwa [pl_ne a0] at g ⊢

/-! ### The sets of labels in a name -/

open Classical in
theorem ok_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 ∨ (F (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ F (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ S.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ F (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ F (pd (t3 (hd W))) = 1))) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨ (ent s (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ ent s (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ S.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ ent s (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ ent s (pd (t3 (hd W))) = 1))) then 1 else 0) (by tdd [S.sig_ok.ap1])
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  by_cases W0 : W = 0
  · rw [if_pos (.inl W0), if_pos (.inl W0)]
  have l {a : 𝔐.N} (h : a ≤ hd W) : pd a < W := ((pd_le a).trans h).trans_lt (hd_lt W0)
  rw [val _ (tl_lt W0), val _ (l (t1_le _)), val _ (l (t2_le _)), val _ (l (t3_le _))]
/-- **Each set of labels in W is one of `S.ok`.** -/
def Ok (W : 𝔐.N) : Prop := (ok_ex S).choose W = 1
theorem sig_Ok : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ok S (v 0) := by unfold Ok; rdd [(ok_ex S).choose_spec.1.app1]
/-- The same for one box. -/
def OkB (b : 𝔐.N) : Prop := (t1 b = 0 ∨ Ok S (pd (t1 b))) ∧ (lb b = 1 ∧ S.ok (t2 b) ∨ ¬ lb b = 1 ∧ (t2 b = 0 ∨ Ok S (pd (t2 b))) ∧ (t3 b = 0 ∨ Ok S (pd (t3 b))))
theorem ok_def : Ok S W ↔ W = 0 ∨ (Ok S (tl W) ∧ OkB S (hd W)) := by
  conv_lhs => rw [Ok, (ok_ex S).choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem ok_nil : Ok S 0 := (ok_def S).mpr (.inl rfl)
theorem ok_cons : Ok S (cons b R) ↔ OkB S b ∧ Ok S R := by rw [ok_def, or_iff_right (cons_ne _ _), tl_cons, hd_cons, and_comm]
theorem ok_mb (h : Ok S W) (m : Mb b W) : OkB S b := by
  revert h m
  refine strong1 (R := fun W => Ok S W → Mb b W → OkB S b) (((sig_Ok S).ap1 (.var 0)).imp ((sig_mb.ap2 (.const _) (.var 0)).imp (Wob.sig_out (OkB S b)))) (fun W ih h m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  obtain ⟨h, k⟩ := ((ok_def S).mp h).resolve_left W0
  rcases (mb_ne W0).mp m with rfl | m
  · exact k
  · exact ih _ (tl_lt W0) h m
theorem ok_pl (h : Ok S W) (k : a = 0 ∨ Ok S (pd a)) : Ok S (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k.resolve_left a0

end LogicUnity.CrossRepo.WeakBase.Gup
