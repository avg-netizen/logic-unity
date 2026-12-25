import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal
import LogicUnity.CrossRepo.RoadWeakBaseLinKt

/-!
# WEAK BASE, the upper side for Kruskal's theorem over Σ, part 1: names for sets of trees

In every model of RCA₀. As in `RoadWeakBaseWoBackName`, but for trees over Σ with all atoms: a *name* W is a list of boxes; **a box is an atom, or a node** `node j p q r`, each place 0 (free) or p + 1 (it holds the name p). The set S(W) of trees: `atom i` is in it iff this box is in W; `node j x y z` is in it iff W has a box with the label j whose places contain x, y, z; a free place contains the trees of S(W) itself. No tree is in all S(W), and S(W) can be empty.
* `Q t W`: one function for membership and quotient: 0 if t is not in S(W), otherwise the quotient W/t, plus 2. `qq t W` is W/t: the first box with t is taken away if t is an atom, and replaced by three boxes if t is a node; in the i-th the place i holds the quotient by t_i. `Tail`: the same along the list W, with its clauses.
* **`quo_memT`**: if t and s are in S(W) and t is not embedded in s, then s is in S(W/t).
* `mem_topT`: S(`topT`) contains all trees over Σ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ktu
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b i p q r s t v w x y z j R W : 𝔐.N}
open RCA0 Ktc Kcn
open Wob (Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le t1_le t2_le t3_le ht u1 u2 u3)

set_option autoImplicit false

/-! ### Membership and quotient -/

@[simp] theorem hd_atom (i : 𝔐.N) : hd (atom i) = 0 := hd_cons _ _
@[simp] theorem hd_node (j x y z : 𝔐.N) : hd (node j x y z) = j + 1 := hd_cons _ _
theorem hd_node_ne (j x y z : 𝔐.N) : hd (node j x y z) ≠ 0 := by rw [hd_node]; exact succ_ne_zero _

section
variable (q : 𝔐.N → 𝔐.N → 𝔐.N)
open Classical in
/-- The box b of W contains t. -/
def Ht (t W b : 𝔐.N) : Prop := if hd t = 0 then b = t else hd b ≠ 0 ∧ ht q t W b
open Classical in
/-- The new boxes in front of r. -/
noncomputable def Nx (t W b r : 𝔐.N) : 𝔐.N := if hd t = 0 then r else cons (u1 q t W b) (cons (u2 q t W b) (cons (u3 q t W b) r))
open Classical in
/-- One step along the list. -/
noncomputable def stp (t W R f : 𝔐.N) : 𝔐.N :=
  if R = 0 then 0 else if Ht q t W (hd R) then Nx q t W (hd R) (tl R) + 1 else if f = 0 then 0 else cons (hd R) (pd f) + 1
end
theorem ht_at {q : 𝔐.N → 𝔐.N → 𝔐.N} (h : hd t = 0) : Ht q t W b ↔ b = t := by rw [Ht, if_pos h]
theorem ht_nd {q : 𝔐.N → 𝔐.N → 𝔐.N} (h : hd t ≠ 0) : Ht q t W b ↔ hd b ≠ 0 ∧ ht q t W b := by rw [Ht, if_neg h]
theorem nx_at {q : 𝔐.N → 𝔐.N → 𝔐.N} (h : hd t = 0) : Nx q t W b r = r := if_pos h
theorem nx_nd {q : 𝔐.N → 𝔐.N → 𝔐.N} (h : hd t ≠ 0) : Nx q t W b r = cons (u1 q t W b) (cons (u2 q t W b) (cons (u3 q t W b) r)) := if_neg h
theorem ht_or {q : 𝔐.N → 𝔐.N → 𝔐.N} : Ht q t W b ↔ (hd t = 0 ∧ b = t) ∨ (¬ hd t = 0 ∧ ¬ hd b = 0 ∧ ht q t W b) := by
  by_cases h : hd t = 0
  · rw [ht_at h]; simp [h]
  · rw [ht_nd h]; simp [h]

open Classical in
theorem rp_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ c R, F c R = stp (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (F c (tl R)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c R w => stp (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (ent w (pair c (tl R))))
    (by simp only [stp, ht_or, ht, Nx, u1, u2, u3]; tdd [fn_pl.app2])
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
  simp only [stp, Ht, ht, Nx, u1, u2, u3, h _ _ (t1_lt t0) (pl_le ((t1_le _).trans k)), h _ _ (t2_lt t0) (pl_le ((t2_le _).trans k)), h _ _ (t3_lt t0) (pl_le ((t3_le _).trans k))]

open Classical in
theorem Q_ex : ∃ Q : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧ ∀ t W, t ≠ 0 → ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    Q t W = (if F W = 0 then 0 else F W + 1) ∧ ∀ R, R ≤ W → F R = stp Q t W R (F (tl R)) := by
  obtain ⟨Q, hQ, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t W w => if rp (pair t (pair W w)) W = 0 then 0 else rp (pair t (pair W w)) W + 1) (by tdd [fn_rp.app2])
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
  hit : ∀ R, R ≤ W → R ≠ 0 → Ht Q t W (hd R) → F R = Nx Q t W (hd R) (tl R) + 1
  miss : ∀ R, R ≤ W → R ≠ 0 → ¬ Ht Q t W (hd R) → F R ≠ 0 → F (tl R) ≠ 0 ∧ F R = cons (hd R) (pd (F (tl R))) + 1
  go : ∀ R, R ≤ W → R ≠ 0 → F (tl R) ≠ 0 → F R ≠ 0
theorem tail_ex (t0 : t ≠ 0) (W : 𝔐.N) : ∃ F, Tail F t W := by
  obtain ⟨F, hF, e, c⟩ := Q_ex.choose_spec.2 t W t0
  change Q t W = _ at e
  change ∀ R, R ≤ W → F R = stp Q t W R (F (tl R)) at c
  refine ⟨F, hF, ?_, ?_, ?_, fun R l R0 h => ?_, fun R l R0 h k => ?_, fun R l R0 h => ?_⟩
  · rw [e]; split_ifs with h
    · simp [h]
    · simp [h]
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
/-- The place that holds the quotient. -/
theorem pd_Q (t0 : t ≠ 0) (h : Q t W ≠ 0) : pd (Q t W) = qq t W + 1 := by
  obtain ⟨F, -, e, -⟩ := Q_ex.choose_spec.2 t W t0
  change Q t W = _ at e
  by_cases g : F W = 0
  · rw [e, if_pos g] at h; exact absurd rfl h
  · rw [qq, e, if_neg g, pd_succ, pd_add g]

/-! ### The boxes of the quotient -/

theorem fn_u1 : Fn fun v : Fin 3 → 𝔐.N => u1 Q (v 0) (v 1) (v 2) := by unfold u1; tdd [fn_Q.app2, fn_pl.app2]
theorem fn_u2 : Fn fun v : Fin 3 → 𝔐.N => u2 Q (v 0) (v 1) (v 2) := by unfold u2; tdd [fn_Q.app2, fn_pl.app2]
theorem fn_u3 : Fn fun v : Fin 3 → 𝔐.N => u3 Q (v 0) (v 1) (v 2) := by unfold u3; tdd [fn_Q.app2, fn_pl.app2]
theorem sig_ht : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Ht Q (v 0) (v 1) (v 2) := by simp only [ht_or, ht]; tdd [fn_Q.app2, fn_pl.app2]

section
variable {F : 𝔐.N → 𝔐.N} (T : Tail F t W)
include T
theorem Tail.of_mb (l : R ≤ W) (m : Mb b R) (h : Ht Q t W b) : F R ≠ 0 := by
  revert l m
  refine strong1 (R := fun R => R ≤ W → Mb b R → F R ≠ 0) (by rdd [sig_mb.ap2, T.fn.app1]) (fun R ih l m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  rcases (mb_ne R0).mp m with rfl | m
  · rw [T.hit R l R0 h]; exact succ_ne_zero _
  · exact T.go R l R0 (ih _ (tl_lt R0) ((tl_le R).trans l) m)
theorem Tail.box (l : R ≤ W) (h : F R ≠ 0) : ∃ b, b < R + 1 ∧ Mb b R ∧ Ht Q t W b := by
  revert l h
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ b, b < R + 1 ∧ Mb b R ∧ Ht Q t W b) (by rdd [sig_mb.ap2, T.fn.app1, sig_ht.ap3]) (fun R ih l h => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  by_cases g : Ht Q t W (hd R)
  · exact ⟨_, (hd_le R).trans_lt (lt_succ_self R), (mb_ne R0).mpr (.inl rfl), g⟩
  · obtain ⟨b, k, m, g⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) (T.miss R l R0 g h).1
    exact ⟨b, k.trans_le (add_le_add_left (tl_le R) 1), (mb_ne R0).mpr (.inr m), g⟩
/-- A box stays, or it contains t and, if t is a node, its three new boxes are there. -/
theorem Tail.keep (l : R ≤ W) (h : F R ≠ 0) (m : Mb b R) : Mb b (pd (F R)) ∨ (Ht Q t W b ∧ (hd t = 0 ∨ Mb (u1 Q t W b) (pd (F R)) ∧ Mb (u2 Q t W b) (pd (F R)) ∧ Mb (u3 Q t W b) (pd (F R)))) := by
  revert l h m
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → Mb b R → Mb b (pd (F R)) ∨ (Ht Q t W b ∧ (hd t = 0 ∨ Mb (u1 Q t W b) (pd (F R)) ∧ Mb (u2 Q t W b) (pd (F R)) ∧ Mb (u3 Q t W b) (pd (F R)))))
    (by tdd [sig_mb.ap2, T.fn.app1, sig_ht.ap3]) (fun R ih l h m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  by_cases g : Ht Q t W (hd R)
  · rw [T.hit R l R0 g, pd_succ]
    by_cases c : hd t = 0
    · rw [nx_at c]
      rcases (mb_ne R0).mp m with rfl | m
      · exact .inr ⟨g, .inl c⟩
      · exact .inl m
    · rw [nx_nd c]; simp only [mb_cons]
      rcases (mb_ne R0).mp m with rfl | m
      · exact .inr ⟨g, .inr ⟨.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))⟩⟩
      · exact .inl (.inr (.inr (.inr m)))
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    rw [e, pd_succ]
    simp only [mb_cons]
    rcases (mb_ne R0).mp m with rfl | m
    · exact .inl (.inl rfl)
    · rcases ih _ (tl_lt R0) ((tl_le R).trans l) a m with k | ⟨k0, k | ⟨k1, k2, k3⟩⟩
      · exact .inl (.inr k)
      · exact .inr ⟨k0, .inl k⟩
      · exact .inr ⟨k0, .inr ⟨.inr k1, .inr k2, .inr k3⟩⟩
end
/-- **t is in S(W) iff some box contains it.** -/
theorem Q_mem (t0 : t ≠ 0) : Q t W ≠ 0 ↔ ∃ b, Mb b W ∧ Ht Q t W b := by
  obtain ⟨F, T⟩ := tail_ex t0 W
  rw [T.mem]
  exact ⟨fun h => (T.box le_rfl h).imp fun _ h => h.2, fun ⟨_, m, h⟩ => T.of_mb le_rfl m h⟩
theorem Q_atom : Q (atom i) W ≠ 0 ↔ Mb (atom i) W := by
  rw [Q_mem (t := atom i) (cons_ne _ _)]; simp only [ht_at (hd_atom i)]; simp
theorem Q_node : Q (node j x y z) W ≠ 0 ↔ ∃ b, Mb b W ∧ hd b ≠ 0 ∧ lb b = j ∧ Q x (pl W (t1 b)) ≠ 0 ∧ Q y (pl W (t2 b)) ≠ 0 ∧ Q z (pl W (t3 b)) ≠ 0 := by
  rw [Q_mem (node_ne _ _ _ _)]; simp only [ht_nd (hd_node_ne j x y z), ht, lb_node, t1_node, t2_node, t3_node]

/-! ### Lemma A -/

theorem tr_ne (h : Tr sig4 sig4 t) : t ≠ 0 := by rcases tr_cases h with ⟨_, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩ <;> exact cons_ne _ _
theorem pl_step {W' : 𝔐.N} (h : Q x W ≠ 0 → Q x W' ≠ 0) (k : Q x (pl W a) ≠ 0) : Q x (pl W' a) ≠ 0 := by
  by_cases a0 : a = 0
  · subst a0; rw [pl_zero] at k ⊢; exact h k
  · rw [pl_ne a0] at k ⊢; exact k

/-- **If t and s are in S(W) and t is not embedded in s, then s is in S(W/t).** -/
theorem quo_memT (ht' : Tr sig4 sig4 t) (hs : Tr sig4 sig4 s) (m : Q t W ≠ 0) (n : Q s W ≠ 0) (e : ¬ Emb t s) : Q s (qq t W) ≠ 0 := by
  revert ht' hs m n e
  refine strong3 (R := fun t W s => Tr sig4 sig4 t → Tr sig4 sig4 s → Q t W ≠ 0 → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0)
    (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, fn_Q.app2, fn_qq.app2, sig_emb.ap2]) (fun t ih W s ht' hs m n e => ?_) t W s
  have t0 := tr_ne ht'
  obtain ⟨F, T⟩ := tail_ex t0 W
  revert hs n e
  refine strong1 (R := fun s => Tr sig4 sig4 s → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0) (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, fn_Q.app2, sig_emb.ap2]) (fun s is hs n e => ?_) s
  rcases tr_cases hs with ⟨i, -, rfl⟩ | ⟨j, x, y, z, -, hx, hy, hz, rfl⟩
  · -- an atom: its box is not the one that is replaced
    rw [Q_atom] at n ⊢
    rcases T.keep le_rfl (T.mem.mp m) n with k | ⟨g, -⟩
    · rwa [T.quo]
    · exfalso
      by_cases c : hd t = 0
      · exact e (by rw [← (ht_at c).mp g]; exact emb_atom.mpr rfl)
      · exact ((ht_nd c).mp g).1 (hd_atom i)
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  -- the parts of s in free places
  have S1 := is x l1 hx; have S2 := is y l2 hy; have S3 := is z l3 hz
  have E1 : ¬ Emb t x := fun k => e (emb_in (.inl k))
  have E2 : ¬ Emb t y := fun k => e (emb_in (.inr (.inl k)))
  have E3 : ¬ Emb t z := fun k => e (emb_in (.inr (.inr k)))
  obtain ⟨b, mb, bn, g0, g1, g2, g3⟩ := Q_node.mp n
  have G1 := pl_step (fun k => S1 k E1) g1; have G2 := pl_step (fun k => S2 k E2) g2; have G3 := pl_step (fun k => S3 k E3) g3
  refine Q_node.mpr ?_
  rcases T.keep le_rfl (T.mem.mp m) mb with k | ⟨g, k⟩
  · exact ⟨b, by rwa [T.quo], bn, g0, G1, G2, G3⟩
  rcases tr_cases ht' with ⟨i, -, rfl⟩ | ⟨j', x', y', z', -, hx', hy', hz', rfl⟩
  · rw [ht_at (hd_atom i)] at g; rw [g] at bn; exact absurd (hd_atom i) bn
  obtain ⟨-, a0, a1, a2, a3⟩ := (ht_nd (hd_node_ne j' x' y' z')).mp g
  obtain ⟨k1, k2, k3⟩ := k.resolve_left (hd_node_ne j' x' y' z')
  rw [← T.quo] at k1 k2 k3
  obtain ⟨m1, m2, m3⟩ := lt_node j' x' y' z'
  rw [t1_node] at a1; rw [t2_node] at a2; rw [t3_node] at a3; rw [lb_node] at a0
  have ne : ¬ (Emb x' x ∧ Emb y' y ∧ Emb z' z) := fun h => e (emb_nn.mpr (.inr ⟨a0.symm.trans g0, h⟩))
  by_cases c1 : Emb x' x
  · by_cases c2 : Emb y' y
    · have c3 : ¬ Emb z' z := fun h => ne ⟨c1, c2, h⟩
      have i2 := ih z' m3 _ z hz' hz a3 g3 c3
      refine ⟨_, k3, ?_⟩
      simp only [u3, hd_node, lb_node, t1_node, t2_node, t3_node, pd_Q (tr_ne hz') a3, pl_succ]
      exact ⟨succ_ne_zero _, g0, G1, G2, i2⟩
    · have i2 := ih y' m2 _ y hy' hy a2 g2 c2
      refine ⟨_, k2, ?_⟩
      simp only [u2, hd_node, lb_node, t1_node, t2_node, t3_node, pd_Q (tr_ne hy') a2, pl_succ]
      exact ⟨succ_ne_zero _, g0, G1, i2, G3⟩
  · have i2 := ih x' m1 _ x hx' hx a1 g1 c1
    refine ⟨_, k1, ?_⟩
    simp only [u1, hd_node, lb_node, t1_node, t2_node, t3_node, pd_Q (tr_ne hx') a1, pl_succ]
    exact ⟨succ_ne_zero _, g0, i2, G2, G3⟩

/-! ### The name of all trees -/

theorem lt4 (h : j < sig4) : j = 0 ∨ j = 1 ∨ j = 1 + 1 ∨ j = 1 + 1 + 1 := by
  have st {n : 𝔐.N} (h : j < n + 1) : j = n ∨ j < n := ((lt_succ_le _ _).mp h).eq_or_lt
  rcases st h with h | h
  · exact .inr (.inr (.inr h))
  rcases st h with h | h
  · exact .inr (.inr (.inl h))
  rcases st h with h | h
  · exact .inr (.inl h)
  · exact .inl (le_antisymm ((lt_succ_le _ _).mp (by rwa [← _root_.zero_add (1 : 𝔐.N)] at h)) _root_.zero_le)
/-- A box with three free places. -/
def fb (j : 𝔐.N) : 𝔐.N := node j 0 0 0
/-- The four boxes with free places. -/
def topF : 𝔐.N := cons (fb 0) (cons (fb 1) (cons (fb (1 + 1)) (cons (fb (1 + 1 + 1)) 0)))
def topT : 𝔐.N := cons (atom 0) (cons (atom 1) (cons (atom (1 + 1)) (cons (atom (1 + 1 + 1)) topF)))
theorem mb_topA (h : i < sig4) : Mb (atom i) (topT : 𝔐.N) := by
  unfold topT; simp only [mb_cons]; rcases lt4 h with rfl | rfl | rfl | rfl <;> simp
theorem mb_topF (h : j < sig4) : Mb (fb j) (topT : 𝔐.N) := by
  unfold topT topF; simp only [mb_cons]; rcases lt4 h with rfl | rfl | rfl | rfl <;> simp
theorem mem_topT (h : Tr sig4 sig4 t) : Q t topT ≠ 0 := by
  revert h
  refine strong1 (R := fun t => Tr sig4 sig4 t → Q t topT ≠ 0) (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, fn_Q.app2]) (fun t ih h => ?_) t
  rcases tr_cases h with ⟨i, l, rfl⟩ | ⟨j, x, y, z, l, hx, hy, hz, rfl⟩
  · exact Q_atom.mpr (mb_topA l)
  · obtain ⟨l1, l2, l3⟩ := lt_node j x y z
    refine Q_node.mpr ⟨fb j, mb_topF l, hd_node_ne _ _ _ _, ?_⟩
    simp only [fb, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ l1 hx, ih _ l2 hy, ih _ l3 hz⟩

end LogicUnity.CrossRepo.WeakBase.Wob.Ktu
