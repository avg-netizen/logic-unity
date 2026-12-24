import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalMap
import LogicUnity.CrossRepo.RoadWeakBaseWoBackOrd
import LogicUnity.CrossRepo.RoadWeakBaseKswSrc

/-!
# WEAK BASE, the well-order that belongs to Kruskal's theorem for c, g, h, f, part 1: the system M, and a map from it to terms, in every model of RCA₀

Expressions ⟨n;p,q;s⟩ with the comparator `cE` of the canonical codes, which is a linear preorder on all expressions (`cE_total`, `cE_T3`).
* **`Mo u`**: u is in M: the seed, or ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,0;s⟩, with p, q in M and s a sorted sum of atoms in M, all exponents 0 (`Ms`). Unlike the expressions of canonical codes, the stages may go down from outside to inside.
* `QM u`, `LM s`: the term of an expression and of a sum: 0 ↦ g c; ⟨0;p,q;s⟩ ↦ f(p,q,s); ⟨1;0,q;s⟩ ↦ h(q, f(g c, q, s)); ⟨2;0,0;s⟩ ↦ g(f(g c, g c, s)); the empty sum ↦ c, a sum with first atom a and rest r ↦ f(a, c, r).
* **`QM_refl`: if QM u is embedded in QM v, where the places of h may be exchanged, then u ≤ v**, for u, v in M.
* `fou_QM`: the values are terms over c, g, h, f.
No order type is stated here.
-/

namespace LogicUnity.CrossRepo.WeakBase.Swo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Uni (Fou fo_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system M -/

/-- The stages 0, 1, 2; at 1 the first part is the seed, at 2 the first two. -/
def Shp (u : 𝔐.N) : Prop := hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0)
theorem sig_shp : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shp (v 0) := by unfold Shp; tdd

open Classical in
theorem mo_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shp u ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shp u ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, p, q]; tdd [Fn.mv, sig_shp.ap1]
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q, tm]; odd [Fn.op, Fn.ato, Fn.xp, OFn.sig, ofn_ST.app2, ofn_cN.app2, ofn_cE.app2]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (F u) = 1, fun u => snd (F u) = 1, by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0), ne_eq]
/-- **u is in M.** -/
def Mo (u : 𝔐.N) : Prop := mo_ex.choose u
/-- s is a sorted sum of atoms in M, with all exponents 0. -/
def Ms (s : 𝔐.N) : Prop := mo_ex.choose_spec.choose s
theorem sig_mo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mo (v 0) := mo_ex.choose_spec.choose_spec.1
theorem sig_ms : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ms (v 0) := mo_ex.choose_spec.choose_spec.2.1
theorem mo_iff : Mo u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shp u ∧ Mo (t1 u) ∧ Mo (t2 u) ∧ Ms (t3 u) := mo_ex.choose_spec.choose_spec.2.2.1 u
theorem ms_iff : Ms s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Mo (ato s) ∧ Ms (tl s) := mo_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem mo_seed : Mo (0 : 𝔐.N) := mo_iff.mpr (.inl rfl)
@[simp] theorem ms_nil : Ms (0 : 𝔐.N) := ms_iff.mpr (.inl rfl)
theorem mo_mv : Mo (mv n p q s) ↔ (n = 0 ∨ (n = 1 ∧ p = 0) ∨ (n = 1 + 1 ∧ p = 0 ∧ q = 0)) ∧ Mo p ∧ Mo q ∧ Ms s := by
  rw [mo_iff, Shp, hd_mv, t1_mv, t2_mv, t3_mv]; simp
theorem ms_go (h : Ms s) : Go s := by
  refine strong1 (R := fun s => Ms s → Go s) (by rdd [sig_ms.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨-, e, a, -, b⟩ := (ms_iff.mp h).resolve_left s0
  have x : xp s = 0 := by rw [e, xp_tm]
  exact go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), a, ih _ (tl_lt s0) b⟩)

/-! ### The map -/

/-- The term of the seed. -/
def zz : 𝔐.N := gg cc
open Classical in
theorem qm_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then zz else if hd u = 0 then ff (C (t1 u)) (C (t2 u)) (L (t3 u)) else
      if hd u = 1 then hh (C (t2 u)) (ff zz (C (t2 u)) (L (t3 u))) else gg (ff zz zz (L (t3 u)))) ∧
    ∀ s, L s = if s = 0 then cc else ff (C (ato s)) cc (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then zz else if hd u = 0 then ff (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))) else
        if hd u = 1 then hh (fst (ent s (t2 u))) (ff zz (fst (ent s (t2 u))) (snd (ent s (t3 u)))) else gg (ff zz zz (snd (ent s (t3 u)))))
      (if u = 0 then cc else ff (fst (ent s (ato u))) cc (snd (ent s (tl u))))) (by unfold zz gg hh ff cc; tdd [Fn.ato])
  refine ⟨fun u => fst (F u), fun u => snd (F u), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (ato_lt u0), val _ (tl_lt u0)]
/-- **The term of an expression.** -/
noncomputable def QM (u : 𝔐.N) : 𝔐.N := qm_ex.choose u
/-- The term of a sum. -/
noncomputable def LM (s : 𝔐.N) : 𝔐.N := qm_ex.choose_spec.choose s
theorem fn_QM : Fn fun v : Fin 1 → 𝔐.N => QM (v 0) := qm_ex.choose_spec.choose_spec.1
theorem fn_LM : Fn fun v : Fin 1 → 𝔐.N => LM (v 0) := qm_ex.choose_spec.choose_spec.2.1
theorem QM_seed : QM (0 : 𝔐.N) = zz := by rw [QM, qm_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem QM_0 (h : u ≠ 0) (k : hd u = 0) : QM u = ff (QM (t1 u)) (QM (t2 u)) (LM (t3 u)) := by rw [QM, qm_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_pos k]; rfl
theorem QM_1 (h : u ≠ 0) (k : hd u = 1) : QM u = hh (QM (t2 u)) (ff zz (QM (t2 u)) (LM (t3 u))) := by
  rw [QM, qm_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg (by rw [k]; exact one_ne), if_pos k]; rfl
theorem QM_2 (h : u ≠ 0) (k : hd u = 1 + 1) : QM u = gg (ff zz zz (LM (t3 u))) := by
  rw [QM, qm_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg (by rw [k]; exact two_ne.1), if_neg (by rw [k]; exact two_ne.2)]; rfl
theorem LM_nil : LM (0 : 𝔐.N) = cc := by rw [LM, qm_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem LM_ne (h : s ≠ 0) : LM s = ff (QM (ato s)) cc (LM (tl s)) := by rw [LM, qm_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem QM_mv0 : QM (mv 0 p q s) = ff (QM p) (QM q) (LM s) := by rw [QM_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv]

/-! ### Small facts on the embedding with exchange -/

theorem nx_cc : ¬ Exm (node j x y z) (cc : 𝔐.N) := fun h => node_ne_atom _ _ _ _ _ (exm_atom.mp h)
theorem xff {x' y' z' : 𝔐.N} (h : Exm (ff x y z) (ff x' y' z')) : (Exm (ff x y z) x' ∨ Exm (ff x y z) y' ∨ Exm (ff x y z) z') ∨ Exm x x' ∧ Exm y y' ∧ Exm z z' := by
  rcases exm_nn.mp h with h | h | h
  exacts [.inl h, .inr h.2, absurd h.1 two_ne.1]
theorem xgf {x' y' z' : 𝔐.N} (h : Exm (gg x) (ff x' y' z')) : Exm (gg x) x' ∨ Exm (gg x) y' ∨ Exm (gg x) z' := by
  rcases exm_nn.mp h with h | h | h
  exacts [h, absurd h.1 three_ne.2.2, absurd h.1 three_ne.1]
theorem xhf {x' y' z' : 𝔐.N} (h : Exm (hh x y) (ff x' y' z')) : Exm (hh x y) x' ∨ Exm (hh x y) y' ∨ Exm (hh x y) z' := by
  rcases exm_nn.mp h with h | h | h
  exacts [h, absurd h.1.symm two_ne.1, absurd h.2.1 two_ne.1]
theorem xfh {x' y' : 𝔐.N} (h : Exm (ff x y z) (hh x' y')) : Exm (ff x y z) x' ∨ Exm (ff x y z) y' := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [.inl h, .inr h, absurd h nx_cc, absurd h.1 two_ne.1, absurd h.1 two_ne.1]
theorem xgh {x' y' : 𝔐.N} (h : Exm (gg x) (hh x' y')) : Exm (gg x) x' ∨ Exm (gg x) y' := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [.inl h, .inr h, absurd h nx_cc, absurd h.1 three_ne.1, absurd h.1 three_ne.1]
theorem xhh {x' y' : 𝔐.N} (h : Exm (hh x y) (hh x' y')) : (Exm (hh x y) x' ∨ Exm (hh x y) y') ∨ (Exm x x' ∧ Exm y y') ∨ Exm x y' ∧ Exm y x' := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [.inl (.inl h), .inl (.inr h), absurd h nx_cc, .inr (.inl ⟨h.2.1, h.2.2.1⟩), .inr (.inr ⟨h.2.2.1, h.2.2.2.1⟩)]
theorem xfg (h : Exm (ff x y z) (gg s)) : Exm (ff x y z) s := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [absurd h nx_cc, absurd h nx_cc, h, absurd h.1.symm three_ne.2.2, absurd h.1 two_ne.1]
theorem xhg (h : Exm (hh x y) (gg s)) : Exm (hh x y) s := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [absurd h nx_cc, absurd h nx_cc, h, absurd h.1.symm three_ne.1, absurd h.2.1 three_ne.1]
theorem xgg (h : Exm (gg x) (gg s)) : Exm (gg x) s ∨ Exm x s := by
  rcases exm_nn.mp h with (h | h | h) | h | h
  exacts [absurd h nx_cc, absurd h nx_cc, .inl h, .inr h.2.2.2, absurd h.1 three_ne.1]

theorem QM_cc : ¬ Exm (QM u) (cc : 𝔐.N) := by
  by_cases u0 : u = 0
  · rw [u0, QM_seed]; exact nx_cc
  by_cases h0 : hd u = 0
  · rw [QM_0 u0 h0]; exact nx_cc
  by_cases h1 : hd u = 1
  · rw [QM_1 u0 h1]; exact nx_cc
  · rw [QM, qm_ex.choose_spec.choose_spec.2.2.1, if_neg u0, if_neg h0, if_neg h1]; exact nx_cc
theorem LM_cc (h : s ≠ 0) : ¬ Exm (LM s) (cc : 𝔐.N) := by rw [LM_ne h]; exact nx_cc
theorem LM_zz (h : s ≠ 0) : ¬ Exm (LM s) (zz : 𝔐.N) := fun k => by rw [LM_ne h] at k; exact nx_cc (xfg k)
theorem QM_zz (h : u ≠ 0) (m : Shp u) : ¬ Exm (QM u) (zz : 𝔐.N) := fun k => by
  rcases m with m | ⟨m, -⟩ | ⟨m, -⟩
  · rw [QM_0 h m] at k; exact nx_cc (xfg k)
  · rw [QM_1 h m] at k; exact nx_cc (xhg k)
  · rw [QM_2 h m] at k; rcases xgg k with k | k <;> exact nx_cc k

/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rm (v u : 𝔐.N) : Prop := (Mo u → Mo v → Exm (QM u) (QM v) → cE u v ≠ .gt) ∧ (Mo u → Ms v → Exm (QM u) (LM v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (Ms u → Mo v → Exm (LM u) (QM v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧ (Ms u → Ms v → Exm (LM u) (LM v) → cC u v ≠ .gt)
theorem sig_rm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rm (v 0) (v 1) := by
  unfold Rm tm; odd [ofn_cE.app2, ofn_cC.app2, sig_mo.ap1, sig_ms.ap1, sig_exm.ap2, fn_QM.app1, fn_LM.app1, Fn.ato]
theorem seed_le (v : 𝔐.N) : cE 0 v ≠ .gt := by rw [cE_def, SE, if_pos rfl]; split_ifs <;> simp
theorem cE_le {u v w : 𝔐.N} (h : cE u v ≠ .gt) (k : cE v w ≠ .gt) : cE u w ≠ .gt := (cE_T3 u v w).1 h k
theorem lt_le {u v : 𝔐.N} (h : cE u v = .lt) : cE u v ≠ .gt := by rw [h]; simp

section
variable (mp' : Mo p) (mq : Mo q) (ms : Ms s) (ip : ∀ u, Rm p u) (iq : ∀ u, Rm q u) (is : ∀ u, Rm s u)
include mp' mq ms ip iq is
/-- Expression in an expression of stage 0. -/
theorem step0 (hu : Mo u) (h : Exm (QM u) (ff (QM p) (QM q) (LM s))) : cE u (mv 0 p q s) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  have comp (h : Exm (QM u) (QM p) ∨ Exm (QM u) (QM q) ∨ Exm (QM u) (LM s)) : cE u (mv 0 p q s) ≠ .gt := by
    rcases h with h | h | h
    · exact cE_le ((ip u).1 hu mp' h) (lt_le p1)
    · exact cE_le ((iq u).1 hu mq h) p2
    · obtain ⟨s0, k⟩ := (is u).2.1 hu ms h
      exact cE_le k (ato_le_of s0 ((ms_iff.mp ms).resolve_left s0).1 p4)
  by_cases u0 : u = 0
  · rw [u0]; exact seed_le _
  obtain ⟨-, sh, a1, a2, a3⟩ := (mo_iff.mp hu).resolve_left u0
  rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩
  · have e := QM_0 u0 m
    rw [e] at h
    rcases xff h with h | ⟨h1, h2, h3⟩
    · rw [← e] at h; exact comp h
    · exact mv_mono u0 (mv_ne _ _ _ _) (by rw [m]; exact _root_.zero_le) (by rw [t1_mv]; exact (ip _).1 a1 mp' h1) (by rw [t2_mv]; exact (iq _).1 a2 mq h2) (by rw [t3_mv]; exact (is _).2.2.2 a3 ms h3)
  · have e := QM_1 u0 m
    rw [e] at h; have := xhf h; rw [← e] at this; exact comp this
  · have e := QM_2 u0 m
    rw [e] at h; have := xgf h; rw [← e] at this; exact comp this
/-- Sum in an expression of stage 0. -/
theorem step0' (hu : Ms u) (h : Exm (LM u) (ff (QM p) (QM q) (LM s))) : cC u (tm (mv 0 p q s + 1) 0 0) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  by_cases u0 : u = 0
  · rw [u0]; exact cC_zero_le _
  obtain ⟨o, -, -, a1, a2⟩ := (ms_iff.mp hu).resolve_left u0
  have e := LM_ne u0
  rw [e] at h
  rcases xff h with (h | h | h) | ⟨h, -⟩
  · rw [← e] at h; exact cC_trans ((ip u).2.2.1 hu mp' h) (one_mono (lt_le p1))
  · rw [← e] at h; exact cC_trans ((iq u).2.2.1 hu mq h) (one_mono p2)
  · rw [← e] at h; exact cC_trans ((is u).2.2.2 hu ms h) p4
  · have l := (cE_T3 _ p _).2.2.1 ((ip _).1 a1 mp' h) p1
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, l]; simp
end

/-- If ⟨0;0,q;s⟩ ≤ q′, then ⟨1;0,q;s⟩ ≤ ⟨1;0,q′;s′⟩. -/
theorem raise_le (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : hd u = 1) (hv : hd v = 1) (p1 : t1 u = 0) (p2 : t1 v = 0) (h : cE (mv 0 0 (t2 u) (t3 u)) (t2 v) ≠ .gt) : cE u v ≠ .gt := by
  obtain ⟨-, a2, a3, a4⟩ := parts (mv_ne 0 0 (t2 u) (t3 u))
  rw [t2_mv] at a2 a3; rw [t3_mv] at a3 a4
  obtain ⟨-, b2, -, -⟩ := parts v0
  have le := cE_le a2 h
  have c : cC (t3 u) (tm (t2 v + 1) 0 0) ≠ .gt := cC_trans a4 (one_mono h)
  rcases e : cE (t2 u) (t2 v) with _ | _ | _
  · rw [cE_ne u0 v0, hu, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), p1, p2, cE_refl, sel_eq, e, sel_lt, s3_eq]
    exact cC_trans c (one_mono b2)
  · have k : cE (t2 u) (mv 0 0 (t2 u) (t3 u)) = .eq := by
      have k1 : cE (mv 0 0 (t2 u) (t3 u)) (t2 u) ≠ .gt := cE_le h (by rw [cE_swap, e]; simp)
      rw [cE_swap] at k1
      revert a2 k1; cases cE (t2 u) (mv 0 0 (t2 u) (t3 u)) <;> simp
    exact mv_mono u0 v0 (by rw [hu, hv]) (by rw [p1]; exact seed_le _) le (by rw [a3 k]; exact cC_zero_le _)
  · exact absurd e le

theorem rm_step (ih : ∀ v', v' < v → ∀ u : 𝔐.N, Rm v' u) (u : 𝔐.N) : Rm v u := by
  -- ⟨0; the parts of v⟩ is below v
  have low (v0 : v ≠ 0) : cE (mv 0 (t1 v) (t2 v) (t3 v)) v ≠ .gt :=
    mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv, cE_refl]; simp) (by rw [t2_mv, cE_refl]; simp) (by rw [t3_mv, cC_refl]; simp)
  have S0 (v0 : v ≠ 0) (hv : Mo v) {w : 𝔐.N} (hw : Mo w) (h : Exm (QM w) (ff (QM (t1 v)) (QM (t2 v)) (LM (t3 v)))) : cE w (mv 0 (t1 v) (t2 v) (t3 v)) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (mo_iff.mp hv).resolve_left v0
    exact step0 b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hw h
  have S0' (v0 : v ≠ 0) (hv : Mo v) (hu : Ms u) (h : Exm (LM u) (ff (QM (t1 v)) (QM (t2 v)) (LM (t3 v)))) : cC u (tm (v + 1) 0 0) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (mo_iff.mp hv).resolve_left v0
    exact cC_trans (step0' b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hu h) (one_mono (low v0))
  refine ⟨fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    obtain ⟨-, sh, a1, a2, a3⟩ := (mo_iff.mp hu).resolve_left u0
    by_cases v0 : v = 0
    · rw [v0, QM_seed] at h; exact absurd h (QM_zz u0 sh)
    obtain ⟨-, sh', b1, b2, b3⟩ := (mo_iff.mp hv).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [QM_0 v0 m'] at h; exact cE_le (S0 v0 hv hu h) (low v0)
    · have S := S0 v0 hv (w := u) hu
      rw [QM_1 v0 m'] at h; rw [e1, QM_seed] at S
      have comp (h : Exm (QM u) (QM (t2 v)) ∨ Exm (QM u) (ff zz (QM (t2 v)) (LM (t3 v)))) : cE u v ≠ .gt := by
        rcases h with h | h
        · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
        · refine cE_le (S h) ?_
          have := low v0; rwa [e1] at this
      rcases sh with m | ⟨m, d1⟩ | ⟨m, -⟩
      · have e := QM_0 u0 m; rw [e] at h; have := xfh h; rw [← e] at this; exact comp this
      · have e := QM_1 u0 m
        rw [e] at h
        have mu : Mo (mv 0 0 (t2 u) (t3 u)) := mo_mv.mpr ⟨.inl rfl, mo_seed, a2, a3⟩
        have eu : QM (mv 0 0 (t2 u) (t3 u)) = ff zz (QM (t2 u)) (LM (t3 u)) := by rw [QM_mv0, QM_seed]
        rcases xhh h with h | ⟨h1, h2⟩ | ⟨-, h2⟩
        · rw [← e] at h; exact comp h
        · have q1 := (ih _ (t2_lt v0) _).1 a2 b2 h1
          have fin (k : cC (t3 u) (t3 v) ≠ .gt) : cE u v ≠ .gt := mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) q1 k
          rcases xff h2 with (h | h | h) | ⟨-, -, h⟩
          · exact absurd (xfg h) nx_cc
          · rw [← eu] at h; exact raise_le u0 v0 m m' d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h)
          · rw [← eu] at h
            obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) _).2.1 mu b3 h
            have a4 := (parts (mv_ne 0 0 (t2 u) (t3 u))).2.2.2
            rw [t3_mv] at a4
            exact fin (cC_trans a4 (cC_trans (one_mono k) (one_le_sum s0 ((ms_iff.mp b3).resolve_left s0).1)))
          · exact fin ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h)
        · rw [← eu] at h2; exact raise_le u0 v0 m m' d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h2)
      · have e := QM_2 u0 m; rw [e] at h; have := xgh h; rw [← e] at this; exact comp this
    · have S := fun {w : 𝔐.N} => S0 v0 hv (w := w)
      rw [QM_2 v0 m'] at h; rw [e1, e2, QM_seed] at S
      have l := low v0; rw [e1, e2] at l
      rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
      · have e := QM_0 u0 m; rw [e] at h; have := xfg h; rw [← e] at this; exact cE_le (S hu this) l
      · have e := QM_1 u0 m; rw [e] at h; have := xhg h; rw [← e] at this; exact cE_le (S hu this) l
      · have e := QM_2 u0 m
        rw [e] at h
        rcases xgg h with h | h
        · rw [← e] at h; exact cE_le (S hu h) l
        · have k := S (w := mv 0 0 0 (t3 u)) (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, a3⟩) (by rw [QM_mv0, QM_seed]; exact h)
          have g : cE (mv 0 0 0 (t3 u)) (mv 0 0 0 (t3 v)) = cC (t3 u) (t3 v) := cE_gE _ _
          rw [g] at k
          exact mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) (by rw [d2]; exact seed_le _) k
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, LM_nil] at h; exact absurd h QM_cc
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (ms_iff.mp hv).resolve_left v0
    rw [LM_ne v0] at h
    have K : Exm (QM u) (QM (ato v)) ∨ Exm (QM u) (LM (tl v)) := by
      have drop (h : Exm (QM u) (QM (ato v)) ∨ Exm (QM u) cc ∨ Exm (QM u) (LM (tl v))) : Exm (QM u) (QM (ato v)) ∨ Exm (QM u) (LM (tl v)) := h.imp_right fun h => h.resolve_left QM_cc
      by_cases u0 : u = 0
      · rw [u0, QM_seed] at h drop ⊢; exact drop (xgf h)
      obtain ⟨-, m | ⟨m, -⟩ | ⟨m, -⟩, -⟩ := (mo_iff.mp hu).resolve_left u0
      · rw [QM_0 u0 m] at h drop ⊢
        rcases xff h with h | ⟨-, h, -⟩
        exacts [drop h, absurd h QM_cc]
      · rw [QM_1 u0 m] at h drop ⊢; exact drop (xhf h)
      · rw [QM_2 u0 m] at h drop ⊢; exact drop (xgf h)
    rcases K with k | k
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((ms_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, QM_seed] at h; exact absurd h (LM_zz u0)
    obtain ⟨-, sh', b1, b2, b3⟩ := (mo_iff.mp hv).resolve_left v0
    have S := S0' v0 hv hu
    have e := LM_ne u0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [QM_0 v0 m'] at h; exact S h
    · rw [QM_1 v0 m', e] at h; rw [e1, QM_seed] at S
      have := xfh h; rw [← e] at this
      rcases this with h | h
      · exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono (parts v0).2.1)
      · exact S h
    · rw [QM_2 v0 m', e] at h; rw [e1, e2, QM_seed] at S
      have := xfg h; rw [← e] at this; exact S this
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, LM_nil] at h; exact absurd h (LM_cc u0)
    obtain ⟨o, d, -, a1, a2⟩ := (ms_iff.mp hu).resolve_left u0
    obtain ⟨o', d', -, b1, b2⟩ := (ms_iff.mp hv).resolve_left v0
    have x : xp u = 0 := by rw [d, xp_tm]
    have x' : xp v = 0 := by rw [d', xp_tm]
    have e := LM_ne u0
    rw [e, LM_ne v0] at h
    rcases xff h with (h | h | h) | ⟨h1, -, h3⟩
    · rw [← e] at h; exact cC_trans ((ih _ (ato_lt v0) u).2.2.1 hu b1 h) (one_le_sum v0 o')
    · exact absurd h nx_cc
    · rw [← e] at h; exact cC_trans ((ih _ (tl_lt v0) u).2.2.2 hu b2 h) (by rw [tl_lt_self (ms_go hv) v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o', x, x', cN_refl]
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _).1 a1 b1 h1) fun _ => by simp) fun _ => (ih _ (tl_lt v0) _).2.2.2 a2 b2 h3
theorem rm_all (v u : 𝔐.N) : Rm v u := strong2 (R := fun v u => Rm v u) sig_rm (fun _ ih u => rm_step ih u) v u
/-- **If the term of u is embedded in the term of v, with exchange allowed in h, then u ≤ v.** -/
theorem QM_refl (hu : Mo u) (hv : Mo v) (h : Exm (QM u) (QM v)) : cE u v ≠ .gt := (rm_all v u).1 hu hv h

/-! ### The values are terms over c, g, h, f -/

theorem fou_cc : Fou (cc : 𝔐.N) := fo_iff.mpr (.inl rfl)
theorem fou_gg (h : Fou x) : Fou (gg x) := fo_iff.mpr (.inr (.inl ⟨_, rfl, h⟩))
theorem fou_hh (h : Fou x) (k : Fou y) : Fou (hh x y) := fo_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, h, k⟩)))
theorem fou_ff (h : Fou x) (k : Fou y) (l : Fou z) : Fou (ff x y z) := fo_iff.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, h, k, l⟩)))
theorem fou_zz : Fou (zz : 𝔐.N) := fou_gg fou_cc
theorem fou_QM' (u : 𝔐.N) : Fou (QM u) ∧ Fou (LM u) := by
  refine strong1 (R := fun u => Fou (QM u) ∧ Fou (LM u)) (by rdd [sig_fou.ap1, fn_QM.app1, fn_LM.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, QM_seed, LM_nil]; exact ⟨fou_zz, fou_cc⟩
  have a1 := (ih _ (t1_lt u0)).1; have a2 := (ih _ (t2_lt u0)).1; have a3 := (ih _ (t3_lt u0)).2
  refine ⟨?_, by rw [LM_ne u0]; exact fou_ff (ih _ (ato_lt u0)).1 fou_cc (ih _ (tl_lt u0)).2⟩
  rw [QM, qm_ex.choose_spec.choose_spec.2.2.1]
  split_ifs
  · exact fou_ff a1 a2 a3
  · exact fou_hh a2 (fou_ff fou_zz a2 a3)
  · exact fou_gg (fou_ff fou_zz fou_zz a3)
theorem fou_QM (u : 𝔐.N) : Fou (QM u) := (fou_QM' u).1

end LogicUnity.CrossRepo.WeakBase.Swo
