import LogicUnity.CrossRepo.RoadWeakBaseFiniteSets
import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalMap

/-!
# WEAK BASE: the finite form for terms, part 1: symbols, and descents of notations as sequences of small terms, in every model of RCA₀

Terms over one constant c, g (one place), f (three places) as in `RoadWeakBaseKcnSrc` (`Tgf`); `Tcf`: those without g.

* `sy t`: the number of symbols of t.
* `Fin3 C`: for all k there is n such that in each finite sequence in which the entry number i < n is in C and has at most k + i symbols, some earlier entry is embedded in a later one.
* **`sy_Qs`**: for a notation x with φ_0 and φ_1 only, the term of `RoadWeakBaseWoKruskalMap` for x has at most 6 + E·ell x symbols, E fixed. For arbitrary codes no such bound is claimed.
* **`s_of_fin`**: `Fin3 Tgf` ⇒ the system S has no derivation of the empty sequent. **`pat_of_fin`**: `Fin3 Tcf` ⇒ PAT has none; for this the terms over c and f are enough.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ftm
open LogicUnity.CrossRepo.WeakBase RCA0 Ktc Kcn WoK
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The symbol f. -/
def F3 (j : 𝔐.N) : Prop := j = 1 + 1
theorem sig_f3 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => F3 (v 0) := by unfold F3; rdd
/-- **The terms over c and f.** -/
def Tcf (t : 𝔐.N) : Prop := Cx F3 All t
theorem tcf_tgf {t : 𝔐.N} (h : Tcf t) : Tgf t := cx_mono sig_f3 sig_all sig_gf sig_all (fun j (h : j = 1 + 1) => by rw [h]; exact two_ne) (fun _ h => h) h

/-! ### The number of symbols -/

open Classical in
theorem sy_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node (lb t) (t1 t) (t2 t) (t3 t) then (if lb t = 1 + 1 + 1 then 1 + F (t3 t) else 1 + F (t1 t) + F (t2 t) + F (t3 t)) else 1 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node (lb t) (t1 t) (t2 t) (t3 t) then (if lb t = 1 + 1 + 1 then 1 + ent s (t3 t) else 1 + ent s (t1 t) + ent s (t2 t) + ent s (t3 t)) else 1) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with b c
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t3_lt h0)]
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)]
  · rfl
/-- **The number of symbols of a term.** -/
noncomputable def sy (t : 𝔐.N) : 𝔐.N := sy_ex.choose t
theorem fn_sy : Fn fun v : Fin 1 → 𝔐.N => sy (v 0) := sy_ex.choose_spec.1
theorem sy_def (t : 𝔐.N) : open Classical in sy t = if t = node (lb t) (t1 t) (t2 t) (t3 t) then (if lb t = 1 + 1 + 1 then 1 + sy (t3 t) else 1 + sy (t1 t) + sy (t2 t) + sy (t3 t)) else 1 := sy_ex.choose_spec.2 t
section
variable {x y z e k r : 𝔐.N}
theorem sy_cc : sy (cc : 𝔐.N) = 1 := by rw [sy_def, if_neg cc_node]
theorem sy_gg : sy (gg x) = 1 + sy x := by rw [gg, sy_def, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_pos rfl]
theorem sy_ff : sy (ff x y z) = 1 + sy x + sy y + sy z := by rw [ff, sy_def, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_neg fun h => three_ne.2.2 h.symm]
end

/-! ### The finite form -/

/-- **The finite form for the terms in C**, with at most k + i symbols for the term number i. -/
def Fin3 (C : 𝔐.N → Prop) : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → C (ent s i) ∧ sy (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Emb (ent s i) (ent s j)
theorem Fin3.mono {C D : 𝔐.N → Prop} (w : Fin3 C) (h : ∀ t, D t → C t) : Fin3 D := fun k => (w k).imp fun _ a s hs => a s fun i hi => ⟨h _ (hs i hi).1, (hs i hi).2⟩
/-- A function of the model whose values are small terms without an embedded pair refutes it. -/
theorem Fin3.pair {C : 𝔐.N → Prop} (w : Fin3 C) {B : 𝔐.N → 𝔐.N} (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0)) (c : ∀ i, C (B i)) (K : 𝔐.N) (sm : ∀ i, sy (B i) ≤ K + i) : ∃ i j, i < j ∧ Emb (B i) (B j) := by
  obtain ⟨n, hn⟩ := w K
  obtain ⟨-, -, val⟩ := mkS_spec hB n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n B) fun i hi => by rw [val i hi]; exact ⟨c i, sm i⟩
  rw [val i (l.trans l'), val j l'] at cv
  exact ⟨i, j, l, cv⟩

/-! ### Notations with φ_0 and φ_1 -/

section
open Gts Gts.Fns
variable {x y : 𝔐.N}
/-- The symbols for the arguments 0 and 1. -/
noncomputable def E0 : 𝔐.N := sy (QQ 0 (gE (sV (0 : 𝔐.N)))) + sy (QQ 0 (gE (sV (WeakBase.one' : 𝔐.N))))
noncomputable def E1 : 𝔐.N := E0 + E0 + (1 + 1 + 1 + 1 + 1)
theorem m00 : mns (0 : 𝔐.N) 0 = 0 := mns_self 0
theorem QQ_mv (p q s : 𝔐.N) : QQ 0 (mv 0 p q s) = ff (QQ 0 p) (QQ 0 q) (QS 0 s) := by
  rw [QQ_ne (mv_ne _ _ _ _), X, hd_mv, t1_mv, t2_mv, t3_mv, m00, gi_zero]
/-- **The symbols of a sum.** -/
theorem sy_QS (x : 𝔐.N) : Lo x → sy (QS 0 (sV x)) ≤ 1 + E1 * ell x := by
  refine strong1 (R := fun x => Lo x → sy (QS 0 (sV x)) ≤ 1 + E1 * ell x) (by gdd [sig_lo.ap1, fn_sy.app1, fn_QS.app2, fn_sV.app1, fn_ell.app1]) (fun x ih h => ?_) x
  by_cases x0 : x = 0
  · rw [x0, sV_zero, QS_nil, sy_cc]; exact le_self_add
  obtain ⟨h1, h2, h3, h4⟩ := (lo_iff.mp h).resolve_left x0
  have i := ih _ (a3_lt x0) h3
  have j := ih _ (tl_lt x0) h4
  have a : sy (QQ 0 (gE (sV (a1 x)))) ≤ E0 := by rw [h1]; exact le_self_add
  have b : sy (QQ 0 (gE (sV (a2 x)))) ≤ E0 := by rcases h2 with h2 | h2 <;> rw [h2]; exacts [le_self_add, le_add_self]
  rw [sV_ne x0, QS_ne (tm_ne _ _ _), ato_tm, pd_succ, xp_tm, tl_tm, EE_zero, sy_ff, sy_cc, aV, QQ_mv, sy_ff, ell_ne x0]
  calc _ ≤ 1 + (1 + E0 + E0 + (1 + E1 * ell (a3 x))) + 1 + (1 + E1 * ell (tl x)) := add_le_add (add_le_add_left (add_le_add_right (add_le_add (add_le_add (add_le_add_right a 1) b) i) 1) 1) j
    _ ≤ 1 + (E0 + E0 + (1 + 1 + 1 + 1 + 1)) + E1 * ell (a3 x) + E1 * ell (tl x) := (le_iff _ _).mpr ⟨1, by ring⟩
    _ = _ := by rw [show E0 + E0 + (1 + 1 + 1 + 1 + 1) = (E1 : 𝔐.N) from rfl]; ring
/-- **The symbols of the term of a notation.** -/
theorem sy_Qs (h : Lo x) (n : NFV x) : sy (WoK.Qs (phS x)) ≤ (1 + 1 + 1 + 1 + 1 + 1) + E1 * ell x := by
  rw [WoK.Qs, phS, rea_eq (hp_ph n), gE, QQ_mv, QQ_seed, sy_ff, sy_gg, sy_cc]
  exact (add_le_add_right (sy_QS x h) _).trans (le_of_eq (by ring))

/-- **The finite form for terms over c, g, f excludes a derivation of the empty sequent in S**, in every model of RCA₀. -/
theorem s_of_fin (w : Fin3 (𝔐 := 𝔐) Tgf) : ¬ ∃ d : 𝔐.N, Gts.Der d ∧ Gts.need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, sm⟩ := small_dsc hd h0
  obtain ⟨K, B, hB, sm⟩ := slow1 hG sm
  obtain ⟨K, B, hB, sm⟩ := slow2 hB sm E1
  have nf i : NFV (B i) := (hB.2.1 i).1.1
  obtain ⟨i, j, l, e⟩ := w.pair (B := fun i => WoK.Qs (phS (B i))) (fn_Qs.app1 (fn_phS.app1 hB.1)) (fun i => tgf_Qs _) ((1 + 1 + 1 + 1 + 1 + 1) + K) fun i =>
    (sy_Qs (hB.2.1 i).2 (nf i)).trans (by rw [_root_.add_assoc _ K i]; exact add_le_add_right (sm i) _)
  exact Qs_refl (leg_ph (nf i)) (leg_ph (nf j)) e ((sLt_ph (nf j) (nf i)).mpr (dsc_lt hB l))
end

/-! ### Notations below ε₀: the terms over c and f -/

section
variable {x y e k r : 𝔐.N}
theorem sy_NU (k : 𝔐.N) : sy (NU k) = (1 + 1 + 1) * k + 1 := by
  refine strong1 (R := fun k => sy (NU k) = (1 + 1 + 1) * k + 1) (by gdd [fn_sy.app1, fn_NU.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_zero, sy_cc]; ring
  · rw [NU_succ, sy_ff, sy_cc, ih _ (lt_succ_self _)]; ring
/-- The term of a notation has at most 1 + 3 times as many symbols as the notation has letters. -/
theorem sy_EE (x : 𝔐.N) : NF x → sy (EE x) ≤ 1 + (1 + 1 + 1) * Fnf.lw x := by
  refine strong1 (R := fun x => NF x → sy (EE x) ≤ 1 + (1 + 1 + 1) * Fnf.lw x) (by gdd [sig_nf.ap1, fn_sy.app1, fn_EE.app1, Fnf.fn_lw.app1]) (fun x ih h => ?_) x
  rcases nf_iff.mp h with rfl | ⟨p, h1, h2, -⟩
  · rw [EE_zero, sy_cc]; exact le_self_add
  have x0 : x ≠ 0 := by rw [p]; exact om_ne _ _ _
  have i := ih _ (ex_lt x0) h1
  have j := ih _ (re_lt x0) h2
  have L : Fnf.lw x = (co x + 1) * (1 + Fnf.lw (ex x)) + Fnf.lw (re x) := (congrArg Fnf.lw p).trans (Fnf.lw_om h1 h2 _)
  rw [EE_ne x0, sy_ff, sy_NU, L]
  calc _ ≤ 1 + ((1 + 1 + 1) * co x + 1) + (1 + (1 + 1 + 1) * Fnf.lw (ex x)) + (1 + (1 + 1 + 1) * Fnf.lw (re x)) := add_le_add (add_le_add_right i _) j
    _ ≤ _ := (le_iff _ _).mpr ⟨(1 + 1 + 1) * co x * Fnf.lw (ex x), by ring⟩
theorem cf_cc : Tcf (cc : 𝔐.N) := cx_cc sig_f3 sig_all
theorem cf_ff {z : 𝔐.N} (h : Tcf x) (k : Tcf y) (l : Tcf z) : Tcf (ff x y z) := (cx_ff sig_f3 sig_all).mpr ⟨rfl, h, k, l⟩
theorem sig_cf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Tcf (v 0) := sig_cx sig_f3 sig_all
theorem cf_NU (k : 𝔐.N) : Tcf (NU k) := by
  refine strong1 (R := fun k => Tcf (NU k)) (by rdd [sig_cf.ap1, fn_NU.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_zero]; exact cf_cc
  · rw [NU_succ]; exact cf_ff (ih _ (lt_succ_self _)) cf_cc cf_cc
theorem cf_EE (x : 𝔐.N) : Tcf (EE x) := by
  refine strong1 (R := fun x => Tcf (EE x)) (by rdd [sig_cf.ap1, fn_EE.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, EE_zero]; exact cf_cc
  · rw [EE_ne x0]; exact cf_ff (cf_NU _) (ih _ (ex_lt x0)) (ih _ (re_lt x0))

/-- Counting in blocks of W + 1: the block s and the number c still to come in it. -/
theorem beat (W : 𝔐.N) : ∃ S C : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧
    ∀ t, S t * (W + 1) ≤ t ∧ C t ≤ W ∧ (S (t + 1) = S t + 1 ∨ S (t + 1) = S t ∧ C (t + 1) < C t) := by
  classical
  let g (x : 𝔐.N) : 𝔐.N := if snd x = 0 then RCA0.pair (fst x + 1) W else RCA0.pair (fst x) (pd (snd x))
  obtain ⟨S, hS, S0, Ss⟩ := Gtz.iter_ex (𝔐 := 𝔐) (G := g) (by simp only [g]; rdd [fn_pd.app1]) (RCA0.pair 0 W)
  have inv : ∀ t, t + snd (S t) = fst (S t) * (W + 1) + W ∧ snd (S t) ≤ W := by
    refine strong1 (R := fun t => t + snd (S t) = fst (S t) * (W + 1) + W ∧ snd (S t) ≤ W) (by rdd [hS.app1]) fun t ih => ?_
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · rw [S0, fst_pair, snd_pair]; exact ⟨by ring, le_rfl⟩
    · obtain ⟨a, b⟩ := ih t (lt_succ_self t)
      rw [Ss]; simp only [g]
      rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
      · rw [if_pos c, fst_pair, snd_pair]; rw [c, _root_.add_zero] at a
        exact ⟨(_root_.add_assoc _ _ _).trans ((congrArg (· + (1 + W)) a).trans (by ring)), le_rfl⟩
      · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]; rw [hc] at a b
        exact ⟨by rw [← a]; ring, le_self_add.trans b⟩
  refine ⟨fun t => fst (S t), fun t => snd (S t), by rdd [hS.app1], by rdd [hS.app1], fun t => ⟨?_, (inv t).2, ?_⟩⟩
  · obtain ⟨a, b⟩ := inv t
    refine le_of_add_le_add_right (a := snd (S t)) ?_
    rw [a]; exact add_le_add_right b _
  · beta_reduce; rw [Ss]; simp only [g]
    rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
    · rw [if_pos c, fst_pair]; exact .inl rfl
    · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]; exact .inr ⟨rfl, lt_succ_self c⟩

/-- **The finite form for terms over one constant c and one symbol f with three places excludes a derivation of the empty sequent in PAT**, in every model of RCA₀. -/
theorem pat_of_fin (w : Fin3 (𝔐 := 𝔐) Tcf) : ¬ ∃ d : 𝔐.N, Gtz.Der d ∧ Gtz.need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, de, sm⟩ := Fnf.small_desc hd h0 0
  obtain ⟨K, G, hG, nf, de, sm⟩ := Fnl.slow (k := k) hG nf de fun i => le_self_add.trans (sm i)
  obtain ⟨S, C, hS, hC, h⟩ := beat (1 + 1 : 𝔐.N)
  let B (t : 𝔐.N) : 𝔐.N := om (G (S t)) (C t) 0
  have hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0) := by simp only [B]; rdd [hG.app1, hS.app1, hC.app1, Fn.om]
  have nB t : NF (B t) := nf_om.mpr ⟨nf _, nf_zero, .inl rfl⟩
  have dB t : nLt (B (t + 1)) (B t) := by
    simp only [B, nLt, cN_om]
    rcases (h t).2.2 with e | ⟨e, l⟩
    · rw [e, show cN (G (S t + 1)) (G (S t)) = .lt from de _]; rfl
    · rw [e, cN_refl, cO_lt.mpr l]; rfl
  obtain ⟨i, j, l, e⟩ := w.pair (B := fun t => EE (B t)) (fn_EE.app1 hB) (fun t => cf_EE _) ((1 + 1 + 1) * K + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) fun t => by
    obtain ⟨a, b, -⟩ := h t
    simp only [B]
    rw [EE_om, EE_zero, sy_ff, sy_cc, sy_NU]
    calc _ ≤ 1 + ((1 + 1 + 1) * (1 + 1) + 1) + (1 + (1 + 1 + 1) * (K + S t)) + 1 := add_le_add_left (add_le_add (add_le_add_right (add_le_add_left (mul_le _ _ _ _ le_rfl b) 1) 1) ((sy_EE _ (nf _)).trans (add_le_add_right (mul_le _ _ _ _ le_rfl (sm _)) 1))) 1
      _ = (1 + 1 + 1) * K + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + S t * (1 + 1 + 1) := by ring
      _ ≤ _ := add_le_add_right a _
  refine EE_refl (nB i) (nB j) e ?_
  rw [cN_swap, show cN (B j) (B i) = .lt from Fnf.desc_lt hB nB dB l]; rfl
end
end LogicUnity.CrossRepo.WeakBase.Ftm
