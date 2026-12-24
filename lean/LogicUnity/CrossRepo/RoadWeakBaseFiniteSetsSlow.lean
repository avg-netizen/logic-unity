import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsTape
import LogicUnity.CrossRepo.RoadWeakBaseFnlMain

/-!
# WEAK BASE: slowing down a descent of notations with φ_0 and φ_1, in every model of RCA₀

* **`clock`**: numbers i, p, q for each time t, as in the slow descent below ε₀ (`RoadWeakBaseFnlSlow`): i grows by 1, or p falls, or q falls, and 3·2^(k^(i+1)) + 2p + q ≤ K + t.
* `slow1`: from a descending sequence G of notations with at most 2^(k^(i+1)) terms: the notations ω^(G i + 1) + ω·p + q descend and have at most K + t terms. `slow2`: each of them is repeated W + 1 times, as ω^(x+1) + c with c from W down to 0; so the number
  of terms times W is at most K' + t.
* **`slow`**: a descending sequence of notations whose tapes have at most K + t rows.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
open LogicUnity.CrossRepo.WeakBase.Fnl (hh fn_hh hh_mono Inv inv_start inv_q inv_p inv_i sT sP sQ st sT_st sI_st sP_st sQ_st stp fn_stp)
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The clock -/

/-- **The numbers i, p, q at the time t.** -/
theorem clock (k : 𝔐.N) : ∃ K : 𝔐.N, ∃ I P Q : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => I (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧ ∀ t,
    Fnl.hh k (I t) + (1 + 1) * P t + Q t ≤ K + t ∧ (I (t + 1) = I t + 1 ∨ (I (t + 1) = I t ∧ P (t + 1) < P t) ∨ (I (t + 1) = I t ∧ P (t + 1) = P t ∧ Q (t + 1) < Q t)) := by
  classical
  obtain ⟨k', hk, kk'⟩ : ∃ k' : 𝔐.N, 1 + 1 + 1 + 1 + 1 + 1 ≤ k' ∧ k ≤ k' := ⟨k + (1 + 1 + 1 + 1 + 1 + 1), le_add_self, le_self_add⟩
  have mono i := hh_mono kk' i
  generalize Fnl.hh k = g at mono
  clear kk'
  let K : 𝔐.N := (1 + 1 + 1 + 1 + 1 + 1) * Fnl.hh k' 0
  obtain ⟨S, hS, S0, Ss⟩ := iter_ex (𝔐 := 𝔐) (G := Fnl.stp k' K) (Fnl.fn_stp k' K) (Fnl.st 0 0 (Fnl.hh k' 0) 0)
  have key (x : 𝔐.N) (h : Fnl.Inv k' K (Fnl.sT x) (Fnl.sI x) (Fnl.sP x) (Fnl.sQ x)) : (Fnl.sT (Fnl.stp k' K x) = Fnl.sT x + 1 ∧ Fnl.Inv k' K (Fnl.sT (Fnl.stp k' K x)) (Fnl.sI (Fnl.stp k' K x)) (Fnl.sP (Fnl.stp k' K x)) (Fnl.sQ (Fnl.stp k' K x))) ∧
      (Fnl.sI (Fnl.stp k' K x) = Fnl.sI x + 1 ∨ (Fnl.sI (Fnl.stp k' K x) = Fnl.sI x ∧ Fnl.sP (Fnl.stp k' K x) < Fnl.sP x) ∨ (Fnl.sI (Fnl.stp k' K x) = Fnl.sI x ∧ Fnl.sP (Fnl.stp k' K x) = Fnl.sP x ∧ Fnl.sQ (Fnl.stp k' K x) < Fnl.sQ x)) := by
    rcases zero_or_succ (Fnl.sQ x) with q0 | ⟨q, hq⟩
    · rcases zero_or_succ (Fnl.sP x) with p0 | ⟨p, hp⟩
      · have e : Fnl.stp k' K x = Fnl.st (Fnl.sT x + 1) (Fnl.sI x + 1) (Fnl.hh k' (Fnl.sI x + 1)) 0 := by rw [Fnl.stp, if_pos q0, if_pos p0]
        rw [p0, q0] at h
        rw [e]; simp only [sT_st, sI_st, sP_st, sQ_st]
        exact ⟨⟨trivial, inv_i hk h⟩, .inl trivial⟩
      · have e : Fnl.stp k' K x = Fnl.st (Fnl.sT x + 1) (Fnl.sI x) p (mns (K + (Fnl.sT x + 1)) ((1 + 1 + 1) * Fnl.hh k' (Fnl.sI x) + (1 + 1) * p)) := by
          rw [Fnl.stp, if_pos q0, if_neg (by rw [hp]; exact succ_ne_zero _), hp, pd_succ]
        rw [hp, q0] at h
        rw [e]; simp only [sT_st, sI_st, sP_st, sQ_st]
        have l : (1 + 1 + 1) * Fnl.hh k' (Fnl.sI x) + (1 + 1) * p ≤ K + (Fnl.sT x + 1) := by
          refine (((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : _ ≤ (1 + 1 + 1) * Fnl.hh k' (Fnl.sI x) + (1 + 1) * (p + 1) + 0).trans h.1).trans ?_
          rw [← add_assoc]; exact le_self_add
        exact ⟨⟨trivial, inv_p h (mns_add l)⟩, .inr (.inl ⟨trivial, by rw [hp]; exact lt_succ_self p⟩)⟩
    · have e : Fnl.stp k' K x = Fnl.st (Fnl.sT x + 1) (Fnl.sI x) (Fnl.sP x) q := by rw [Fnl.stp, if_neg (by rw [hq]; exact succ_ne_zero _), hq, pd_succ]
      rw [hq] at h
      rw [e]; simp only [sT_st, sI_st, sP_st, sQ_st]
      exact ⟨⟨trivial, inv_q h⟩, .inr (.inr ⟨trivial, trivial, by rw [hq]; exact lt_succ_self q⟩)⟩
  have inv : ∀ t, Fnl.sT (S t) = t ∧ Fnl.Inv k' K (Fnl.sT (S t)) (Fnl.sI (S t)) (Fnl.sP (S t)) (Fnl.sQ (S t)) := by
    refine strong1 (R := fun t => Fnl.sT (S t) = t ∧ Fnl.Inv k' K (Fnl.sT (S t)) (Fnl.sI (S t)) (Fnl.sP (S t)) (Fnl.sQ (S t))) (by unfold Fnl.Inv Fnl.sT Fnl.sI Fnl.sP Fnl.sQ; rdd [fn_hh.app2, fn_pw.app2, hS.app1]) fun t ih => ?_
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · rw [S0]; simp only [sT_st, sI_st, sP_st, sQ_st]
      exact ⟨trivial, inv_start hk le_self_add⟩
    · obtain ⟨a, b⟩ := ih t (lt_succ_self t)
      have := (key _ b).1
      rw [Ss]; exact ⟨this.1.trans (by rw [a]), this.2⟩
  refine ⟨K, fun t => Fnl.sI (S t), fun t => Fnl.sP (S t), fun t => Fnl.sQ (S t), by unfold Fnl.sI; rdd [hS.app1], by unfold Fnl.sP; rdd [hS.app1], by unfold Fnl.sQ; rdd [hS.app1], fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨a, b, -⟩ := inv t
    rw [a] at b
    refine (add_le_add_left (add_le_add_left ((mono _).trans ?_) _) _).trans b
    exact (le_iff _ _).mpr ⟨(1 + 1) * Fnl.hh k' (Fnl.sI (S t)), by ring⟩
  · beta_reduce; rw [Ss]; exact (key _ (inv t).2).2

/-! ### ω·p -/

theorem vp_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ F 0 = 0 ∧ ∀ n, F (n + 1) = vs (F n) vom := by
  obtain ⟨F, hF, a, b⟩ := iter_ex (𝔐 := 𝔐) (G := fun x => vs x vom) (by unfold vom WeakBase.one'; rdd [fn_vs.app2, Fn.tv]) 0
  exact ⟨F, hF, a, b⟩
/-- **ω·p.** -/
noncomputable def vp (p : 𝔐.N) : 𝔐.N := vp_ex.choose p
theorem fn_vp : Fn fun v : Fin 1 → 𝔐.N => vp (v 0) := vp_ex.choose_spec.1
theorem vp_zero : vp (0 : 𝔐.N) = 0 := vp_ex.choose_spec.2.1
theorem vp_succ (p : 𝔐.N) : vp (p + 1) = vs (vp p) vom := vp_ex.choose_spec.2.2 p
section
variable {a b x p q p' q' : 𝔐.N}
theorem vom_vw (h : Vn a) (a0 : a ≠ 0) : vLt vom (vw a) := by rw [vLt, vom, vw, tv_same]; exact lt_pos h vn_one (pos_vn h a0)
/-- ω·p is a notation with 2p terms, below each ω^(a+1) with a ≠ 0. -/
theorem vp_spec (p : 𝔐.N) : Vn (vp p) ∧ Lo (vp p) ∧ ell (vp p) = (1 + 1) * p := by
  refine strong1 (R := fun p => Vn (vp p) ∧ Lo (vp p) ∧ ell (vp p) = (1 + 1) * p) (by gdd [sig_vn.ap1, sig_lo.ap1, fn_vp.app1, fn_ell.app1]) (fun p ih => ?_) p
  rcases zero_or_succ p with rfl | ⟨p, rfl⟩
  · rw [vp_zero, ell_zero]; exact ⟨vn_zero, lo_zero, by ring⟩
  · obtain ⟨a, b, c⟩ := ih p (lt_succ_self p)
    rw [vp_succ, (lo_vs b lo_om.1).2, c, lo_om.2]; exact ⟨vn_vs a vn_vom, (lo_vs b lo_om.1).1, by ring⟩
theorem vp_vw (h : Vn a) (a0 : a ≠ 0) (p : 𝔐.N) : vLt (vp p) (vw a) := by
  refine strong1 (R := fun p => vLt (vp p) (vw a)) (by gdd [sig_vLt.ap2, fn_vp.app1]) (fun p ih => ?_) p
  rcases zero_or_succ p with rfl | ⟨p, rfl⟩
  · rw [vp_zero]; exact pos_vw a
  · rw [vp_succ]; exact below_vw (vp_spec p).1 vn_vom (ih p (lt_succ_self p)) (vom_vw h a0)
theorem vk_vw (h : Vn a) (a0 : a ≠ 0) (q : 𝔐.N) : vLt (vk q) (vw a) := vLt_tr (vk_om q) (vom_vw h a0)
/-- ω·p + q. -/
noncomputable def fi (p q : 𝔐.N) : 𝔐.N := vs (vp p) (vk q)
theorem fi_spec (p q : 𝔐.N) : Vn (fi p q) ∧ Lo (fi p q) ∧ ell (fi p q) = (1 + 1) * p + q := by
  obtain ⟨a, b, c⟩ := vp_spec p
  exact ⟨vn_vs a (vn_vk q).1, (lo_vs b (lo_vk q).1).1, by rw [fi, (lo_vs b (lo_vk q).1).2, c, (lo_vk q).2]⟩
theorem fi_vw (h : Vn a) (a0 : a ≠ 0) (p q : 𝔐.N) : vLt (fi p q) (vw a) := below_vw (vp_spec p).1 (vn_vk q).1 (vp_vw h a0 p) (vk_vw h a0 q)
theorem fi_q (h : q < q') (p : 𝔐.N) : vLt (fi p q) (fi p q') := vs_r (vn_vk q).1 (vp_spec p).1 (vn_vk q').1 (vk_lt h)
theorem vp_mono (h : p < p') : cV (vp (p + 1)) (vp p') ≠ .gt := by
  revert h
  refine strong1 (R := fun p' => p < p' → ¬ cV (vp (p + 1)) (vp p') = .gt) (by odd [OFn.sig, ofn_cV.app2, fn_vp.app1]) (fun p' ih h => ?_) p'
  rcases zero_or_succ p' with rfl | ⟨r, rfl⟩
  · exact absurd h (not_lt_zero _)
  · rcases ((lt_succ_le _ _).mp h).lt_or_eq with l | rfl
    · refine cV_le_tr (ih r (lt_succ_self r) l) ?_
      rw [vp_succ r]; exact le_vs (vp_spec r).1 vn_vom
    · rw [cV_refl]; simp
theorem fi_p (h : p < p') (q q' : 𝔐.N) : vLt (fi p q) (fi p' q') := by
  have a : vLt (fi p q) (vp (p + 1)) := by rw [vp_succ]; exact vs_r (vn_vk q).1 (vp_spec p).1 vn_vom (vk_om q)
  exact vLt_le (vLt_le a (vp_mono h)) (le_vs (vp_spec p').1 (vn_vk q').1)
/-- ω^(a+1) + x, for x below ω^(b+1): first a counts. -/
theorem up_a (ha : Vn a) (hb : Vn b) (l : vLt a b) (hx : Vn x) (k : vLt x (vw b)) {y : 𝔐.N} (hy : Vn y) : vLt (vs (vw a) x) (vs (vw b) y) :=
  vLt_le (below_vw (vn_vw ha) hx (vw_lt ha hb l) k) (le_vs (vn_vw hb) hy)
theorem pos_of (l : vLt a b) (ha : Vn a) : b ≠ 0 := by rintro rfl; exact vLt_irr (vLt_le l (zero_le_vn ha))
end

/-! ### The slow descent -/

/-- What a sequence of notations has to be: a function of the model that descends. -/
def Dsc (G : 𝔐.N → 𝔐.N) : Prop := Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ (∀ i, Vn (G i) ∧ Lo (G i)) ∧ ∀ i, vLt (G (i + 1)) (G i)
section
variable {G : 𝔐.N → 𝔐.N} {k K : 𝔐.N}
/-- **At most K + t terms**, from at most 2^(k^(i+1)) terms. -/
theorem slow1 (hG : Dsc G) (sm : ∀ i, ell (G i) ≤ Fnl.hh k i) : ∃ K : 𝔐.N, ∃ B : 𝔐.N → 𝔐.N, Dsc B ∧ ∀ t, ell (B t) ≤ K + t := by
  obtain ⟨gF, gN, gD⟩ := hG
  obtain ⟨K, I, P, Q, hI, hP, hQ, h⟩ := clock k
  have F t := fi_spec (P t) (Q t)
  have L t := lo_vw (gN (I t)).2
  refine ⟨K + (1 + 1), fun t => vs (vw (G (I t))) (fi (P t) (Q t)), ⟨?_, fun t => ⟨vn_vs (vn_vw (gN _).1) (F t).1, (lo_vs (L t).1 (F t).2.1).1⟩, fun t => ?_⟩, fun t => ?_⟩
  · unfold fi; rdd [fn_vs.app2, fn_vw.app1, fn_vp.app1, fn_vk.app1, gF.app1, hI.app1, hP.app1, hQ.app1]
  · beta_reduce
    rcases (h t).2 with e | ⟨e, l⟩ | ⟨e, e', l⟩
    · rw [e]; exact up_a (gN _).1 (gN _).1 (gD _) (F _).1 (fi_vw (gN _).1 (pos_of (gD _) (gN _).1) _ _) (F _).1
    · rw [e]; exact vs_r (F _).1 (vn_vw (gN _).1) (F _).1 (fi_p l _ _)
    · rw [e, e']; exact vs_r (fi_spec _ _).1 (vn_vw (gN _).1) (F _).1 (fi_q l _)
  · beta_reduce
    rw [(lo_vs (L t).1 (F t).2.1).2, (L t).2, (F t).2.2]
    calc _ ≤ Fnl.hh k (I t) + (1 + 1) + ((1 + 1) * P t + Q t) := add_le_add_left (add_le_add_left (sm _) _) _
      _ = Fnl.hh k (I t) + (1 + 1) * P t + Q t + (1 + 1) := by ring
      _ ≤ K + t + (1 + 1) := add_le_add_left (h t).1 _
      _ = _ := by ring
/-- **W times the number of terms is at most K' + t**, for each given W. -/
theorem slow2 (hG : Dsc G) (sm : ∀ i, ell (G i) ≤ K + i) (W : 𝔐.N) : ∃ K : 𝔐.N, ∃ B : 𝔐.N → 𝔐.N, Dsc B ∧ ∀ t, W * ell (B t) ≤ K + t := by
  classical
  obtain ⟨gF, gN, gD⟩ := hG
  let g (x : 𝔐.N) : 𝔐.N := if snd x = 0 then pair (fst x + 1) W else pair (fst x) (pd (snd x))
  obtain ⟨S, hS, S0, Ss⟩ := iter_ex (𝔐 := 𝔐) (G := g) (by simp only [g]; rdd [fn_pd.app1]) (pair 0 W)
  have inv : ∀ t, t + snd (S t) = fst (S t) * (W + 1) + W ∧ snd (S t) ≤ W := by
    refine strong1 (R := fun t => t + snd (S t) = fst (S t) * (W + 1) + W ∧ snd (S t) ≤ W) (by rdd [hS.app1]) fun t ih => ?_
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · rw [S0, fst_pair, snd_pair]; exact ⟨by ring, le_rfl⟩
    · obtain ⟨a, b⟩ := ih t (lt_succ_self t)
      rw [Ss]; simp only [g]
      rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
      · rw [if_pos c, fst_pair, snd_pair]; rw [c, _root_.add_zero] at a
        exact ⟨(add_assoc _ _ _).trans ((congrArg (· + (1 + W)) a).trans (by ring)), le_rfl⟩
      · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]; rw [hc] at a b
        exact ⟨by rw [← a]; ring, le_self_add.trans b⟩
  have L t := lo_vw (gN (fst (S t))).2
  have C t := lo_vk (snd (S t))
  refine ⟨W * (K + (1 + 1) + W), fun t => vs (vw (G (fst (S t)))) (vk (snd (S t))), ⟨?_, fun t => ⟨vn_vs (vn_vw (gN _).1) (vn_vk _).1, (lo_vs (L t).1 (C t).1).1⟩, fun t => ?_⟩, fun t => ?_⟩
  · rdd [fn_vs.app2, fn_vw.app1, fn_vk.app1, gF.app1, hS.app1]
  · beta_reduce
    rw [Ss]; simp only [g]
    rcases zero_or_succ (snd (S t)) with c | ⟨c, hc⟩
    · rw [if_pos c, fst_pair, snd_pair]
      exact up_a (gN _).1 (gN _).1 (gD _) (vn_vk _).1 (vk_vw (gN _).1 (pos_of (gD _) (gN _).1) _) (vn_vk _).1
    · rw [if_neg (by rw [hc]; exact succ_ne_zero _), fst_pair, snd_pair, hc, pd_succ]
      exact vs_r (vn_vk _).1 (vn_vw (gN _).1) (vn_vk _).1 (vk_lt (lt_succ_self c))
  · obtain ⟨a, b⟩ := inv t
    beta_reduce
    rw [(lo_vs (L t).1 (C t).1).2, (L t).2, (C t).2]
    have T : fst (S t) * (W + 1) ≤ t := by
      refine le_of_add_le_add_right (a := snd (S t)) ?_
      rw [a]; exact add_le_add_right b _
    calc _ ≤ W * (K + fst (S t) + (1 + 1) + W) := mul_le _ _ _ _ le_rfl (add_le_add (add_le_add_left (sm _) _) b)
      _ ≤ W * (K + (1 + 1) + W) + fst (S t) * (W + 1) := (le_iff _ _).mpr ⟨fst (S t), by ring⟩
      _ ≤ _ := add_le_add_right T _
/-- **A slow descent**: tapes with at most K + t rows. -/
theorem slow (hG : Dsc G) (sm : ∀ i, ell (G i) ≤ Fnl.hh k i) : ∃ K : 𝔐.N, ∃ B : 𝔐.N → 𝔐.N, Dsc B ∧ ∀ t, leng (fT (B t)) ≤ K + t := by
  obtain ⟨K, B, hB, h⟩ := slow1 hG sm
  obtain ⟨K, B, hB, h⟩ := slow2 hB h (c2 + c2 + c2)
  exact ⟨leng (stm : 𝔐.N) + (c2 + c2) + K, B, hB, fun t => (leng_fT (hB.2.1 t).2).trans (by rw [add_assoc _ K t]; exact add_le_add_right (h t) _)⟩
end
end LogicUnity.CrossRepo.WeakBase.Gts.Fns
