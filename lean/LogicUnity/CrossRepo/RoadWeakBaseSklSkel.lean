import LogicUnity.CrossRepo.RoadWeakBaseSklBase

/-!
# WEAK BASE, finite objects: skeletons and renaming, in every model of RCA₀ (section 8, second part)

Finite proof, section 8: the skeleton, (BL) for words, (REN).
* `sk f hf t`: the skeleton of the script t, each exponent replaced by its notation, and each base letter q by f q. The skeleton of the paper proof is `sk id`.
* `cf_sk`, `sm_sk`: cnf and the sum depend only on the skeleton. `cf_live`: (N6). `sk_proc`: the skeleton of `proc i x t` depends only on the skeletons of x and t.
* **(BL)** `oc_rd`: a base letter of `rd d w` is a letter of w; `oc_rd_lt`: it is < d if w is scoped at d (`Scp d w`).
* **(REN)** `sk_rd`. The renaming f is any function of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Skl
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### (N6) -/

theorem ins_ne (e n x : 𝔐.N) : ins e n x ≠ 0 := by
  unfold ins; split_ifs with h
  · exact om_ne _ _ _
  · cases cN e (ex x) <;> simp [h, om]
theorem ad_ne {a b : 𝔐.N} : ad a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  by_cases h : a = 0
  · rw [h, ad_zero]; simp
  · rw [ad, ad_ex.choose_spec.2, if_neg h]; simp [h, ins_ne]
theorem mp_ne {a f : 𝔐.N} : mp a f ≠ 0 ↔ a ≠ 0 := by
  unfold mp; split_ifs with h k <;> simp [h, om]
section
variable {q p i j s t t' x x' E w w' d : 𝔐.N}
/-- **(N6)** for scripts: cnf is 0 iff there is no base letter. -/
theorem cf_live_ws (w : Ws t) : cf t = 0 ↔ lv t = 0 := by
  rw [← not_iff_not]
  refine w.ind1 (R := fun t => ¬ cf t = 0 ↔ ¬ lv t = 0) (by rdd [fn_cf.app1, fn_lv.app1]) (by simp) (fun p => by simp [om, one_ne]) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_)
  · rw [cf_seq]; exact ad_ne.trans ((or_congr a b).trans (lv_seq _ _).symm)
  · rw [cf_loop, lv_loop]; exact mp_ne.trans a

/-! ### The skeleton -/

theorem fn_ident : Fn fun v : Fin 1 → 𝔐.N => id (v 0) := .var 0
section
variable {f g : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0))
include hf in
theorem sk_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t 0 (say (f (tl t))) (seq (F i (pa t)) (F i (pb t))) (loop (F i (pa t)) (cf (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ t => say (f (tl t))) (b := fun _ _ x y => seq x y) (c := fun _ t x _ => loop x (cf (pb t))) (.const _) (by sdd [hf.app1]) (by sdd) (by sdd [fn_cf.app1])
/-- **The skeleton** of t, with the base letters renamed by f. -/
noncomputable def sk (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (t : 𝔐.N) : 𝔐.N := (sk_ex hf).choose 0 t
theorem fn_sk : Fn fun v : Fin 1 → 𝔐.N => sk hf (v 0) := (sk_ex hf).choose_spec.1.app2 (.const 0) (.var 0)
@[simp] theorem sk_nil : sk hf 0 = 0 := by rw [sk, (sk_ex hf).choose_spec.2, scr_nil]
@[simp] theorem sk_say : sk hf (say p) = say (f p) := by rw [sk, (sk_ex hf).choose_spec.2, scr_say, tl_say]
@[simp] theorem sk_seq : sk hf (seq s t) = seq (sk hf s) (sk hf t) := by rw [sk, (sk_ex hf).choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem sk_loop : sk hf (loop s t) = loop (sk hf s) (cf t) := by rw [sk, (sk_ex hf).choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl

theorem sk_inv0 (w : Ws t) (h : 0 = sk hf t) : t = 0 := by
  rcases w.cases with e | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · exact e
  · exact absurd (h.trans (sk_say hf)).symm (say_ne _)
  · exact absurd (h.trans (sk_seq hf)).symm (seq_ne _ _)
  · exact absurd (h.trans (sk_loop hf)).symm (loop_ne _ _)
theorem sk_inv1 (w : Ws t) (h : say q = sk hf t) : ∃ p, t = say p ∧ f p = q := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact ⟨p, rfl, (say_inj.mp (h.trans (sk_say hf))).symm⟩
  · exact absurd (h.trans (sk_seq hf)) say_ne_seq
  · exact absurd (h.trans (sk_loop hf)) say_ne_loop
theorem sk_inv2 (w : Ws t) (h : seq p q = sk hf t) : ∃ s r, t = seq s r ∧ Ws s ∧ Ws r ∧ p = sk hf s ∧ q = sk hf r := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact absurd (h.trans (sk_say hf)).symm say_ne_seq
  · have := seq_inj.mp (h.trans (sk_seq hf)); have k := ws_seq.mp w
    exact ⟨s, r, rfl, k.1, k.2, this.1, this.2⟩
  · exact absurd (h.trans (sk_loop hf)) seq_ne_loop
theorem sk_inv3 (w : Ws t) (h : loop p q = sk hf t) : ∃ s r, t = loop s r ∧ Ws s ∧ Ws r ∧ p = sk hf s ∧ q = cf r := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact absurd (h.trans (sk_say hf)).symm say_ne_loop
  · exact absurd (h.trans (sk_seq hf)).symm seq_ne_loop
  · have := loop_inj.mp (h.trans (sk_loop hf)); have k := ws_loop.mp w
    exact ⟨s, r, rfl, k.1, k.2, this.1, this.2⟩

/-- cnf depends only on the skeleton, and not on the letters. -/
theorem cf_sk (w : Ws t) (w' : Ws t') (h : sk hf t = sk hg t') : cf t = cf t' := by
  refine w.ind (R := fun t t' _ _ => Ws t' → sk hf t = sk hg t' → cf t = cf t') (by rdd [sig_ws.ap1, (fn_sk hf).app1, (fn_sk hg).app1, fn_cf.app1])
    (fun t' _ _ w h => ?_) (fun p t' _ _ w h => ?_) (fun s r _ _ a b t' _ _ w h => ?_) (fun s r _ _ a _ t' _ _ w h => ?_) t' 0 0 w' h
  · rw [sk_inv0 hg w ((sk_nil hf).symm.trans h)]
  · obtain ⟨q, rfl, -⟩ := sk_inv1 hg w ((sk_say hf).symm.trans h); simp
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv2 hg w ((sk_seq hf).symm.trans h)
    rw [cf_seq, cf_seq, a _ 0 0 ws e, b _ 0 0 wr e']
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv3 hg w ((sk_loop hf).symm.trans h)
    rw [cf_loop, cf_loop, a _ 0 0 ws e, e']
theorem lv_sk (w : Ws t) (w' : Ws t') (h : sk hf t = sk hg t') : lv t = 0 ↔ lv t' = 0 := by
  rw [← cf_live_ws w, ← cf_live_ws w', cf_sk hf hg w w' h]
/-- The sum depends only on the skeleton. -/
theorem sm_sk (w : Ws t) (w' : Ws t') (h : sk fn_ident t = sk fn_ident t') : sm E t = sm E t' := by
  refine w.ind (R := fun t t' _ _ => Ws t' → sk fn_ident t = sk fn_ident t' → sm E t = sm E t') (by rdd [sig_ws.ap1, (fn_sk fn_ident).app1, fn_sm.app2])
    (fun t' _ _ w h => ?_) (fun p t' _ _ w h => ?_) (fun s r _ _ a b t' _ _ w h => ?_) (fun s r _ _ a _ t' _ _ w h => ?_) t' 0 0 w' h
  · rw [sk_inv0 _ w ((sk_nil _).symm.trans h)]
  · obtain ⟨q, rfl, e⟩ := sk_inv1 _ w ((sk_say _).symm.trans h); rw [show q = p from e]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv2 _ w ((sk_seq _).symm.trans h)
    rw [sm_seq, sm_seq, a _ 0 0 ws e, b _ 0 0 wr e']
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv3 _ w ((sk_loop _).symm.trans h)
    rw [sm_loop, sm_loop, a _ 0 0 ws e, e']
/-- If f fixes the base letters of t, then the renamed skeleton is the skeleton. -/
theorem sk_fix (w : Ws t) (h : ∀ q, Oc q t → f q = q) : sk hf t = sk fn_ident t := by
  refine w.ind1 (R := fun t => (∀ q, q < t → Oc q t → f q = q) → sk hf t = sk fn_ident t) (by rdd [sig_oc.ap2, (fn_sk fn_ident).app1, (fn_sk hf).app1, hf.app1]) (by simp) (fun p h => ?_) (fun s t _ _ a b h => ?_) (fun s t _ _ a _ h => ?_) fun q _ => h q
  · rw [sk_say, sk_say, h p (p_lt_say p) (oc_say.mpr rfl)]; rfl
  · rw [sk_seq, sk_seq, a fun q l o => h q (l.trans (pa_lt_seq _ _).1) (oc_seq.mpr (.inl o)), b fun q l o => h q (l.trans (pa_lt_seq _ _).2) (oc_seq.mpr (.inr o))]
  · rw [sk_loop, sk_loop, a fun q l o => h q (l.trans (pa_lt_loop _ _).1) (oc_loop.mpr o)]

/-- The letters i and j correspond in t. -/
def Cor (f : 𝔐.N → 𝔐.N) (i j t : 𝔐.N) : Prop := ∀ q, q < t → Oc q t → (f q = j ↔ q = i)
include hf in
theorem sig_cor : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cor f i j (v 0) := by unfold Cor; rdd [sig_oc.ap2, hf.app1]
theorem Cor.of (h : ∀ q, Oc q t → (f q = j ↔ q = i)) : Cor f i j t := fun q _ => h q
theorem cor_say : Cor f i j (say p) → (f p = j ↔ p = i) := fun h => h p (p_lt_say p) (oc_say.mpr rfl)
theorem cor_seq (h : Cor f i j (seq s t)) : Cor f i j s ∧ Cor f i j t :=
  ⟨fun q l o => h q (l.trans (pa_lt_seq _ _).1) (oc_seq.mpr (.inl o)), fun q l o => h q (l.trans (pa_lt_seq _ _).2) (oc_seq.mpr (.inr o))⟩
theorem cor_loop (h : Cor f i j (loop s t)) : Cor f i j s := fun q l o => h q (l.trans (pa_lt_loop _ _).1) (oc_loop.mpr o)

theorem sk_sl (w : Ws t) (w' : Ws t') (h : sk hf t = sk hg t') (c : Cor f i j t) (hi : ∀ p, g p = p) : sk hf (sl i t) = sk hg (sl j t') ∧ sk hf (sn i t) = sk hg (sn j t') := by
  refine w.ind (R := fun t t' _ _ => Ws t' → sk hf t = sk hg t' → Cor f i j t → sk hf (sl i t) = sk hg (sl j t') ∧ sk hf (sn i t) = sk hg (sn j t'))
    (by rdd [sig_ws.ap1, (sig_cor hf).ap1, (fn_sk hf).app1, (fn_sk hg).app1, fn_sl.app2, fn_sn.app2])
    (fun t' _ _ w h _ => ?_) (fun p t' _ _ w h c => ?_) (fun s r _ _ a b t' _ _ w h c => ?_) (fun s r _ _ a _ t' _ _ w h c => ?_) t' 0 0 w' h c
  · rw [sk_inv0 hg w ((sk_nil hf).symm.trans h)]; simp
  · obtain ⟨q, rfl, e⟩ := sk_inv1 hg w ((sk_say hf).symm.trans h)
    rw [hi] at e; subst e
    simp only [sl_say, sn_say, cor_say c]
    split_ifs <;> simp [hi]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv2 hg w ((sk_seq hf).symm.trans h)
    obtain ⟨c1, c2⟩ := cor_seq c
    have A := a _ 0 0 ws e c1; have B := b _ 0 0 wr e' c2
    simp only [sl_seq, sn_seq, sk_seq, A, B, and_self]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv3 hg w ((sk_loop hf).symm.trans h)
    have A := a _ 0 0 ws e (cor_loop c)
    simp only [sl_loop, sn_loop, sk_loop, A, e', and_self]

/-- **The skeleton of `proc i x t` depends only on those of x and t**, also with a renaming f of the base letters, if i and j correspond. -/
theorem sk_proc (w : Ws t) (w' : Ws t') (h : sk hf t = sk hg t') (c : Cor f i j t) (hi : ∀ p, g p = p) (hx : sk hf x = sk hg x') : sk hf (proc i x t) = sk hg (proc j x' t') := by
  refine w.ind (R := fun t t' x x' => Ws t' → sk hf t = sk hg t' → Cor f i j t → sk hf x = sk hg x' → sk hf (proc i x t) = sk hg (proc j x' t'))
    (by rdd [sig_ws.ap1, (sig_cor hf).ap1, (fn_sk hf).app1, (fn_sk hg).app1, fn_proc.app3])
    (fun t' x x' w h _ hx => ?_) (fun p t' x x' w h c hx => ?_) (fun s r _ _ a b t' x x' w h c hx => ?_) (fun s r vs vr a _ t' x x' w h c hx => ?_) t' x x' w' h c hx
  · rw [sk_inv0 hg w ((sk_nil hf).symm.trans h), proc_nil, proc_nil, hx]
  · obtain ⟨q, rfl, e⟩ := sk_inv1 hg w ((sk_say hf).symm.trans h)
    rw [hi] at e; subst e
    simp only [proc_say, cor_say c]
    split_ifs <;> simp [hi, hx]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv2 hg w ((sk_seq hf).symm.trans h)
    obtain ⟨c1, c2⟩ := cor_seq c
    rw [proc_seq, proc_seq]
    exact b _ _ _ wr e' c2 (a _ _ _ ws e c1 hx)
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sk_inv3 hg w ((sk_loop hf).symm.trans h)
    obtain ⟨A, B⟩ := sk_sl hf hg vs ws e (cor_loop c) hi
    have l1 : lv r = 0 ↔ lv r' = 0 := by rw [← cf_live_ws vr, ← cf_live_ws wr, e']
    have l2 := lv_sk hf hg (ws_sl (i := i) vs) (ws_sl (i := j) ws) A
    simp only [proc_loop, l1, l2]
    split_ifs
    · exact a _ _ _ ws e (cor_loop c) hx
    · simp [hx, B, e']
    · simp [hx, B, e', cf_sk hf hg (ws_sl vs) (ws_sl ws) A]
end

/-! ### Words -/

theorem rd_ne (h : w ≠ 0) (i : 𝔐.N) : rd i w = proc i (say (hd w)) (rd (i + 1) (tl w)) := by rw [rd, rd_ex.choose_spec.2, if_neg h]; rfl
theorem leng_ne (h : w ≠ 0) : leng w = leng (tl w) + 1 := by rw [leng, leng_ex.choose_spec.2, if_neg h]; rfl
theorem leng_eq : leng w = 0 ↔ w = 0 := ⟨fun h => by_contra fun k => succ_ne_zero _ ((leng_ne k).symm.trans h), fun h => by rw [h, leng_nil]⟩
theorem nth_hd (h : w ≠ 0) : nth w 0 = hd w := by rw [nth_def, if_neg h, if_pos rfl]
theorem nth_tl (h : w ≠ 0) (k : 𝔐.N) : nth w (k + 1) = nth (tl w) k := by rw [nth_def, if_neg h, if_neg (succ_ne_zero _), pd_succ]
theorem succ_lt_leng (h : w ≠ 0) {k : 𝔐.N} : k + 1 < leng w ↔ k < leng (tl w) := by rw [leng_ne h]; exact add_lt_add_iff_right 1
theorem zero_lt_leng (h : w ≠ 0) : 0 < leng w := by rw [leng_ne h]; exact lt_of_le_of_ne _root_.zero_le (succ_ne_zero _).symm

theorem ws_rd (d w : 𝔐.N) : Ws (rd d w) := by
  refine strong2 (R := fun w d => Ws (rd d w)) (by rdd [sig_ws.ap1, fn_rd.app2]) (fun w ih d => ?_) w d
  by_cases h : w = 0
  · rw [h, rd_nil]; exact ws_nil
  · rw [rd_ne h]; exact ws_proc (ih _ (tl_lt h) _) (ws_say _)

/-- **(BL)**: a base letter of `rd d w` is a letter of w. -/
theorem oc_rd (h : Oc q (rd d w)) : ∃ k, k < leng w ∧ nth w k = q := by
  refine strong2 (R := fun w d => Oc q (rd d w) → ∃ k, k < leng w ∧ nth w k = q) (by rdd [sig_oc.ap2, fn_rd.app2, fn_leng.app1, fn_nth.app2]) (fun w ih d h => ?_) w d h
  by_cases w0 : w = 0
  · rw [w0, rd_nil] at h; exact absurd h oc_nil
  · rw [rd_ne w0] at h
    rcases oc_proc (ws_rd _ _) h with h | ⟨h, -⟩
    · exact ⟨0, zero_lt_leng w0, by rw [nth_hd w0]; exact oc_say.mp h⟩
    · obtain ⟨k, l, e⟩ := ih _ (tl_lt w0) _ h
      exact ⟨k + 1, (succ_lt_leng w0).mpr l, by rw [nth_tl w0, e]⟩

/-- w is scoped at d: the letter number k is < d + k. -/
def Scp (d w : 𝔐.N) : Prop := ∀ k, k < leng w → nth w k < d + k
theorem sig_scp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Scp (v 0) (v 1) := by unfold Scp; rdd [fn_leng.app1, fn_nth.app2]
theorem Scp.tl (h : Scp d w) (w0 : w ≠ 0) : Scp (d + 1) (tl w) := fun k l => by
  have := h (k + 1) ((succ_lt_leng w0).mpr l)
  rwa [nth_tl w0, show d + (k + 1) = d + 1 + k by ac_rfl] at this
/-- **(BL)**: the base letters of `rd d w` are < d, for w scoped at d. -/
theorem oc_rd_lt (s : Scp d w) (h : Oc q (rd d w)) : q < d := by
  refine strong2 (R := fun w d => Scp d w → Oc q (rd d w) → q < d) (by rdd [sig_oc.ap2, fn_rd.app2, sig_scp.ap2]) (fun w ih d s h => ?_) w d s h
  by_cases w0 : w = 0
  · rw [w0, rd_nil] at h; exact absurd h oc_nil
  · rw [rd_ne w0] at h
    rcases oc_proc (ws_rd _ _) h with h | ⟨h, n⟩
    · have := s 0 (zero_lt_leng w0)
      rwa [nth_hd w0, _root_.add_zero, oc_say.mp h] at this
    · exact lt_of_le_of_ne ((lt_succ_le _ _).mp (ih _ (tl_lt w0) _ (s.tl w0) h)) n

/-- One letter p, read at d, corresponds to f p, read at j. -/
def Let (f : 𝔐.N → 𝔐.N) (d j p : 𝔐.N) : Prop := p < d ∧ f p < j ∨ d ≤ p ∧ f p + d = j + p
/-- **(REN)**: w′ is w with the letters renamed by f, and each letter p of w has p < d and f p < j, or p ≥ d and f p = j + (p - d). Then the skeleton of the reading of w′ at j is that of the reading of w at d, with f applied to the base letters. -/
theorem sk_rd {f : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (l : leng w' = leng w) (h : ∀ k, k < leng w → nth w' k = f (nth w k) ∧ Let f d j (nth w k)) :
    sk hf (rd d w) = sk fn_ident (rd j w') := by
  refine strong4 (R := fun w w' d j => leng w' = leng w → (∀ k, k < leng w → nth w' k = f (nth w k) ∧ Let f d j (nth w k)) → sk hf (rd d w) = sk fn_ident (rd j w'))
    (by unfold Let; rdd [fn_leng.app1, fn_nth.app2, fn_rd.app2, hf.app1, (fn_sk hf).app1, (fn_sk fn_ident).app1]) (fun w ih w' d j l h => ?_) w w' d j l h
  by_cases w0 : w = 0
  · rw [w0, leng_nil, leng_eq] at l; rw [w0, l]; simp
  have w0' : w' ≠ 0 := fun e => w0 (by rw [e, leng_nil] at l; exact leng_eq.mp l.symm)
  have h' (k : 𝔐.N) (lk : k < leng (tl w)) := h (k + 1) ((succ_lt_leng w0).mpr lk)
  simp only [nth_tl w0, nth_tl w0'] at h'
  rw [rd_ne w0, rd_ne w0']
  refine sk_proc hf fn_ident (ws_rd _ _) (ws_rd _ _) (ih _ (tl_lt w0) _ _ _ ?_ fun k lk => ⟨(h' k lk).1, ?_⟩) (Cor.of fun q o => ?_) (fun _ => rfl) ?_
  · rw [leng_ne w0, leng_ne w0'] at l; exact add_right_cancel l
  · rcases (h' k lk).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨a.trans (lt_succ_self _), b.trans (lt_succ_self _)⟩
    · rcases a.eq_or_lt with a | a
      · refine .inl ⟨a ▸ lt_succ_self _, ?_⟩
        rw [← a] at b ⊢; rw [add_right_cancel b]; exact lt_succ_self _
      · exact .inr ⟨(succ_le _ _).mpr a, by rw [← _root_.add_assoc, b]; ac_rfl⟩
  · obtain ⟨k, lk, rfl⟩ := oc_rd o
    rcases (h' k lk).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact iff_of_false b.ne a.ne
    · exact ⟨fun e => by rw [e] at b; exact (add_left_cancel b).symm, fun e => by rw [e] at b ⊢; exact add_right_cancel b⟩
  · rw [sk_say, sk_say, ← nth_hd w0, ← nth_hd w0', (h 0 (zero_lt_leng w0)).1]; rfl
end

end LogicUnity.CrossRepo.WeakBase.Skl
