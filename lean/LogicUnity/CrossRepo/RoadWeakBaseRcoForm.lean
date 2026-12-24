import LogicUnity.CrossRepo.RoadWeakBaseUrdSum

/-!
# WEAK BASE, the tree of a reading, part 1: renaming the letters of a word changes the script of the word only by the renaming, in every model of RCA₀

`er t`: the script t with every letter replaced by 0. `sx f t`: the base letters q of t are renamed to f q, and each exponent r is replaced by er r. (`Skl.sk` keeps of an exponent only its notation cnf(r); the tree of a script needs its form.)
* **`sx_rd`**: (REN) for `sx`: words with corresponding letters have scripts of one form. The proof is that of `Skl.sk_rd`, with er in place of cnf.
* `sA_two`, **`sA_eq`**: two words of one length whose letters are links to the same places, or name equal trees, have the same tree of the script. (`Urd.sum_eq` says this for the sums.)
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rco
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Skl Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem er_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t 0 (say 0) (seq (F i (pa t)) (F i (pb t))) (loop (F i (pa t)) (F i (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ _ => say 0) (b := fun _ _ x y => seq x y) (c := fun _ _ x y => loop x y) (.const _) (by sdd) (by sdd) (by sdd)
/-- The script t with every letter replaced by 0. -/
noncomputable def er (t : 𝔐.N) : 𝔐.N := er_ex.choose 0 t
theorem fn_er : Fn fun v : Fin 1 → 𝔐.N => er (v 0) := (er_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
section
variable {q p i j s t u t' u' x x' E E' w w' d : 𝔐.N}
@[simp] theorem er_nil : er (0 : 𝔐.N) = 0 := by rw [er, er_ex.choose_spec.2, scr_nil]
@[simp] theorem er_say : er (say p) = say 0 := by rw [er, er_ex.choose_spec.2, scr_say]
@[simp] theorem er_seq : er (seq s t) = seq (er s) (er t) := by rw [er, er_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem er_loop : er (loop s t) = loop (er s) (er t) := by rw [er, er_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl
theorem lv_er (w : Ws t) : lv (er t) = 0 ↔ lv t = 0 := by
  rw [← not_iff_not]
  refine w.ind1 (R := fun t => ¬ lv (er t) = 0 ↔ ¬ lv t = 0) (by rdd [fn_er.app1, fn_lv.app1]) (by simp) (fun p => by simp) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_)
  · rw [er_seq]; exact (lv_seq _ _).trans ((or_congr a b).trans (lv_seq _ _).symm)
  · rw [er_loop, lv_loop, lv_loop]; exact a
/-- The tree of an exponent does not see the letters. -/
theorem sA_er (w : Ws t) : sA 0 (er t) = sA 0 t := by
  refine w.ind1 (R := fun t => sA 0 (er t) = sA 0 t) (by rdd [fn_er.app1, fn_sA.app2]) (by simp) (fun p => by rw [er_say, sA_say', sA_say']) (fun s t _ _ a b => by rw [er_seq, sA_seq, sA_seq, a, b]) (fun s t vs _ a b => ?_)
  rw [er_loop, sA_loop, sA_loop, a, b]
  by_cases c : lv s = 0
  · rw [if_pos c, if_pos ((lv_er vs).mpr c)]
  · rw [if_neg c, if_neg fun h => c ((lv_er vs).mp h)]

/-! ### The form of a script -/

section
variable {f g : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0))
include hf in
theorem sx_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t 0 (say (f (tl t))) (seq (F i (pa t)) (F i (pb t))) (loop (F i (pa t)) (er (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ t => say (f (tl t))) (b := fun _ _ x y => seq x y) (c := fun _ t x _ => loop x (er (pb t))) (.const _) (by sdd [hf.app1]) (by sdd) (by sdd [fn_er.app1])
/-- **The form** of t, with the base letters renamed by f. -/
noncomputable def sx (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (t : 𝔐.N) : 𝔐.N := (sx_ex hf).choose 0 t
theorem fn_sx : Fn fun v : Fin 1 → 𝔐.N => sx hf (v 0) := (sx_ex hf).choose_spec.1.app2 (.const 0) (.var 0)
@[simp] theorem sx_nil : sx hf 0 = 0 := by rw [sx, (sx_ex hf).choose_spec.2, scr_nil]
@[simp] theorem sx_say : sx hf (say p) = say (f p) := by rw [sx, (sx_ex hf).choose_spec.2, scr_say, tl_say]
@[simp] theorem sx_seq : sx hf (seq s t) = seq (sx hf s) (sx hf t) := by rw [sx, (sx_ex hf).choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem sx_loop : sx hf (loop s t) = loop (sx hf s) (er t) := by rw [sx, (sx_ex hf).choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl

theorem sx_inv0 (w : Ws t) (h : 0 = sx hf t) : t = 0 := by
  rcases w.cases with e | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · exact e
  · exact absurd (h.trans (sx_say hf)).symm (say_ne _)
  · exact absurd (h.trans (sx_seq hf)).symm (seq_ne _ _)
  · exact absurd (h.trans (sx_loop hf)).symm (loop_ne _ _)
theorem sx_inv1 (w : Ws t) (h : say q = sx hf t) : ∃ p, t = say p ∧ f p = q := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact ⟨p, rfl, (say_inj.mp (h.trans (sx_say hf))).symm⟩
  · exact absurd (h.trans (sx_seq hf)) say_ne_seq
  · exact absurd (h.trans (sx_loop hf)) say_ne_loop
theorem sx_inv2 (w : Ws t) (h : seq p q = sx hf t) : ∃ s r, t = seq s r ∧ Ws s ∧ Ws r ∧ p = sx hf s ∧ q = sx hf r := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact absurd (h.trans (sx_say hf)).symm say_ne_seq
  · have := seq_inj.mp (h.trans (sx_seq hf)); have k := ws_seq.mp w
    exact ⟨s, r, rfl, k.1, k.2, this.1, this.2⟩
  · exact absurd (h.trans (sx_loop hf)) seq_ne_loop
theorem sx_inv3 (w : Ws t) (h : loop p q = sx hf t) : ∃ s r, t = loop s r ∧ Ws s ∧ Ws r ∧ p = sx hf s ∧ q = er r := by
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · simp at h
  · exact absurd (h.trans (sx_say hf)).symm say_ne_loop
  · exact absurd (h.trans (sx_seq hf)).symm seq_ne_loop
  · have := loop_inj.mp (h.trans (sx_loop hf)); have k := ws_loop.mp w
    exact ⟨s, r, rfl, k.1, k.2, this.1, this.2⟩

/-- er depends only on the form, and not on the letters. -/
theorem er_sx (w : Ws t) (w' : Ws t') (h : sx hf t = sx hg t') : er t = er t' := by
  refine w.ind (R := fun t t' _ _ => Ws t' → sx hf t = sx hg t' → er t = er t') (by rdd [sig_ws.ap1, (fn_sx hf).app1, (fn_sx hg).app1, fn_er.app1])
    (fun t' _ _ w h => ?_) (fun p t' _ _ w h => ?_) (fun s r _ _ a b t' _ _ w h => ?_) (fun s r _ _ a _ t' _ _ w h => ?_) t' 0 0 w' h
  · rw [sx_inv0 hg w ((sx_nil hf).symm.trans h)]
  · obtain ⟨q, rfl, -⟩ := sx_inv1 hg w ((sx_say hf).symm.trans h); simp
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv2 hg w ((sx_seq hf).symm.trans h)
    rw [er_seq, er_seq, a _ 0 0 ws e, b _ 0 0 wr e']
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv3 hg w ((sx_loop hf).symm.trans h)
    rw [er_loop, er_loop, a _ 0 0 ws e, e']
theorem lv_sx (w : Ws t) (w' : Ws t') (h : sx hf t = sx hg t') : lv t = 0 ↔ lv t' = 0 := by
  rw [← lv_er w, ← lv_er w', er_sx hf hg w w' h]
theorem sx_sl (w : Ws t) (w' : Ws t') (h : sx hf t = sx hg t') (c : Cor f i j t) (hi : ∀ p, g p = p) : sx hf (sl i t) = sx hg (sl j t') ∧ sx hf (sn i t) = sx hg (sn j t') := by
  refine w.ind (R := fun t t' _ _ => Ws t' → sx hf t = sx hg t' → Cor f i j t → sx hf (sl i t) = sx hg (sl j t') ∧ sx hf (sn i t) = sx hg (sn j t'))
    (by rdd [sig_ws.ap1, (sig_cor hf).ap1, (fn_sx hf).app1, (fn_sx hg).app1, fn_sl.app2, fn_sn.app2])
    (fun t' _ _ w h _ => ?_) (fun p t' _ _ w h c => ?_) (fun s r _ _ a b t' _ _ w h c => ?_) (fun s r _ _ a _ t' _ _ w h c => ?_) t' 0 0 w' h c
  · rw [sx_inv0 hg w ((sx_nil hf).symm.trans h)]; simp
  · obtain ⟨q, rfl, e⟩ := sx_inv1 hg w ((sx_say hf).symm.trans h)
    rw [hi] at e; subst e
    simp only [sl_say, sn_say, cor_say c]
    split_ifs <;> simp [hi]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv2 hg w ((sx_seq hf).symm.trans h)
    obtain ⟨c1, c2⟩ := cor_seq c
    have A := a _ 0 0 ws e c1; have B := b _ 0 0 wr e' c2
    simp only [sl_seq, sn_seq, sx_seq, A, B, and_self]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv3 hg w ((sx_loop hf).symm.trans h)
    have A := a _ 0 0 ws e (cor_loop c)
    simp only [sl_loop, sn_loop, sx_loop, A, e', and_self]

/-- **The form of `proc i x t` depends only on those of x and t**, also with a renaming f of the base letters, if i and j correspond. -/
theorem sx_proc (w : Ws t) (w' : Ws t') (h : sx hf t = sx hg t') (c : Cor f i j t) (hi : ∀ p, g p = p) (hx : sx hf x = sx hg x') : sx hf (proc i x t) = sx hg (proc j x' t') := by
  refine w.ind (R := fun t t' x x' => Ws t' → sx hf t = sx hg t' → Cor f i j t → sx hf x = sx hg x' → sx hf (proc i x t) = sx hg (proc j x' t'))
    (by rdd [sig_ws.ap1, (sig_cor hf).ap1, (fn_sx hf).app1, (fn_sx hg).app1, fn_proc.app3])
    (fun t' x x' w h _ hx => ?_) (fun p t' x x' w h c hx => ?_) (fun s r _ _ a b t' x x' w h c hx => ?_) (fun s r vs vr a _ t' x x' w h c hx => ?_) t' x x' w' h c hx
  · rw [sx_inv0 hg w ((sx_nil hf).symm.trans h), proc_nil, proc_nil, hx]
  · obtain ⟨q, rfl, e⟩ := sx_inv1 hg w ((sx_say hf).symm.trans h)
    rw [hi] at e; subst e
    simp only [proc_say, cor_say c]
    split_ifs <;> simp [hi, hx]
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv2 hg w ((sx_seq hf).symm.trans h)
    obtain ⟨c1, c2⟩ := cor_seq c
    rw [proc_seq, proc_seq]
    exact b _ _ _ wr e' c2 (a _ _ _ ws e c1 hx)
  · obtain ⟨s', r', rfl, ws, wr, e, e'⟩ := sx_inv3 hg w ((sx_loop hf).symm.trans h)
    obtain ⟨A, B⟩ := sx_sl hf hg vs ws e (cor_loop c) hi
    have l1 : lv r = 0 ↔ lv r' = 0 := by rw [← lv_er vr, ← lv_er wr, e']
    have l2 := lv_sx hf hg (ws_sl (i := i) vs) (ws_sl (i := j) ws) A
    simp only [proc_loop, l1, l2]
    split_ifs
    · exact a _ _ _ ws e (cor_loop c) hx
    · simp [hx, B, e']
    · simp [hx, B, e', er_sx hf hg (ws_sl vs) (ws_sl ws) A]

end

/-! ### Words -/

/-- **(REN)**: w′ is w with the letters renamed by f, and each letter p of w has p < d and f p < j, or p ≥ d and f p = j + (p - d). Then the form of the reading of w′ at j is that of the reading of w at d, with f applied to the base letters. -/
theorem sx_rd {f : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (l : leng w' = leng w) (h : ∀ k, k < leng w → nth w' k = f (nth w k) ∧ Let f d j (nth w k)) :
    sx hf (rd d w) = sx fn_ident (rd j w') := by
  refine strong4 (R := fun w w' d j => leng w' = leng w → (∀ k, k < leng w → nth w' k = f (nth w k) ∧ Let f d j (nth w k)) → sx hf (rd d w) = sx fn_ident (rd j w'))
    (by unfold Let; rdd [fn_leng.app1, fn_nth.app2, fn_rd.app2, hf.app1, (fn_sx hf).app1, (fn_sx fn_ident).app1]) (fun w ih w' d j l h => ?_) w w' d j l h
  by_cases w0 : w = 0
  · rw [w0, leng_nil, leng_eq] at l; rw [w0, l]; simp
  have w0' : w' ≠ 0 := fun e => w0 (by rw [e, leng_nil] at l; exact leng_eq.mp l.symm)
  have h' (k : 𝔐.N) (lk : k < leng (tl w)) := h (k + 1) ((succ_lt_leng w0).mpr lk)
  simp only [nth_tl w0, nth_tl w0'] at h'
  rw [rd_ne w0, rd_ne w0']
  refine sx_proc hf fn_ident (ws_rd _ _) (ws_rd _ _) (ih _ (tl_lt w0) _ _ _ ?_ fun k lk => ⟨(h' k lk).1, ?_⟩) (Cor.of fun q o => ?_) (fun _ => rfl) ?_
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
  · rw [sx_say, sx_say, ← nth_hd w0, ← nth_hd w0', (h 0 (zero_lt_leng w0)).1]; rfl

/-! ### The tree of a script -/

theorem sA_two {f g : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (w : Ws t) (wu : Ws u) (wu' : Ws u') (h : sx hf t = sx fn_ident u) (h' : sx hg t = sx fn_ident u')
    (a : ∀ q, Oc q t → f q < leng E ∧ g q < leng E' ∧ nth E (f q) = nth E' (g q)) : sA E u = sA E' u' := by
  refine w.ind (R := fun t u u' _ => (∀ q, q < t → Oc q t → f q < leng E ∧ g q < leng E' ∧ nth E (f q) = nth E' (g q)) → Ws u → Ws u' → sx hf t = sx fn_ident u → sx hg t = sx fn_ident u' → sA E u = sA E' u')
    (by rdd [sig_ws.ap1, sig_oc.ap2, hf.app1, hg.app1, fn_leng.app1, fn_nth.app2, (fn_sx hf).app1, (fn_sx hg).app1, (fn_sx fn_ident).app1, fn_sA.app2])
    (fun u u' _ _ w w' h h' => ?_) (fun p u u' _ a w w' h h' => ?_) (fun s r _ _ A B u u' _ a w w' h h' => ?_) (fun s r vs _ A _ u u' _ a w w' h h' => ?_) u u' 0 (fun q _ => a q) wu wu' h h'
  · rw [sx_inv0 _ w ((sx_nil _).symm.trans h), sx_inv0 _ w' ((sx_nil _).symm.trans h'), sA_nil, sA_nil]
  · obtain ⟨q, rfl, e⟩ := sx_inv1 _ w ((sx_say _).symm.trans h)
    obtain ⟨q', rfl, e'⟩ := sx_inv1 _ w' ((sx_say _).symm.trans h')
    obtain ⟨b, b', c⟩ := a p (p_lt_say p) (oc_say.mpr rfl)
    rw [show q = f p from e, show q' = g p from e', sA_say, sA_say, if_pos b, if_pos b', c]
  · obtain ⟨s1, r1, rfl, ws, wr, e, e'⟩ := sx_inv2 _ w ((sx_seq _).symm.trans h)
    obtain ⟨s2, r2, rfl, ws', wr', f1, f2⟩ := sx_inv2 _ w' ((sx_seq _).symm.trans h')
    rw [sA_seq, sA_seq, A _ _ 0 (fun q l o => a q (l.trans (pa_lt_seq _ _).1) (oc_seq.mpr (.inl o))) ws ws' e f1, B _ _ 0 (fun q l o => a q (l.trans (pa_lt_seq _ _).2) (oc_seq.mpr (.inr o))) wr wr' e' f2]
  · obtain ⟨s1, r1, rfl, ws, wr, e, e'⟩ := sx_inv3 _ w ((sx_loop _).symm.trans h)
    obtain ⟨s2, r2, rfl, ws', wr', f1, f2⟩ := sx_inv3 _ w' ((sx_loop _).symm.trans h')
    have l1 := (lv_sx _ _ vs ws e).symm.trans (lv_sx _ _ vs ws' f1)
    have l2 : sA 0 r1 = sA 0 r2 := by rw [← sA_er wr, ← sA_er wr', ← e', ← f2]
    rw [sA_loop, sA_loop, A _ _ 0 (fun q l o => a q (l.trans (pa_lt_loop _ _).1) (oc_loop.mpr o)) ws ws' e f1, l2]
    simp only [l1]

/-- **Related words have equal trees of their scripts.** -/
theorem sA_eq (l : leng w = leng w') (hw : Scp (leng E) w) (h : ∀ r, r < leng w → Lr (leng E) (leng E') E E' (nth w r) (nth w' r)) : sA E (rd (leng E) w) = sA E' (rd (leng E') w') := by
  obtain ⟨x, lx, hx⟩ := wdx (leng E) w
  have link (r : 𝔐.N) (hr : r < leng w) (c : ¬ nth w r < leng E) : mns (nth w r) (leng E) < r := by
    have := hw r hr
    rw [← mns_add (not_lt.mp c)] at this; exact lt_of_add_lt_add_left this
  have s1 : sx (fn_ren (leng w) w (leng E)) (rd (leng w) x) = sx fn_ident (rd (leng E) w) := by
    refine sx_rd _ lx.symm fun r hr => ?_
    rw [lx] at hr
    rw [hx r hr]
    by_cases c : nth w r < leng E
    · rw [if_pos c, Let, ren_lt hr]; exact ⟨rfl, .inl ⟨hr, c⟩⟩
    · rw [if_neg c, Let, ren_ge]
      exact ⟨(mns_add (not_lt.mp c)).symm, .inr ⟨le_self_add, by ac_rfl⟩⟩
  have s2 : sx (fn_ren (leng w) w' (leng E')) (rd (leng w) x) = sx fn_ident (rd (leng E') w') := by
    refine sx_rd _ (l.symm.trans lx.symm) fun r hr => ?_
    rw [lx] at hr
    rw [hx r hr]
    rcases h r hr with ⟨c, c', -⟩ | ⟨c, c', e⟩
    · rw [if_pos c, Let, ren_lt hr]; exact ⟨rfl, .inl ⟨hr, c'⟩⟩
    · rw [if_neg c.not_gt, Let, ren_ge, e]
      exact ⟨(mns_add c').symm, .inr ⟨le_self_add, by ac_rfl⟩⟩
  have sx : Scp (leng w) x := fun r hr => by
    rw [lx] at hr; rw [hx r hr]; split_ifs with c
    · exact hr.trans_le le_self_add
    · exact add_lt_add_right (link r hr c) _
  refine sA_two (fn_ren (leng w) w (leng E)) (fn_ren (leng w) w' (leng E')) (ws_rd _ _) (ws_rd _ _) (ws_rd _ _) s1 s2 fun q o => ?_
  have hq := oc_rd_lt sx o
  obtain ⟨r, hr, e⟩ := oc_rd o
  rw [lx] at hr
  rw [hx r hr] at e
  by_cases c : nth w r < leng E
  · rw [if_pos c] at e; subst e
    rw [ren_lt hr, ren_lt hr]
    rcases h r hr with k | ⟨k, -⟩
    · exact k
    · exact absurd c k.not_gt
  · rw [if_neg c] at e; exact absurd (e ▸ le_self_add) hq.not_ge
end

end LogicUnity.CrossRepo.WeakBase.Rco
