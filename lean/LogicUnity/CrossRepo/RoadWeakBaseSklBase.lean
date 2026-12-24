import LogicUnity.CrossRepo.RoadWeakBaseFinCanon

/-!
# WEAK BASE, finite objects: scripts and their base letters, in every model of RCA₀ (section 8, first part)

Finite proof, section 8, (BL), on the codes of `RoadWeakBaseFinScript`.
* `Ws t`: t is a script (each number is read as one, but only these are built by the four constructors); `Ws.ind`: induction on scripts, for a bounded formula with three universally quantified numbers (Π⁰₁).
* `Oc q t`: q is a base letter of t, that is, `sl q t` is live. Clauses: `oc_nil`, `oc_say`, `oc_seq`, `oc_loop`.
* `On i t`: all base letters of t are i, that is, `sn i t` is dead. Clauses: `on_nil`, `on_say`, `on_seq`, `on_loop`; `on_iff`.
* **(BL)** for one step: `oc_proc`.
All inductions are for Π⁰₁ formulas.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Skl
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Scripts built by the constructors -/

theorem nrm_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t 0 (say (tl t)) (seq (F i (pa t)) (F i (pb t))) (loop (F i (pa t)) (F i (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ t => say (tl t)) (b := fun _ _ x y => seq x y) (c := fun _ _ x y => loop x y) (.const _) (by sdd) (by sdd) (by sdd)
/-- The script t, built again by the constructors. -/
noncomputable def nrm (t : 𝔐.N) : 𝔐.N := nrm_ex.choose 0 t
theorem fn_nrm : Fn fun v : Fin 1 → 𝔐.N => nrm (v 0) := (nrm_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
theorem nrm_def (t : 𝔐.N) : nrm t = scr t 0 (say (tl t)) (seq (nrm (pa t)) (nrm (pb t))) (loop (nrm (pa t)) (nrm (pb t))) := nrm_ex.choose_spec.2 0 t

theorem say_inj {p q : 𝔐.N} : say p = say q ↔ p = q := cons_inj.trans (and_iff_right rfl)
theorem seq_inj {s t s' t' : 𝔐.N} : seq s t = seq s' t' ↔ s = s' ∧ t = t' := by simp only [seq, cons_inj, true_and]
theorem loop_inj {s t s' t' : 𝔐.N} : loop s t = loop s' t' ↔ s = s' ∧ t = t' := by simp only [loop, cons_inj, true_and]
theorem say_ne_seq {p s t : 𝔐.N} : say p ≠ seq s t := fun h => one_ne (cons_inj.mp h).1.symm
theorem say_ne_loop {p s t : 𝔐.N} : say p ≠ loop s t := fun h => two_ne.1 (cons_inj.mp h).1.symm
theorem seq_ne_loop {s t s' t' : 𝔐.N} : seq s t ≠ loop s' t' := fun h => two_ne.2 (cons_inj.mp h).1.symm

/-- t is a script. -/
def Ws (t : 𝔐.N) : Prop := nrm t = t
theorem sig_ws : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ws (v 0) := by unfold Ws; rdd [fn_nrm.app1]
@[simp] theorem ws_nil : Ws (0 : 𝔐.N) := by rw [Ws, nrm_def, scr_nil]
@[simp] theorem ws_say (p : 𝔐.N) : Ws (say p) := by rw [Ws, nrm_def, scr_say, tl_say]
@[simp] theorem ws_seq {s t : 𝔐.N} : Ws (seq s t) ↔ Ws s ∧ Ws t := by rw [Ws, nrm_def, scr_seq, pa_seq, pb_seq, seq_inj]; rfl
@[simp] theorem ws_loop {s t : 𝔐.N} : Ws (loop s t) ↔ Ws s ∧ Ws t := by rw [Ws, nrm_def, scr_loop, pa_loop, pb_loop, loop_inj]; rfl

theorem pa_lt_seq (s t : 𝔐.N) : s < seq s t ∧ t < seq s t := ⟨by simpa using pa_lt (seq_ne s t), by simpa using pb_lt (seq_ne s t)⟩
theorem pa_lt_loop (s t : 𝔐.N) : s < loop s t ∧ t < loop s t := ⟨by simpa using pa_lt (loop_ne s t), by simpa using pb_lt (loop_ne s t)⟩

theorem Ws.cases {t : 𝔐.N} (h : Ws t) : t = 0 ∨ (∃ p, t = say p) ∨ (∃ s r, t = seq s r) ∨ ∃ s r, t = loop s r := by
  have e : t = _ := (h.symm.trans (nrm_def t))
  rw [scr] at e
  split_ifs at e with a b c
  · exact .inl a
  · exact .inr (.inl ⟨_, e⟩)
  · exact .inr (.inr (.inl ⟨_, _, e⟩))
  · exact .inr (.inr (.inr ⟨_, _, e⟩))

/-- Strong induction with three more numbers, all universally quantified. -/
theorem strong4 {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) (s : ∀ x, (∀ y, y < x → ∀ z w u, R y z w u) → ∀ z w u, R x z w u) : ∀ x z w u, R x z w u := by
  intro x z w u
  have := strong2 (R := fun x p => R x (fst p) (fst (snd p)) (snd (snd p))) (h.fn (σ := ![fun v => v 0, fun v => fst (v 1), fun v => fst (snd (v 1)), fun v => snd (snd (v 1))]) (by intro i; fin_cases i <;> simp <;> rdd))
    (fun x ih p => s x (fun y l z w u => by simpa using ih y l (pair z (pair w u))) _ _ _) x (pair z (pair w u))
  simpa using this

/-- **Induction on scripts.** -/
theorem Ws.ind {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) (h0 : ∀ x y z, R 0 x y z) (h1 : ∀ p x y z, R (say p) x y z)
    (h2 : ∀ s t, Ws s → Ws t → (∀ x y z, R s x y z) → (∀ x y z, R t x y z) → ∀ x y z, R (seq s t) x y z)
    (h3 : ∀ s t, Ws s → Ws t → (∀ x y z, R s x y z) → (∀ x y z, R t x y z) → ∀ x y z, R (loop s t) x y z) {t : 𝔐.N} (w : Ws t) : ∀ x y z, R t x y z := by
  refine fun x y z => strong4 (R := fun t x y z => Ws t → R t x y z) (by rdd [sig_ws.ap1, h]) (fun t ih x y z w => ?_) t x y z w
  rcases w.cases with rfl | ⟨p, rfl⟩ | ⟨s, r, rfl⟩ | ⟨s, r, rfl⟩
  · exact h0 _ _ _
  · exact h1 _ _ _ _
  · obtain ⟨a, b⟩ := ws_seq.mp w
    exact h2 _ _ a b (fun x y z => ih _ (pa_lt_seq _ _).1 x y z a) (fun x y z => ih _ (pa_lt_seq _ _).2 x y z b) _ _ _
  · obtain ⟨a, b⟩ := ws_loop.mp w
    exact h3 _ _ a b (fun x y z => ih _ (pa_lt_loop _ _).1 x y z a) (fun x y z => ih _ (pa_lt_loop _ _).2 x y z b) _ _ _

/-- Induction on scripts, without further numbers. -/
theorem Ws.ind1 {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (h0 : R 0) (h1 : ∀ p, R (say p))
    (h2 : ∀ s t, Ws s → Ws t → R s → R t → R (seq s t)) (h3 : ∀ s t, Ws s → Ws t → R s → R t → R (loop s t)) {t : 𝔐.N} (w : Ws t) : R t :=
  Ws.ind (R := fun t _ _ _ => R t) (h.ap1 (.var 0)) (fun _ _ _ => h0) (fun p _ _ _ => h1 p) (fun s t a b c d _ _ _ => h2 s t a b (c 0 0 0) (d 0 0 0)) (fun s t a b c d _ _ _ => h3 s t a b (c 0 0 0) (d 0 0 0)) w 0 0 0

/-! ### Base letters -/

/-- q is a base letter of t. -/
def Oc (q t : 𝔐.N) : Prop := lv (sl q t) ≠ 0
/-- All base letters of t are i. -/
def On (i t : 𝔐.N) : Prop := lv (sn i t) = 0
section
variable {q p i s t x : 𝔐.N}
@[simp] theorem oc_nil : ¬ Oc q 0 := by simp [Oc]
@[simp] theorem oc_say : Oc q (say p) ↔ p = q := by unfold Oc; rw [sl_say]; split_ifs with h <;> simp [h, one_ne]
@[simp] theorem oc_seq : Oc q (seq s t) ↔ Oc q s ∨ Oc q t := by unfold Oc; rw [sl_seq, lv_seq]
@[simp] theorem oc_loop : Oc q (loop s t) ↔ Oc q s := by unfold Oc; rw [sl_loop, lv_loop]
@[simp] theorem on_nil : On i 0 := by simp [On]
@[simp] theorem on_say : On i (say p) ↔ p = i := by unfold On; rw [sn_say]; split_ifs with h <;> simp [h, one_ne]
@[simp] theorem on_seq : On i (seq s t) ↔ On i s ∧ On i t := by unfold On; rw [sn_seq, ← not_iff_not, not_and_or]; exact lv_seq _ _
@[simp] theorem on_loop : On i (loop s t) ↔ On i s := by unfold On; rw [sn_loop, lv_loop]
theorem sig_oc : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Oc (v 0) (v 1) := by simp only [Oc, ne_eq]; rdd [fn_lv.app1, fn_sl.app2]
theorem sig_on : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => On (v 0) (v 1) := by unfold On; rdd [fn_lv.app1, fn_sn.app2]
theorem p_lt_say (p : 𝔐.N) : p < say p := by simpa using tl_lt (say_ne p)

theorem ws_sl (w : Ws t) : Ws (sl i t) := by
  refine w.ind1 (R := fun t => Ws (sl i t)) (by rdd [sig_ws.ap1, fn_sl.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ c a _ => ?_)
  · rw [sl_say]; split_ifs <;> simp
  · simp [a, b]
  · simp [a, c]
theorem ws_sn (w : Ws t) : Ws (sn i t) := by
  refine w.ind1 (R := fun t => Ws (sn i t)) (by rdd [sig_ws.ap1, fn_sn.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ c a _ => ?_)
  · rw [sn_say]; split_ifs <;> simp
  · simp [a, b]
  · simp [a, c]
theorem ws_proc (w : Ws t) (h : Ws x) : Ws (proc i x t) := by
  refine w.ind (R := fun t x _ _ => Ws x → Ws (proc i x t)) (by rdd [sig_ws.ap1, fn_proc.app3]) (by simp) (fun p x _ _ h => ?_) (fun s t _ _ a b x _ _ h => ?_) (fun s t c d a _ x _ _ h => ?_) x 0 0 h
  · rw [proc_say]; split_ifs <;> simp [h]
  · rw [proc_seq]; exact b _ 0 0 (a _ 0 0 h)
  · rw [proc_loop]; split_ifs
    · exact a _ 0 0 h
    · simp [h, d, ws_sn c]
    · simp [h, d, ws_sn c, ws_sl c]
/-- A base letter is smaller than the script. -/
theorem Oc.lt (w : Ws t) (h : Oc q t) : q < t := by
  refine w.ind1 (R := fun t => Oc q t → q < t) (by rdd [sig_oc.ap2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
  · rw [oc_say]; rintro rfl; exact p_lt_say _
  · rw [oc_seq]; exact fun h => h.elim (fun h => (a h).trans (pa_lt_seq _ _).1) fun h => (b h).trans (pa_lt_seq _ _).2
  · rw [oc_loop]; exact fun h => (a h).trans (pa_lt_loop _ _).1
theorem oc_sn (w : Ws t) : Oc q (sn i t) ↔ Oc q t ∧ q ≠ i := by
  refine w.ind1 (R := fun t => Oc q (sn i t) ↔ Oc q t ∧ q ≠ i) (by simp only [ne_eq]; rdd [sig_oc.ap2, fn_sn.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_)
  · rw [sn_say]; split_ifs with h
    · simp only [oc_nil, oc_say, false_iff]; exact fun k => k.2 (k.1.symm.trans h)
    · simp only [oc_say]; exact ⟨fun k => ⟨k, fun l => h (k.trans l)⟩, And.left⟩
  · simp only [sn_seq, oc_seq, a, b]; tauto
  · simp only [sn_loop, oc_loop, a]
theorem oc_sl (w : Ws t) (h : Oc q (sl i t)) : q = i ∧ Oc q t := by
  refine w.ind1 (R := fun t => Oc q (sl i t) → q = i ∧ Oc q t) (by rdd [sig_oc.ap2, fn_sl.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
  · rw [sl_say]; split_ifs with h
    · simp only [h, oc_say]; exact fun k => ⟨k.symm, k⟩
    · simp
  · simp only [sl_seq, oc_seq]; exact fun h => h.elim (fun h => ⟨(a h).1, .inl (a h).2⟩) fun h => ⟨(b h).1, .inr (b h).2⟩
  · simpa only [sl_loop, oc_loop] using a
theorem lv_iff (w : Ws t) : lv t ≠ 0 ↔ ∃ q, q < t ∧ Oc q t := by
  refine ⟨fun h => ?_, ?_⟩
  · refine w.ind1 (R := fun t => lv t ≠ 0 → ∃ q, q < t ∧ Oc q t) (by simp only [ne_eq]; rdd [sig_oc.ap2, fn_lv.app1]) (by simp) (fun p _ => ⟨p, p_lt_say p, by simp⟩) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
    · rw [lv_seq]
      rintro (h | h)
      · obtain ⟨q, l, o⟩ := a h; exact ⟨q, l.trans (pa_lt_seq _ _).1, by simp [o]⟩
      · obtain ⟨q, l, o⟩ := b h; exact ⟨q, l.trans (pa_lt_seq _ _).2, by simp [o]⟩
    · rw [lv_loop]; intro h; obtain ⟨q, l, o⟩ := a h; exact ⟨q, l.trans (pa_lt_loop _ _).1, by simp [o]⟩
  · rintro ⟨q, -, h⟩
    refine w.ind1 (R := fun t => Oc q t → lv t ≠ 0) (by simp only [ne_eq]; rdd [sig_oc.ap2, fn_lv.app1]) (by simp) (fun p _ => by simp [one_ne]) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
    · rw [lv_seq, oc_seq]; exact Or.imp a b
    · rwa [lv_loop, oc_loop]
/-- `On i t` by single letters. -/
theorem on_iff (w : Ws t) : On i t ↔ ∀ q, Oc q t → q = i := by
  rw [On, ← not_iff_not, ← ne_eq, lv_iff (ws_sn w)]
  simp only [oc_sn w]; push Not
  exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, Oc.lt (ws_sn w) ((oc_sn w).mpr h), h⟩⟩
theorem sl_on (w : Ws t) (h : On i t) : sl i t = t := by
  refine w.ind1 (R := fun t => On i t → sl i t = t) (by rdd [sig_on.ap2, fn_sl.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
  · rw [on_say, sl_say]; exact fun h => if_pos h
  · rw [on_seq, sl_seq]; exact fun h => by rw [a h.1, b h.2]
  · rw [on_loop, sl_loop]; exact fun h => by rw [a h]
theorem sn_free (w : Ws t) (h : ¬ Oc i t) : sn i t = t := by
  refine w.ind1 (R := fun t => ¬ Oc i t → sn i t = t) (by rdd [sig_oc.ap2, fn_sn.app2]) (by simp) (fun p => ?_) (fun s t _ _ a b => ?_) (fun s t _ _ a _ => ?_) h
  · rw [oc_say, sn_say]; exact fun h => if_neg h
  · rw [oc_seq, sn_seq, not_or]; exact fun h => by rw [a h.1, b h.2]
  · rw [oc_loop, sn_loop]; exact fun h => by rw [a h]

/-- **(BL)**, one step. -/
theorem oc_proc (w : Ws t) (h : Oc q (proc i x t)) : Oc q x ∨ Oc q t ∧ q ≠ i := by
  refine w.ind (R := fun t x _ _ => Oc q (proc i x t) → Oc q x ∨ Oc q t ∧ q ≠ i) (by simp only [ne_eq]; rdd [sig_oc.ap2, fn_proc.app3]) (fun x _ _ h => ?_) (fun p x _ _ => ?_) (fun s t _ _ a b x _ _ h => ?_) (fun s t c d a _ x _ _ => ?_) x 0 0 h
  · rw [proc_nil] at h; exact .inl h
  · rw [proc_say]; split_ifs with c
    · rw [oc_loop]; exact .inl
    · rw [oc_seq, oc_say]; rintro (k | k)
      · exact .inl k
      · exact .inr ⟨k, fun l => c (k.trans l)⟩
  · rw [proc_seq] at h; rw [oc_seq]
    rcases b _ 0 0 h with h | h
    · rcases a _ 0 0 h with h | h
      · exact .inl h
      · exact .inr ⟨.inl h.1, h.2⟩
    · exact .inr ⟨.inr h.1, h.2⟩
  · rw [proc_loop, oc_loop]; split_ifs
    · exact a _ 0 0
    · rw [oc_seq, oc_loop, oc_sn c]; exact id
    · rw [oc_loop, oc_seq, oc_sn c]; exact id
end

end LogicUnity.CrossRepo.WeakBase.Skl
