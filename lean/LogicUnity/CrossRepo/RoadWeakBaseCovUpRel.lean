import LogicUnity.CrossRepo.RoadWeakBaseCovUpMem

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 8: comparison of words, good names

In every model of RCA₀.
* `RR a c u u'`: for words w, w′ with dc w ≤ dc w′, and also rd (dc w) ≤ rd (dc w′) if a: dc(uw) ≤ dc(u′w′), and if c the same for rd. It composes (`rr_comp`); letters: `rr_L`, `rr_B`; a longer word: `rr_skip`.
* Good names, a program: `Gd 0` the sets of trees, `Gd 1` the lists of segments, `Gd 2` words of letters "K(Q,·)", `Gd 3` one block, `Gd 4` words of blocks, `Gd 5` words of blocks and then a word of `Gd 2`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d X Y Z M T S R Q Q' u' w' b' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Comparison of words -/

theorem ap_ne (h : u ≠ 0) (w : 𝔐.N) : ap u w = cons (hd u) (ap (tl u) w) := by rw [ap, ap_ex.choose_spec.2, if_neg h]; rfl
theorem ap_assoc (u v w : 𝔐.N) : ap (ap u v) w = ap u (ap v w) := by
  have h1 : Fn fun x : Fin 1 → 𝔐.N => ap (ap (x 0) v) w := fn_ap.app2 (fn_ap.app2 (.var 0) (.const _)) (.const _)
  have h2 : Fn fun x : Fin 1 → 𝔐.N => ap (x 0) (ap v w) := fn_ap.app2 (.var 0) (.const _)
  refine strong1 (R := fun u => ap (ap u v) w = ap u (ap v w)) (Fn.eqF h1 h2) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, ap_nil, ap_nil]
  · rw [ap_ne u0, ap_ne u0, ap_cons, ih _ (tl_lt u0)]
/-- See the header. -/
def RR (a c : Prop) (u u' : 𝔐.N) : Prop := ∀ w w', Lt (dc w) (dc w') → (a → rd (dc w) ≤ rd (dc w')) → Lt (dc (ap u w)) (dc (ap u' w')) ∧ (c → rd (dc (ap u w)) ≤ rd (dc (ap u' w')))
theorem rr_comp {A B C : Prop} {u₁ u₁' u₂ u₂' : 𝔐.N} (h : RR B C u₁ u₁') (k : RR A B u₂ u₂') : RR A C (ap u₁ u₂) (ap u₁' u₂') := fun w w' l m => by
  obtain ⟨x, y⟩ := k w w' l m; rw [ap_assoc, ap_assoc]; exact h _ _ x y
theorem rr_nil (A : Prop) : RR A A (0 : 𝔐.N) 0 := fun w w' l m => by rw [ap_nil, ap_nil]; exact ⟨l, m⟩
theorem rr_weak {A A' C C' : Prop} (h : RR A C u u') (a : A → A') (c : C' → C) : RR A' C' u u' := fun w w' l m => ⟨(h w w' l fun x => m (a x)).1, fun x => (h w w' l fun x => m (a x)).2 (c x)⟩
theorem rr_L (h : Lt Q Q') (A : Prop) : RR True A (cons (pair 1 Q) 0) (cons (pair 1 Q') 0) := fun w w' l m => by
  simp only [ap_cons, ap_nil, dc_r, rd_K]
  exact ⟨lt_iff.mpr (.inr (.inr ⟨l, .inl ⟨m trivial, h⟩⟩)), fun _ => add_le_add_left (m trivial) 1⟩
theorem rr_B (h : Lt b b') (k : rd b ≤ rd b') (A : Prop) : RR A True (cons (pair 0 b) 0) (cons (pair 0 b') 0) := fun w w' l _ => by
  simp only [ap_cons, ap_nil, dc_l, rd_K]
  exact ⟨lt_iff.mpr (.inr (.inr ⟨h, .inl ⟨k, l⟩⟩)), fun _ => add_le_add_left k 1⟩
theorem dc_ne (h : w ≠ 0) : dc w = Kp (dc (tl w)) (snd (hd w)) ∨ dc w = Kp (snd (hd w)) (dc (tl w)) := by
  have e : dc w = _ := dc_ex.choose_spec.2 w
  rw [if_neg h] at e; split_ifs at e
  · exact .inl e
  · exact .inr e
theorem lt_K (h : Lt x y ∨ Lt x z) : Lt x (Kp y z) := by
  rw [lt_def, kl_K, kr_K]; exact .inr ⟨Kp_ne _ _, h.elim .inl fun h => .inr (.inl h)⟩
/-- A tree is below each longer one. -/
theorem up_all (u : 𝔐.N) (h : Lt x (dc w)) : Lt x (dc (ap u w)) := by
  have h2 : Fn fun x : Fin 1 → 𝔐.N => dc (ap (x 0) w) := fn_dc.app1 (fn_ap.app2 (.var 0) (.const _))
  refine strong1 (R := fun u => Lt x (dc (ap u w))) (sig_lt.ap2 (.const _) h2) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rwa [u0, ap_nil]
  · have i := ih _ (tl_lt u0)
    rw [ap_ne u0]
    rcases dc_ne (cons_ne (hd u) (ap (tl u) w)) with e | e <;> rw [e, tl_cons]
    · exact lt_K (.inl i)
    · exact lt_K (.inr i)
/-- u does not make rd smaller. -/
def Ur (u : 𝔐.N) : Prop := ∀ w, rd (dc w) ≤ rd (dc (ap u w))
theorem rr_skip {A C : Prop} {v : 𝔐.N} (h : RR A C u u') (k : C → Ur v) : RR A C u (ap v u') := fun w w' l m => by
  obtain ⟨x, y⟩ := h w w' l m
  rw [ap_assoc]; exact ⟨up_all v x, fun c => (y c).trans (k c _)⟩
theorem rr_zero {A C : Prop} (h : C → A) (k : C → Ur u') : RR A C 0 u' := fun w w' l m => by
  rw [ap_nil]; exact ⟨up_all _ l, fun c => (m (h c)).trans (k c _)⟩

/-! ### Good names -/

/-- A bound m for the segments: each has the form n > m. -/
theorem bb_ex : ∃ B : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => B (v 0) (v 1)) ∧ ∀ m M, B m M ↔ M = 0 ∨ m < t2 (hd M) ∧ B m (tl M) := by
  classical
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  obtain ⟨G, hG, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun m M s => if M = 0 ∨ m < t2 (hd M) ∧ ent s (pair m (tl M)) = 1 then 1 else 0) (by tdd)
  refine ⟨fun m M => G m M = 1, by rdd [hG.app2], fun m M => ?_⟩
  obtain ⟨s, h, val⟩ := eq m M
  beta_reduce
  rw [h, key]
  refine or_congr_ne fun M0 => ?_
  rw [val _ _ (add_lt_add_right (tl_lt M0) m)]
def Bb (m M : 𝔐.N) : Prop := bb_ex.choose m M
theorem sig_bb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Bb (v 0) (v 1) := bb_ex.choose_spec.1
theorem bb_iff : Bb m M ↔ M = 0 ∨ m < t2 (hd M) ∧ Bb m (tl M) := bb_ex.choose_spec.2 m M

/-- The i-th component of a table of six. -/
noncomputable def p6 : ℕ → 𝔐.N → 𝔐.N
  | 0, c => fst c
  | n + 1, c => p6 n (snd c)
theorem fn_p6 (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => p6 i (v 0) := by
  induction i with
  | zero => unfold p6; rdd
  | succ i ih => unfold p6; exact ih.app1 (by rdd)
section
variable (G : ℕ → 𝔐.N → Prop)
/-- The six conditions for one name: a set of trees, and parts of the lists 1 to 5. -/
def g0 (X : 𝔐.N) : Prop := X = 0 ∨ X = nD (t1 X) ∧ G 5 (t1 X) ∨ X = nS (t1 X) (t2 X) ∧ G 1 (t2 X) ∧ Bb (t1 X) (tl (t2 X))
def h1 (b : 𝔐.N) : Prop := b = nB (t1 b) (t2 b) ∧ G 0 (t1 b)
def h2 (b : 𝔐.N) : Prop := b = nE ∨ b = nL (t1 b) ∧ G 0 (t1 b) ∨ b = nC (t1 b) (t2 b) ∧ G 2 (t1 b) ∧ G 2 (t2 b) ∨ b = nW (t1 b) ∧ G 2 (t1 b)
def h3 (b : 𝔐.N) : Prop := b = nB (t1 b) (t2 b) ∧ G 0 (t1 b) ∨ b = nC (t1 b) (t2 b) ∧ G 2 (t1 b) ∧ G 3 (t2 b)
def h4 (b : 𝔐.N) : Prop := h3 G b ∨ b = nC (t1 b) (t2 b) ∧ G 4 (t1 b) ∧ G 4 (t2 b) ∨ b = nW (t1 b) ∧ G 3 (t1 b)
def h5 (b : 𝔐.N) : Prop := b = nC (t1 b) (t2 b) ∧ G 4 (t1 b) ∧ G 2 (t2 b)
/-- A list with a condition on its parts. -/
def gl (h : 𝔐.N → Prop) (i : ℕ) (X : 𝔐.N) : Prop := X = 0 ∨ X = cons (hd X) (tl X) ∧ h (hd X) ∧ G i (tl X)
end
theorem gd_ex : ∃ G : ℕ → 𝔐.N → Prop, (∀ i, Sig0 𝔐 fun v : Fin 1 → 𝔐.N => G i (v 0)) ∧ (∀ X, G 0 X ↔ g0 G X) ∧ (∀ X, G 1 X ↔ gl G (h1 G) 1 X) ∧ (∀ X, G 2 X ↔ gl G (h2 G) 2 X) ∧ (∀ X, G 3 X ↔ gl G (h3 G) 3 X) ∧ (∀ X, G 4 X ↔ gl G (h4 G) 4 X) ∧ ∀ X, G 5 X ↔ gl G (h5 G) 5 X := by
  classical
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  let B (s : 𝔐.N) (i : ℕ) (X : 𝔐.N) : Prop := p6 i (ent s X) = 1
  have x0 : Fn fun v : Fin 2 → 𝔐.N => v 0 := .var 0
  have sB (i : ℕ) {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Sig0 𝔐 fun v => B (v 1) i (f v) := Fn.eqF ((fn_p6 i).app1 (by tdd [hf])) (.const _)
  have hX : Fn fun v : Fin 2 → 𝔐.N => hd (v 0) := by tdd
  have tX : Fn fun v : Fin 2 → 𝔐.N => tl (v 0) := by tdd
  have T1 {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => t1 (f v) := by tdd [hf]
  have T2 {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => t2 (f v) := by tdd [hf]
  have eC {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Sig0 𝔐 fun v => f v = nC (t1 (f v)) (t2 (f v)) := Fn.eqF hf (fn_nC (T1 hf) (T2 hf))
  have eB {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Sig0 𝔐 fun v => f v = nB (t1 (f v)) (t2 (f v)) := Fn.eqF hf (fn_nB (T1 hf) (T2 hf))
  have eW {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Sig0 𝔐 fun v => f v = nW (t1 (f v)) := Fn.eqF hf (fn_nW (T1 hf))
  have eL {f : (Fin 2 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Sig0 𝔐 fun v => f v = nL (t1 (f v)) := Fn.eqF hf (fn_nL (T1 hf))
  have x00 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 0 = 0 := Fn.eqF x0 (.const _)
  have S0 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => g0 (B (v 1)) (v 0) :=
    x00.or (((Fn.eqF x0 (fn_nD (T1 x0))).and (sB 5 (T1 x0))).or ((Fn.eqF x0 (fn_nS (T1 x0) (T2 x0))).and ((sB 1 (T2 x0)).and (sig_bb.ap2 (T1 x0) (by have := T2 x0; tdd [this])))))
  have G {h : 𝔐.N → 𝔐.N → Prop} (i : ℕ) (k : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => h (v 1) (hd (v 0))) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => gl (B (v 1)) (h (v 1)) i (v 0) :=
    x00.or ((Fn.eqF x0 (.cons hX tX)).and (k.and (sB i tX)))
  have H3 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => h3 (B (v 1)) (hd (v 0)) := ((eB hX).and (sB 0 (T1 hX))).or ((eC hX).and ((sB 2 (T1 hX)).and (sB 3 (T2 hX))))
  have S1 := G (h := fun s => h1 (B s)) 1 ((eB hX).and (sB 0 (T1 hX)))
  have S2 := G (h := fun s => h2 (B s)) 2 ((Fn.eqF hX (.const _)).or (((eL hX).and (sB 0 (T1 hX))).or (((eC hX).and ((sB 2 (T1 hX)).and (sB 2 (T2 hX)))).or ((eW hX).and (sB 2 (T1 hX))))))
  have S3 := G (h := fun s => h3 (B s)) 3 H3
  have S4 := G (h := fun s => h4 (B s)) 4 (H3.or (((eC hX).and ((sB 4 (T1 hX)).and (sB 4 (T2 hX)))).or ((eW hX).and (sB 3 (T1 hX)))))
  have S5 := G (h := fun s => h5 (B s)) 5 ((eC hX).and ((sB 4 (T1 hX)).and (sB 2 (T2 hX))))
  have I {P : (Fin 2 → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : Fn fun v => if P v then (1 : 𝔐.N) else 0 := .ite h (.const _) (.const _)
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun X s => pair (if g0 (B s) X then 1 else 0) (pair (if gl (B s) (h1 (B s)) 1 X then 1 else 0) (pair (if gl (B s) (h2 (B s)) 2 X then 1 else 0)
    (pair (if gl (B s) (h3 (B s)) 3 X then 1 else 0) (pair (if gl (B s) (h4 (B s)) 4 X then 1 else 0) (pair (if gl (B s) (h5 (B s)) 5 X then 1 else 0) 0)))))) (.pair (I S0) (.pair (I S1) (.pair (I S2) (.pair (I S3) (.pair (I S4) (.pair (I S5) (.const _)))))))
  refine ⟨fun i X => p6 i (F X) = 1, fun i => Fn.eqF ((fn_p6 i).app1 hF) (.const _), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro X <;> obtain ⟨s, h, val⟩ := eq X <;> beta_reduce <;> rw [h] <;> simp only [p6, fst_pair, snd_pair, key]
  · refine or_congr_ne fun X0 => ?_
    simp only [B, val _ (t1_lt X0), val _ (t2_lt X0)]
  all_goals
    refine or_congr_ne fun X0 => ?_
    simp only [h1, h2, h3, h4, h5, B, val _ (tl_lt X0), val _ (hx_lt X0), val _ (hy_lt X0)]
/-- **Good names.** -/
def Gd (i : ℕ) (X : 𝔐.N) : Prop := gd_ex.choose i X
theorem sig_gd (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd i (v 0) := gd_ex.choose_spec.1 i
theorem gd0 : Gd 0 X ↔ g0 Gd X := gd_ex.choose_spec.2.1 X
theorem gd1 : Gd 1 X ↔ gl Gd (h1 Gd) 1 X := gd_ex.choose_spec.2.2.1 X
theorem gd2 : Gd 2 X ↔ gl Gd (h2 Gd) 2 X := gd_ex.choose_spec.2.2.2.1 X
theorem gd3 : Gd 3 X ↔ gl Gd (h3 Gd) 3 X := gd_ex.choose_spec.2.2.2.2.1 X
theorem gd4 : Gd 4 X ↔ gl Gd (h4 Gd) 4 X := gd_ex.choose_spec.2.2.2.2.2.1 X
theorem gd5 : Gd 5 X ↔ gl Gd (h5 Gd) 5 X := gd_ex.choose_spec.2.2.2.2.2.2 X

end LogicUnity.CrossRepo.WeakBase.Cup
