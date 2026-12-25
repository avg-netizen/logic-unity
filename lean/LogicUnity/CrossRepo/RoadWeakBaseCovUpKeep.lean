import LogicUnity.CrossRepo.RoadWeakBaseCovUpGood

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 10: nothing is lost

After `cover-order/PROOF.md`, Lemmas 3 and 4. In every model of RCA₀.
* **`quo_keep`**: T a good name, t and x in T, t ≰ x ⟹ x is in T/t. By induction on t + T, with the same for words, where "t is not below s" is replaced by "not `RR A C t s`", with A, C from the kind of the list.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k m n p q r s t u w x y z a b c d X Y Z M T S R Q F : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Members of lists -/

theorem mW_or {i : ℕ} (l : 2 ≤ i ∧ i ≤ 5) (h : hh i b) (w R : 𝔐.N) : mW w (cons b R) ↔ mW w (cons b 0) ∨ mW w R := by
  have C (X Y : 𝔐.N) : mW w (cons (nC X Y) R) ↔ mW w (cons (nC X Y) 0) ∨ mW w R := by rw [mem_C, mem_C, or_iff_left (mW_nil w)]
  have B (T n : 𝔐.N) : mW w (cons (nB T n) R) ↔ mW w (cons (nB T n) 0) ∨ mW w R := by rw [mem_B, mem_B, or_iff_left (mW_nil w)]
  have W (X : 𝔐.N) : mW w (cons (nW X) R) ↔ mW w (cons (nW X) 0) ∨ mW w R := by rw [mem_W, mem_W, or_iff_left (mW_nil w)]
  obtain ⟨l1, l2⟩ := l
  interval_cases i
  · rcases e2 h with rfl | ⟨T, rfl, -⟩ | ⟨X, Y, rfl, -⟩ | ⟨X, rfl, -⟩
    · rw [mem_E', mem_E', or_iff_left (mW_nil w)]
    · rw [mem_L, mem_L, or_iff_left (mW_nil w)]
    · exact C _ _
    · exact W _
  · rcases e3 h with ⟨T, n, rfl, -⟩ | ⟨X, Y, rfl, -⟩
    · exact B _ _
    · exact C _ _
  · rcases e4 h with h | ⟨X, Y, rfl, -⟩ | ⟨X, rfl, -⟩
    · rcases e3 h with ⟨T, n, rfl, -⟩ | ⟨X, Y, rfl, -⟩
      · exact B _ _
      · exact C _ _
    · exact C _ _
    · exact W _
  · obtain ⟨X, Y, rfl, -⟩ := e5 h; exact C _ _
theorem in1_C : mW w (cons (nC X Y) 0) ↔ ∃ u u', Ct w u u' X Y := by rw [mem_C, or_iff_left (mW_nil w)]
theorem in1_W : mW w (cons (nW X) 0) ↔ w = 0 ∨ ∃ u u', u ≠ 0 ∧ Ct w u u' X (cons (nW X) 0) := by rw [mem_W, or_iff_left (mW_nil w)]
theorem ap_mono {u a c : 𝔐.N} (h : a ≤ c) : ap u a ≤ ap u c := by
  refine strong1 (R := fun u => ap u a ≤ ap u c) (by have h1 := fn_ap.app2 (.var (𝔐 := 𝔐) (n := 1) 0) (.const a); have h2 := fn_ap.app2 (.var (𝔐 := 𝔐) (n := 1) 0) (.const c); tdd [h1, h2]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rwa [u0, ap_nil, ap_nil]
  · rw [ap_ne u0, ap_ne u0]; exact cons_mono le_rfl (ih _ (tl_lt u0))
theorem dc_ap0 (w : 𝔐.N) : dc (ap w 0) = dc w := by
  refine strong1 (R := fun w => dc (ap w 0) = dc w) (Fn.eqF (fn_dc.app1 (fn_ap.app2 (.var 0) (.const _))) fn_dc) (fun w ih => ?_) w
  by_cases w0 : w = 0
  · rw [w0, ap_nil]
  · have e (z : 𝔐.N) : dc z = _ := dc_ex.choose_spec.2 z
    rw [ap_ne w0, e (cons _ _), e w, if_neg (cons_ne _ _), if_neg w0, hd_cons, tl_cons]
    have := ih _ (tl_lt w0); unfold dc at this; rw [this]

/-- The forms of a part. -/
theorem shape {i : ℕ} (l : 2 ≤ i ∧ i ≤ 5) (h : hh i b) : b = nE ∨ (∃ T, b = nL T) ∨ (∃ T n, b = nB T n) ∨ (∃ (j k : ℕ) (X Y : 𝔐.N), b = nC X Y ∧ (2 ≤ j ∧ j ≤ 5) ∧ (2 ≤ k ∧ k ≤ 5) ∧ Gd j X ∧ Gd k Y) ∨
    ∃ (j : ℕ) (X : 𝔐.N), b = nW X ∧ (2 ≤ j ∧ j ≤ 5) ∧ Gd j X := by
  obtain ⟨l1, l2⟩ := l
  interval_cases i
  · rcases e2 h with h | ⟨T, h, -⟩ | ⟨X, Y, h, a, c⟩ | ⟨X, h, a⟩
    exacts [.inl h, .inr (.inl ⟨T, h⟩), .inr (.inr (.inr (.inl ⟨2, 2, X, Y, h, by decide, by decide, a, c⟩))), .inr (.inr (.inr (.inr ⟨2, X, h, by decide, a⟩)))]
  · rcases e3 h with ⟨T, n, h, -⟩ | ⟨X, Y, h, a, c⟩
    exacts [.inr (.inr (.inl ⟨T, n, h⟩)), .inr (.inr (.inr (.inl ⟨2, 3, X, Y, h, by decide, by decide, a, c⟩)))]
  · rcases e4 h with h | ⟨X, Y, h, a, c⟩ | ⟨X, h, a⟩
    · rcases e3 h with ⟨T, n, h, -⟩ | ⟨X, Y, h, a, c⟩
      exacts [.inr (.inr (.inl ⟨T, n, h⟩)), .inr (.inr (.inr (.inl ⟨2, 3, X, Y, h, by decide, by decide, a, c⟩)))]
    · exact .inr (.inr (.inr (.inl ⟨4, 4, X, Y, h, by decide, by decide, a, c⟩)))
    · exact .inr (.inr (.inr (.inr ⟨3, X, h, by decide, a⟩)))
  · obtain ⟨X, Y, h, a, c⟩ := e5 h; exact .inr (.inr (.inr (.inl ⟨4, 2, X, Y, h, by decide, by decide, a, c⟩)))
/-- A member of a good list is not longer than its copy as a proper list. -/
theorem pr_all (n p : 𝔐.N) : fst p + snd p = n → (Gd 2 (snd p) ∨ Gd 3 (snd p) ∨ Gd 4 (snd p) ∨ Gd 5 (snd p)) → mW (fst p) (snd p) → fst p ≤ ap (fst p) 0 := by
  refine strong2 (𝔐 := 𝔐) (R := fun n p => fst p + snd p = n → (Gd 2 (snd p) ∨ Gd 3 (snd p) ∨ Gd 4 (snd p) ∨ Gd 5 (snd p)) → mW (fst p) (snd p) → fst p ≤ ap (fst p) 0)
    (by have := sig_mW (𝔐 := 𝔐); tdd [(sig_gd 2).ap1, (sig_gd 3).ap1, (sig_gd 4).ap1, (sig_gd 5).ap1, this.ap2, fn_ap.app2]) (fun n ih p h g m => ?_) n p
  have I {j : ℕ} (l' : 2 ≤ j ∧ j ≤ 5) (s X : 𝔐.N) (l : s + X < fst p + snd p) (g : Gd j X) (m : mW s X) : s ≤ ap s 0 := by
    have := ih _ (h ▸ l) (pair s X); simp only [fst_pair, snd_pair] at this
    refine this trivial ?_ m
    obtain ⟨a, b⟩ := l'
    interval_cases j
    exacts [.inl g, .inr (.inl g), .inr (.inr (.inl g)), .inr (.inr (.inr g))]
  have g' : ∃ i, (2 ≤ i ∧ i ≤ 5) ∧ Gd i (snd p) := by
    rcases g with g | g | g | g
    exacts [⟨2, by decide, g⟩, ⟨3, by decide, g⟩, ⟨4, by decide, g⟩, ⟨5, by decide, g⟩]
  obtain ⟨i, l, g⟩ := g'
  clear ih h
  generalize fst p = s at *; generalize snd p = X at *
  have l' : 1 ≤ i ∧ i ≤ 5 := ⟨by omega, l.2⟩
  rcases gd_cases l' g with rfl | ⟨b, R, rfl, hb, gR⟩
  · exact absurd m (mW_nil s)
  rcases (mW_or l hb s R).mp m with m | m
  swap
  · exact I l s R (add_lt_add_right (c_lt R) s) gR m
  have two {u u' : 𝔐.N} (h : u' ≤ ap u' 0) : ap u u' ≤ ap (ap u u') 0 := by rw [ap_assoc]; exact ap_mono h
  rcases shape l hb with rfl | ⟨T, rfl⟩ | ⟨T, n, rfl⟩ | ⟨j, k, X', Y, rfl, l1, l2, g1, g2⟩ | ⟨j, X', rfl, l1, g1⟩
  · rw [(mem_E'.mp m).resolve_right (mW_nil s), ap_nil]
  · obtain ⟨Q, rfl, -⟩ := (mem_L.mp m).resolve_right (mW_nil s); rw [ap_cons, ap_nil]
  · obtain ⟨Q, rfl, -⟩ := (mem_B.mp m).resolve_right (mW_nil s); rw [ap_cons, ap_nil]
  · obtain ⟨u, u', a, rfl, c, d⟩ := in1_C.mp m
    exact two (I l2 _ _ (add_lt_add_of_le_of_lt (ap_le u u').1 ((lt_node _ _ _ _).2.1.trans (lt_c1 _ _))) g2 d)
  · rcases in1_W.mp m with rfl | ⟨u, u', u0, a, rfl, c, d⟩
    · rw [ap_nil]
    · exact two (I l _ _ (add_lt_add_of_lt_of_le ((ap_le u u').2 u0) (cons_mono le_rfl _root_.zero_le)) ((gd_cons l').mpr ⟨hb, gd_nil l'⟩) d)
theorem mem_pr {i : ℕ} (l : 2 ≤ i ∧ i ≤ 5) (g : Gd i X) (m : mW s X) : s ≤ ap s 0 := by
  have := pr_all (s + X) (pair s X); simp only [fst_pair, snd_pair] at this
  refine this trivial ?_ m
  obtain ⟨a, b⟩ := l
  interval_cases i
  exacts [.inl g, .inr (.inl g), .inr (.inr (.inl g)), .inr (.inr (.inr g))]

/-! ### Words of letters "K(Q,·)" do not make rd smaller -/

theorem flat_all (n p : 𝔐.N) : fst p + fst (snd p) = n → Gd 2 (fst (snd p)) → mW (fst p) (fst (snd p)) → rd (dc (snd (snd p))) ≤ rd (dc (ap (fst p) (snd (snd p)))) := by
  refine strong2 (𝔐 := 𝔐) (R := fun n p => fst p + fst (snd p) = n → Gd 2 (fst (snd p)) → mW (fst p) (fst (snd p)) → rd (dc (snd (snd p))) ≤ rd (dc (ap (fst p) (snd (snd p)))))
    (by have := sig_mW (𝔐 := 𝔐); tdd [(sig_gd 2).ap1, this.ap2, fn_rd.app1, fn_dc.app1, fn_ap.app2]) (fun n ih p h g m => ?_) n p
  have I (s X w : 𝔐.N) (l : s + X < fst p + fst (snd p)) (g : Gd 2 X) (m : mW s X) : rd (dc w) ≤ rd (dc (ap s w)) := by
    have := ih _ (h ▸ l) (pair s (pair X w)); simp only [fst_pair, snd_pair] at this; exact this trivial g m
  clear ih h
  generalize fst p = s at *; generalize fst (snd p) = X at *; generalize snd (snd p) = w at *
  have l2 : 1 ≤ 2 ∧ 2 ≤ 5 := by decide
  rcases gd_cases l2 g with rfl | ⟨b, R, rfl, hb, gR⟩
  · exact absurd m (mW_nil s)
  rcases (mW_or (by decide) hb s R).mp m with m | m
  swap
  · exact I s R w (add_lt_add_right (c_lt R) s) gR m
  rcases e2 hb with rfl | ⟨T, rfl, g1⟩ | ⟨X', Y, rfl, g1, g2⟩ | ⟨X', rfl, g1⟩
  · rw [(mem_E'.mp m).resolve_right (mW_nil s), ap_nil]
  · obtain ⟨Q, rfl, -⟩ := (mem_L.mp m).resolve_right (mW_nil s)
    rw [ap_cons, ap_nil, dc_r, rd_K]; exact (lt_succ_self _).le
  · obtain ⟨u, u', a, rfl, c, d⟩ := in1_C.mp m
    rw [ap_assoc]
    exact (I _ _ w (add_lt_add_of_le_of_lt (ap_le u u').1 ((lt_node _ _ _ _).2.1.trans (lt_c1 _ _))) g2 d).trans (I _ _ _ (add_lt_add_of_le_of_lt a ((lt_node _ _ _ _).1.trans (lt_c1 _ _))) g1 c)
  · rcases in1_W.mp m with rfl | ⟨u, u', u0, a, rfl, c, d⟩
    · rw [ap_nil]
    · rw [ap_assoc]
      exact (I _ _ w (add_lt_add_of_lt_of_le ((ap_le u u').2 u0) (cons_mono le_rfl _root_.zero_le)) ((gd_cons l2).mpr ⟨i2W g1, gd_nil l2⟩) d).trans (I _ _ _ (add_lt_add_of_le_of_lt a ((lt_node _ _ _ _).1.trans (lt_c1 _ _))) g1 c)
theorem flat_up (g : Gd 2 X) (m : mW s X) : Ur s := fun w => by
  have := flat_all (s + X) (pair s (pair X w)); simp only [fst_pair, snd_pair] at this; exact this trivial g m

/-! ### All words over a set -/

/-- s and t are words over X; N₁ = (X/u)*, Z = X*/u′, for t = u·u′. If s is in none of the two new parts, then t is below s. -/
theorem star_step {A : Prop} {u u' X₁ : 𝔐.N} (pr : ∀ v, mW v X → v ≤ ap v 0) (up : A → ∀ v, mW v X → Ur v)
    (h1 : ∀ v, mW v X → ¬ mW v X₁ → RR A A u v) (h2 : ∀ v, mW v (cons (nW X) 0) → ¬ mW v Z → RR A A u' v) (m : mW s (cons (nW X) 0))
    (n1 : ¬ mW s (cons (nW X₁) 0)) (n2 : ¬ mW s (cons (nC (cons (nW X₁) 0) (cons (nC X Z) 0)) 0)) : RR A A (ap u u') s := by
  intro w w'
  have key := strong2 (𝔐 := 𝔐) (R := fun s z => mW s (cons (nW X) 0) → ¬ mW s (cons (nW X₁) 0) → ¬ mW s (cons (nC (cons (nW X₁) 0) (cons (nC X Z) 0)) 0) →
    Lt (dc (fst z)) (dc (snd z)) → (A → rd (dc (fst z)) ≤ rd (dc (snd z))) → Lt (dc (ap (ap u u') (fst z))) (dc (ap s (snd z))) ∧ (A → rd (dc (ap (ap u u') (fst z))) ≤ rd (dc (ap s (snd z))))) ?_ (fun s ih z m n1 n2 => ?_) s (pair w w') m n1 n2
  · simpa only [fst_pair, snd_pair] using key
  · have := sig_mW (𝔐 := 𝔐)
    have o : Sig0 𝔐 fun _ : Fin 2 → 𝔐.N => A := Wob.sig_out A
    tdd [this.ap2, o, sig_lt.ap2, fn_rd.app1, fn_dc.app1, fn_ap.app2]
  have ih' (s' : 𝔐.N) (l : s' < s) (m : mW s' (cons (nW X) 0)) (n1 : ¬ mW s' (cons (nW X₁) 0)) (n2 : ¬ mW s' (cons (nC (cons (nW X₁) 0) (cons (nC X Z) 0)) 0)) : RR A A (ap u u') s' := fun w w' => by
    have := ih s' l (pair w w') m n1 n2; simpa only [fst_pair, snd_pair] using this
  suffices H : RR A A (ap u u') s from H _ _
  have zero : mW (0 : 𝔐.N) (cons (nW X₁) 0) := in1_W.mpr (.inl rfl)
  rcases in1_W.mp m with rfl | ⟨v, v', v0, a, rfl, c, d⟩
  · exact absurd zero n1
  by_cases k : mW v X₁
  · refine rr_skip (ih' v' ((ap_le v v').2 v0) d (fun q => n1 (in1_W.mpr (.inr ⟨v, v', v0, a, rfl, k, q⟩))) fun q => ?_) fun x => up x v c
    obtain ⟨x, x', x1, rfl, x2, x3⟩ := in1_C.mp q
    exact n2 (in1_C.mpr ⟨ap v x, x', ap_mono x1, ap_assoc _ _ _, in1_W.mpr (.inr ⟨v, x, v0, (pr v c).trans (ap_mono _root_.zero_le), rfl, k, x2⟩), x3⟩)
  · refine rr_comp (h1 v c k) (h2 v' d fun q => n2 (in1_C.mpr ⟨0, ap v v', _root_.zero_le, ap_nil _, zero, in1_C.mpr ⟨v, v', a, rfl, c, q⟩⟩))

/-! ### Lists: the step -/

/-- The claim for sets of trees. -/
def KT (t X : 𝔐.N) : Prop := Gd 0 X → Mem t X → ∀ x, Mem x X → ¬ Mem x (quo t X) → Lt t x
/-- The claim for lists of the kind i, with A, C. -/
def KW (i : ℕ) (A C : Prop) (t X : 𝔐.N) : Prop := Gd i X → mW t X → ∀ s, mW s X → ¬ mW s (wq t X) → RR A C t s
/-- The kinds of the lists and what they give. -/
def Kp4 (i : ℕ) (A C : Prop) : Prop := (i = 2 ∧ A ∧ C) ∨ (i = 3 ∧ ¬ A ∧ C) ∨ (i = 4 ∧ ¬ A ∧ ¬ C) ∨ (i = 5 ∧ A ∧ ¬ C)
section
variable (iT : ∀ a b : 𝔐.N, a + b < t + X → KT a b) (iW : ∀ (i : ℕ) (A C : Prop) (a b : 𝔐.N), Kp4 i A C → a + b < t + X → KW i A C a b)
include iT iW
theorem kw_step {i : ℕ} {A C : Prop} (k : Kp4 i A C) : KW i A C t X := by
  intro g m s ms ns
  have l : 2 ≤ i ∧ i ≤ 5 := by rcases k with k | k | k | k <;> (have := k.1; omega)
  have l' : 1 ≤ i ∧ i ≤ 5 := ⟨by omega, l.2⟩
  rcases gd_cases l' g with rfl | ⟨b, R, rfl, hb, gR⟩
  · exact absurd m (mW_nil t)
  have miss (h : Ms t b R) : RR A C t s := by
    have m' := h.1.mp m
    rw [h.2 m', mW_or l hb] at ns
    obtain ⟨n1, n2⟩ := not_or.mp ns
    exact iW i A C t R k (add_lt_add_right (c_lt R) t) gR m' s (((mW_or l hb s R).mp ms).resolve_left n1) n2
  have gb : Gd i (cons b 0) := (gd_cons l').mpr ⟨hb, gd_nil l'⟩
  have le1 {a c : 𝔐.N} (h : a ≤ t) (k : c < b) : a + c < t + cons b R := add_lt_add_of_le_of_lt h (k.trans (lt_c1 _ _))
  have hd2 {j d : 𝔐.N} : d ≤ cons (pair j d) (0 : 𝔐.N) := (snd_le_pair j d).trans (by have := hd_le (cons (pair j d) (0 : 𝔐.N)); rwa [hd_cons] at this)
  -- products
  have PC {i1 i2 : ℕ} {D D' C' : Prop} {X' Y : 𝔐.N} (e : b = nC X' Y) (k1 : Kp4 i1 D C') (k2 : Kp4 i2 A D') (cc : C → C') (dd : D → D') (g1 : Gd i1 X') (g2 : Gd i2 Y) : RR A C t s := by
    subst e
    rcases cs_C t X' Y R with ⟨u, u', ⟨a1, rfl, a3, a4⟩, -, q⟩ | ⟨-, q⟩
    · rw [q, mem_C, mem_C] at ns
      obtain ⟨n1, n2⟩ := not_or.mp ns; obtain ⟨n2, n3⟩ := not_or.mp n2
      obtain ⟨v, v', b1, rfl, b3, b4⟩ := (mem_C.mp ms).resolve_right n3
      exact rr_weak (rr_comp (iW _ _ _ _ _ k1 (le1 a1 (lt_node _ _ _ _).1) g1 a3 v b3 fun h => n1 ⟨v, v', b1, rfl, h, b4⟩)
        (rr_weak (iW _ _ _ _ _ k2 (le1 (ap_le u u').1 (lt_node _ _ _ _).2.1) g2 a4 v' b4 fun h => n2 ⟨v, v', b1, rfl, b3, h⟩) id dd)) id cc
    · exact miss q
  have PB {T n : 𝔐.N} (e : b = nB T n) (g1 : Gd 0 T) : RR A C t s := by
    subst e
    rcases cs_B t T n R with ⟨d, rfl, a2, a3, -, q⟩ | ⟨-, q⟩
    · rw [q, mem_B, mem_B] at ns
      obtain ⟨n1, n2⟩ := not_or.mp ns; obtain ⟨n2, n3⟩ := not_or.mp n2
      obtain ⟨d', rfl, b2, b3⟩ := (mem_B.mp ms).resolve_right n3
      refine rr_weak (C := True) (rr_B (iT _ _ (le1 hd2 (lt_node _ _ _ _).1) g1 a2 d' b2 fun h => n1 ⟨d', rfl, h, b3⟩) (not_lt.mp fun h => n2 ⟨d', rfl, b2, .inr (add_lt_add_left h 1)⟩) A) id fun _ => trivial
    · exact miss q
  have PW {j : ℕ} {X' : 𝔐.N} (e : b = nW X') (E : A = C) (lj : 2 ≤ j ∧ j ≤ 5) (g1 : Gd j X') (H : ∀ u, u ≤ t → mW u X' → ∀ v, mW v X' → ¬ mW v (wq u X') → RR A A u v) (up : A → j = 2) : RR A C t s := by
    subst e; subst E
    have U (a : A) (v : 𝔐.N) (m : mW v X') : Ur v := by have := up a; subst this; exact flat_up g1 m
    rcases cs_W t X' R with ⟨rfl, -, q⟩ | ⟨-, u, u', u0, ⟨a1, rfl, a3, a4⟩, -, q⟩ | ⟨-, q⟩
    · rw [q] at ns
      have ms := ((mW_or l hb s R).mp ms).resolve_right ns
      refine rr_zero id fun a => ?_
      have := up a; subst this
      exact flat_up ((gd_cons (by decide)).mpr ⟨i2W g1, gd_nil (by decide)⟩) ms
    · rw [q, mem_W, mem_C] at ns
      obtain ⟨n1, n2⟩ := not_or.mp ns; obtain ⟨n2, n3⟩ := not_or.mp n2
      have ms := ((mW_or l hb s R).mp ms).resolve_right n3
      exact star_step (fun v m => mem_pr lj g1 m) U (H u a1 a3)
        (iW _ _ _ _ _ k (add_lt_add_of_lt_of_le ((ap_le u u').2 u0) (cons_mono le_rfl _root_.zero_le)) gb a4) ms (fun h => n1 (in1_W.mp h)) fun h => n2 (in1_C.mp h)
    · exact miss q
  rcases k with ⟨rfl, a, c⟩ | ⟨rfl, a, c⟩ | ⟨rfl, a, c⟩ | ⟨rfl, a, c⟩
  · rcases e2 hb with rfl | ⟨T, rfl, g1⟩ | ⟨X', Y, e, g1, g2⟩ | ⟨X', e, g1⟩
    · rcases cs_E t R with ⟨rfl, -, q⟩ | ⟨-, q⟩
      · rw [q] at ns; rw [(mem_E'.mp ms).resolve_right ns]; exact rr_weak (rr_nil A) id fun _ => a
      · exact miss q
    · rcases cs_L t T R with ⟨d, rfl, a2, -, q⟩ | ⟨-, q⟩
      · rw [q, mem_L] at ns
        obtain ⟨n1, n3⟩ := not_or.mp ns
        obtain ⟨d', rfl, b2⟩ := (mem_L.mp ms).resolve_right n3
        exact rr_weak (rr_L (iT _ _ (le1 hd2 (lt_node _ _ _ _).1) g1 a2 d' b2 fun h => n1 ⟨d', rfl, h⟩) C) (fun _ => a) id
      · exact miss q
    · exact PC (i1 := 2) (i2 := 2) (D := True) (D' := True) (C' := C) e (.inl ⟨rfl, trivial, c⟩) (.inl ⟨rfl, a, trivial⟩) id id g1 g2
    · exact PW (j := 2) e (propext (iff_of_true a c)) (by decide) g1 (fun u hu m v mv nv => iW 2 A A u X' (.inl ⟨rfl, a, a⟩) (by subst e; exact le1 hu (lt_node _ _ _ _).1) g1 m v mv nv) fun _ => rfl
  · rcases e3 hb with ⟨T, n, e, g1⟩ | ⟨X', Y, e, g1, g2⟩
    · exact PB e g1
    · exact PC (i1 := 2) (i2 := 3) (D := True) (D' := True) (C' := C) e (.inl ⟨rfl, trivial, c⟩) (.inr (.inl ⟨rfl, a, trivial⟩)) id id g1 g2
  · rcases e4 hb with hb | ⟨X', Y, e, g1, g2⟩ | ⟨X', e, g1⟩
    · rcases e3 hb with ⟨T, n, e, g1⟩ | ⟨X', Y, e, g1, g2⟩
      · exact PB e g1
      · exact PC (i1 := 2) (i2 := 3) (D := True) (D' := True) (C' := True) e (.inl ⟨rfl, trivial, trivial⟩) (.inr (.inl ⟨rfl, a, trivial⟩)) (fun _ => trivial) id g1 g2
    · exact PC (i1 := 4) (i2 := 4) (D := False) (D' := False) (C' := C) e (.inr (.inr (.inl ⟨rfl, id, c⟩))) (.inr (.inr (.inl ⟨rfl, a, id⟩))) id id g1 g2
    · exact PW (j := 3) e (propext (iff_of_false a c)) (by decide) g1 (fun u hu m v mv nv => rr_weak (iW 3 A True u X' (.inr (.inl ⟨rfl, a, trivial⟩)) (by subst e; exact le1 hu (lt_node _ _ _ _).1) g1 m v mv nv) id fun _ => trivial) fun x => absurd x a
  · obtain ⟨X', Y, e, g1, g2⟩ := e5 hb
    exact PC (i1 := 4) (i2 := 2) (D := False) (D' := True) (C' := C) e (.inr (.inr (.inl ⟨rfl, id, c⟩))) (.inl ⟨rfl, a, trivial⟩) id (fun _ => trivial) g1 g2
end

/-! ### The words of S_F/t -/

theorem mem_nq {B C : 𝔐.N} : Mem x (nq B C) ↔ ∃ w, w ≤ x ∧ dc w = x ∧ ∃ u u', Ct w u u' (cons (nW (cons (nC (cons (nW (cons (nL C) 0)) 0) (cons (nB B 0) 0)) 0)) 0) (cons (nW (cons (nL C) 0)) 0) := by
  rw [nq, mem_D]; simp only [in1_C]
section
variable {B C : 𝔐.N}
theorem q_zero : Mem 0 (nq B C) :=
  mem_nq.mpr ⟨0, le_rfl, dc_nil, 0, 0, le_rfl, ap_nil _, in1_W.mpr (.inl rfl), in1_W.mpr (.inl rfl)⟩
theorem cC_cons (h : Mem Q C) (m : mW w (cons (nW (cons (nL C) 0)) 0)) : mW (cons (pair 1 Q) w) (cons (nW (cons (nL C) 0)) 0) :=
  in1_W.mpr (.inr ⟨cons (pair 1 Q) 0, w, cons_ne _ _, cons_mono le_rfl _root_.zero_le, by rw [ap_cons, ap_nil], mem_L.mpr (.inl ⟨Q, rfl, h⟩), m⟩)
/-- A label b of B before a word. -/
theorem q_l (h : Mem b B) (m : Mem Q (nq B C)) : Mem (Kp Q b) (nq B C) := by
  obtain ⟨w, a, rfl, u, u', c1, rfl, c3, c4⟩ := mem_nq.mp m
  refine mem_nq.mpr ⟨cons (pair 0 b) (ap u u'), rdg_l a b, dc_l _ _, cons (pair 0 b) u, u', cons_mono le_rfl c1, ap_cons _ _ _, ?_, c4⟩
  exact in1_W.mpr (.inr ⟨cons (pair 0 b) 0, u, cons_ne _ _, cons_mono le_rfl _root_.zero_le, by rw [ap_cons, ap_nil],
    in1_C.mpr ⟨0, cons (pair 0 b) 0, _root_.zero_le, ap_nil _, in1_W.mpr (.inl rfl), mem_B.mpr (.inl ⟨b, rfl, h, .inl rfl⟩)⟩, c3⟩)
/-- A letter Q of C before a word. -/
theorem q_r (h : Mem Q C) (m : Mem b (nq B C)) : Mem (Kp Q b) (nq B C) := by
  obtain ⟨w, a, rfl, u, u', c1, rfl, c3, c4⟩ := mem_nq.mp m
  rcases in1_W.mp c3 with rfl | ⟨v, v', v0, d1, rfl, d3, d4⟩
  · exact mem_nq.mpr ⟨cons (pair 1 Q) (ap 0 u'), rdg_r a Q, dc_r _ _, 0, cons (pair 1 Q) u', _root_.zero_le, by rw [ap_nil, ap_nil], c3, cC_cons h c4⟩
  · obtain ⟨z, z', f1, rfl, f3, f4⟩ := in1_C.mp d3
    refine mem_nq.mpr ⟨cons (pair 1 Q) (ap (ap (ap z z') v') u'), rdg_r a Q, dc_r _ _, cons (pair 1 Q) (ap (ap z z') v'), u', cons_mono le_rfl c1, ap_cons _ _ _, ?_, c4⟩
    exact in1_W.mpr (.inr ⟨cons (pair 1 Q) (ap z z'), v', cons_ne _ _, cons_mono le_rfl d1, ap_cons _ _ _, in1_C.mpr ⟨cons (pair 1 Q) z, z', cons_mono le_rfl f1, ap_cons _ _ _, cC_cons h f3, f4⟩, d4⟩)
/-- **Lemma 4**, for a set S that contains the parts of its members. -/
theorem q_keep (hS : ∀ x, x ≠ 0 → Mem x S → x = Kp (kl x) (kr x) ∧ Mem (kr x) S ∧ Mem (kl x) S) (hB : ∀ b, Mem b S → ¬ Lt (kr t) b → Mem b B) (hC : ∀ Q, Mem Q S → ¬ In t Q → Mem Q C)
    (m : Mem x S) (n : ¬ Lt t x) : Mem x (nq B C) := by
  revert m n
  refine strong1 (R := fun x => Mem x S → ¬ Lt t x → Mem x (nq B C)) ((sig_mem.ap2 (.var 0) (.const _)).imp ((sig_lt.ap2 (.const _) (.var 0)).not.imp (sig_mem.ap2 (.var 0) (.const _)))) (fun x ih m n => ?_) x
  by_cases x0 : x = 0
  · rw [x0]; exact q_zero
  obtain ⟨e, m1, m2⟩ := hS x x0 m
  rw [lt_def, not_or] at n
  obtain ⟨-, n⟩ := n
  have n1 : ¬ Lt t (kl x) := fun h => n ⟨x0, .inl h⟩
  have n2 : ¬ Lt t (kr x) := fun h => n ⟨x0, .inr (.inl h)⟩
  rw [e]
  by_cases c : Lt (kr t) (kr x)
  · exact q_r (hC _ m2 fun h => n ⟨x0, .inr (.inr ⟨c, .inr h⟩)⟩) (ih _ (kr_lt x0) m1 n2)
  · exact q_l (hB _ m1 c) (ih _ (kl_lt x0) m2 n1)
end

/-! ### Lemma 3 -/

section
variable {N : 𝔐.N} (iF : ∀ F, F < N → Gd 0 F → Mem (kl t) F → Mem (kl x) F → rd (kr t) ≤ rd (kr x) → Mem (kl x) (quo (kl t) F))
include iF
theorem sb_keep (l : F < N) (g : Gd 0 F) (m : Mem (kl x) F) (h : rd (kr t) ≤ rd (kr x)) : Mem (kl x) (sb qT (kl t) F) := by
  unfold sb; split_ifs with c
  · exact m
  · exact iF F l g c m h
theorem fm_C (g : Gd 1 M) (l : M ≤ N) (ft : Fm t M) (fx : Fm x M) : Fm x (pd (qC t M)) := by
  revert g l ft fx
  have s1 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fm t (v 0) := (Fn.eqF (fn_qC.app2 (.const _) (.var 0)) (.const _)).not
  have s2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fm x (v 0) := (Fn.eqF (fn_qC.app2 (.const _) (.var 0)) (.const _)).not
  have s3 : Fn fun v : Fin 1 → 𝔐.N => pd (qC t (v 0)) := by have := fn_qC.app2 (.const t) (.var (𝔐 := 𝔐) (n := 1) 0); tdd [this]
  refine strong1 (R := fun M => Gd 1 M → M ≤ N → Fm t M → Fm x M → Fm x (pd (qC t M))) ((sig_gd 1).imp (Sig0.imp (by tdd) (s1.imp (s2.imp (s2.ap1 s3))))) (fun M ih g l ft fx => ?_) M
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, f, g⟩
  · exact absurd ft (fm_nil t)
  have lF : F < N := ((lt_node _ _ _ _).1.trans (lt_c1 _ _)).trans_le l
  have lR : R ≤ N := (c_lt R).le.trans l
  by_cases lo : Lo t R
  · obtain ⟨a, b⟩ := seg_lo t F n R lo
    have ft' := a.mp ft
    obtain ⟨R0, q0, q1, -⟩ := bb_C (m := 0) _root_.zero_le g ft'
    rw [b ft']
    by_cases lx : Lo x R
    · exact (seg_lo x _ n _ ⟨q0, by rw [q1]; exact lx.2⟩).1.mpr (ih R (c_lt R) g lR ft' ((seg_lo x F n R lx).1.mp fx))
    · obtain ⟨b1, b2⟩ := (seg_hi x F n R lx).1.mp fx
      have rx : rd (kr t) ≤ rd (kr x) := le_of_add_le_add_right (lo.2.le.trans (not_lt.mp fun h => lx ⟨R0, h⟩))
      exact (seg_hi x _ n _ fun h => lx ⟨R0, by rw [← q1]; exact h.2⟩).1.mpr ⟨b1, sb_keep iF lF f b2 rx⟩
  · obtain ⟨a, b⟩ := seg_hi t F n R lo
    obtain ⟨a1, a2⟩ := a.mp ft
    rw [b ft]
    by_cases c : rd (kr x) < rd (kr t)
    · refine (seg_lo x _ n _ ⟨cons_ne _ _, by rw [hd_cons, c2B]; exact add_lt_add_left c 1⟩).1.mpr ?_
      by_cases lx : Lo x R
      · exact (seg_lo x F _ R lx).1.mpr ((seg_lo x F n R lx).1.mp fx)
      · exact (seg_hi x F _ R lx).1.mpr ⟨.inr (add_lt_add_left c 1), ((seg_hi x F n R lx).1.mp fx).2⟩
    · have lx : ¬ Lo x R := fun h => lo ⟨h.1, (add_le_add_left (not_lt.mp c) 1).trans_lt h.2⟩
      obtain ⟨b1, b2⟩ := (seg_hi x F n R lx).1.mp fx
      exact (seg_hi x _ n _ fun h => c (lt_of_add_lt_add_right (by have := h.2; rwa [hd_cons, c2B] at this))).1.mpr ⟨b1, iF F lF f a2 b2 (not_lt.mp c)⟩
theorem fm_M {K : 𝔐.N} (rx : rd (kr t) ≤ rd (kr x)) (hK : Mem (kl x) K) (g : Gd 1 M) (l : M ≤ N) (h : rd (kr x) < m ∧ Bb m (tl M) ∨ m ≤ rd (kr x) ∧ Fm x M) : Fm x (ap (qM t M) (cons (nB K (m + 1)) 0)) := by
  revert g l h
  have s2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fm x (v 0) := (Fn.eqF (fn_qC.app2 (.const _) (.var 0)) (.const _)).not
  have s3 : Fn fun v : Fin 1 → 𝔐.N => ap (qM t (v 0)) (cons (nB K (m + 1)) 0) := fn_ap.app2 (fn_qM.app2 (.const _) (.var 0)) (.const _)
  have s4 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Bb m (tl (v 0)) := sig_bb.ap2 (.const _) (by tdd)
  refine strong1 (R := fun M => Gd 1 M → M ≤ N → (rd (kr x) < m ∧ Bb m (tl M) ∨ m ≤ rd (kr x) ∧ Fm x M) → Fm x (ap (qM t M) (cons (nB K (m + 1)) 0)))
    ((sig_gd 1).imp (Sig0.imp (by tdd) (Sig0.imp (.or ((Wob.sig_out _).and s4) ((Wob.sig_out _).and s2)) (s2.ap1 s3)))) (fun M ih g l h => ?_) M
  have no (y : 𝔐.N) : ¬ Lo y 0 := fun h => h.1 rfl
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, f, g⟩
  · rw [qM_nil, ap_nil]
    rcases h with h | h
    · exact (seg_hi x _ _ _ (no x)).1.mpr ⟨.inr (add_lt_add_left h.1 1), hK⟩
    · exact absurd h.2 (fm_nil x)
  have lF : F < N := ((lt_node _ _ _ _).1.trans (lt_c1 _ _)).trans_le l
  have lR : R ≤ N := (c_lt R).le.trans l
  rw [tl_cons] at h
  rw [qM_cons, ap_cons]
  -- the first bound of the rest
  have bd : ap (qM t R) (cons (nB K (m + 1)) 0) ≠ 0 ∧ t2 (hd (ap (qM t R) (cons (nB K (m + 1)) 0))) = if R = 0 then m + 1 else t2 (hd R) := by
    rcases gd1_cases g with rfl | ⟨F', n', R', rfl, -, -⟩
    · rw [qM_nil, ap_nil, hd_cons, c2B, if_pos rfl]; exact ⟨cons_ne _ _, rfl⟩
    · rw [qM_cons, ap_cons, hd_cons, hd_cons, c2B, c2B, if_neg (cons_ne _ _)]; exact ⟨cons_ne _ _, rfl⟩
  obtain ⟨b0, b1⟩ := bd
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine (seg_lo x _ n _ ⟨b0, ?_⟩).1.mpr (ih R (c_lt R) g lR (.inl ⟨h1, ?_⟩))
    · rw [b1]; split_ifs with R0
      · exact add_lt_add_left h1 1
      · exact ((lt_succ_le _ _).mp (add_lt_add_left h1 1)).trans_lt ((bb_iff.mp h2).resolve_left R0).1
    · rcases (bb_iff.mp h2) with e | e
      · have z : tl (0 : 𝔐.N) = 0 := le_antisymm (tl_le 0) _root_.zero_le
        rw [e, z]; exact bb_nil
      · exact e.2
  · by_cases lx : Lo x R
    · refine (seg_lo x _ n _ ⟨b0, by rw [b1, if_neg lx.1]; exact lx.2⟩).1.mpr (ih R (c_lt R) g lR (.inr ⟨h1, (seg_lo x F n R lx).1.mp h2⟩))
    · obtain ⟨c1, c2⟩ := (seg_hi x F n R lx).1.mp h2
      refine (seg_hi x _ n _ fun h => ?_).1.mpr ⟨c1, sb_keep iF lF f c2 rx⟩
      have h := h.2; rw [b1] at h; split_ifs at h with R0
      · exact absurd (lt_of_add_lt_add_right h) (not_lt.mpr h1)
      · exact lx ⟨R0, h⟩
end

/-! ### Sets of trees: the step -/

section
variable (iT : ∀ a b : 𝔐.N, a + b < t + X → KT a b)
include iT
theorem cut_S (e : X = nS m M) (t0 : t ≠ 0) (g : Gd 1 M) (b : Bb m (tl M)) (mt : Mem t X) (mx : Mem x X) (n : ¬ In t x) : Mem x (cS t m M) := by
  have G0 : Gd 0 X := e ▸ gd_S.mpr ⟨g, b⟩
  have lM : M < X := by rw [e]; exact (lt_node _ _ _ _).2.1
  obtain ⟨-, -, m2, m3⟩ := (cs_S t m M t0).1.mp (e ▸ mt)
  revert mx n
  refine strong1 (R := fun x => Mem x X → ¬ In t x → Mem x (cS t m M)) ((sig_mem.ap2 (.var 0) (.const _)).imp ((sig_in.ap2 (.const _) (.var 0)).not.imp (sig_mem.ap2 (.var 0) (.const _)))) (fun x ih mx n => ?_) x
  by_cases x0 : x = 0
  · rw [x0]; unfold cS; split_ifs <;> exact mem_S0 _ _
  obtain ⟨y1, y2, y3, y4⟩ := (cs_S x m M x0).1.mp (e ▸ mx)
  rw [← e] at y2 y3
  rw [in_def, not_and] at n
  have n := n x0
  rw [not_or, not_or] at n
  obtain ⟨n1, n2, n3⟩ := n
  have z1 := ih _ (kr_lt x0) y2 n3
  have z2 := ih _ (kl_lt x0) y3 n2
  have lt0 {F : 𝔐.N} (l : F ≤ X) : kl t + F < t + X := add_lt_add_of_lt_of_le (kl_lt t0) l
  have iF : ∀ F, F < X → Gd 0 F → Mem (kl t) F → Mem (kl x) F → rd (kr t) ≤ rd (kr x) → Mem (kl x) (quo (kl t) F) := fun F l f a b c => by
    by_contra q; exact n1 ⟨c, iT _ _ (lt0 l.le) f a _ b q⟩
  unfold cS at z1 z2 ⊢
  split_ifs at z1 z2 ⊢ with c
  · refine (cs_S x _ _ x0).1.mpr ⟨y1, z1, z2, ?_⟩
    by_cases r : rd (kr x) < rd (kr t)
    · exact .inl r
    have r := not_lt.mp r
    refine .inr (fm_M iF r ?_ g lM.le ?_)
    · by_contra q; exact n1 ⟨r, iT _ _ (lt0 le_rfl) G0 (e ▸ m2) _ y3 (e ▸ q)⟩
    · by_cases q : rd (kr x) < m
      · exact .inl ⟨q, b⟩
      · exact .inr ⟨not_lt.mp q, y4.resolve_left q⟩
  · exact (cs_S x _ _ x0).1.mpr ⟨y1, z1, z2, y4.imp id (fm_C iF g lM.le (m3.resolve_left c))⟩
theorem cut_E (e : X = 0) (t0 : t ≠ 0) (mt : Mem t 0) (mx : Mem x 0) (n : ¬ In t x) : Mem x (cE' t) := by
  obtain ⟨-, -, m2⟩ := (mem_E t0).mp mt
  revert mx n
  refine strong1 (R := fun x => Mem x 0 → ¬ In t x → Mem x (cE' t)) ((sig_mem.ap2 (.var 0) (.const _)).imp ((sig_in.ap2 (.const _) (.var 0)).not.imp (sig_mem.ap2 (.var 0) (.const _)))) (fun x ih mx n => ?_) x
  by_cases x0 : x = 0
  · rw [x0]; exact mem_S0 _ _
  obtain ⟨y1, y2, y3⟩ := (mem_E x0).mp mx
  rw [in_def, not_and] at n
  have n := n x0
  rw [not_or, not_or] at n
  obtain ⟨n1, n2, n3⟩ := n
  refine (cs_S x _ _ x0).1.mpr ⟨y1, ih _ (kr_lt x0) y2 n3, ih _ (kl_lt x0) y3 n2, ?_⟩
  by_cases r : rd (kr x) < rd (kr t)
  · exact .inl r
  refine .inr ((seg_hi x _ _ _ fun h => h.1 rfl).1.mpr ⟨.inl rfl, ?_⟩)
  by_contra q; exact n1 ⟨not_lt.mp r, iT _ _ (by rw [e]; exact add_lt_add_left (kl_lt t0) 0) gd_E m2 _ y3 q⟩
theorem kt_step (iW : ∀ (i : ℕ) (A C : Prop) (a b : 𝔐.N), Kp4 i A C → a + b < t + X → KW i A C a b) : KT t X := by
  intro g mt x mx nx
  by_cases t0 : t = 0
  · rw [t0]; exact lt_zero x
  by_contra c
  have hB (m1 : Mem (kr t) X) (b : 𝔐.N) (mb : Mem b X) (nb : ¬ Lt (kr t) b) : Mem b (quo (kr t) X) := by
    by_contra q; exact nb (iT _ _ (add_lt_add_left (kr_lt t0) X) g m1 _ mb q)
  rcases gd0_cases g with rfl | ⟨Y, rfl, g5⟩ | ⟨k, M, e, g1, b⟩
  · obtain ⟨-, m1, m2⟩ := (mem_E t0).mp mt
    rw [quo_E0 t0 mt] at nx
    exact nx (q_keep (S := 0) (fun x x0 m => (mem_E x0).mp m) (hB m1) (fun Q mQ nQ => cut_E iT rfl t0 mt mQ nQ) mx c)
  · rcases cs_D t Y with ⟨w, a1, a2, a3, -, q⟩ | ⟨-, h⟩
    · rw [q, mem_D] at nx
      obtain ⟨w', b1, b2, b3⟩ := mem_D.mp mx
      have := (iW 5 True False w Y (.inr (.inr (.inr ⟨rfl, trivial, id⟩))) (add_lt_add_of_le_of_lt a1 (lt_node _ _ _ _).1) g5 a3 w' b3 (fun h => nx ⟨w', b1, b2, h⟩) 0 0 (by rw [dc_nil]; exact lt_zero _) fun _ => le_rfl).1
      rw [dc_ap0, dc_ap0, a2, b2] at this; exact c this
    · exact h mt
  · obtain ⟨-, m1, m2, m3⟩ := (cs_S t k M t0).1.mp (e ▸ mt)
    have q := (cs_S t k M t0).2 (e ▸ mt)
    rw [← e] at q m1
    rw [q] at nx
    exact nx (q_keep (S := X) (fun x x0 m => by obtain ⟨h1, h2, h3, -⟩ := (cs_S x k M x0).1.mp (e ▸ m); rw [← e] at h2 h3; exact ⟨h1, h2, h3⟩) (hB m1) (fun Q mQ nQ => cut_S iT e t0 g1 b mt mQ nQ) mx c)
end

/-! ### The induction -/

/-- The claims with all parameters. -/
def Kwb (i : ℕ) (A C : Prop) (t X s w w' : 𝔐.N) : Prop :=
  Gd i X → mW t X → mW s X → ¬ mW s (wq t X) → Lt (dc w) (dc w') → (A → rd (dc w) ≤ rd (dc w')) → Lt (dc (ap t w)) (dc (ap s w')) ∧ (C → rd (dc (ap t w)) ≤ rd (dc (ap s w')))
def Ktb (t X s : 𝔐.N) : Prop := Gd 0 X → Mem t X → Mem s X → ¬ Mem s (quo t X) → Lt t s
theorem sig_ktb : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Ktb (v 0) (v 1) (v 2) :=
  ((sig_gd 0).ap1 (.var 1)).imp ((sig_mem.ap2 (.var 0) (.var 1)).imp ((sig_mem.ap2 (.var 2) (.var 1)).imp ((sig_mem.ap2 (.var 2) (fn_quo.app2 (.var 0) (.var 1))).not.imp (sig_lt.ap2 (.var 0) (.var 2)))))
theorem sig_kwb (i : ℕ) (A C : Prop) : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => Kwb i A C (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have d3 : Fn fun v : Fin 5 → 𝔐.N => dc (v 3) := fn_dc.app1 (.var 3)
  have d4 : Fn fun v : Fin 5 → 𝔐.N => dc (v 4) := fn_dc.app1 (.var 4)
  have a1 : Fn fun v : Fin 5 → 𝔐.N => dc (ap (v 0) (v 3)) := fn_dc.app1 (fn_ap.app2 (.var 0) (.var 3))
  have a2 : Fn fun v : Fin 5 → 𝔐.N => dc (ap (v 2) (v 4)) := fn_dc.app1 (fn_ap.app2 (.var 2) (.var 4))
  exact ((sig_gd i).ap1 (.var 1)).imp ((sig_mW.ap2 (.var 0) (.var 1)).imp ((sig_mW.ap2 (.var 2) (.var 1)).imp ((sig_mW.ap2 (.var 2) (fn_wq.app2 (.var 0) (.var 1))).not.imp ((sig_lt.ap2 d3 d4).imp
    (((Wob.sig_out A).imp (Fn.leF (fn_rd.app1 d3) (fn_rd.app1 d4))).imp ((sig_lt.ap2 a1 a2).and ((Wob.sig_out C).imp (Fn.leF (fn_rd.app1 a1) (fn_rd.app1 a2)))))))))
theorem sig_ap5 {n : ℕ} {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3) (v 4)) {a b c d e : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) (he : Fn e) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) (e v) := k.fn (σ := ![a, b, c, d, e]) fun i => by fin_cases i <;> assumption
def KA (t X s w w' : 𝔐.N) : Prop := Ktb t X s ∧ Kwb 2 True True t X s w w' ∧ Kwb 3 False True t X s w w' ∧ Kwb 4 False False t X s w w' ∧ Kwb 5 True False t X s w w'
theorem ka_all (t X s w w' : 𝔐.N) : KA t X s w w' := by
  have key := strong2 (𝔐 := 𝔐) (R := fun n p => fst p + fst (snd p) = n → KA (fst p) (fst (snd p)) (fst (snd (snd p))) (fst (snd (snd (snd p)))) (snd (snd (snd (snd p))))) ?_ (fun n ih p h => ?_)
    (t + X) (pair t (pair X (pair s (pair w w'))))
  · simp only [fst_pair, snd_pair] at key; exact key trivial
  · have p1 : Fn fun v : Fin 2 → 𝔐.N => fst (v 1) := by tdd
    have p2 : Fn fun v : Fin 2 → 𝔐.N => fst (snd (v 1)) := by tdd
    have p3 : Fn fun v : Fin 2 → 𝔐.N => fst (snd (snd (v 1))) := by tdd
    have p4 : Fn fun v : Fin 2 → 𝔐.N => fst (snd (snd (snd (v 1)))) := by tdd
    have p5 : Fn fun v : Fin 2 → 𝔐.N => snd (snd (snd (snd (v 1)))) := by tdd
    have w (i : ℕ) (A C : Prop) := sig_ap5 (sig_kwb (𝔐 := 𝔐) i A C) p1 p2 p3 p4 p5
    exact Sig0.imp (by tdd) ((sig_ktb.ap3 p1 p2 p3).and ((w _ _ _).and ((w _ _ _).and ((w _ _ _).and (w _ _ _)))))
  have I (a b : 𝔐.N) (l : a + b < fst p + fst (snd p)) (s w w' : 𝔐.N) : KA a b s w w' := by
    have := ih _ (h ▸ l) (pair a (pair b (pair s (pair w w')))); simp only [fst_pair, snd_pair] at this; exact this trivial
  clear ih h
  generalize fst p = t at *; generalize fst (snd p) = X at *
  have iT (a b : 𝔐.N) (l : a + b < t + X) : KT a b := fun g m x mx nx => (I a b l x 0 0).1 g m mx nx
  have iW (i : ℕ) (A C : Prop) (a b : 𝔐.N) (k : Kp4 i A C) (l : a + b < t + X) : KW i A C a b := fun g m s ms ns w w' h h' => by
    obtain ⟨-, k2, k3, k4, k5⟩ := I a b l s w w'
    rcases k with ⟨rfl, x, y⟩ | ⟨rfl, x, y⟩ | ⟨rfl, x, y⟩ | ⟨rfl, x, y⟩
    · rw [eq_true x] at h'; rw [eq_true y]; exact k2 g m ms ns h h'
    · rw [eq_false x] at h'; rw [eq_true y]; exact k3 g m ms ns h h'
    · rw [eq_false x] at h'; rw [eq_false y]; exact k4 g m ms ns h h'
    · rw [eq_true x] at h'; rw [eq_false y]; exact k5 g m ms ns h h'
  exact ⟨fun g m => kt_step iT iW g m _, fun g m ms ns h h' => kw_step iT iW (.inl ⟨rfl, trivial, trivial⟩) g m _ ms ns _ _ h h', fun g m ms ns h h' => kw_step iT iW (.inr (.inl ⟨rfl, id, trivial⟩)) g m _ ms ns _ _ h h',
    fun g m ms ns h h' => kw_step iT iW (.inr (.inr (.inl ⟨rfl, id, id⟩))) g m _ ms ns _ _ h h', fun g m ms ns h h' => kw_step iT iW (.inr (.inr (.inr ⟨rfl, trivial, id⟩))) g m _ ms ns _ _ h h'⟩
/-- **Nothing is lost in the quotient**: T a good name, t and x in T, t not below x ⟹ x is in T/t. -/
theorem quo_keep (g : Gd 0 T) (mt : Mem t T) (mx : Mem x T) (n : ¬ Lt t x) : Mem x (quo t T) := by
  by_contra c; exact n ((ka_all t T x 0 0).1 g mt mx c)

end LogicUnity.CrossRepo.WeakBase.Cup
