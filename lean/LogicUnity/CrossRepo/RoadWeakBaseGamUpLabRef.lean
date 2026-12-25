import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabMap
import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabSys

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 4: the order in a quotient

After `nt-order/PROOF.md`, section 3. In every model of RCA₀.
* **`map_le`**: for t, x, y in X, t in neither x nor y: if the codes of x and y in X/t are in order, then x ≤ y. One lemma for each kind of part (`ref_P`, `ref_W`, `ref_T0`, `ref_T2`, `ref_T3`, `ref_L`), by induction on y, then an induction on t.
* `theMp`: the map with its laws. With `lsOf` (lane D): **the sets of labels Lab/b/b′… are ranked by expressions of M_Γ**, Lab by Γ, all others below Γ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Rk
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k l m n p q r s t u v w x y z a b c d e x' y' A C X Y Z T T' X' Y' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Cup (sc sc_inj)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The order of the codes in b/t implies the order in b. -/
def Rp (t b : 𝔐.N) : Prop := ∀ x y, Ip x b → Ip y b → ¬ Le t x → ¬ Le t y → Le (fp t b x) (fp t b y) → Le x y
/-- The same for a list. -/
def Rl (t X : 𝔐.N) : Prop := ∀ x y, Il x X → Il y X → ¬ Le t x → ¬ Le t y → Le (Ft t X x) (Ft t X y) → Le x y

theorem ref_P (h1 : Rl u X) (h2 : Rl w Y) : Rp (nd 0 u w) (pP X Y) := by
  intro x y hx hy nx ny h
  obtain ⟨x1, x2, rfl, a1, a2⟩ := ip_P.mp hx
  obtain ⟨y1, y2, rfl, b1, b2⟩ := ip_P.mp hy
  rw [le_00] at nx ny
  rw [fp_P, fp_P] at h
  rw [le_00]
  split_ifs at h with c d d
  · simp only [le_00, le_11] at h
    exact ⟨rfl, h.2.1.2.1.2.1, h2 _ _ a2 b2 (fun k => nx ⟨rfl, c, k⟩) (fun k => ny ⟨rfl, d, k⟩) h.2.1.2.1.2.2⟩
  · simp at h
  · simp at h
  · simp only [le_00] at h
    exact ⟨rfl, h1 _ _ a1 b1 c d h.2.1.2.1, h.2.1.2.2⟩

/-- An induction on the right side, for all left sides. -/
theorem ind_y {T : 𝔐.N} (_ : t ≠ 0) (F : 𝔐.N → 𝔐.N → Prop) (hF : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => F (v 0) (v 1))
    (s : ∀ y, Ip y T → ¬ Le t y → (∀ y', y' < y → Ip y' T → ¬ Le t y' → ∀ x, Ip x T → ¬ Le t x → F x y' → Le x y') → ∀ x, Ip x T → ¬ Le t x → F x y → Le x y) :
    ∀ x y, Ip x T → Ip y T → ¬ Le t x → ¬ Le t y → F x y → Le x y := by
  intro x y
  have := strong2 (𝔐 := 𝔐) (R := fun y x => Ip x T → Ip y T → ¬ Le t x → ¬ Le t y → F x y → Le x y) (by tdd [sig_ip.ap2, sig_le.ap2, hF.ap2])
    (fun y ih x hx hy nx ny h => s y hy ny (fun y' l h1 h2 x' h3 h4 h5 => ih y' l x' h3 h1 h4 h2 h5) x hx nx h) y x
  exact this

theorem ref_W (ht : Ip (nd 2 u w) (pW X)) (h1 : Rl u X) (h2 : Rp w (pW X)) : Rp (nd 2 u w) (pW X) := by
  have sh {y : 𝔐.N} (hy : Ip y (pW X)) (ny : ¬ Le (nd 2 u w) y) := il_ww ((map_all _ y _).1 ht hy ny)
  refine ind_y (nd_ne _ _ _) (fun x y => Le (fp (nd 2 u w) (pW X) x) (fp (nd 2 u w) (pW X) y)) (by rdd [sig_le.ap2, fn_fp.app3]) fun y hy ny ih x hx nx h => ?_
  rcases ip_W.mp hy with rfl | ⟨d, y, rfl, d1, d2⟩
  · rcases ip_W.mp hx with rfl | ⟨b, x, rfl, b1, b2⟩
    · simp
    rw [le_n2] at nx
    rw [fp_W0] at h
    by_cases c : Le u b
    · rw [fp_Wl c] at h; simp at h
    · rcases sh b2 fun k => nx (.inl k) with ⟨a, e, -⟩ | ⟨a, g, e, -⟩
      · rw [fp_Wa c _ _ _ e] at h; simp at h
      · rw [fp_Wb c _ _ _ e] at h; simp at h
  rcases ip_W.mp hx with rfl | ⟨b, x, rfl, b1, b2⟩
  · rw [le_z2]; exact zero_W d2
  have ny' := ny; have nx' := nx
  rw [le_n2] at nx' ny'
  have I := ih y (lt_nd2 _ _ _) d2 fun k => ny' (.inl k)
  rw [le_n2]
  by_cases c' : Le u d
  · rw [fp_Wl c'] at h
    by_cases c : Le u b
    · rw [fp_Wl c] at h; simp [o0] at h
      exact .inr ⟨rfl, h.1, h2 _ _ b2 d2 (fun k => nx' (.inr ⟨rfl, c, k⟩)) (fun k => ny' (.inr ⟨rfl, c', k⟩)) h.2⟩
    · rcases sh b2 fun k => nx' (.inl k) with ⟨a, e, -⟩ | ⟨a, g, e, -⟩
      · rw [fp_Wa c _ _ _ e] at h; simp at h
      · rw [fp_Wb c _ _ _ e] at h; simp [o0] at h
  · rcases sh d2 fun k => ny' (.inl k) with ⟨a', e', -⟩ | ⟨a', g', e', -⟩
    · rw [fp_Wa c' _ _ _ e'] at h
      by_cases c : Le u b
      · rw [fp_Wl c] at h; simp at h
      · rcases sh b2 fun k => nx' (.inl k) with ⟨a, e, -⟩ | ⟨a, g, e, -⟩
        · rw [fp_Wa c _ _ _ e] at h
          simp only [le_00, le_n2, le_nil, true_and, and_true] at h
          rcases h with h | ⟨j1, j2⟩
          · exact .inl (I _ hx nx (by rw [fp_Wa c _ _ _ e, e']; simpa using h))
          · exact .inr ⟨rfl, h1 _ _ b1 d1 c c' j1, I _ b2 (fun k => nx' (.inl k)) (by rw [e, e']; simpa using j2)⟩
        · rw [fp_Wb c _ _ _ e] at h; simp at h
    · rw [fp_Wb c' _ _ _ e'] at h
      by_cases c : Le u b
      · rw [fp_Wl c] at h; simp [o0] at h
        exact .inl (I _ hx nx (by rw [fp_Wl c, e']; simpa [o0] using h))
      · rcases sh b2 fun k => nx' (.inl k) with ⟨a, e, -⟩ | ⟨a, g, e, -⟩
        · rw [fp_Wa c _ _ _ e] at h; simp at h
        · rw [fp_Wb c _ _ _ e] at h
          simp only [le_00, le_11, le_n2, le_nil, true_and, and_true] at h
          obtain ⟨h | ⟨j1, j2⟩, j3⟩ := h
          · exact .inl (I _ hx nx (by rw [fp_Wb c _ _ _ e, e']; simpa using ⟨h, j3⟩))
          · exact .inr ⟨rfl, h1 _ _ b1 d1 c c' j1, I _ b2 (fun k => nx' (.inl k)) (by rw [e, e']; simpa using ⟨j2, j3⟩)⟩

/-- For a part whose codes are all `nd 0 a 0`: it is enough to look at a. -/
theorem ref_g (ht : Ip t b) (sh : ∀ x, Il x (qq t b) → ∃ a, x = nd 0 a 0) (h : ∀ x y, Ip x b → Ip y b → ¬ Le t x → ¬ Le t y → Le (t1 (fp t b x)) (t1 (fp t b y)) → Le x y) : Rp t b := by
  intro x y hx hy nx ny k
  obtain ⟨a, e⟩ := sh _ ((map_all _ x _).1 ht hx nx)
  obtain ⟨a', e'⟩ := sh _ ((map_all _ y _).1 ht hy ny)
  refine h x y hx hy nx ny ?_
  rw [e, e'] at k ⊢; simpa using k

theorem ref_T0 (ht : Ip (nd 0 u 0) (pT A C)) (h1 : Rl u C) : Rp (nd 0 u 0) (pT A C) := by
  refine ref_g ht (fun x h => by rw [qq, q1_T0, q2_T] at h; obtain ⟨a, e, -⟩ := il_one h; exact ⟨a, e⟩) ?_
  refine ind_y (nd_ne _ _ _) (fun x y => Le (t1 (fp (nd 0 u 0) (pT A C) x)) (t1 (fp (nd 0 u 0) (pT A C) y))) (by tdd [sig_le.ap2, fn_fp.app3]) fun y hy ny ih x hx nx h => ?_
  have hx' := ip_T.mp hx
  rcases ip_T.mp hy with ⟨d, rfl, d1⟩ | ⟨d, y, rfl, d1, d2⟩ | ⟨y, z, rfl, d1, d2⟩
  · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩
    · simp [fp_T00] at h
      rw [le_00] at nx ny ⊢
      exact ⟨rfl, h1 _ _ b1 d1 (fun k => nx ⟨rfl, k, le_nil.mpr rfl⟩) (fun k => ny ⟨rfl, k, le_nil.mpr rfl⟩) h, le_nil.mpr rfl⟩
    · simp [fp_T00, fp_T02] at h
    · simp [fp_T00, fp_T03] at h
  · rw [le_n2] at ny
    have I := ih y (lt_nd2 _ _ _) d2 fun k => ny (.inl k)
    rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n2]
    · simp [fp_T00, fp_T02] at h
      exact .inl (I _ hx nx (by simpa [fp_T00] using h))
    · simp [fp_T02] at h
      rcases h with h | ⟨j1, j2⟩
      · exact .inl (I _ hx nx (by simpa [fp_T02] using h))
      · rw [le_n2] at nx; exact .inr ⟨rfl, j1, I _ b2 (fun k => nx (.inl k)) j2⟩
    · simp [fp_T02, fp_T03] at h
      exact .inl (I _ hx nx (by simpa [fp_T03] using h))
  · rw [le_n3] at ny
    have I := ih y (lt_nd1 _ _ _) d1 fun k => ny (.inl k)
    have J := ih z (lt_nd2 _ _ _) d2 fun k => ny (.inr (.inl k))
    rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n3]
    · simp [fp_T00, fp_T03] at h
      exact h.elim (fun h => .inl (I _ hx nx (by simpa [fp_T00] using h))) fun h => .inr (.inl (J _ hx nx (by simpa [fp_T00] using h)))
    · simp [fp_T02, fp_T03] at h
      exact h.elim (fun h => .inl (I _ hx nx (by simpa [fp_T02] using h))) fun h => .inr (.inl (J _ hx nx (by simpa [fp_T02] using h)))
    · simp [fp_T03] at h
      rcases h with h | h | ⟨j1, j2⟩
      · exact .inl (I _ hx nx (by simpa [fp_T03] using h))
      · exact .inr (.inl (J _ hx nx (by simpa [fp_T03] using h)))
      · rw [le_n3] at nx; exact .inr (.inr ⟨rfl, I _ b1 (fun k => nx (.inl k)) j1, J _ b2 (fun k => nx (.inr (.inl k))) j2⟩)

theorem ref_T2 (ht : Ip (nd 2 u w) (pT A C)) (h1 : Rl u A) (h2 : Rp w (pT A C)) : Rp (nd 2 u w) (pT A C) := by
  refine ref_g ht (fun x h => by rw [qq, q1_T2, q2_T] at h; obtain ⟨a, e, -⟩ := il_one h; exact ⟨a, e⟩) ?_
  refine ind_y (nd_ne _ _ _) (fun x y => Le (t1 (fp (nd 2 u w) (pT A C) x)) (t1 (fp (nd 2 u w) (pT A C) y))) (by tdd [sig_le.ap2, fn_fp.app3]) fun y hy ny ih x hx nx h => ?_
  have hx' := ip_T.mp hx
  rcases ip_T.mp hy with ⟨d, rfl, d1⟩ | ⟨d, y, rfl, d1, d2⟩ | ⟨y, z, rfl, d1, d2⟩
  · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩
    · simp [fp_T20] at h
      rw [le_00]; exact ⟨rfl, h, le_nil.mpr rfl⟩
    · by_cases c : Le w x <;> simp [fp_T20, fp_T22, c] at h
    · simp [fp_T20, fp_T23] at h
  · rw [le_n2] at ny
    have I := ih y (lt_nd2 _ _ _) d2 fun k => ny (.inl k)
    by_cases c' : Le w y
    · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n2]
      · simp [fp_T20, fp_T22, c'] at h
        exact .inl (I _ hx nx (by simpa [fp_T20] using h))
      · by_cases c : Le w x
        · simp [fp_T22, c, c'] at h
          rcases h with h | ⟨j1, j2⟩
          · exact .inl (I _ hx nx (by simpa [fp_T22, c] using h))
          · rw [le_n2] at nx
            exact .inr ⟨rfl, h1 _ _ b1 d1 (fun k => nx (.inr ⟨rfl, k, c⟩)) (fun k => ny (.inr ⟨rfl, k, c'⟩)) j1, I _ b2 (fun k => nx (.inl k)) j2⟩
        · simp [fp_T22, c, c'] at h
          exact .inl (I _ hx nx (by simpa [fp_T22, c] using h))
      · simp [fp_T22, fp_T23, c'] at h
        exact .inl (I _ hx nx (by simpa [fp_T23] using h))
    · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩
      · simp [fp_T20, fp_T22, c'] at h
      · by_cases c : Le w x
        · simp [fp_T22, c, c'] at h
        · simp [fp_T22, c, c'] at h
          rw [le_n2]; exact .inr ⟨rfl, h.1, h2 _ _ b2 d2 c c' h.2⟩
      · simp [fp_T22, fp_T23, c'] at h
  · rw [le_n3] at ny
    have I := ih y (lt_nd1 _ _ _) d1 fun k => ny (.inl k)
    have J := ih z (lt_nd2 _ _ _) d2 fun k => ny (.inr (.inl k))
    rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n3]
    · simp [fp_T20, fp_T23] at h
      exact h.elim (fun h => .inl (I _ hx nx (by simpa [fp_T20] using h))) fun h => .inr (.inl (J _ hx nx (by simpa [fp_T20] using h)))
    · by_cases c : Le w x <;> simp [fp_T22, fp_T23, c] at h <;>
        exact h.elim (fun h => .inl (I _ hx nx (by simpa [fp_T22, c] using h))) fun h => .inr (.inl (J _ hx nx (by simpa [fp_T22, c] using h)))
    · simp [fp_T23] at h
      rcases h with h | h | ⟨j1, j2⟩
      · exact .inl (I _ hx nx (by simpa [fp_T23] using h))
      · exact .inr (.inl (J _ hx nx (by simpa [fp_T23] using h)))
      · rw [le_n3] at nx; exact .inr (.inr ⟨rfl, I _ b1 (fun k => nx (.inl k)) j1, J _ b2 (fun k => nx (.inr (.inl k))) j2⟩)

/-! ### T(A,C)/b(u,w): words with a constant -/

/-- The word and the constant of a code. -/
noncomputable def wv (r : 𝔐.N) : 𝔐.N := t1 (t1 (t1 r))
noncomputable def wc (r : 𝔐.N) : 𝔐.N := t2 (t1 r)
@[simp] theorem wv_cw (l r : 𝔐.N) : wv (cw l r) = nd 2 l (wv r) := by simp [wv, cw]
@[simp] theorem wc_cw (l r : 𝔐.N) : wc (cw l r) = wc r := by simp [wc, cw]
@[simp] theorem wv_nd (x : 𝔐.N) : wv (nd 0 (nd 0 o0 x) 0) = 0 := by simp [wv, o0]
@[simp] theorem wc_nd (x : 𝔐.N) : wc (nd 0 (nd 0 o0 x) 0) = x := by simp [wc]
@[simp] theorem le_o0 : Le (o0 : 𝔐.N) o0 := by simp [o0]
@[simp] theorem l11 : Le (l1 x) (l1 y) ↔ Le x y := by simp [l1]
@[simp] theorem l22 : Le (l2 x) (l2 y) ↔ Le x y := by simp [l2]
@[simp] theorem l33 : Le (l3 x) (l3 y) ↔ Le x y := by simp [l3]
@[simp] theorem l12 : ¬ Le (l1 x) (l2 y) := by simp [l1, l2]
@[simp] theorem l13 : ¬ Le (l1 x) (l3 y) := by simp [l1, l3]
@[simp] theorem l21 : ¬ Le (l2 x) (l1 y) := by simp [l1, l2]
@[simp] theorem l23 : ¬ Le (l2 x) (l3 y) := by simp [l2, l3]
@[simp] theorem l31 : ¬ Le (l3 x) (l1 y) := by simp [l1, l3]
@[simp] theorem l32 : ¬ Le (l3 x) (l2 y) := by simp [l2, l3]

theorem ref_T3 (ht : Ip (nd 3 u w) (pT A C)) (h1 : Rp u (pT A C)) (h2 : Rp w (pT A C)) : Rp (nd 3 u w) (pT A C) := by
  have key := ind_y (t := nd 3 u w) (T := pT A C) (nd_ne _ _ _) (fun x y => Le (wv (fp (nd 3 u w) (pT A C) x)) (wv (fp (nd 3 u w) (pT A C) y)) ∧ Le (wc (fp (nd 3 u w) (pT A C) x)) (wc (fp (nd 3 u w) (pT A C) y)))
    (by unfold wv wc; tdd [sig_le.ap2, fn_fp.app3]) fun y hy ny ih x hx nx h => ?_
  · intro x y hx hy nx ny k
    obtain ⟨v, c, e, -⟩ := il_wc ((map_all _ x _).1 ht hx nx)
    obtain ⟨v', c', e', -⟩ := il_wc ((map_all _ y _).1 ht hy ny)
    refine key x y hx hy nx ny ?_
    rw [e, e'] at k ⊢; simpa [wv, wc] using k
  have hx' := ip_T.mp hx
  rcases ip_T.mp hy with ⟨d, rfl, d1⟩ | ⟨d, y, rfl, d1, d2⟩ | ⟨y, z, rfl, d1, d2⟩
  · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩
    · simp [fp_T30] at h
      rw [le_00]; exact ⟨rfl, h, le_nil.mpr rfl⟩
    · simp [fp_T30, fp_T32] at h
    · by_cases c : Le u x <;> simp [fp_T30, fp_T33, c] at h
  · rw [le_n2] at ny
    have I := ih y (lt_nd2 _ _ _) d2 fun k => ny (.inl k)
    rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n2]
    · simp [fp_T30, fp_T32] at h
      exact .inl (I _ hx nx (by simpa [fp_T30] using h))
    · simp [fp_T32] at h
      obtain ⟨h | ⟨j1, j2⟩, j3⟩ := h
      · exact .inl (I _ hx nx (by simpa [fp_T32] using ⟨h, j3⟩))
      · rw [le_n2] at nx; exact .inr ⟨rfl, j1, I _ b2 (fun k => nx (.inl k)) ⟨j2, j3⟩⟩
    · by_cases c : Le u x <;> simp [fp_T32, fp_T33, c] at h <;> exact .inl (I _ hx nx (by simpa [fp_T33, c] using h))
  · rw [le_n3] at ny
    have I := ih y (lt_nd1 _ _ _) d1 fun k => ny (.inl k)
    have J := ih z (lt_nd2 _ _ _) d2 fun k => ny (.inr (.inl k))
    by_cases c' : Le u y
    · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n3]
      · simp [fp_T30, fp_T33, c'] at h
        exact .inl (I _ hx nx (by simpa [fp_T30] using h))
      · simp [fp_T32, fp_T33, c'] at h
        exact .inl (I _ hx nx (by simpa [fp_T32] using h))
      · by_cases c : Le u x
        · simp [fp_T33, c, c'] at h
          obtain ⟨h | ⟨j1, j2⟩, j3⟩ := h
          · exact .inl (I _ hx nx (by simpa [fp_T33, c] using ⟨h, j3⟩))
          · rw [le_n3] at nx
            exact .inr (.inr ⟨rfl, I _ b1 (fun k => nx (.inl k)) ⟨j2, j3⟩, h2 _ _ b2 d2 (fun k => nx (.inr (.inr ⟨rfl, c, k⟩))) (fun k => ny (.inr (.inr ⟨rfl, c', k⟩))) j1⟩)
        · simp [fp_T33, c, c'] at h
          exact .inl (I _ hx nx (by simpa [fp_T33, c] using h))
    · rcases hx' with ⟨c, rfl, b1⟩ | ⟨b, x, rfl, b1, b2⟩ | ⟨x, x', rfl, b1, b2⟩ <;> rw [le_n3]
      · simp [fp_T30, fp_T33, c'] at h
        exact .inr (.inl (J _ hx nx (by simpa [fp_T30] using h)))
      · simp [fp_T32, fp_T33, c'] at h
        exact .inr (.inl (J _ hx nx (by simpa [fp_T32] using h)))
      · by_cases c : Le u x
        · simp [fp_T33, c, c'] at h
          exact .inr (.inl (J _ hx nx (by simpa [fp_T33, c] using h)))
        · simp [fp_T33, c, c'] at h
          obtain ⟨h | ⟨j1, j2⟩, j3⟩ := h
          · exact .inr (.inl (J _ hx nx (by simpa [fp_T33, c] using ⟨h, j3⟩)))
          · rw [le_n3] at nx
            exact .inr (.inr ⟨rfl, h1 _ _ b1 d1 c c' j1, J _ b2 (fun k => nx (.inr (.inl k))) ⟨j2, j3⟩⟩)

/-! ### The labels -/

theorem le_nj {i j : ℕ} (hj : j = 3 ∨ j = 4) : Le (nd i x x') (nd j y y') ↔ Le (nd i x x') y ∨ Le (nd i x x') y' ∨ i = j ∧ Le x y ∧ Le x' y' := by
  rcases hj with rfl | rfl
  · exact le_n3
  · exact le_n4
theorem ip_L' : Ip x pL ↔ x = 0 ∨ ∃ i u w, (i = 3 ∨ i = 4) ∧ x = nd i u w ∧ Ip u pL ∧ Ip w pL := by
  rw [ip_L]; refine or_congr_right ⟨?_, ?_⟩
  · rintro (⟨u, w, h⟩ | ⟨u, w, h⟩)
    exacts [⟨3, u, w, .inl rfl, h⟩, ⟨4, u, w, .inr rfl, h⟩]
  · rintro ⟨i, u, w, rfl | rfl, h⟩
    exacts [.inl ⟨u, w, h⟩, .inr ⟨u, w, h⟩]
theorem ref_L {i : ℕ} (hi : i = 3 ∨ i = 4) (ht : Ip (nd i u w) pL) (h1 : Rp u pL) (h2 : Rp w pL) : Rp (nd i u w) pL := by
  refine ref_g ht (fun x h => by rw [qq, q1_L, q2_L] at h; obtain ⟨a, e, -⟩ := il_one h; exact ⟨a, e⟩) ?_
  refine ind_y (nd_ne _ _ _) (fun x y => Le (t1 (fp (nd i u w) pL x)) (t1 (fp (nd i u w) pL y))) (by tdd [sig_le.ap2, fn_fp.app3]) fun y hy ny ih x hx nx h => ?_
  rcases ip_L'.mp hx with rfl | ⟨j, x, x', hj, rfl, b1, b2⟩
  · exact zero_L hy
  rcases ip_L'.mp hy with rfl | ⟨j', y, z, hj', rfl, d1, d2⟩
  · by_cases ij : j = i
    · subst ij; by_cases c : Le u x <;> simp [fp_L0, fp_Le, c] at h
    · simp [fp_L0, fp_Ln ij] at h
  rw [le_nj hj'] at ny
  have I := ih y (lt_nd1 _ _ _) d1 fun k => ny (.inl k)
  have J := ih z (lt_nd2 _ _ _) d2 fun k => ny (.inr (.inl k))
  rw [le_nj hj']
  by_cases ij' : j' = i
  · subst ij'
    by_cases c' : Le u y
    · by_cases ij : j = j'
      · subst ij
        by_cases c : Le u x
        · simp [fp_Le, c, c'] at h
          rcases h with h | ⟨j1, j2⟩
          · exact .inl (I _ hx nx (by simpa [fp_Le, c] using h))
          · rw [le_nj hj] at nx
            exact .inr (.inr ⟨rfl, I _ b1 (fun k => nx (.inl k)) j2, h2 _ _ b2 d2 (fun k => nx (.inr (.inr ⟨rfl, c, k⟩))) (fun k => ny (.inr (.inr ⟨rfl, c', k⟩))) j1⟩)
        · simp [fp_Le, c, c'] at h
          exact .inl (I _ hx nx (by simpa [fp_Le, c] using h))
      · simp [fp_Le, fp_Ln ij, c'] at h
        exact .inl (I _ hx nx (by simpa [fp_Ln ij] using h))
    · by_cases ij : j = j'
      · subst ij
        by_cases c : Le u x
        · simp [fp_Le, c, c'] at h
          exact .inr (.inl (J _ hx nx (by simpa [fp_Le, c] using h)))
        · simp [fp_Le, c, c'] at h
          rcases h with h | ⟨j1, j2⟩
          · exact .inr (.inl (J _ hx nx (by simpa [fp_Le, c] using h)))
          · rw [le_nj hj] at nx
            exact .inr (.inr ⟨rfl, h1 _ _ b1 d1 c c' j1, J _ b2 (fun k => nx (.inr (.inl k))) j2⟩)
      · simp [fp_Le, fp_Ln ij, c'] at h
        exact .inr (.inl (J _ hx nx (by simpa [fp_Ln ij] using h)))
  · by_cases ij : j = i
    · subst ij
      by_cases c : Le u x <;> simp [fp_Le, fp_Ln ij', c] at h <;>
        exact h.elim (fun h => .inl (I _ hx nx (by simpa [fp_Le, c] using h))) fun h => .inr (.inl (J _ hx nx (by simpa [fp_Le, c] using h)))
    · simp [fp_Ln ij', fp_Ln ij] at h
      rcases h with h | h | ⟨j1, j2⟩
      · exact .inl (I _ hx nx (by simpa [fp_Ln ij] using h))
      · exact .inr (.inl (J _ hx nx (by simpa [fp_Ln ij] using h)))
      · rw [le_nj hj] at nx
        exact .inr (.inr ⟨by omega, I _ b1 (fun k => nx (.inl k)) j1, J _ b2 (fun k => nx (.inr (.inl k))) j2⟩)

/-! ### All parts and lists -/

theorem ref_all (t T : 𝔐.N) : (Ip t T → Rp t T) ∧ (Il t T → Rl t T) := by
  have key : ∀ t T p : 𝔐.N, (Ip t T → Ip (fst p) T → Ip (snd p) T → ¬ Le t (fst p) → ¬ Le t (snd p) → Le (fp t T (fst p)) (fp t T (snd p)) → Le (fst p) (snd p)) ∧
      (Il t T → Il (fst p) T → Il (snd p) T → ¬ Le t (fst p) → ¬ Le t (snd p) → Le (Ft t T (fst p)) (Ft t T (snd p)) → Le (fst p) (snd p)) := by
    refine strong3 (by tdd [sig_ip.ap2, sig_il.ap2, sig_le.ap2, fn_fp.app3, fn_Ft.app3]) fun t ih T p => ?_
    have iP {s S : 𝔐.N} (l : s < t) (h : Ip s S) : Rp s S := fun x y a b c d e => by
      have := (ih s l S (pair x y)).1 h; rw [fst_pair, snd_pair] at this; exact this a b c d e
    have iL {s S : 𝔐.N} (l : s < t) (h : Il s S) : Rl s S := fun x y a b c d e => by
      have := (ih s l S (pair x y)).2 h; rw [fst_pair, snd_pair] at this; exact this a b c d e
    suffices H : (Ip t T → Rp t T) ∧ (Il t T → Rl t T) from ⟨fun h => H.1 h _ _, fun h => H.2 h _ _⟩
    clear p
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rcases ip_form ht with ⟨rfl, rfl⟩ | ⟨X, Y, rfl⟩ | ⟨X, rfl⟩ | ⟨A, C, rfl⟩ | rfl
      · intro x y hx hy; rw [ip_U.mp hx, ip_U.mp hy]; simp
      · obtain ⟨u, w, rfl, a, b⟩ := ip_P.mp ht
        exact ref_P (iL (lt_nd1 _ _ _) a) (iL (lt_nd2 _ _ _) b)
      · rcases ip_W.mp ht with rfl | ⟨u, w, rfl, a, b⟩
        · intro x y hx _ nx; exact absurd (zero_W hx) nx
        · exact ref_W ht (iL (lt_nd1 _ _ _) a) (iP (lt_nd2 _ _ _) b)
      · rcases ip_T.mp ht with ⟨u, rfl, a⟩ | ⟨u, w, rfl, a, b⟩ | ⟨u, w, rfl, a, b⟩
        · exact ref_T0 ht (iL (lt_nd1 _ _ _) a)
        · exact ref_T2 ht (iL (lt_nd1 _ _ _) a) (iP (lt_nd2 _ _ _) b)
        · exact ref_T3 ht (iP (lt_nd1 _ _ _) a) (iP (lt_nd2 _ _ _) b)
      · rcases ip_L'.mp ht with rfl | ⟨i, u, w, hi, rfl, a, b⟩
        · intro x y hx _ nx; exact absurd (zero_L hx) nx
        · exact ref_L hi ht (iP (lt_nd1 _ _ _) a) (iP (lt_nd2 _ _ _) b)
    · intro x y hx hy nx ny h
      obtain ⟨b, Y, rfl, ht'⟩ := il_cases ht
      obtain ⟨b1, Y1, e1, hx'⟩ := il_cases hx; obtain ⟨rfl, rfl⟩ := cons_inj.mp e1
      obtain ⟨b2, Y2, e2, hy'⟩ := il_cases hy; obtain ⟨rfl, rfl⟩ := cons_inj.mp e2
      rcases ht' with ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩
      · have i := iP (lt_nd1 _ _ _) a
        have sh {x : 𝔐.N} (hx : Ip x b) (nx : ¬ Le u x) := il_two ((map_all _ x _).1 a hx nx)
        rcases hx' with ⟨x, rfl, kx⟩ | ⟨x, rfl, kx⟩ <;> rcases hy' with ⟨y, rfl, ky⟩ | ⟨y, rfl, ky⟩
        · rw [Ft_00, Ft_00] at h
          rw [le_00] at nx ny ⊢
          exact ⟨rfl, i _ _ kx ky (fun k => nx ⟨rfl, k, le_nil.mpr rfl⟩) (fun k => ny ⟨rfl, k, le_nil.mpr rfl⟩) h, le_nil.mpr rfl⟩
        · rw [Ft_00, Ft_01] at h
          rw [le_00] at nx
          rcases sh kx fun k => nx ⟨rfl, k, le_nil.mpr rfl⟩ with ⟨a, e, -⟩ | ⟨a, e, -⟩ <;> rw [e] at h <;> simp at h
        · rw [Ft_00, Ft_01] at h
          rw [le_00] at ny
          rcases sh ky fun k => ny ⟨rfl, k, le_nil.mpr rfl⟩ with ⟨a, e, -⟩ | ⟨a, e, -⟩ <;> rw [e] at h <;> simp at h
        · rw [Ft_01, Ft_01] at h
          simp only [le_11, true_and] at h; exact le_11.mpr ⟨rfl, h.1⟩
      · have i := iL (lt_nd1 _ _ _) a
        rcases hx' with ⟨x, rfl, kx⟩ | ⟨x, rfl, kx⟩ <;> rcases hy' with ⟨y, rfl, ky⟩ | ⟨y, rfl, ky⟩
        · rwa [Ft_10, Ft_10] at h
        · rw [Ft_10, Ft_11] at h; simp at h
        · rw [Ft_10, Ft_11] at h; simp at h
        · rw [Ft_11, Ft_11, le_11] at h
          rw [le_11] at nx ny ⊢
          exact ⟨rfl, i _ _ kx ky (fun k => nx ⟨rfl, k, le_nil.mpr rfl⟩) (fun k => ny ⟨rfl, k, le_nil.mpr rfl⟩) h.2.1, le_nil.mpr rfl⟩
  exact ⟨fun h x y a b c d e => by have := (key t T (pair x y)).1 h; rw [fst_pair, snd_pair] at this; exact this a b c d e,
    fun h x y a b c d e => by have := (key t T (pair x y)).2 h; rw [fst_pair, snd_pair] at this; exact this a b c d e⟩
/-- **The order of the codes in X/t implies the order in X.** -/
theorem map_le (ht : Il t X) (hx : Il x X) (hy : Il y X) (nx : ¬ Le t x) (ny : ¬ Le t y) (h : Le (Ft t X x) (Ft t X y)) : Le x y := (ref_all t X).2 ht x y hx hy nx ny h

/-- **The map into a quotient, with its laws.** -/
noncomputable def theMp (𝔐 : Model.{0}) [RCA0 𝔐] : Mp 𝔐 where
  Ft := Ft
  fn_Ft := fn_Ft
  map_in _ _ _ := map_in
  map_le _ _ _ _ := map_le

end LogicUnity.CrossRepo.WeakBase.Gup.Rk
#print axioms LogicUnity.CrossRepo.WeakBase.Gup.Rk.theMp
