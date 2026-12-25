import LogicUnity.CrossRepo.RoadWeakBasePatWord
import LogicUnity.CrossRepo.RoadWeakBaseKcnSen

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 4: covered gives embedded, in every model of RCA₀

`Cv w w' H`: the list H is a covering of the word w into the word w′: strictly increasing, and it keeps ≤₁ and ≤₂. `CovM w w'`: there is such a list.
**`emb_of_cov`**: for terms s, t over c, g, h, f, if `W s` is covered by `W t`, then s is embedded in t.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.PatM
open RCA0 Ktc Uni

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- The list H is a covering of w into w'. -/
def Cv (w w' H : 𝔐.N) : Prop := (∀ i j, i < j → j < leng w → nth H i < nth H j) ∧ (∀ i, i < leng w → nth H i < leng w') ∧
  (∀ i j, i < leng w → j < leng w → R1 w i j → R1 w' (nth H i) (nth H j)) ∧ ∀ i j, i < leng w → j < leng w → R2 w i j → R2 w' (nth H i) (nth H j)
/-- **w is covered by w'.** -/
def CovM (w w' : 𝔐.N) : Prop := ∃ H, Cv w w' H

theorem sz_pos {u : 𝔐.N} (h : Fou u) : 0 < sz u := by
  rcases fo_iff.mp h with rfl | ⟨x, rfl, -⟩ | ⟨x, y, rfl, -⟩ | ⟨x, y, z, rfl, -⟩
  · rw [sz_cc]; exact zero_lt_one'
  · rw [sz_gg]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _)
  · rw [sz_hh]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _)
  · rw [sz_ff]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _)
theorem fn_An : Fn fun v : Fin 2 → 𝔐.N => An (v 0) (v 1) := by unfold An; rdd [fn_nth.app2]
theorem fn_Bn : Fn fun v : Fin 2 → 𝔐.N => Bn (v 0) (v 1) := by unfold Bn; rdd [fn_nth.app2]
theorem fn_Cn : Fn fun v : Fin 2 → 𝔐.N => Cn (v 0) (v 1) := by unfold Cn; rdd [fn_nth.app2]
theorem sig_fo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fou (v 0) := sig_cx sig_noK sig_all

/-- A block that begins in a part ends in it. -/
theorem seg {u d w : 𝔐.N} (T : ∀ k, k < sz u → k + An (W u) k ≤ sz u) (U : Sits u d w) {j : 𝔐.N} (a : d ≤ j) (b : j < d + sz u) : j + An w j ≤ d + sz u := by
  obtain ⟨k, rfl⟩ := exists_add_of_le a
  have l : k < sz u := lt_of_add_lt_add_left b
  have := T k l
  rw [An, U k l, add_assoc]; exact add_le_add_right this d
/-- **A block that begins in the word of a term ends in it.** -/
theorem W_top {t : 𝔐.N} (h : Fou t) : ∀ k, k < sz t → k + An (W t) k ≤ sz t := by
  refine strong1 (R := fun t => Fou t → ∀ k, k < sz t → k + An (W t) k ≤ sz t) (by rdd [sig_fo.ap1, fn_sz.app1, fn_An.app2, fn_W.app1]) (fun t ih h k hk => ?_) t h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · have e := (abc (sits_cc (sits_self (cc : 𝔐.N)))).1
    rw [sz_cc] at hk ⊢
    obtain rfl : k = 0 := by om hk
    rw [e]; om hk
  · have T := ih _ (lt_node _ _ _ _).2.2 hx
    obtain ⟨e0, e1, S, e2⟩ := sits_gg (sits_self (gg x))
    have e0 := (abc e0).1; have e1 := (abc e1).1; have e2 := (abc e2).1
    rw [_root_.zero_add] at e1 S e2
    rw [sz_gg] at hk ⊢
    by_cases k0 : k = 0; · rw [k0, e0]; om hk
    by_cases k1 : k = 1; · rw [k1, e1]; om hk
    by_cases k2 : k = sz x + 1 + 1; · rw [k2, e2]
    have g := seg T S (j := k) (by om k0 k1) (by om hk k2)
    om g
  · have T := ih _ (lt_node _ _ _ _).1 hx; have T' := ih _ (lt_node _ _ _ _).2.1 hy
    obtain ⟨e0, S, e1, S'⟩ := sits_hh (sits_self (hh x y))
    have e0 := (abc e0).1; have e1 := (abc e1).1
    rw [_root_.zero_add] at e1 S S'
    rw [sz_hh] at hk ⊢
    by_cases k0 : k = 0; · rw [k0, e0]; om hk
    by_cases k1 : k = sz x + 1; · rw [k1, e1]; om hk
    by_cases k2 : k < sz x + 1
    · have g := seg T S (j := k) (by om k0) (by om k2)
      om g
    · have g := seg T' S' (j := k) (by om k1 k2) (by om hk)
      om g
  · have T := ih _ (lt_node _ _ _ _).1 hx; have T' := ih _ (lt_node _ _ _ _).2.1 hy; have T'' := ih _ (lt_node _ _ _ _).2.2 hz
    obtain ⟨e0, S, e1, S', e2, S''⟩ := sits_ff (sits_self (ff x y z))
    have e0 := (abc e0).1; have e1 := (abc e1).1; have e2 := (abc e2).1
    rw [_root_.zero_add] at e1 S S' e2 S''
    rw [sz_ff] at hk ⊢
    by_cases k0 : k = 0; · rw [k0, e0]; om hk
    by_cases k1 : k = sz x + 1; · rw [k1, e1]; om hk
    by_cases k3 : k = sz x + sz y + 1 + 1; · rw [k3, e2]; om hk
    by_cases k2 : k < sz x + 1
    · have g := seg T S (j := k) (by om k0) (by om k2)
      om g
    by_cases k4 : k < sz x + sz y + 1 + 1
    · have g := seg T' S' (j := k) (by om k1 k2) (by om k4)
      om g
    · have g := seg T'' S'' (j := k) (by om k3 k4) (by om hk)
      om g

section
variable {w w' H : 𝔐.N} (c : Cv w w' H)
include c
/-- The image of a block stays in the block of the image. -/
theorem blk {u d k : 𝔐.N} (hu : Fou u) (U : Sits u d w) (l : d + sz u ≤ leng w) (hk : k < sz u) : nth H (d + k) < nth H d + An w' (nth H d) := by
  have s := sz_pos hu
  have e : An w d = sz u := by
    have := U 0 s
    rw [_root_.add_zero] at this
    rw [An, this]
    have A := sits_self u
    rcases fo_iff.mp hu with rfl | ⟨x, rfl, -⟩ | ⟨x, y, rfl, -⟩ | ⟨x, y, z, rfl, -⟩
    · rw [sz_cc]; exact (abc (sits_cc A)).1
    · rw [sz_gg]; exact (abc (sits_gg A).1).1
    · rw [sz_hh]; exact (abc (sits_hh A).1).1
    · rw [sz_ff]; exact (abc (sits_ff A).1).1
  exact (c.2.2.1 d (d + k) (by om l s) (by om l hk) ⟨le_self_add, by rw [e]; exact add_lt_add_right hk d⟩).2
theorem dive {u a d e k : 𝔐.N} (hu : Fou u) (ha : Fou a) (U : Sits u d w) (l : d + sz u ≤ leng w) (A : Sits a e w') (x : e ≤ nth H d) (y : nth H d < e + sz a) (hk : k < sz u) : nth H (d + k) < e + sz a :=
  (blk c hu U l hk).trans_le (seg (W_top ha) A x y)
/-- A successor goes to a successor. -/
theorem suc {d b x y z : 𝔐.N} (l : d + b < leng w) (b0 : 0 < b) (e : Bn w d = b ∨ Cn w d = b) (g : nth w' (nth H d) = tr x y z) : (¬ y = 0 ∧ nth H (d + b) = nth H d + y) ∨ (¬ z = 0 ∧ nth H (d + b) = nth H d + z) := by
  have b1 : ¬ b = 0 := b0.ne'
  have s := c.2.2.2 d (d + b) (by om l) l (by rcases e with e | e; exacts [.inr (.inl (by rw [e]; exact ⟨b1, rfl⟩)), .inr (.inr (by rw [e]; exact ⟨b1, rfl⟩))])
  have n := c.1 d (d + b) (lt_add_of_pos_right _ b0) l
  obtain ⟨-, g1, g2⟩ := abc g
  unfold R2 at s; rw [g1, g2] at s
  rcases s with s | s | s
  · exact absurd s n.ne'
  · exact .inl s
  · exact .inr s
/-- A point with a further point above it in ≤₁ does not go to one that is maximal. -/
theorem nomax {d x y : 𝔐.N} (l : d + 1 < leng w) (e : 1 < An w d) (g : nth w' (nth H d) = tr 1 x y) : False := by
  have s := (c.2.2.1 d (d + 1) (by om l) l ⟨le_self_add, add_lt_add_right e d⟩).2
  have n := c.1 d (d + 1) (lt_succ_self _) l
  rw [(abc g).1] at s
  om s n

/-- What the first point of a term with a symbol is: it has a successor inside the word. -/
theorem fst_suc {u d : 𝔐.N} (hu : Fou u) (n : ¬ u = cc) (U : Sits u d w) : ∃ b, 0 < b ∧ b < sz u ∧ Bn w d = b := by
  rcases (fo_iff.mp hu).resolve_left n with ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · refine ⟨1, zero_lt_one', ?_, (abc (sits_gg U).1).2.1⟩
    rw [sz_gg]; exact lt_of_le_of_lt le_add_self (lt_succ_self _)
  · refine ⟨sz x + 1, lt_of_le_of_lt _root_.zero_le (lt_succ_self _), ?_, (abc (sits_hh U).1).2.1⟩
    rw [sz_hh]; generalize sz x = p; generalize sz y = q; om p q
  · refine ⟨sz x + 1, lt_of_le_of_lt _root_.zero_le (lt_succ_self _), ?_, (abc (sits_ff U).1).2.1⟩
    rw [sz_ff]; generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r
/-- The first point of such a term does not go to a point without a successor. -/
theorem nomark {u d x : 𝔐.N} (hu : Fou u) (n : ¬ u = cc) (U : Sits u d w) (l : d + sz u ≤ leng w) (g : nth w' (nth H d) = tr x 0 0) : False := by
  obtain ⟨b, b0, bs, e⟩ := fst_suc c hu n U
  rcases suc c ((add_lt_add_right bs d).trans_le l) b0 (.inl e) g with s | s
  exacts [s.1 rfl, s.1 rfl]
set_option maxHeartbeats 2000000 in
theorem emb_all : ∀ v u d e : 𝔐.N, Fou u → Fou v → Sits u d w → Sits v e w' → d + sz u ≤ leng w → e ≤ nth H d → (∀ k, k < sz u → nth H (d + k) < e + sz v) → Emb u v := by
  refine Skl.strong4 (R := fun v u d e => Fou u → Fou v → Sits u d w → Sits v e w' → d + sz u ≤ leng w → e ≤ nth H d → (∀ k, k < sz u → nth H (d + k) < e + sz v) → Emb u v)
    (by rdd [sig_fo.ap1, sig_sits.ap3, fn_sz.app1, fn_leng.app1, fn_nth.app2, sig_emb.ap2]) fun v ih u d e hu hv U V l x y => ?_
  by_cases n : u = cc
  · rw [n]; exact c_emb sig_noK sig_all hv
  have s0 := sz_pos hu
  have y0 := y 0 s0
  rw [_root_.add_zero] at y0
  have mk {r : 𝔐.N} (g : nth w' (nth H d) = tr r 0 0) : False := nomark c hu n U l g
  -- into a part
  have into (a e' : 𝔐.N) (la : a < v) (ha : Fou a) (A : Sits a e' w') (h1 : e' ≤ nth H d) (h2 : nth H d < e' + sz a) : Emb u a :=
    ih a la u d e' hu ha U A l h1 fun k hk => dive c hu ha U l A h1 h2 hk
  rcases fo_iff.mp hv with rfl | ⟨t, rfl, ht⟩ | ⟨t, t', rfl, ht, ht'⟩ | ⟨t, t', t'', rfl, ht, ht', ht''⟩
  · rw [sz_cc] at y0
    have : nth H d = e := by om x y0
    exact (mk (by rw [this]; exact sits_cc V)).elim
  · -- g
    obtain ⟨e0, e1, T, e2⟩ := sits_gg V
    have L := lt_node (1 + 1 + 1) cc cc t
    rw [sz_gg] at y0 y
    by_cases i1 : nth H d = e + 1
    · exact (mk (by rw [i1]; exact e1)).elim
    by_cases i2 : nth H d = e + (sz t + 1 + 1)
    · exact (mk (by rw [i2]; exact e2)).elim
    by_cases i0 : nth H d = e
    · have g0 := e0; rw [← i0] at g0
      rcases (fo_iff.mp hu).resolve_left n with ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
      · obtain ⟨f0, f1, P, f2⟩ := sits_gg U
        rw [sz_gg] at l
        have z1 := sz_pos hp
        have s1 := suc c (b := 1) (by om l) zero_lt_one' (.inl (abc f0).2.1) g0
        have s2 := suc c (b := sz p + 1 + 1) (by om l) (by om z1) (.inr (abc f0).2.2) g0
        have m1 := c.1 (d + 1) (d + (sz p + 1 + 1)) (by om z1) (by om l)
        have m2 := c.1 (d + 1) (d + (1 + 1)) (by om z1) (by om l)
        have a1 : nth H (d + 1) = e + 1 := by om s1 s2 m1 i0
        have a2 : nth H (d + (sz p + 1 + 1)) = e + (sz t + 1 + 1) := by om s1 s2 m1 i0
        refine emb_nn.mpr (.inr ⟨rfl, emb_atom.mpr rfl, emb_atom.mpr rfl, ih t L.2.2 p _ _ hp ht P T (by om l) (by om a1 m2) fun k hk => ?_⟩)
        have m3 := c.1 (d + (1 + 1) + k) (d + (sz p + 1 + 1)) (by om hk) (by om l)
        om m3 a2
      · obtain ⟨f0, P, f1, Q⟩ := sits_hh U
        rw [sz_hh] at l
        have z1 := sz_pos hp; have z2 := sz_pos hq
        have s1 := suc c (b := sz p + 1) (by om l) (by om z1) (.inl (abc f0).2.1) g0
        have m1 := c.1 d (d + 1) (by om l) (by om l)
        have m2 := c.1 (d + 1) (d + (sz p + 1)) (by om z1) (by om l)
        have a1 : nth H (d + (sz p + 1)) = e + (sz t + 1 + 1) := by om s1 m1 m2 i0
        exact (nomax c (d := d + (sz p + 1)) (by om l z2) (by rw [(abc f1).1]; om z2) (by rw [a1]; exact e2)).elim
      · obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_ff U
        rw [sz_ff] at l
        have z1 := sz_pos hp; have z2 := sz_pos hq
        have s1 := suc c (b := sz p + 1) (by om l) (by om z1) (.inl (abc f0).2.1) g0
        have s2 := suc c (b := sz p + sz q + 1 + 1) (by om l) (by om z1) (.inr (abc f0).2.2) g0
        have m1 := c.1 d (d + 1) (by om l) (by om l)
        have m2 := c.1 (d + 1) (d + (sz p + 1)) (by om z1) (by om l)
        have m3 := c.1 (d + (sz p + 1)) (d + (sz p + sz q + 1 + 1)) (by om z1) (by om l)
        exact (by om s1 s2 m1 m2 m3 i0 : False).elim
    · exact emb_in (.inr (.inr (into t _ L.2.2 ht T (by om i0 i1 x) (by om i2 y0))))
  · -- h
    obtain ⟨e0, T, e1, T'⟩ := sits_hh V
    have L := lt_node 0 t t' cc
    rw [sz_hh] at y0 y
    by_cases i1 : nth H d = e + (sz t + 1)
    · exact (mk (by rw [i1]; exact e1)).elim
    by_cases i0 : nth H d = e
    · have g0 := e0; rw [← i0] at g0
      rcases (fo_iff.mp hu).resolve_left n with ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
      · obtain ⟨f0, f1, P, f2⟩ := sits_gg U
        rw [sz_gg] at l
        have z1 := sz_pos hp
        have s1 := suc c (b := 1) (by om l) zero_lt_one' (.inl (abc f0).2.1) g0
        have s2 := suc c (b := sz p + 1 + 1) (by om l) (by om z1) (.inr (abc f0).2.2) g0
        have m1 := c.1 (d + 1) (d + (sz p + 1 + 1)) (by om z1) (by om l)
        exact (by om s1 s2 m1 : False).elim
      · obtain ⟨f0, P, f1, Q⟩ := sits_hh U
        rw [sz_hh] at l y
        have z1 := sz_pos hp; have z2 := sz_pos hq
        have s1 := suc c (b := sz p + 1) (by om l) (by om z1) (.inl (abc f0).2.1) g0
        have m1 := c.1 d (d + 1) (by om l) (by om l)
        have a1 : nth H (d + (sz p + 1)) = e + (sz t + 1) := by om s1 i0
        have m3 := c.1 (d + (sz p + 1)) (d + (sz p + 1 + 1)) (by om l) (by om l z2)
        refine emb_nn.mpr (.inr ⟨rfl, ih t L.1 p _ _ hp ht P T (by om l) (by om m1 i0) fun k hk => ?_, ih t' L.2.1 q _ _ hq ht' Q T' (by om l) (by om m3 a1) fun k hk => ?_, emb_atom.mpr rfl⟩)
        · have m2 := c.1 (d + 1 + k) (d + (sz p + 1)) (by om hk) (by om l)
          om m2 a1
        · have := y (sz p + 1 + 1 + k) (by om hk)
          rw [← add_assoc] at this; om this
      · obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_ff U
        rw [sz_ff] at l
        have z1 := sz_pos hp; have z2 := sz_pos hq
        have s1 := suc c (b := sz p + 1) (by om l) (by om z1) (.inl (abc f0).2.1) g0
        have s2 := suc c (b := sz p + sz q + 1 + 1) (by om l) (by om z1) (.inr (abc f0).2.2) g0
        have m3 := c.1 (d + (sz p + 1)) (d + (sz p + sz q + 1 + 1)) (by om z1) (by om l)
        exact (by om s1 s2 m3 : False).elim
    by_cases i2 : nth H d < e + (sz t + 1)
    · exact emb_in (.inl (into t _ L.1 ht T (by om i0 x) (by om i2)))
    · exact emb_in (.inr (.inl (into t' _ L.2.1 ht' T' (by om i1 i2) (by om y0))))
  · -- f
    obtain ⟨e0, T, e1, T', e2, T''⟩ := sits_ff V
    have L := lt_node (1 + 1) t t' t''
    rw [sz_ff] at y0 y
    by_cases i1 : nth H d = e + (sz t + 1)
    · exact (mk (by rw [i1]; exact e1)).elim
    by_cases i3 : nth H d = e + (sz t + sz t' + 1 + 1)
    · exact (mk (by rw [i3]; exact e2)).elim
    by_cases i0 : nth H d = e
    · have g0 := e0; rw [← i0] at g0
      -- the successors of the first point are maximal
      have mx {b : 𝔐.N} (l' : d + b + 1 < leng w) (b0 : 0 < b) (h : Bn w d = b ∨ Cn w d = b) (a : 1 < An w (d + b)) : False := by
        rcases suc c (by om l') b0 h g0 with s | s
        · exact nomax c l' a (x := 0) (y := 0) (by rw [s.2, i0]; exact e1)
        · exact nomax c l' a (x := 0) (y := 0) (by rw [s.2, i0]; exact e2)
      rcases (fo_iff.mp hu).resolve_left n with ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
      · obtain ⟨f0, f1, P, f2⟩ := sits_gg U
        rw [sz_gg] at l
        have z1 := sz_pos hp
        exact (mx (b := 1) (by om l) zero_lt_one' (.inl (abc f0).2.1) (by rw [(abc f1).1]; om z1)).elim
      · obtain ⟨f0, P, f1, Q⟩ := sits_hh U
        rw [sz_hh] at l
        have z1 := sz_pos hp; have z2 := sz_pos hq
        exact (mx (b := sz p + 1) (by om l z2) (by om z1) (.inl (abc f0).2.1) (by rw [(abc f1).1]; om z2)).elim
      · obtain ⟨f0, P, f1, Q, f2, S⟩ := sits_ff U
        rw [sz_ff] at l y
        have z1 := sz_pos hp; have z2 := sz_pos hq; have z3 := sz_pos hr
        have s1 := suc c (b := sz p + 1) (by om l) (by om z1) (.inl (abc f0).2.1) g0
        have s2 := suc c (b := sz p + sz q + 1 + 1) (by om l) (by om z1) (.inr (abc f0).2.2) g0
        have m1 := c.1 d (d + 1) (by om l) (by om l)
        have m6 := c.1 (d + (sz p + 1)) (d + (sz p + sz q + 1 + 1)) (by om z1) (by om l)
        have a1 : nth H (d + (sz p + 1)) = e + (sz t + 1) := by om s1 s2 m6 i0
        have a2 : nth H (d + (sz p + sz q + 1 + 1)) = e + (sz t + sz t' + 1 + 1) := by om s1 s2 m6 i0
        have m3 := c.1 (d + (sz p + 1)) (d + (sz p + 1 + 1)) (by om l) (by om l)
        have m5 := c.1 (d + (sz p + sz q + 1 + 1)) (d + (sz p + sz q + 1 + 1 + 1)) (by om l) (by om l z3)
        refine emb_nn.mpr (.inr ⟨rfl, ih t L.1 p _ _ hp ht P T (by om l) (by om m1 i0) fun k hk => ?_, ih t' L.2.1 q _ _ hq ht' Q T' (by om l) (by om m3 a1) fun k hk => ?_,
          ih t'' L.2.2 r _ _ hr ht'' S T'' (by om l) (by om m5 a2) fun k hk => ?_⟩)
        · have m2 := c.1 (d + 1 + k) (d + (sz p + 1)) (by om hk) (by om l)
          om m2 a1
        · have m2 := c.1 (d + (sz p + 1 + 1) + k) (d + (sz p + sz q + 1 + 1)) (by om hk) (by om l)
          om m2 a2
        · have := y (sz p + sz q + 1 + 1 + 1 + k) (by om hk)
          rw [← add_assoc] at this; om this
    by_cases i2 : nth H d < e + (sz t + 1)
    · exact emb_in (.inl (into t _ L.1 ht T (by om i0 x) (by om i2)))
    by_cases i4 : nth H d < e + (sz t + sz t' + 1 + 1)
    · exact emb_in (.inr (.inl (into t' _ L.2.1 ht' T' (by om i1 i2) (by om i4))))
    · exact emb_in (.inr (.inr (into t'' _ L.2.2 ht'' T'' (by om i3 i4) (by om y0))))
end
/-- **Covered gives embedded**, in every model of RCA₀, for the terms over c, g, h, f. -/
theorem emb_of_cov {s t : 𝔐.N} (hs : Fou s) (ht : Fou t) (h : CovM (W s) (W t)) : Emb s t := by
  obtain ⟨H, c⟩ := h
  refine emb_all c t s 0 0 hs ht (sits_self s) (sits_self t) (by rw [_root_.zero_add]; exact le_rfl) _root_.zero_le fun k hk => ?_
  rw [_root_.zero_add, _root_.zero_add]; exact c.2.1 k hk
end
end LogicUnity.CrossRepo.WeakBase.PatM
