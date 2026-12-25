import LogicUnity.CrossRepo.RoadWeakBasePatCov

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 8: embedded iff covered, in every model of RCA₀

**`cov_iff_emb`**: for terms s, t over c, g, h, f: `W s` is covered by `W t` iff s is embedded in t.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatM
open RCA0 Ktc Uni

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

theorem shl_at {d l e H : 𝔐.N} (h : At (shl d l) e H) {k : 𝔐.N} (hk : k < leng l) : nth H (e + k) = d + nth l k := by rw [h k (by rw [leng_shl]; exact hk), nth_shl _ _ _ hk]
/-- Inside a part, from each place to the next. -/
theorem step {H m d e n : 𝔐.N} (E : ∀ k, k < n → nth H (d + k) = e + nth m k) (c : ∀ j, j < n → ∀ i, i < j → nth m i < nth m j) {k : 𝔐.N} (h : k + 1 < n) : nth H (d + k) < nth H (d + k + 1) := by
  rw [add_assoc, E k ((lt_succ_self k).trans h), E _ h]; exact add_lt_add_right (c _ h k (lt_succ_self k)) e

theorem cw_gg {p x m : 𝔐.N} (hp : Fou p) (c : Cw p x m) : Cw (gg p) (gg x) (mG (sz x) m) := by
  generalize e : mG (sz x) m = H
  have A := at_self H
  rw [← e, mG, at_cons, at_cons, at_app, at_cons, leng_shl, c.1] at A
  obtain ⟨H0, H1, S, H2, -⟩ := A
  rw [mG] at e; rw [e] at H0 H1 S H2
  simp only [_root_.zero_add] at H1 S H2
  have S (k : 𝔐.N) (hk : k < sz p) : nth H (1 + 1 + k) = 1 + 1 + nth m k := shl_at S (by rw [c.1]; exact hk)
  have H2 : nth H (sz p + 1 + 1) = sz x + 1 + 1 := by rw [← H2]; congr 1; ac_rfl
  have hl : leng H = sz p + 1 + 1 + 1 := by rw [← e]; simp only [leng_cons, Skl.leng_app, leng_shl, leng_nil, c.1, _root_.zero_add]
  obtain ⟨e0, e1, P, e2⟩ := sits_gg (sits_self (gg p)); obtain ⟨f0, f1, X, f2⟩ := sits_gg (sits_self (gg x))
  simp only [_root_.zero_add] at e1 P e2 f1 X f2
  have z := sz_pos hp
  have cs (i : 𝔐.N) (l : i < sz p + 1 + 1 + 1) : i = 0 ∨ i = 1 ∨ (∃ k, k < sz p ∧ i = 1 + 1 + k) ∨ i = sz p + 1 + 1 := by
    by_cases i0 : i = 0; · exact .inl i0
    by_cases i1 : i = 1; · exact .inr (.inl i1)
    by_cases i2 : i = sz p + 1 + 1; · exact .inr (.inr (.inr i2))
    obtain ⟨k, rfl⟩ := exists_add_of_le (show 1 + 1 ≤ i by om i0 i1)
    exact .inr (.inr (.inl ⟨k, by om l i2, rfl⟩))
  have rg (i : 𝔐.N) (l : i < sz (gg p)) : nth H i < sz (gg x) := by
    have c3 : ∀ k, k < sz p → nth m k < sz x := c.2.2.1
    rw [sz_gg] at l ⊢; generalize sz x = q at *
    rcases cs i l with rfl | rfl | ⟨k, hk, rfl⟩ | rfl
    · rw [H0]; om q
    · rw [H1]; om q
    · have := c3 k hk; rw [S k hk]; om this
    · rw [H2]; om q
  have R (i j : 𝔐.N) (l : i < sz (gg p)) (l' : j < sz (gg p)) : (R1 (W (gg p)) i j → R1 (W (gg x)) (nth H i) (nth H j)) ∧ (R2 (W (gg p)) i j → R2 (W (gg x)) (nth H i) (nth H j)) := by
    rw [sz_gg] at l
    rcases cs i l with rfl | rfl | ⟨k, hk, rfl⟩ | rfl
    · exact at_root e0 (by rw [f0, sz_gg]) H0 rg (fun _ => ⟨one_ne, H1⟩) (fun _ => ⟨succ_ne_zero _, H2⟩) j l'
    · refine at_block e1 f1 H1 (fun j a b => ?_) j
      by_cases j1 : j = 1
      · rw [j1, H1]; generalize sz x = q; exact ⟨le_rfl, by om q⟩
      · obtain ⟨k, rfl⟩ := exists_add_of_le (show 1 + 1 ≤ j by om a j1)
        have hk : k < sz p := by om b
        have := c.2.2.1 k hk; rw [S k hk]; generalize nth m k = r at *; exact ⟨by om r, by om this⟩
    · exact piece hp P X c S hk j
    · exact at_mark e2 f2 H2 j
  refine ⟨by rw [hl, sz_gg], inc fun i l => ?_, rg, fun i l j l' => (R i j l l').1, fun i l j l' => (R i j l l').2⟩
  rw [sz_gg] at l
  rcases cs i ((lt_succ_self i).trans l) with rfl | rfl | ⟨k, hk, rfl⟩ | rfl
  · rw [_root_.zero_add, H0, H1]; exact zero_lt_one'
  · have := S 0 z; rw [_root_.add_zero] at this; rw [this, H1]; generalize nth m 0 = r; om r
  · by_cases k1 : k + 1 < sz p
    · exact step S c.2.1 k1
    · have : (1 + 1 + k + 1 : 𝔐.N) = sz p + 1 + 1 := by om k1 hk
      rw [this, H2, S k hk]; have := c.2.2.1 k hk; om this
  · exact absurd l (lt_irrefl _)

theorem cw_hh {p q x y m m' : 𝔐.N} (hp : Fou p) (hq : Fou q) (c : Cw p x m) (c' : Cw q y m') : Cw (hh p q) (hh x y) (mH (sz x) m m') := by
  generalize e : mH (sz x) m m' = H
  have A := at_self H
  rw [← e, mH, at_cons, at_app, at_cons, leng_shl, c.1] at A
  obtain ⟨H0, S, H1, S'⟩ := A
  rw [mH] at e; rw [e] at H0 S H1 S'
  simp only [_root_.zero_add] at S H1 S'
  have S (k : 𝔐.N) (hk : k < sz p) : nth H (1 + k) = 1 + nth m k := shl_at S (by rw [c.1]; exact hk)
  have H1 : nth H (sz p + 1) = sz x + 1 := by rw [← H1]; congr 1; ac_rfl
  have S' (k : 𝔐.N) (hk : k < sz q) : nth H (sz p + 1 + 1 + k) = sz x + 1 + 1 + nth m' k := by rw [← shl_at S' (by rw [c'.1]; exact hk)]; congr 1; ac_rfl
  have hl : leng H = sz p + sz q + 1 + 1 := by rw [← e]; simp only [leng_cons, Skl.leng_app, leng_shl, leng_nil, c.1, c'.1, _root_.zero_add]; ac_rfl
  obtain ⟨e0, P, e1, Q⟩ := sits_hh (sits_self (hh p q)); obtain ⟨f0, X, f1, Y⟩ := sits_hh (sits_self (hh x y))
  simp only [_root_.zero_add] at e1 P Q f1 X Y
  have z := sz_pos hp; have z' := sz_pos hq
  have cs (i : 𝔐.N) (l : i < sz p + sz q + 1 + 1) : i = 0 ∨ (∃ k, k < sz p ∧ i = 1 + k) ∨ i = sz p + 1 ∨ ∃ k, k < sz q ∧ i = sz p + 1 + 1 + k := by
    by_cases i0 : i = 0; · exact .inl i0
    by_cases i1 : i = sz p + 1; · exact .inr (.inr (.inl i1))
    by_cases i2 : i < sz p + 1
    · obtain ⟨k, rfl⟩ := exists_add_of_le (show 1 ≤ i by om i0)
      exact .inr (.inl ⟨k, by om i2, rfl⟩)
    · obtain ⟨k, rfl⟩ := exists_add_of_le (show sz p + 1 + 1 ≤ i by om i1 i2)
      exact .inr (.inr (.inr ⟨k, by om l, rfl⟩))
  have rg (i : 𝔐.N) (l : i < sz (hh p q)) : nth H i < sz (hh x y) := by
    rw [sz_hh] at l ⊢
    rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · rw [H0]; generalize sz x = r; generalize sz y = r'; om r r'
    · have := c.2.2.1 k hk; rw [S k hk]; generalize sz y = r'; om this r'
    · rw [H1]; generalize sz x = r; generalize sz y = r'; om r r'
    · have := c'.2.2.1 k hk; rw [S' k hk]; generalize sz x = r; om this r
  have R (i j : 𝔐.N) (l : i < sz (hh p q)) (l' : j < sz (hh p q)) : (R1 (W (hh p q)) i j → R1 (W (hh x y)) (nth H i) (nth H j)) ∧ (R2 (W (hh p q)) i j → R2 (W (hh x y)) (nth H i) (nth H j)) := by
    rw [sz_hh] at l
    rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact at_root e0 (by rw [f0, sz_hh]) H0 rg (fun _ => ⟨succ_ne_zero _, H1⟩) (fun h => absurd rfl h) j l'
    · exact piece hp P X c S hk j
    · refine at_block e1 f1 H1 (fun j a b => ?_) j
      by_cases j1 : j = sz p + 1
      · rw [j1, H1]; generalize sz x = r; generalize sz y = r'; exact ⟨le_rfl, by om r r'⟩
      · obtain ⟨k, rfl⟩ := exists_add_of_le (show sz p + 1 + 1 ≤ j by om a j1)
        have hk : k < sz q := by om b
        have := c'.2.2.1 k hk; rw [S' k hk]; generalize nth m' k = r at *; generalize sz x = r' at *; exact ⟨by om r r', by om this r'⟩
    · exact piece hq Q Y c' S' hk j
  refine ⟨by rw [hl, sz_hh], inc fun i l => ?_, rg, fun i l j l' => (R i j l l').1, fun i l j l' => (R i j l l').2⟩
  rw [sz_hh] at l
  rcases cs i ((lt_succ_self i).trans l) with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · have := S 0 z; rw [_root_.add_zero] at this; rw [_root_.zero_add, this, H0]; generalize nth m 0 = r; om r
  · by_cases k1 : k + 1 < sz p
    · exact step S c.2.1 k1
    · have : (1 + k + 1 : 𝔐.N) = sz p + 1 := by om k1 hk
      rw [this, H1, S k hk]; have := c.2.2.1 k hk; om this
  · have := S' 0 z'; rw [_root_.add_zero] at this; rw [this, H1]; generalize nth m' 0 = r; generalize sz x = r'; om r r'
  · exact step S' c'.2.1 (by om l)

set_option maxHeartbeats 1000000 in
theorem cw_ff {p q s x y z m m' m'' : 𝔐.N} (hp : Fou p) (hq : Fou q) (hs : Fou s) (c : Cw p x m) (c' : Cw q y m') (c'' : Cw s z m'') : Cw (ff p q s) (ff x y z) (mF (sz x) (sz y) m m' m'') := by
  generalize e : mF (sz x) (sz y) m m' m'' = H
  have A := at_self H
  rw [← e, mF, at_cons, at_app, at_cons, at_app, at_cons, leng_shl, leng_shl, c.1, c'.1] at A
  obtain ⟨H0, S, H1, S', H2, S''⟩ := A
  rw [mF] at e; rw [e] at H0 S H1 S' H2 S''
  simp only [_root_.zero_add] at S H1 S' H2 S''
  have S (k : 𝔐.N) (hk : k < sz p) : nth H (1 + k) = 1 + nth m k := shl_at S (by rw [c.1]; exact hk)
  have H1 : nth H (sz p + 1) = sz x + 1 := by rw [← H1]; congr 1; ac_rfl
  have S' (k : 𝔐.N) (hk : k < sz q) : nth H (sz p + 1 + 1 + k) = sz x + 1 + 1 + nth m' k := by rw [← shl_at S' (by rw [c'.1]; exact hk)]; congr 1; ac_rfl
  have H2 : nth H (sz p + sz q + 1 + 1) = sz x + sz y + 1 + 1 := by rw [← H2]; congr 1; ac_rfl
  have S'' (k : 𝔐.N) (hk : k < sz s) : nth H (sz p + sz q + 1 + 1 + 1 + k) = sz x + sz y + 1 + 1 + 1 + nth m'' k := by rw [← shl_at S'' (by rw [c''.1]; exact hk)]; congr 1; ac_rfl
  have hl : leng H = sz p + sz q + sz s + 1 + 1 + 1 := by rw [← e]; simp only [leng_cons, Skl.leng_app, leng_shl, leng_nil, c.1, c'.1, c''.1, _root_.zero_add]; ac_rfl
  obtain ⟨e0, P, e1, Q, e2, U⟩ := sits_ff (sits_self (ff p q s)); obtain ⟨f0, X, f1, Y, f2, Z⟩ := sits_ff (sits_self (ff x y z))
  simp only [_root_.zero_add] at e1 P Q e2 U f1 X Y f2 Z
  have z1 := sz_pos hp; have z2 := sz_pos hq; have z3 := sz_pos hs
  have cs (i : 𝔐.N) (l : i < sz p + sz q + sz s + 1 + 1 + 1) : i = 0 ∨ (∃ k, k < sz p ∧ i = 1 + k) ∨ i = sz p + 1 ∨ (∃ k, k < sz q ∧ i = sz p + 1 + 1 + k) ∨ i = sz p + sz q + 1 + 1 ∨ ∃ k, k < sz s ∧ i = sz p + sz q + 1 + 1 + 1 + k := by
    by_cases i0 : i = 0; · exact .inl i0
    by_cases i1 : i = sz p + 1; · exact .inr (.inr (.inl i1))
    by_cases i3 : i = sz p + sz q + 1 + 1; · exact .inr (.inr (.inr (.inr (.inl i3))))
    by_cases i2 : i < sz p + 1
    · obtain ⟨k, rfl⟩ := exists_add_of_le (show 1 ≤ i by om i0)
      exact .inr (.inl ⟨k, by om i2, rfl⟩)
    by_cases i4 : i < sz p + sz q + 1 + 1
    · obtain ⟨k, rfl⟩ := exists_add_of_le (show sz p + 1 + 1 ≤ i by om i1 i2)
      exact .inr (.inr (.inr (.inl ⟨k, by om i4, rfl⟩)))
    · obtain ⟨k, rfl⟩ := exists_add_of_le (show sz p + sz q + 1 + 1 + 1 ≤ i by om i3 i4)
      exact .inr (.inr (.inr (.inr (.inr ⟨k, by om l, rfl⟩))))
  have rg (i : 𝔐.N) (l : i < sz (ff p q s)) : nth H i < sz (ff x y z) := by
    rw [sz_ff] at l ⊢
    rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · rw [H0]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r''
    · have := c.2.2.1 k hk; rw [S k hk]; generalize sz y = r'; generalize sz z = r''; om this r' r''
    · rw [H1]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r''
    · have := c'.2.2.1 k hk; rw [S' k hk]; generalize sz x = r; generalize sz z = r''; om this r r''
    · rw [H2]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r''
    · have := c''.2.2.1 k hk; rw [S'' k hk]; generalize sz x = r; generalize sz y = r'; om this r r'
  have R (i j : 𝔐.N) (l : i < sz (ff p q s)) (l' : j < sz (ff p q s)) : (R1 (W (ff p q s)) i j → R1 (W (ff x y z)) (nth H i) (nth H j)) ∧ (R2 (W (ff p q s)) i j → R2 (W (ff x y z)) (nth H i) (nth H j)) := by
    rw [sz_ff] at l
    rcases cs i l with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact at_root e0 (by rw [f0, sz_ff]) H0 rg (fun _ => ⟨succ_ne_zero _, H1⟩) (fun _ => ⟨succ_ne_zero _, H2⟩) j l'
    · exact piece hp P X c S hk j
    · exact at_mark e1 f1 H1 j
    · exact piece hq Q Y c' S' hk j
    · exact at_mark e2 f2 H2 j
    · exact piece hs U Z c'' S'' hk j
  refine ⟨by rw [hl, sz_ff], inc fun i l => ?_, rg, fun i l j l' => (R i j l l').1, fun i l j l' => (R i j l l').2⟩
  rw [sz_ff] at l
  rcases cs i ((lt_succ_self i).trans l) with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · have := S 0 z1; rw [_root_.add_zero] at this; rw [_root_.zero_add, this, H0]; generalize nth m 0 = r; om r
  · by_cases k1 : k + 1 < sz p
    · exact step S c.2.1 k1
    · have : (1 + k + 1 : 𝔐.N) = sz p + 1 := by om k1 hk
      rw [this, H1, S k hk]; have := c.2.2.1 k hk; om this
  · have := S' 0 z2; rw [_root_.add_zero] at this; rw [this, H1]; generalize nth m' 0 = r; generalize sz x = r'; om r r'
  · by_cases k1 : k + 1 < sz q
    · exact step S' c'.2.1 k1
    · have : (sz p + 1 + 1 + k + 1 : 𝔐.N) = sz p + sz q + 1 + 1 := by om k1 hk
      rw [this, H2, S' k hk]; have := c'.2.2.1 k hk; generalize sz x = r'; om this r'
  · have := S'' 0 z3; rw [_root_.add_zero] at this; rw [this, H2]; generalize nth m'' 0 = r; generalize sz x = r'; generalize sz y = r''; om r r' r''
  · exact step S'' c''.2.1 (by om l)

/-- **For an embedding, `Mp` is a covering.** -/
theorem mp_cw : ∀ t s : 𝔐.N, Fou s → Fou t → Emb s t → Cw s t (Mp t s) := by
  refine strong2 (R := fun t s => Fou s → Fou t → Emb s t → Cw s t (Mp t s)) (by rdd [sig_fo.ap1, sig_emb.ap2, sig_Cw.ap3, fn_Mp.app2]) fun t ih s hs ht h => ?_
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  have nc {j a b d : 𝔐.N} : ¬ Emb (node j a b d) cc := not_atom
  rcases fo_iff.mp ht with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · obtain rfl : s = cc := emb_atom.mp h
    have o {i : 𝔐.N} (l : i < sz (cc : 𝔐.N)) : i = 0 := by rw [sz_cc] at l; om l
    rw [Mp_cc]
    refine ⟨by rw [sz_cc, leng_cons, leng_nil, _root_.zero_add], fun j hj i hi => ?_, fun i hi => ?_, fun i hi j hj r => ?_, fun i hi j hj r => ?_⟩
    · rw [o hj] at hi; exact absurd hi (RCA0.not_lt_zero _)
    · rw [o hi, nth_zero]; exact sz_pos hs
    · rw [o hi, o hj] at r ⊢; rwa [nth_zero]
    · rw [o hi, o hj] at r ⊢; rwa [nth_zero]
  · have L := lt_node (1 + 1 + 1) cc cc x
    have X := (sits_gg (sits_self (gg x))).2.2.1
    rw [_root_.zero_add] at X
    rw [Mp_gg]
    split_ifs with k
    · exact cw_in hs X (by rw [sz_gg]; generalize sz x = r; om r) (ih x L.2.2 s hs hx k)
    rcases fo_iff.mp hs with rfl | ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
    · exact absurd (c_emb sig_noK sig_all hx) k
    · rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      · exact absurd h nc
      · exact absurd h nc
      · exact absurd h k
      · rw [show t3 (gg p) = p from t3_node _ _ _ _]; exact cw_gg hp (ih x L.2.2 p hp hx h)
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h nc, absurd h nc, absurd h k, absurd h n3]
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h nc, absurd h nc, absurd h k, absurd h n6]
  · have L := lt_node 0 x y cc
    obtain ⟨-, X, -, Y⟩ := sits_hh (sits_self (hh x y))
    rw [_root_.zero_add] at X Y
    rw [Mp_hh]
    split_ifs with k k'
    · exact cw_in hs X (by rw [sz_hh]; generalize sz x = r; generalize sz y = r'; om r r') (ih x L.1 s hs hx k)
    · exact cw_in hs Y (by rw [sz_hh]; generalize sz x = r; generalize sz y = r'; om r r') (ih y L.2.1 s hs hy k')
    rcases fo_iff.mp hs with rfl | ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
    · exact absurd (c_emb sig_noK sig_all hx) k
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h k, absurd h k', absurd h nc, absurd h.symm n3]
    · rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩
      · exact absurd h k
      · exact absurd h k'
      · exact absurd h nc
      · rw [show t1 (hh p q) = p from t1_node _ _ _ _, show t2 (hh p q) = q from t2_node _ _ _ _]; exact cw_hh hp hq (ih x L.1 p hp hx h) (ih y L.2.1 q hq hy h')
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h k, absurd h k', absurd h nc, absurd h.symm n2]
  · have L := lt_node (1 + 1) x y z
    obtain ⟨-, X, -, Y, -, Z⟩ := sits_ff (sits_self (ff x y z))
    rw [_root_.zero_add] at X Y Z
    rw [Mp_ff]
    split_ifs with k k' k''
    · exact cw_in hs X (by rw [sz_ff]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r'') (ih x L.1 s hs hx k)
    · exact cw_in hs Y (by rw [sz_ff]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r'') (ih y L.2.1 s hs hy k')
    · exact cw_in hs Z (by rw [sz_ff]; generalize sz x = r; generalize sz y = r'; generalize sz z = r''; om r r' r'') (ih z L.2.2 s hs hz k'')
    rcases fo_iff.mp hs with rfl | ⟨p, rfl, hp⟩ | ⟨p, q, rfl, hp, hq⟩ | ⟨p, q, r, rfl, hp, hq, hr⟩
    · exact absurd (c_emb sig_noK sig_all hx) k
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h k, absurd h k', absurd h k'', absurd h.symm n6]
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h k, absurd h k', absurd h k'', absurd h n2]
    · rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', h''⟩
      · exact absurd h k
      · exact absurd h k'
      · exact absurd h k''
      · rw [show t1 (ff p q r) = p from t1_node _ _ _ _, show t2 (ff p q r) = q from t2_node _ _ _ _, show t3 (ff p q r) = r from t3_node _ _ _ _]
        exact cw_ff hp hq hr (ih x L.1 p hp hx h) (ih y L.2.1 q hq hy h') (ih z L.2.2 r hr hz h'')
/-- **Embedded iff covered**, in every model of RCA₀, for the terms over c, g, h, f. -/
theorem cov_iff_emb {s t : 𝔐.N} (hs : Fou s) (ht : Fou t) : CovM (W s) (W t) ↔ Emb s t := ⟨emb_of_cov hs ht, fun h => ⟨_, (mp_cw t s hs ht h).cv⟩⟩
end
end LogicUnity.CrossRepo.WeakBase.PatM
