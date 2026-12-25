import RoadWeakBasePatLaw

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 7: embedded gives covered, in every model of RCA₀

`Mp t s`: a list, by recursion on the two terms: if s is embedded in t, it is a covering of the word of s into the word of t.
**`cov_iff_emb`**: in each model of RCA₀, for terms s, t over c, g, h, f: s is embedded in t iff `W s` is covered by `W t`.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatM
open RCA0 Ktc Uni

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-! ### The list -/

open Classical in
theorem shl_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ l d, A l d = if l = 0 then 0 else cons (d + hd l) (A (tl l) d) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun l d s => if l = 0 then 0 else cons (d + hd l) (ent s (pair (tl l) d))) (by tdd)
  refine ⟨F, hF, fun l d => ?_⟩
  obtain ⟨s, h, val⟩ := e l d
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_left (tl_lt h) d)]
/-- The list l with d added to each entry. -/
noncomputable def shl (d l : 𝔐.N) : 𝔐.N := shl_ex.choose l d
theorem fn_shl : Fn fun v : Fin 2 → 𝔐.N => shl (v 0) (v 1) := shl_ex.choose_spec.1.app2 (.var 1) (.var 0)
theorem shl_ne {l : 𝔐.N} (h : l ≠ 0) (d : 𝔐.N) : shl d l = cons (d + hd l) (shl d (tl l)) := by rw [shl, shl_ex.choose_spec.2, if_neg h]; rfl
theorem shl_nil (d : 𝔐.N) : shl d 0 = 0 := by rw [shl, shl_ex.choose_spec.2, if_pos rfl]
theorem leng_shl (d l : 𝔐.N) : leng (shl d l) = leng l := by
  refine strong1 (R := fun l => leng (shl d l) = leng l) (by rdd [fn_leng.app1, fn_shl.app2]) (fun l ih => ?_) l
  by_cases h : l = 0
  · rw [h, shl_nil]
  · rw [shl_ne h, leng_cons, ih _ (tl_lt h), Skl.leng_ne h]
theorem nth_shl (d l k : 𝔐.N) (hk : k < leng l) : nth (shl d l) k = d + nth l k := by
  refine strong2 (R := fun l k => k < leng l → nth (shl d l) k = d + nth l k) (by rdd [fn_leng.app1, fn_shl.app2, fn_nth.app2]) (fun l ih k hk => ?_) l k hk
  by_cases h : l = 0
  · rw [h, leng_nil] at hk; exact absurd hk (RCA0.not_lt_zero _)
  · rcases RCA0.zero_or_succ k with rfl | ⟨j, rfl⟩
    · rw [shl_ne h, nth_zero, Skl.nth_hd h]
    · rw [shl_ne h, nth_succ, Skl.nth_tl h]; exact ih _ (tl_lt h) _ ((Skl.succ_lt_leng h).mp hk)

noncomputable def mG (n m : 𝔐.N) : 𝔐.N := cons 0 (cons 1 (app (shl (1 + 1) m) (cons (n + 1 + 1) 0)))
noncomputable def mH (n m m' : 𝔐.N) : 𝔐.N := cons 0 (app (shl 1 m) (cons (n + 1) (shl (n + 1 + 1) m')))
noncomputable def mF (n n' m m' m'' : 𝔐.N) : 𝔐.N := cons 0 (app (shl 1 m) (cons (n + 1) (app (shl (n + 1 + 1) m') (cons (n + n' + 1 + 1) (shl (n + n' + 1 + 1 + 1) m'')))))
open Classical in
theorem Mp_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ t s, A t s =
    if t = node 0 (t1 t) (t2 t) (t3 t) then (if Emb s (t1 t) then shl 1 (A (t1 t) s) else if Emb s (t2 t) then shl (sz (t1 t) + 1 + 1) (A (t2 t) s) else mH (sz (t1 t)) (A (t1 t) (t1 s)) (A (t2 t) (t2 s)))
    else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then (if Emb s (t1 t) then shl 1 (A (t1 t) s) else if Emb s (t2 t) then shl (sz (t1 t) + 1 + 1) (A (t2 t) s) else if Emb s (t3 t) then shl (sz (t1 t) + sz (t2 t) + 1 + 1 + 1) (A (t3 t) s) else
      mF (sz (t1 t)) (sz (t2 t)) (A (t1 t) (t1 s)) (A (t2 t) (t2 s)) (A (t3 t) (t3 s)))
    else if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then (if Emb s (t3 t) then shl (1 + 1) (A (t3 t) s) else mG (sz (t3 t)) (A (t3 t) (t3 s))) else cons 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t s a =>
    if t = node 0 (t1 t) (t2 t) (t3 t) then (if Emb s (t1 t) then shl 1 (ent a (pair (t1 t) s)) else if Emb s (t2 t) then shl (sz (t1 t) + 1 + 1) (ent a (pair (t2 t) s)) else mH (sz (t1 t)) (ent a (pair (t1 t) (t1 s))) (ent a (pair (t2 t) (t2 s))))
    else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then (if Emb s (t1 t) then shl 1 (ent a (pair (t1 t) s)) else if Emb s (t2 t) then shl (sz (t1 t) + 1 + 1) (ent a (pair (t2 t) s)) else if Emb s (t3 t) then shl (sz (t1 t) + sz (t2 t) + 1 + 1 + 1) (ent a (pair (t3 t) s)) else
      mF (sz (t1 t)) (sz (t2 t)) (ent a (pair (t1 t) (t1 s))) (ent a (pair (t2 t) (t2 s))) (ent a (pair (t3 t) (t3 s))))
    else if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then (if Emb s (t3 t) then shl (1 + 1) (ent a (pair (t3 t) s)) else mG (sz (t3 t)) (ent a (pair (t3 t) (t3 s)))) else cons 0 0)
    (by unfold mG mH mF; tdd [sig_emb.ap2, fn_shl.app2, fn_sz.app1, fn_app.app2])
  refine ⟨F, hF, fun t s => ?_⟩
  obtain ⟨a, h, val⟩ := e t s
  -- the places of s are at most s
  have le1 : t1 s ≤ s := by by_cases h : s = 0; · subst h; simp [t1, tl, hd, pd]
                            · exact (t1_lt h).le
  have le2 : t2 s ≤ s := by by_cases h : s = 0; · subst h; simp [t2, tl, hd, pd]
                            · exact (t2_lt h).le
  have le3 : t3 s ≤ s := by by_cases h : s = 0; · subst h; simp [t3, tl, hd, pd]
                            · exact (t3_lt h).le
  have v1 (h0 : t ≠ 0) {r : 𝔐.N} (l : r ≤ s) := val (t1 t) r (add_lt_add_of_lt_of_le (t1_lt h0) l)
  have v2 (h0 : t ≠ 0) {r : 𝔐.N} (l : r ≤ s) := val (t2 t) r (add_lt_add_of_lt_of_le (t2_lt h0) l)
  have v3 (h0 : t ≠ 0) {r : 𝔐.N} (l : r ≤ s) := val (t3 t) r (add_lt_add_of_lt_of_le (t3_lt h0) l)
  rw [h]
  by_cases a0 : t = node 0 (t1 t) (t2 t) (t3 t)
  · have h0 : t ≠ 0 := by rw [a0]; exact node_ne _ _ _ _
    rw [if_pos a0, if_pos a0, v1 h0 le_rfl, v2 h0 le_rfl, v1 h0 le1, v2 h0 le2]
  rw [if_neg a0, if_neg a0]
  by_cases a1 : t = node (1 + 1) (t1 t) (t2 t) (t3 t)
  · have h0 : t ≠ 0 := by rw [a1]; exact node_ne _ _ _ _
    rw [if_pos a1, if_pos a1, v1 h0 le_rfl, v2 h0 le_rfl, v3 h0 le_rfl, v1 h0 le1, v2 h0 le2, v3 h0 le3]
  rw [if_neg a1, if_neg a1]
  by_cases a2 : t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t)
  · have h0 : t ≠ 0 := by rw [a2]; exact node_ne _ _ _ _
    rw [if_pos a2, if_pos a2, v3 h0 le_rfl, v3 h0 le3]
  rw [if_neg a2, if_neg a2]
/-- The covering for an embedding of s in t. -/
noncomputable def Mp (t s : 𝔐.N) : 𝔐.N := Mp_ex.choose t s
theorem fn_Mp : Fn fun v : Fin 2 → 𝔐.N => Mp (v 0) (v 1) := Mp_ex.choose_spec.1

section
variable {x y z s : 𝔐.N}
theorem Mp_cc : Mp (cc : 𝔐.N) s = cons 0 0 := by
  have n {j a b c : 𝔐.N} : ¬ (cc : 𝔐.N) = node j a b c := atom_ne_node _ _ _ _ _
  rw [Mp, Mp_ex.choose_spec.2, if_neg n, if_neg n, if_neg n]
open Classical in
theorem Mp_hh : Mp (hh x y) s = if Emb s x then shl 1 (Mp x s) else if Emb s y then shl (sz x + 1 + 1) (Mp y s) else mH (sz x) (Mp x (t1 s)) (Mp y (t2 s)) := by
  rw [hh, Mp, Mp_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]; rfl
open Classical in
theorem Mp_ff : Mp (ff x y z) s = if Emb s x then shl 1 (Mp x s) else if Emb s y then shl (sz x + 1 + 1) (Mp y s) else if Emb s z then shl (sz x + sz y + 1 + 1 + 1) (Mp z s) else mF (sz x) (sz y) (Mp x (t1 s)) (Mp y (t2 s)) (Mp z (t3 s)) := by
  rw [ff, Mp, Mp_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_pos rfl]; rfl
open Classical in
theorem Mp_gg : Mp (gg x) s = if Emb s x then shl (1 + 1) (Mp x s) else mG (sz x) (Mp x (t3 s)) := by
  rw [gg, Mp, Mp_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg fun h => succ_ne_zero _ (node_inj.mp h).1, if_neg fun h => lab_ne.2.2.2.2.2 (node_inj.mp h).1.symm, if_pos rfl]; rfl
end

/-! ### It is a covering -/

/-- `Cv` with bounded quantifiers, and with the length of the list. -/
def Cw (s t H : 𝔐.N) : Prop := leng H = sz s ∧ (∀ j, j < sz s → ∀ i, i < j → nth H i < nth H j) ∧ (∀ i, i < sz s → nth H i < sz t) ∧
  (∀ i, i < sz s → ∀ j, j < sz s → R1 (W s) i j → R1 (W t) (nth H i) (nth H j)) ∧ ∀ i, i < sz s → ∀ j, j < sz s → R2 (W s) i j → R2 (W t) (nth H i) (nth H j)
theorem sig_R1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R1 (v 0) (v 1) (v 2) := by unfold R1; rdd [fn_An.app2]
theorem sig_R2 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R2 (v 0) (v 1) (v 2) := by unfold R2; rdd [fn_Bn.app2, fn_Cn.app2]
theorem sig_Cw : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Cw (v 0) (v 1) (v 2) := by unfold Cw; rdd [fn_leng.app1, fn_sz.app1, fn_nth.app2, sig_R1.ap3, sig_R2.ap3, fn_W.app1]
theorem Cw.cv {s t H : 𝔐.N} (c : Cw s t H) : Cv (W s) (W t) H := ⟨fun i j l h => c.2.1 j h i l, c.2.2.1, fun i j a b => c.2.2.2.1 i a j b, fun i j a b => c.2.2.2.2 i a j b⟩
/-- Increasing from each place to the next is enough. -/
theorem inc {H n : 𝔐.N} (h : ∀ i, i + 1 < n → nth H i < nth H (i + 1)) : ∀ j, j < n → ∀ i, i < j → nth H i < nth H j := by
  intro j
  refine strong1 (R := fun j => j < n → ∀ i, i < j → nth H i < nth H j) (by rdd [fn_nth.app2]) (fun j ih hj i hi => ?_) j
  rcases RCA0.zero_or_succ j with rfl | ⟨k, rfl⟩
  · exact absurd hi (RCA0.not_lt_zero _)
  · have a := h k hj
    rcases ((lt_succ_le _ _).mp hi).lt_or_eq with l | rfl
    · exact (ih k (lt_succ_self k) ((lt_succ_self k).trans hj) i l).trans a
    · exact a

/-- The relations at a point of a part are those of the part. -/
theorem piece {u v u' v' d e H m : 𝔐.N} (hu : Fou u) (U : Sits u d (W u')) (V : Sits v e (W v')) (c : Cw u v m) (E : ∀ k, k < sz u → nth H (d + k) = e + nth m k) {k : 𝔐.N} (hk : k < sz u) (j : 𝔐.N) :
    (R1 (W u') (d + k) j → R1 (W v') (nth H (d + k)) (nth H j)) ∧ (R2 (W u') (d + k) j → R2 (W v') (nth H (d + k)) (nth H j)) := by
  obtain ⟨o1, o2, -, ⟨o4, o4'⟩, -⟩ := W_pt hu k hk
  have hm := c.2.2.1 k hk
  have a : An (W u') (d + k) = An (W u) k := by rw [An, U k hk]; rfl
  have b : Bn (W u') (d + k) = Bn (W u) k := by rw [Bn, U k hk]; rfl
  have g : Cn (W u') (d + k) = Cn (W u) k := by rw [Cn, U k hk]; rfl
  have a' : An (W v') (e + nth m k) = An (W v) (nth m k) := by rw [An, V _ hm]; rfl
  have b' : Bn (W v') (e + nth m k) = Bn (W v) (nth m k) := by rw [Bn, V _ hm]; rfl
  have g' : Cn (W v') (e + nth m k) = Cn (W v) (nth m k) := by rw [Cn, V _ hm]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨l, rfl⟩ := exists_add_of_le (le_self_add.trans h1)
    rw [a, add_assoc] at h2
    have k1 := le_of_add_le_add_left h1; have k2 := lt_of_add_lt_add_left h2
    have hl : l < sz u := k2.trans_le o2
    have r := c.2.2.2.1 k hk l hl ⟨k1, k2⟩
    rw [E k hk, E l hl]
    exact ⟨add_le_add_right r.1 e, by rw [a', add_assoc]; exact add_lt_add_right r.2 e⟩
  · have go (l : 𝔐.N) (hl : l < sz u) (r : R2 (W u) k l) : R2 (W v') (nth H (d + k)) (nth H (d + l)) := by
      have r := c.2.2.2.2 k hk l hl r
      rw [E k hk, E l hl]
      unfold R2 at r ⊢; rw [b', g']
      rcases r with r | ⟨r, r'⟩ | ⟨r, r'⟩
      · exact .inl (by rw [r])
      · exact .inr (.inl ⟨r, by rw [r', add_assoc]⟩)
      · exact .inr (.inr ⟨r, by rw [r', add_assoc]⟩)
    rintro (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact .inl rfl
    · rw [b] at h1 ⊢; rw [add_assoc]; exact go _ ((add_lt_add_right o4 k).trans_le o2) (.inr (.inl ⟨h1, rfl⟩))
    · rw [g] at h1 ⊢; rw [add_assoc]; exact go _ ((add_lt_add_right o4' k).trans_le o2) (.inr (.inr ⟨h1, rfl⟩))
/-- A term in a part of a term. -/
theorem cw_in {u a v e m : 𝔐.N} (hu : Fou u) (A : Sits a e (W v)) (l : e + sz a ≤ sz v) (c : Cw u a m) : Cw u v (shl e m) := by
  have E (k : 𝔐.N) (hk : k < sz u) : nth (shl e m) k = e + nth m k := nth_shl _ _ _ (by rw [c.1]; exact hk)
  have p (k : 𝔐.N) (hk : k < sz u) (j : 𝔐.N) := piece (H := shl e m) (d := 0) hu (sits_self u) A c (fun k hk => by rw [_root_.zero_add]; exact E k hk) hk j
  simp only [_root_.zero_add] at p
  exact ⟨by rw [leng_shl]; exact c.1, fun j hj i hi => by rw [E i (hi.trans hj), E j hj]; exact add_lt_add_right (c.2.1 j hj i hi) e, fun i hi => by rw [E i hi]; exact (add_lt_add_right (c.2.2.1 i hi) e).trans_le l,
    fun i hi j _ => (p i hi j).1, fun i hi j _ => (p i hi j).2⟩
section
variable {u v H n n' b c b' c' : 𝔐.N}
/-- The relations at the first point. -/
theorem at_root (e : nth (W u) 0 = tr n b c) (e' : nth (W v) 0 = tr (sz v) b' c') (h0 : nth H 0 = 0) (rg : ∀ i, i < sz u → nth H i < sz v) (hb : ¬ b = 0 → ¬ b' = 0 ∧ nth H b = b') (hc : ¬ c = 0 → ¬ c' = 0 ∧ nth H c = c') (j : 𝔐.N) (hj : j < sz u) :
    (R1 (W u) 0 j → R1 (W v) (nth H 0) (nth H j)) ∧ (R2 (W u) 0 j → R2 (W v) (nth H 0) (nth H j)) := by
  obtain ⟨x, y, z⟩ := abc e; obtain ⟨x', y', z'⟩ := abc e'
  unfold R1 R2; rw [h0, x', y', z', y, z]; simp only [_root_.zero_add]
  constructor
  · exact fun _ => ⟨_root_.zero_le, rg j hj⟩
  · rintro (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl h0
    · exact .inr (.inl (hb a))
    · exact .inr (.inr (hc a))
/-- The relations at a point without a successor. -/
theorem at_block {i i' : 𝔐.N} (e : nth (W u) i = tr n 0 0) (e' : nth (W v) i' = tr n' b' c') (hi : nth H i = i') (K : ∀ j, i ≤ j → j < i + n → i' ≤ nth H j ∧ nth H j < i' + n') (j : 𝔐.N) :
    (R1 (W u) i j → R1 (W v) (nth H i) (nth H j)) ∧ (R2 (W u) i j → R2 (W v) (nth H i) (nth H j)) := by
  obtain ⟨x, y, z⟩ := abc e; obtain ⟨x', y', z'⟩ := abc e'
  unfold R1 R2; rw [hi, x, y, z, x']
  constructor
  · rintro ⟨a, b⟩; exact K j a b
  · rintro (rfl | ⟨a, -⟩ | ⟨a, -⟩)
    exacts [.inl hi, absurd rfl a, absurd rfl a]
theorem at_mark {i i' : 𝔐.N} (e : nth (W u) i = tr 1 0 0) (e' : nth (W v) i' = tr 1 b' c') (hi : nth H i = i') (j : 𝔐.N) :
    (R1 (W u) i j → R1 (W v) (nth H i) (nth H j)) ∧ (R2 (W u) i j → R2 (W v) (nth H i) (nth H j)) :=
  at_block e e' hi (fun j a b => by
    obtain rfl : j = i := le_antisymm ((lt_succ_le _ _).mp b) a
    rw [hi]; exact ⟨le_rfl, lt_succ_self _⟩) j
end
theorem at_self (z : 𝔐.N) : At z 0 z := fun k _ => by rw [_root_.zero_add]
end
end LogicUnity.CrossRepo.WeakBase.PatM
