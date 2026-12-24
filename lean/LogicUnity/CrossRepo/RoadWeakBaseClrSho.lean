import LogicUnity.CrossRepo.RoadWeakBaseClrRed

/-!
# WEAK BASE: short names with the same relations, in every model of RCA₀

* `sho_ex`: as `red_ex`, but every relation holds in the new lists if and only if it holds in the old ones: order, equality, sums, "empty", "one entry". For this the sums, the first entries and the empty list are added to the family.
* **`short_ex`**: let c be an increasing tuple of n names over a linear order (D', L). There is an increasing tuple c' of names with the same seven relations, place by place not above c, such that every name has at most `b1` terms and every term at most `b2` exponents.
  b1 and b2 depend only on n (`Bds n b1 b2`), not on c and not on the order.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sums of nonincreasing lists -/

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

theorem sum_ex {a b : 𝔐.N} (ha : a ∈ Pw D L) (hb : b ∈ Pw D L) : ∃ c, c ∈ Pw D L ∧ AddR L a b c := by
  by_cases b0 : len b = 0
  · exact ⟨a, ha, .inl ⟨b0, rfl⟩⟩
  have h0 := pos_iff_ne_zero.mpr b0
  have ht := hb.2.1 0 h0
  obtain ⟨p, v, B⟩ := blk_ex l ht ha
  have cut : Cut L a (ent b 0) (p + v) := ⟨B.le, fun i hi q => absurd (Blk.i_dn l ht ha B (hi.trans_le B.le) q) (not_le.mpr hi), B.dn⟩
  generalize p + v = k at cut
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun i y => (i < k ∧ y = ent a i) ∨ ∃ j, j < len b ∧ (i = k + j ∧ y = ent b j)) (by bdd [Fn0.len, Fn0.ent]) (k + len b) fun i hi => by
    rcases lt_or_ge i k with q | q
    · exact ⟨_, .inl ⟨q, rfl⟩⟩
    · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q; exact ⟨_, .inr ⟨j, lt_of_add_lt_add_left hi, rfl, rfl⟩⟩
  have e1 (i) (hi : i < k) : ent c i = ent a i := ((c3 i (hi.trans_le le_self_add)).resolve_right fun ⟨j, _, e, _⟩ => absurd hi (not_lt.mpr (e ▸ le_self_add))).2
  have e2 (j) (hj : j < len b) : ent c (k + j) = ent b j := by
    obtain ⟨j', -, e, h⟩ := (c3 (k + j) (add_lt_add_right hj k)).resolve_left fun q => absurd q.1 (not_lt.mpr le_self_add)
    rw [h, RCA0.cancel _ _ _ e]
  refine ⟨c, ⟨c1, fun i hi => ?_, fun i hi j hj => ?_⟩, .inr ⟨b0, k, (lt_succ_le _ _).mpr cut.1, cut, c2, e1, e2⟩⟩
  · rw [c2] at hi
    rcases lt_or_ge i k with q | q
    · rw [e1 i q]; exact ha.2.1 i (q.trans_le cut.1)
    · obtain ⟨m, rfl⟩ := (RCA0.le_iff _ _).mp q
      have hm := lt_of_add_lt_add_left hi; rw [e2 m hm]; exact hb.2.1 m hm
  · rw [c2] at hi
    rcases lt_or_ge i k with q | q
    · rw [e1 i q, e1 j (hj.trans q)]; exact ha.2.2 i (q.trans_le cut.1) j hj
    · obtain ⟨m, rfl⟩ := (RCA0.le_iff _ _).mp q
      have hm := lt_of_add_lt_add_left hi
      rw [e2 m hm]
      rcases lt_or_ge j k with r | r
      · rw [e1 j r]
        intro z
        have hj' := ha.2.1 j (r.trans_le cut.1)
        rcases zero_or_succ m with rfl | ⟨m', rfl⟩
        · exact cut.2.1 j r z
        · have n := hb.2.2 _ hm 0 (pos_iff_ne_zero.mpr (succ_ne_zero m'))
          rcases l.tot _ _ ht (hb.2.1 _ hm) with q | q | q
          · exact n q
          · exact cut.2.1 j r (q ▸ z)
          · exact cut.2.1 j r (l.tr _ _ _ hj' (hb.2.1 _ hm) ht z q)
      · obtain ⟨m', rfl⟩ := (RCA0.le_iff _ _).mp r
        have h' := lt_of_add_lt_add_left hj
        rw [e2 m' (h'.trans hm)]; exact hb.2.2 m hm m' h'
omit l in
theorem sum_uniq {a b c c' : 𝔐.N} (hc : IsSeq c) (hc' : IsSeq c') (h : AddR L a b c) (h' : AddR L a b c') : c = c' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, k, -, h3, h4, h5, h6⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', k', -, h3', h4', h5', h6'⟩
  · rw [h2, h2']
  · exact absurd h1 h1'
  · exact absurd h1' h1
  · obtain rfl := cut_unique h3 h3'
    refine seq_ext hc hc' (h4.trans h4'.symm) fun i hi => ?_
    rcases lt_or_ge i k with q | q
    · rw [h5 i q, h5' i q]
    · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
      have hj : j < len b := lt_of_add_lt_add_left (h4 ▸ hi)
      rw [h6 j hj, h6' j hj]
end

/-! ### The same relations in both directions -/

/-- The lists of y have at most B entries, and the same relations as those of x. -/
structure Sho (D L : Set 𝔐.N) (n B x y : 𝔐.N) : Prop where
  seq : IsSeq y
  len : len y = n
  mem : ∀ a, a < n → ent y a ∈ Pw D L
  le : ∀ a, a < n → ¬ Less (LexL L) (ent x a) (ent y a)
  short : ∀ a, a < n → WeakBase.len (ent y a) ≤ B
  sub : ∀ a, a < n → ∀ i, i < WeakBase.len (ent y a) → ∃ j, j < WeakBase.len (ent x a) ∧ ent (ent y a) i = ent (ent x a) j
  hd : ∀ a, a < n → ¬ WeakBase.len (ent x a) = 0 → ent (ent y a) 0 = ent (ent x a) 0
  nil : ∀ a, a < n → (WeakBase.len (ent x a) = 0 ↔ WeakBase.len (ent y a) = 0)
  one : ∀ a, a < n → (WeakBase.len (ent x a) = 1 ↔ WeakBase.len (ent y a) = 1)
  lt : ∀ a, a < n → ∀ b, b < n → (Less (LexL L) (ent x a) (ent x b) ↔ Less (LexL L) (ent y a) (ent y b))
  eq : ∀ a, a < n → ∀ b, b < n → (ent x a = ent x b ↔ ent y a = ent y b)
  add : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → (AddR L (ent x a) (ent x b) (ent x c) ↔ AddR L (ent y a) (ent y b) (ent y c))

/-- The number of the lists after sums and first entries are added. -/
def ex (n : 𝔐.N) : 𝔐.N := tri (1 + 1) n n + 1

theorem sho_ex {D L : Set 𝔐.N} (l : Lin D L) {n w x : 𝔐.N} (C : Cert (ex n) 8 w) (mem : ∀ a, a < n → ent x a ∈ Pw D L) : ∃ y, Sho D L n (bk (ex n) w) x y := by
  have hL := l.graph
  have hP := pw_mem l
  have n1 : ¬ (0 : 𝔐.N) = 1 := zero_lt_one'.ne
  have n2 : ¬ (0 : 𝔐.N) = 1 + 1 := (succ_ne_zero 1).symm
  have n3 : ¬ (1 : 𝔐.N) = 1 + 1 := (lt_succ_self 1).ne
  obtain ⟨X, X1, X2, X3⟩ := exists_seq (R := fun z s => s ∈ Pw D L ∧ ((∀ a, a < n → z = tri 0 a 0 → s = ent x a) ∧ (∀ a, a < n → ∀ b, b < n → z = tri 1 a b → AddR L (ent x a) (ent x b) s) ∧
      ∀ a, a < n → z = tri (1 + 1) a 0 → ¬ len (ent x a) = 0 → len s = 1 ∧ ent s 0 = ent (ent x a) 0)) (by bdd [Fn0.memF hP, Fn0.addR hL, Fn0.tri, Fn0.len, Fn0.ent]) (ex n) fun z _ => by
    by_cases c1 : ∃ a, a < n ∧ z = tri 0 a 0
    · obtain ⟨a, ha, rfl⟩ := c1
      exact ⟨_, mem a ha, fun a' _ e => by rw [(tri_inj e).2.1], fun a' _ b' _ e => absurd (tri_inj e).1 n1, fun a' _ e => absurd (tri_inj e).1 n2⟩
    by_cases c2 : ∃ a, a < n ∧ ∃ b, b < n ∧ z = tri 1 a b
    · obtain ⟨a, ha, b, hb, rfl⟩ := c2
      obtain ⟨s, h1, h2⟩ := sum_ex l (mem a ha) (mem b hb)
      exact ⟨s, h1, fun a' _ e => absurd (tri_inj e).1.symm n1, fun a' _ b' _ e => by obtain ⟨-, rfl, rfl⟩ := tri_inj e; exact h2, fun a' _ e => absurd (tri_inj e).1 n3⟩
    by_cases c3 : ∃ a, a < n ∧ (z = tri (1 + 1) a 0 ∧ ¬ len (ent x a) = 0)
    · obtain ⟨a, ha, rfl, h0⟩ := c3
      obtain ⟨s, h1, h2, h3⟩ := pre_ex (ent x a) 1
      exact ⟨s, pw_pre h1 (mem a ha) (h2 ▸ by have := (succ_le _ _).mpr (pos_iff_ne_zero.mpr h0); rwa [zero_add] at this) fun i hi => h3 i (h2 ▸ hi), fun a' _ e => absurd (tri_inj e).1.symm n2, fun a' _ b' _ e => absurd (tri_inj e).1.symm n3,
        fun a' _ e _ => by obtain ⟨-, rfl, -⟩ := tri_inj e; exact ⟨h2, h3 0 zero_lt_one'⟩⟩
    · exact ⟨0, pw_nil, fun a ha e => absurd ⟨a, ha, e⟩ c1, fun a ha b hb e => absurd ⟨a, ha, b, hb, e⟩ c2, fun a ha e h => absurd ⟨a, ha, e, h⟩ c3⟩
  have i1 {a} (ha : a < n) : tri 0 a 0 < ex n := (lt_succ_le _ _).mpr (pair_mono zero_le (pair_mono ha.le zero_le))
  have i2 {a b} (ha : a < n) (hb : b < n) : tri 1 a b < ex n := (lt_succ_le _ _).mpr (pair_mono (lt_succ_self 1).le (pair_mono ha.le hb.le))
  have i3 {a} (ha : a < n) : tri (1 + 1) a 0 < ex n := (lt_succ_le _ _).mpr (pair_mono le_rfl (pair_mono ha.le zero_le))
  have xa {a} (ha : a < n) : ent X (tri 0 a 0) = ent x a := (X3 _ (i1 ha)).2.1 a ha rfl
  obtain ⟨Y, h, hb⟩ := red_ex l C X1 X2 fun z hz => (X3 z hz).1
  obtain ⟨y, y1, y2, y3⟩ := seq_fn (g := fun a => ent Y (tri 0 a 0)) (by bdd [Fn0.ent, Fn0.tri]) n
  have o := pw_lin l
  -- equality and order, back
  have lt' {i j} (hi : i < ex n) (hj : j < ex n) : Less (LexL L) (ent X i) (ent X j) ↔ Less (LexL L) (ent Y i) (ent Y j) := by
    refine ⟨h.lt i hi j hj, fun q => ?_⟩
    rcases o.tot _ _ (X3 i hi).1 (X3 j hj).1 with c | c | c
    · exact c
    · rw [h.eq i hi j hj c] at q; exact absurd q (o.irr _ (h.mem j hj))
    · exact absurd q (o.asymm (h.mem j hj) (h.mem i hi) (h.lt j hj i hi c))
  have eq' {i j} (hi : i < ex n) (hj : j < ex n) : ent X i = ent X j ↔ ent Y i = ent Y j := by
    refine ⟨h.eq i hi j hj, fun q => ?_⟩
    rcases o.tot _ _ (X3 i hi).1 (X3 j hj).1 with c | c | c
    · exact absurd (h.lt i hi j hj c) (q ▸ o.irr _ (h.mem i hi))
    · exact c
    · exact absurd (h.lt j hj i hi c) (q ▸ o.irr _ (h.mem i hi))
  have nil {a} (ha : a < n) : len (ent x a) = 0 ↔ len (ent Y (tri 0 a 0)) = 0 := by
    have k1 := h.ln _ (i1 ha); have k2 := h.hd _ (i1 ha)
    rw [xa ha] at k1 k2
    exact ⟨fun e => le_antisymm (e ▸ k1) zero_le, fun e => by_contra fun c => (k2 c).1 e⟩
  refine ⟨y, y1, y2, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · rw [y3 a ha]; exact h.mem _ (i1 ha)
  · rw [y3 a ha, ← xa ha]; exact h.le _ (i1 ha)
  · rw [y3 a ha]; exact hb _ (i1 ha)
  · rw [y3 a ha, ← xa ha]; exact h.sub _ (i1 ha)
  · rw [y3 a ha, ← xa ha]; exact fun q => (h.hd _ (i1 ha) q).2
  · rw [y3 a ha]; exact nil ha
  · rw [y3 a ha]
    by_cases c : len (ent x a) = 0
    · rw [c, (nil ha).mp c]
    · obtain ⟨-, -, -, k⟩ := X3 _ (i3 ha)
      obtain ⟨k1, k2⟩ := k a ha rfl c
      have m1 : ¬ len (ent X (tri (1 + 1) a 0)) = 0 := by rw [k1]; exact zero_lt_one'.ne'
      obtain ⟨m2, m3⟩ := h.hd _ (i3 ha) m1
      have m4 : len (ent Y (tri (1 + 1) a 0)) = 1 := le_antisymm ((h.ln _ (i3 ha)).trans k1.le) (by have := (succ_le _ _).mpr (pos_iff_ne_zero.mpr m2); rwa [zero_add] at this)
      have m5 : ent (ent Y (tri 0 a 0)) 0 = ent (ent x a) 0 := by have := h.hd _ (i1 ha); rw [xa ha] at this; exact (this c).2
      have q1 : len (ent x a) = 1 ↔ ent X (tri 0 a 0) = ent X (tri (1 + 1) a 0) := by
        rw [xa ha]
        refine ⟨fun e => seq_ext (mem a ha).1 (X3 _ (i3 ha)).1.1 (e.trans k1.symm) fun i hi => ?_, fun e => by rw [e]; exact k1⟩
        obtain rfl := lt_one (e ▸ hi); exact k2.symm
      have q2 : len (ent Y (tri 0 a 0)) = 1 ↔ ent Y (tri 0 a 0) = ent Y (tri (1 + 1) a 0) := by
        refine ⟨fun e => seq_ext (h.mem _ (i1 ha)).1 (h.mem _ (i3 ha)).1 (e.trans m4.symm) fun i hi => ?_, fun e => by rw [e]; exact m4⟩
        obtain rfl := lt_one (e ▸ hi); rw [m5, m3, k2]
      rw [q1, q2]; exact eq' (i1 ha) (i3 ha)
  · rw [y3 a ha, y3 b hb, ← xa ha, ← xa hb]; exact lt' (i1 ha) (i1 hb)
  · rw [y3 a ha, y3 b hb, ← xa ha, ← xa hb]; exact eq' (i1 ha) (i1 hb)
  · rw [y3 a ha, y3 b hb, y3 c hc]
    have s := (X3 _ (i2 ha hb)).2.2.1 a ha b hb rfl
    have s' := h.add _ (i1 ha) _ (i1 hb) _ (i2 ha hb) (by rw [xa ha, xa hb]; exact s)
    constructor
    · intro k
      have := h.add _ (i1 ha) _ (i1 hb) _ (i1 hc) (by rw [xa ha, xa hb, xa hc]; exact k); exact this
    · intro k
      have e := (eq' (i1 hc) (i2 ha hb)).mpr (sum_uniq (h.mem _ (i1 hc)).1 (h.mem _ (i2 ha hb)).1 k s')
      rw [xa hc] at e; rw [e]; exact s

/-! ### Names -/

/-- The relations of names in terms of sums and of the first terms. -/
theorem same_of_heads {L : Set 𝔐.N} {n c c' : 𝔐.N} (add : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (AddR (TL L) (ent c a) (ent c b) (ent c d) ↔ AddR (TL L) (ent c' a) (ent c' b) (ent c' d)))
    (nil : ∀ a, a < n → (len (ent c a) = 0 ↔ len (ent c' a) = 0)) (one : ∀ a, a < n → (len (ent c a) = 1 ↔ len (ent c' a) = 1)) (sd : ∀ a, a < n → ¬ len (ent c a) = 0 → fst (ent (ent c' a) 0) = fst (ent (ent c a) 0))
    (xn : ∀ a, a < n → ¬ len (ent c a) = 0 → (len (snd (ent (ent c a) 0)) = 0 ↔ len (snd (ent (ent c' a) 0)) = 0)) (x1 : ∀ a, a < n → ¬ len (ent c a) = 0 → (len (snd (ent (ent c a) 0)) = 1 ↔ len (snd (ent (ent c' a) 0)) = 1))
    (xh : ∀ a, a < n → ¬ len (ent c a) = 0 → ¬ len (snd (ent (ent c a) 0)) = 0 → ent (snd (ent (ent c' a) 0)) 0 = ent (snd (ent (ent c a) 0)) 0)
    (xs : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → ¬ len (ent c a) = 0 → ¬ len (ent c b) = 0 → ¬ len (ent c d) = 0 →
      (AddR (NLt 𝔐) (snd (ent (ent c a) 0)) (snd (ent (ent c b) 0)) (snd (ent (ent c d) 0)) ↔ AddR (NLt 𝔐) (snd (ent (ent c' a) 0)) (snd (ent (ent c' b) 0)) (snd (ent (ent c' d) 0)))) :
    Same L L n c c' := by
  have ne {a : 𝔐.N} (h : len a = 1) : ¬ len a = 0 := fun e => zero_lt_one'.ne (e.symm.trans h)
  have ONE (a) (ha : a < n) : One (ent c a) ↔ One (ent c' a) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨(one a ha).mp h1, (sd a ha (ne h1)).trans h2, (xn a ha (ne h1)).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; have h1 := (one a ha).mpr h1; exact ⟨h1, (sd a ha (ne h1)).symm.trans h2, (xn a ha (ne h1)).mpr h3⟩
  have MRK (a) (ha : a < n) (j : 𝔐.N) : Mrk j (ent c a) ↔ Mrk j (ent c' a) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(one a ha).mp h1, (sd a ha (ne h1)).trans h2, (x1 a ha (ne h1)).mp h3, (xh a ha (ne h1) (ne h3)).trans h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; have h1 := (one a ha).mpr h1; have h3 := (x1 a ha (ne h1)).mpr h3; exact ⟨h1, (sd a ha (ne h1)).symm.trans h2, h3, (xh a ha (ne h1) (ne h3)).symm.trans h4⟩
  have MUL (a) (ha : a < n) (b) (hb : b < n) (d) (hd : d < n) (j : 𝔐.N) (m : Mrk j (ent c b)) : MulR j (ent c a) (ent c d) ↔ MulR j (ent c' a) (ent c' d) := by
    have m' := (MRK b hb j).mp m
    unfold MulR
    rw [nil a ha, nil d hd, one d hd]
    refine or_congr Iff.rfl ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, ?_, ?_⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, ?_, ?_⟩⟩
    all_goals
      have a0 := mt (nil a ha).mp h0
      have d0 := ne ((one d hd).mpr h1)
    · rw [sd a ha a0, sd d hd d0]; exact h2
    · have := (xs a ha b hb d hd a0 (ne m.1) d0).mp ((add_one m.2.2.1).mpr (by rw [m.2.2.2]; exact h3)); rw [add_one m'.2.2.1, m'.2.2.2] at this; exact this
    · rw [sd a ha a0, sd d hd d0] at h2; exact h2
    · have := (xs a ha b hb d hd a0 (ne m.1) d0).mpr ((add_one m'.2.2.1).mpr (by rw [m'.2.2.2]; exact h3)); rw [add_one m.2.2.1, m.2.2.2] at this; exact this
  refine ⟨add, fun a ha => ?_, ONE, one, fun a ha b hb d hd => ?_, fun a ha => ?_, fun a ha b hb => ?_⟩
  · unfold ClP; rw [nil a ha, one a ha]
    refine or_congr Iff.rfl (and_congr_right fun h => xn a ha (ne ((one a ha).mpr h)))
  · constructor
    · rintro ⟨j, -, m, h⟩; have m' := (MRK b hb j).mp m; exact ⟨j, m'.lt, m', (MUL a ha b hb d hd j m).mp h⟩
    · rintro ⟨j, -, m', h⟩; have m := (MRK b hb j).mpr m'; exact ⟨j, m.lt, m, (MUL a ha b hb d hd j m).mpr h⟩
  · exact ⟨fun ⟨j, _, m⟩ => ⟨j, ((MRK a ha j).mp m).lt, (MRK a ha j).mp m⟩, fun ⟨j, _, m⟩ => ⟨j, ((MRK a ha j).mpr m).lt, (MRK a ha j).mpr m⟩⟩
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨j, -, h1, h2⟩)
      · exact .inl ⟨(ONE a ha).mp h1, (MRK b hb _).mp h2⟩
      · have m := (MRK a ha j).mp h1; exact .inr ⟨j, m.lt, m, (MRK b hb _).mp h2⟩
    · rintro (⟨h1, h2⟩ | ⟨j, -, h1, h2⟩)
      · exact .inl ⟨(ONE a ha).mpr h1, (MRK b hb _).mpr h2⟩
      · have m := (MRK a ha j).mpr h1; exact .inr ⟨j, m.lt, m, (MRK b hb _).mpr h2⟩

/-- The two bounds for n places. -/
def Bds (n b1 b2 : 𝔐.N) : Prop := ∃ w1 w2, Cert (ex n) 8 w1 ∧ b1 = bk (ex n) w1 ∧ Cert (ex (pair n b1 + 1)) 8 w2 ∧ b2 = bk (ex (pair n b1 + 1)) w2
theorem bds_ex (n : 𝔐.N) : ∃ b1 b2, Bds n b1 b2 := by
  obtain ⟨w1, h1⟩ := cert_ex (8 : 𝔐.N) (ex n)
  obtain ⟨w2, h2⟩ := cert_ex (8 : 𝔐.N) (ex (pair n (bk (ex n) w1) + 1))
  exact ⟨_, _, w1, w2, h1, rfl, h2, rfl⟩

/-- **Short names with the same relations, not above the given ones.** -/
theorem short_ex {D L : Set 𝔐.N} (l : Lin D L) {n b1 b2 c : 𝔐.N} (H : Bds n b1 b2) (T : Tup (NmD D L) (NmL L) n c) :
    ∃ c', Tup (NmD D L) (NmL L) n c' ∧ Same L L n c c' ∧ (∀ p, p < n → ¬ Less (NmL L) (ent c p) (ent c' p)) ∧ ∀ p, p < n → len (ent c' p) ≤ b1 ∧ ∀ i, i < len (ent c' p) → len (snd (ent (ent c' p) i)) ≤ b2 := by
  obtain ⟨w1, w2, C1, rfl, C2, rfl⟩ := H
  set b1 := bk (ex n) w1
  have lT := td_lin l
  have lN := names_lin l
  have lE : Lin (Pw (Set.univ : Set 𝔐.N) (NLt 𝔐)) (LexL (NLt 𝔐)) := pw_lin nlt_lin
  -- fewer terms
  obtain ⟨y, Y⟩ := sho_ex lT C1 T.dom
  -- the lists of exponents of all terms
  obtain ⟨E, E1, E2, E3⟩ := exists_seq (R := fun z s => s ∈ Pw Set.univ (NLt 𝔐) ∧ ∀ a, a < n → ∀ i, i < len (ent y a) → z = pair a i → s = snd (ent (ent y a) i)) (by bdd [Fn0.memF lE.dom, Fn0.len, Fn0.ent, Fn0.snd]) (pair n b1 + 1) fun z _ => by
    by_cases h : ∃ a, a < n ∧ ∃ i, i < len (ent y a) ∧ z = pair a i
    · obtain ⟨a, ha, i, hi, rfl⟩ := h
      exact ⟨_, ((Y.mem a ha).2.1 i hi).2.2, fun a' _ i' _ e => by obtain ⟨rfl, rfl⟩ := pair_inj e; rfl⟩
    · exact ⟨0, pw_nil, fun a ha i hi e => absurd ⟨a, ha, i, hi, e⟩ h⟩
  have ix {a i} (ha : a < n) (hi : i < len (ent y a)) : pair a i < pair n b1 + 1 := (lt_succ_le _ _).mpr (pair_mono ha.le (hi.le.trans (Y.short a ha)))
  have ee {a i} (ha : a < n) (hi : i < len (ent y a)) : ent E (pair a i) = snd (ent (ent y a) i) := (E3 _ (ix ha hi)).2 a ha i hi rfl
  obtain ⟨F, Z⟩ := sho_ex nlt_lin C2 fun z hz => (E3 z hz).1
  -- the new terms
  let R (t t' : 𝔐.N) : Prop := ∃ a, a < n ∧ ∃ i, i < len (ent y a) ∧ (t = ent (ent y a) i ∧ t' = pair (fst t) (ent F (pair a i)))
  have hR : PI (TL L) (TL L) R := by
    rintro t t' r r' ⟨a, ha, i, hi, rfl, rfl⟩ ⟨b, hb, j, hj, rfl, rfl⟩
    have h1 := Z.lt _ (ix ha hi) _ (ix hb hj)
    have h2 := Z.eq _ (ix ha hi) _ (ix hb hj)
    rw [ee ha hi, ee hb hj] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [tl_iff, tl_iff]; unfold TLt; rw [fst_pair, fst_pair, snd_pair, snd_pair, h1]
    · constructor
      · intro e; rw [e, h2.mp (by rw [e])]
      · intro e
        obtain ⟨e1, e2⟩ := pair_inj e
        rw [((Y.mem a ha).2.1 i hi).1, ((Y.mem b hb).2.1 j hj).1, e1, h2.mpr e2]
  obtain ⟨c', c1, c2, c3⟩ := exists_seq (R := fun a s => IsSeq s ∧ (len s = len (ent y a) ∧ ∀ i, i < len (ent y a) → ent s i = pair (fst (ent (ent y a) i)) (ent F (pair a i)))) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst]) n fun a _ =>
    seq_fn (g := fun i => pair (fst (ent (ent y a) i)) (ent F (pair a i))) (by bdd [Fn0.ent, Fn0.fst]) _
  have SR (a) (ha : a < n) : SeqR R (ent y a) (ent c' a) := ⟨(Y.mem a ha).1, (c3 a ha).1, (c3 a ha).2.1.symm, fun i hi => ⟨a, ha, i, hi, rfl, (c3 a ha).2.2 i hi⟩⟩
  have mem (a) (ha : a < n) : ent c' a ∈ NmD D L := by
    obtain ⟨s1, s2, s3⟩ := c3 a ha
    refine ⟨s1, fun i hi => ?_, fun i hi j hj => ?_⟩
    · have hi := s2 ▸ hi
      rw [s3 i hi]
      exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact ((Y.mem a ha).2.1 i hi).2.1, by rw [snd_pair]; exact Z.mem _ (ix ha hi)⟩
    · have hi := s2 ▸ hi
      exact fun z => (Y.mem a ha).2.2 i hi j hj ((hR _ _ _ _ ((SR a ha).2.2.2 j (hj.trans hi)) ((SR a ha).2.2.2 i hi)).1.mpr z)
  -- the first term
  have hd (a) (ha : a < n) (h : ¬ len (ent c a) = 0) : 0 < len (ent y a) ∧ fst (ent (ent c' a) 0) = fst (ent (ent c a) 0) ∧ snd (ent (ent c' a) 0) = ent F (pair a 0) ∧ ent E (pair a 0) = snd (ent (ent c a) 0) := by
    have h0 := pos_iff_ne_zero.mpr (mt (Y.nil a ha).mpr h)
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [(c3 a ha).2.2 0 h0, fst_pair, Y.hd a ha h]
    · rw [(c3 a ha).2.2 0 h0, snd_pair]
    · rw [ee ha h0, Y.hd a ha h]
  refine ⟨c', ⟨c1, c2, mem, fun i hi j hj => ?_⟩, same_of_heads (fun a ha b hb d hd => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha h => (hd a ha h).2.1) (fun a ha h => ?_) (fun a ha h => ?_) (fun a ha h h' => ?_) (fun a ha b hb d hd' h h' h'' => ?_), fun a ha => ?_, fun a ha => ⟨?_, fun i hi => ?_⟩⟩
  · exact ((hR.seq _ _ _ _ (SR j (hj.trans hi)) (SR i hi)).1).mp ((Y.lt j (hj.trans hi) i hi).mp (T.inc i hi j hj))
  · rw [Y.add a ha b hb d hd]; exact add_PI hR (SR a ha) (SR b hb) (SR d hd)
  · rw [Y.nil a ha, (c3 a ha).2.1]
  · rw [Y.one a ha, (c3 a ha).2.1]
  · obtain ⟨h0, -, e1, e2⟩ := hd a ha h; rw [e1, ← e2]; exact Z.nil _ (ix ha h0)
  · obtain ⟨h0, -, e1, e2⟩ := hd a ha h; rw [e1, ← e2]; exact Z.one _ (ix ha h0)
  · obtain ⟨h0, -, e1, e2⟩ := hd a ha h; rw [e1, ← e2]; exact Z.hd _ (ix ha h0) (by rw [e2]; exact h')
  · obtain ⟨h0, -, e1, e2⟩ := hd a ha h
    obtain ⟨h0', -, e1', e2'⟩ := hd b hb h'
    obtain ⟨h0'', -, e1'', e2''⟩ := hd d hd' h''
    rw [e1, ← e2, e1', ← e2', e1'', ← e2'']; exact Z.add _ (ix ha h0) _ (ix hb h0') _ (ix hd' h0'')
  · -- not above
    intro q
    have q1 : ¬ Less (NmL L) (ent y a) (ent c' a) := by
      refine seq_le (R := R) (R' := fun t t' => t = t') (fun x u v h e => ?_) (SR a ha) ⟨(Y.mem a ha).1, (Y.mem a ha).1, rfl, fun _ _ => rfl⟩
      obtain ⟨b, hb, i, hi, rfl, rfl⟩ := h
      subst e
      intro z
      have ht := (Y.mem b hb).2.1 i hi
      rcases tl_iff.mp z with z | ⟨-, z⟩
      · rw [fst_pair] at z; exact lT.irr _ ht (tl_iff.mpr (.inl z))
      · rw [snd_pair, ← ee hb hi] at z; exact Z.le _ (ix hb hi) z
    rcases lN.tot _ _ (Y.mem a ha) (mem a ha) with z | z | z
    · exact q1 z
    · exact Y.le a ha (z ▸ q)
    · exact Y.le a ha (lN.tr _ _ _ (T.dom a ha) (mem a ha) (Y.mem a ha) q z)
  · rw [(c3 a ha).2.1]; exact Y.short a ha
  · have hi := (c3 a ha).2.1 ▸ hi
    rw [(c3 a ha).2.2 i hi, snd_pair]; exact Z.short _ (ix ha hi)

end LogicUnity.CrossRepo.WeakBase.Clr
