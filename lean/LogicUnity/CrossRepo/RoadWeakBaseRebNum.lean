import LogicUnity.CrossRepo.RoadWeakBaseRebTyp
import LogicUnity.CrossRepo.RoadWeakBaseReaLow

/-!
# WEAK BASE: canonical tuples for ξ ↦ β + ξ

Let b₀ < … < b_(n−1) be the exponents of β, n any number of the model. They cut X into n + 1 gaps. The order E2 of the pairs (u, k), first place first, serves as a fixed order with infinitely many places in each gap: (0, k) stands below b₀, (t + 1, 0) stands for b_t, and (t + 1, k) for the k-th place after b_t.

* `Num`: a list e of exponents that contains all b_t, and the list q of their numbers: the first number says in which gap the exponent lies, the second one counts from the beginning of the gap, among the members of e. `num_ex`.
* `Cano b n m s κ`: κ is the tuple s with the numbers in place of the exponents. `cano_fn`: κ is a function of the model; the sizes of the gaps are not needed.
* **`cano_low`**: if the canonical tuple of r is below that of s, then there is a tuple p ≤ s with the type of r. It takes at each number the smaller one of the two exponents that r and s have there.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **q numbers the exponents e by their gaps**; b lists the n exponents of β. -/
structure Num (D L : Set 𝔐.N) (n b e q : 𝔐.N) : Prop where
  tup : Tup D L (len e) e
  has : ∀ t, t < n → ∃ i, i < len e ∧ ent e i = ent b t
  seq : IsSeq q ∧ len q = len e
  gap : ∀ i, i < len e → ent q i = pair (fst (ent q i)) (snd (ent q i)) ∧ (fst (ent q i) < n + 1 ∧ ∀ t, t < n → (¬ Less L (ent e i) (ent b t) ↔ t < fst (ent q i)))
  mark : ∀ i, i < len e → ∀ t, t < n → ent e i = ent b t → ent q i = pair (t + 1) 0
  inc : ∀ i, i < len e → ∀ j, j < i → Less (L2 𝔐) (ent q j) (ent q i)
  ini : ∀ i, i < len e → ∀ k, k < snd (ent q i) → ∃ j, j < i ∧ ent q j = pair (fst (ent q i)) k

theorem num_def {D L : Set 𝔐.N} {n b e q : 𝔐.N} : Num D L n b e q ↔ Tup D L (len e) e ∧ (∀ t, t < n → ∃ i, i < len e ∧ ent e i = ent b t) ∧ (IsSeq q ∧ len q = len e) ∧
    (∀ i, i < len e → ent q i = pair (fst (ent q i)) (snd (ent q i)) ∧ (fst (ent q i) < n + 1 ∧ ∀ t, t < n → (¬ Less L (ent e i) (ent b t) ↔ t < fst (ent q i)))) ∧
    (∀ i, i < len e → ∀ t, t < n → ent e i = ent b t → ent q i = pair (t + 1) 0) ∧ (∀ i, i < len e → ∀ j, j < i → Less (L2 𝔐) (ent q j) (ent q i)) ∧
    ∀ i, i < len e → ∀ k, k < snd (ent q i) → ∃ j, j < i ∧ ent q j = pair (fst (ent q i)) k :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The exponent x has the number y. -/
def Cod (e q x y : 𝔐.N) : Prop := ∃ i, i < len e ∧ (ent e i = x ∧ ent q i = y)
/-- **κ is the canonical tuple of s.** -/
def Cano (D L : Set 𝔐.N) (n b m s κ : 𝔐.N) : Prop := ∃ e q, Num D L n b e q ∧ IsSeq κ ∧ len κ = m ∧ ∀ i, i < m → SeqR (Cod e q) (ent s i) (ent κ i)

section
variable {D L : Set 𝔐.N} (l : Lin D L) {n b : 𝔐.N} (hb : Tup D L n b)
include l

theorem num_sig : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Num D L (v 0) (v 1) (v 2) (v 3) := by
  have hL := l.graph
  refine Sig0.of_iff (P := fun v : Fin 4 → 𝔐.N => _) ?_ fun v => num_def
  bdd [Fn0.tup l, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd, Fn0.less hL, Fn0.less (e2_lin (𝔐 := 𝔐)).graph]

include hb
/-- **Every list of exponents that contains those of β has a numbering.** -/
theorem num_ex {e : 𝔐.N} (he : Tup D L (len e) e) (has : ∀ t, t < n → ∃ i, i < len e ∧ ent e i = ent b t) : ∃ q, Num D L n b e q := by
  have hL := l.graph
  -- ¬ (a < b) and b < c, and so on
  have le_lt {x y z : 𝔐.N} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (h : ¬ Less L y x) (k : Less L y z) : Less L x z := by
    rcases l.tot _ _ hx hy with q | q | q
    exacts [l.tr _ _ _ hx hy hz q k, q ▸ k, absurd q h]
  obtain ⟨q, q1, q2, q3⟩ := exists_seq (R := fun i x => (x = pair (fst x) (snd x) ∧ (fst x < n + 1 ∧ ∀ t, t < n → (¬ Less L (ent e i) (ent b t) ↔ t < fst x))) ∧
      ((fst x = 0 ∧ snd x = i) ∨ ∃ u, u < n ∧ (fst x = u + 1 ∧ ∃ j, j < i + 1 ∧ (ent e j = ent b u ∧ j + snd x = i))))
      (by bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd, Fn0.less hL]) (len e) fun i hi => by
    obtain ⟨u, u1, u2⟩ := sig_least (P := fun u => u = n ∨ (u < n ∧ Less L (ent e i) (ent b u))) (Sig0.sig1 (by bdd [Fn0.ent, Fn0.less hL])) (.inl rfl)
    have un : u ≤ n := u1.elim le_of_eq fun h => h.1.le
    have G (t : 𝔐.N) (ht : t < n) : ¬ Less L (ent e i) (ent b t) ↔ t < u := by
      refine ⟨fun h => not_le.mp fun c => ?_, fun h k => u2 t h (.inr ⟨ht, k⟩)⟩
      rcases u1 with rfl | ⟨a, k⟩
      · exact absurd ht (not_lt.mpr c)
      · rcases c.eq_or_lt with rfl | c
        · exact h k
        · exact h (l.tr _ _ _ (he.dom i hi) (hb.dom u a) (hb.dom t ht) k (hb.inc t ht u c))
    rcases zero_or_succ u with rfl | ⟨v, rfl⟩
    · exact ⟨pair 0 i, by rw [fst_pair, snd_pair]; exact ⟨⟨rfl, (lt_succ_le _ _).mpr un, G⟩, .inl ⟨rfl, rfl⟩⟩⟩
    · have vn : v < n := (succ_le _ _).mp un
      obtain ⟨j, hj, ej⟩ := has v vn
      have ji : j ≤ i := not_lt.mp fun c => (G v vn).mpr (lt_succ_self v) (ej ▸ he.inc j hj i c)
      obtain ⟨k, rfl⟩ := le_iff_exists_add.mp ji
      exact ⟨pair (v + 1) k, by rw [fst_pair, snd_pair]; exact ⟨⟨rfl, (lt_succ_le _ _).mpr un, G⟩, .inr ⟨v, vn, rfl, j, (lt_succ_le _ _).mpr ji, ej, rfl⟩⟩⟩
  -- the beginning of a gap is one place
  have beg {i j u : 𝔐.N} (hi : i < len e) (hj : j < len e) (h : ent e i = ent b u) (k : ent e j = ent b u) : i = j := (he.eq_iff l hi hj).mp (h.trans k.symm)
  refine ⟨q, he, has, ⟨q1, q2⟩, fun i hi => (q3 i hi).1, fun i hi t ht h => ?_, fun i hi j hj => l2.mpr ?_, fun i hi k hk => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := q3 i hi
    have t1 : t < fst (ent q i) := (a3 t ht).mp fun c => l.irr _ (hb.dom t ht) (h ▸ c)
    rcases a4 with ⟨z, -⟩ | ⟨u, hu, z, j, hj, ej, s⟩
    · exact absurd (z ▸ t1) (not_lt_zero t)
    · have tu : t = u := by
        refine le_antisymm ((lt_succ_le _ _).mp (z ▸ t1)) (not_lt.mp fun c => ?_)
        exact (a3 u hu).mpr (z ▸ lt_succ_self u) (h ▸ hb.inc u hu t c)
      subst tu
      have := beg hi (((lt_succ_le _ _).mp hj).trans_lt hi) h ej
      subst this
      rw [a1, z, show snd (ent q i) = 0 from add_left_cancel (s.trans (RCA0.add_zero i).symm)]
  · have hj' := hj.trans hi
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := q3 i hi; obtain ⟨⟨c1, c2, c3⟩, c4⟩ := q3 j hj'
    have le : fst (ent q j) ≤ fst (ent q i) := not_lt.mp fun c => by
      have cn := c.trans_le ((lt_succ_le _ _).mp c2)
      refine RCA0.irrefl _ ((a3 _ cn).mp fun k => (c3 _ cn).mpr c ?_)
      exact l.tr _ _ _ (he.dom j hj') (he.dom i hi) (hb.dom _ cn) (he.inc i hi j hj) k
    rcases le.eq_or_lt with g | g
    · refine .inr ⟨g, ?_⟩
      rcases a4 with ⟨z, s⟩ | ⟨u, hu, z, x, hx, ex, s⟩ <;> rcases c4 with ⟨z', s'⟩ | ⟨u', hu', z', x', hx', ex', s'⟩
      · rw [s, s']; exact hj
      · exact absurd (z.symm.trans (g.symm.trans z')) (succ_ne_zero _).symm
      · exact absurd (z'.symm.trans (g.trans z)) (succ_ne_zero _).symm
      · obtain rfl : u' = u := add_right_cancel (z'.symm.trans (g.trans z))
        obtain rfl := beg (((lt_succ_le _ _).mp hx).trans_lt hi) (((lt_succ_le _ _).mp hx').trans_lt hj') ex ex'
        rw [← s, ← s'] at hj; exact (add_lt_add_iff_left x).mp hj
    · exact .inl g
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := q3 i hi
    -- the place j lies in the same gap
    have same {j : 𝔐.N} (hj : j < i) (low : ∀ t, t < fst (ent q i) → ∃ y, y < j + 1 ∧ ¬ Less L (ent e y) (ent b t)) : ∀ t, t < n → (¬ Less L (ent e j) (ent b t) ↔ t < fst (ent q i)) := fun t ht => by
      have hj' := hj.trans hi
      refine ⟨fun h => (a3 t ht).mp fun k => h (l.tr _ _ _ (he.dom j hj') (he.dom i hi) (hb.dom t ht) (he.inc i hi j hj) k), fun h k => ?_⟩
      have key {y : 𝔐.N} (hy : y < j + 1) (z : ¬ Less L (ent e y) (ent b t)) : False := by
        rcases ((lt_succ_le _ _).mp hy).eq_or_lt with rfl | c
        · exact z k
        · exact z (l.tr _ _ _ (he.dom y (c.trans hj')) (he.dom j hj') (hb.dom t ht) (he.inc j hj' y c) k)
      obtain ⟨y, h1, h2⟩ := low t h
      exact key h1 h2
    have fin {j : 𝔐.N} (hj : j < i) (S : ∀ t, t < n → (¬ Less L (ent e j) (ent b t) ↔ t < fst (ent q i))) : fst (ent q j) = fst (ent q i) := by
      obtain ⟨⟨c1, c2, c3⟩, -⟩ := q3 j (hj.trans hi)
      refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
      · have cn := c.trans_le ((lt_succ_le _ _).mp c2)
        exact RCA0.irrefl _ ((S _ cn).mp ((c3 _ cn).mpr c))
      · have cn := c.trans_le ((lt_succ_le _ _).mp a2)
        exact RCA0.irrefl _ ((c3 _ cn).mp ((S _ cn).mpr c))
    rcases a4 with ⟨z, s⟩ | ⟨u, hu, z, x, hx, ex, s⟩
    · have hj : k < i := s ▸ hk
      have f := fin hj (same hj fun t ht => absurd (z ▸ ht) (not_lt_zero t))
      obtain ⟨⟨c1, -, -⟩, c4⟩ := q3 k (hj.trans hi)
      rcases c4 with ⟨-, s'⟩ | ⟨u', -, z', -⟩
      · exact ⟨k, hj, by rw [c1, f, s']⟩
      · exact absurd (z.symm.trans (f.symm.trans z')) (succ_ne_zero _).symm
    · have hj : x + k < i := s ▸ add_lt_add_right hk x
      have xi : x < len e := (le_self_add.trans_lt hj).trans hi
      have f := fin hj (same hj fun t ht => ⟨x, (lt_succ_le _ _).mpr le_self_add, fun c => by
        rw [ex] at c
        rcases ((lt_succ_le _ _).mp (z ▸ ht)).eq_or_lt with rfl | d
        · exact l.irr _ (hb.dom t hu) c
        · exact l.asymm (hb.dom u hu) (hb.dom t (d.trans hu)) c (hb.inc u hu t d)⟩)
      obtain ⟨⟨c1, -, -⟩, c4⟩ := q3 (x + k) (hj.trans hi)
      rcases c4 with ⟨z', -⟩ | ⟨u', hu', z', x', hx', ex', s'⟩
      · exact absurd (z'.symm.trans (f.trans z)) (succ_ne_zero _).symm
      · obtain rfl : u' = u := add_right_cancel (z'.symm.trans (f.trans z))
        obtain rfl := beg (((lt_succ_le _ _).mp hx').trans_lt (hj.trans hi)) xi ex' ex
        exact ⟨_, hj, by rw [c1, f, add_left_cancel s']⟩
omit hb

theorem Num.dom {e q : 𝔐.N} (h : Num D L n b e q) {i : 𝔐.N} (hi : i < len e) : ent q i ∈ E2 𝔐 := by rw [(h.gap i hi).1]; exact e2_pair _ _
theorem Num.qt {e q : 𝔐.N} (h : Num D L n b e q) : Tup (E2 𝔐) (L2 𝔐) (len e) q := ⟨h.seq.1, h.seq.2, fun _ hi => h.dom l hi, h.inc⟩
theorem Num.PI {e q : 𝔐.N} (h : Num D L n b e q) : PI L (L2 𝔐) (Cod e q) := by
  rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
  exact ⟨(h.tup.lt_iff l hi hj).trans ((h.qt l).lt_iff e2_lin hi hj).symm, (h.tup.eq_iff l hi hj).trans ((h.qt l).eq_iff e2_lin hi hj).symm⟩

theorem Cano.pts {m s κ : 𝔐.N} (hs : Pts D L m s) (h : Cano D L n b m s κ) : Pts (E2 𝔐) (L2 𝔐) m κ ∧ ∀ i, i < m → ∀ k, k < len (ent κ i) → fst (ent (ent κ i) k) < n + 1 := by
  obtain ⟨e, q, N, h1, h2, h3⟩ := h
  have g (i : 𝔐.N) (hi : i < m) (k : 𝔐.N) (hk : k < len (ent κ i)) : ∃ j, j < len e ∧ ent q j = ent (ent κ i) k := by
    obtain ⟨j, hj, -, e⟩ := (h3 i hi).2.2.2 k ((h3 i hi).2.2.1 ▸ hk); exact ⟨j, hj, e⟩
  refine ⟨⟨h1, h2, fun i hi => PI.pw (N.PI l) (h3 i hi) (hs.2.2 i hi) fun k hk => ?_⟩, fun i hi k hk => ?_⟩
  · obtain ⟨j, hj, e⟩ := g i hi k hk; exact e ▸ N.dom l hj
  · obtain ⟨j, hj, e⟩ := g i hi k hk; exact e ▸ (N.gap j hj).2.1

/-- **The canonical tuple as a function of the model.** -/
theorem cano_fn (hb : Tup D L n b) (m : 𝔐.N) : ∃ g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧ ∀ s, Pts D L m s → Cano D L n b m s (g s) := by
  have hW := (pw_lin l).dom
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pts D L m (v 0) := by unfold Pts; bdd [Fn0.memF hW, Fn0.isSeq, Fn0.len, Fn0.ent]
  have hC : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Cod (v 0) (v 1) (v 2) (v 3) := by unfold Cod; bdd [Fn0.len, Fn0.ent]
  have key : ∀ s, ∃ x, Pts D L m s → Num D L n b (fst (snd x)) (snd (snd x)) ∧ (IsSeq (fst x) ∧ (len (fst x) = m ∧ ∀ i, i < m →
      (IsSeq (ent s i) ∧ (IsSeq (ent (fst x) i) ∧ (len (ent s i) = len (ent (fst x) i) ∧ ∀ k, k < len (ent s i) → Cod (fst (snd x)) (snd (snd x)) (ent (ent s i) k) (ent (ent (fst x) i) k)))))) := by
    intro s
    by_cases h : Pts D L m s
    · obtain ⟨e, e1, e2⟩ := sort_ex l (P := fun u => (∃ i, i < m ∧ ∃ j, j < len (ent s i) ∧ ent (ent s i) j = u) ∨ ∃ t, t < n ∧ ent b t = u) (by bdd [Fn0.len, Fn0.ent])
        (by rintro _ (⟨i, hi, j, hj, rfl⟩ | ⟨t, ht, rfl⟩); exacts [(h.2.2 i hi).2.1 j hj, hb.dom t ht]) (s + b + 1)
      obtain ⟨q, N⟩ := num_ex l hb e1 fun t ht => (e2 _).mpr ⟨(lt_succ_le _ _).mpr ((ent_le _ _).trans le_add_self), .inr ⟨t, ht, rfl⟩⟩
      obtain ⟨κ, k1, k2, k3⟩ := exists_seq (R := fun i z => SeqR (Cod e q) (ent s i) z) (by bdd [Fn0.seqR (R := Cod e q) (by unfold Cod; bdd [Fn0.len, Fn0.ent]), Fn0.ent]) m fun i hi => by
        obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => Cod e q (ent (ent s i) j) v) (by unfold Cod; bdd [Fn0.len, Fn0.ent]) (len (ent s i)) fun j hj => by
          obtain ⟨p, hp, ep⟩ := (e2 (ent (ent s i) j)).mpr ⟨(lt_succ_le _ _).mpr (((ent_le _ _).trans (ent_le _ _)).trans le_self_add), .inl ⟨i, hi, j, hj, rfl⟩⟩
          exact ⟨_, p, hp, ep, rfl⟩
        exact ⟨z, (h.2.2 i hi).1, z1, z2.symm, z3⟩
      exact ⟨pair κ (pair e q), fun _ => by simp only [fst_pair, snd_pair]; exact ⟨N, k1, k2, k3⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨g, hg, hs⟩ := fn_ch (by bdd [hP.app1, (num_sig l).app4, hC.app4, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) key
  exact ⟨fun s => fst (g s), by rdd [hg.app1], fun s h => ⟨_, _, hs s h⟩⟩

/-! ### Two numberings -/

/-- v is the smaller one of the exponents with the number q_i in the two lists; it is e_i if the second list has none. -/
def Mn (L : Set 𝔐.N) (e q e' q' i v : 𝔐.N) : Prop := (∃ j, j < len e' ∧ (ent q' j = ent q i ∧ (Less L (ent e' j) (ent e i) ∧ v = ent e' j))) ∨ ((∀ j, j < len e' → ent q' j = ent q i → ¬ Less L (ent e' j) (ent e i)) ∧ v = ent e i)

section
variable {e q e' q' i v : 𝔐.N} (N : Num D L n b e q) (N' : Num D L n b e' q')
include hb N N'

theorem Mn.dom (hi : i < len e) (h : Mn L e q e' q' i v) : v ∈ D := by
  rcases h with ⟨j, hj, -, -, rfl⟩ | ⟨-, rfl⟩
  exacts [N'.tup.dom j hj, N.tup.dom i hi]
theorem Mn.le (hi : i < len e) (h : Mn L e q e' q' i v) : ¬ Less L (ent e i) v := by
  rcases h with ⟨j, hj, -, h, rfl⟩ | ⟨-, rfl⟩
  exacts [l.asymm (N'.tup.dom j hj) (N.tup.dom i hi) h, l.irr _ (N.tup.dom i hi)]
theorem Mn.le' {j : 𝔐.N} (hj : j < len e') (k : ent q' j = ent q i) (h : Mn L e q e' q' i v) : ¬ Less L (ent e' j) v := by
  rcases h with ⟨j', hj', k', -, rfl⟩ | ⟨h, rfl⟩
  · rw [((N'.qt l).eq_iff e2_lin hj' hj).mp (k'.trans k.symm)]; exact l.irr _ (N'.tup.dom j hj)
  · exact h j hj k
theorem Mn.gap (hi : i < len e) (h : Mn L e q e' q' i v) : ∀ t, t < n → (¬ Less L v (ent b t) ↔ t < fst (ent q i)) := by
  rcases h with ⟨j, hj, k, -, rfl⟩ | ⟨-, rfl⟩
  exacts [k ▸ (N'.gap j hj).2.2, (N.gap i hi).2.2]
theorem Mn.mark {t : 𝔐.N} (hi : i < len e) (ht : t < n) (k : ent e i = ent b t) (h : Mn L e q e' q' i v) : v = ent b t := by
  rcases h with ⟨j, hj, k', c, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨j0, h0, e0⟩ := N'.has t ht
    rw [← ((N'.qt l).eq_iff e2_lin h0 hj).mp ((N'.mark j0 h0 t ht e0).trans ((N.mark i hi t ht k).symm.trans k'.symm))]; exact e0
  · exact k
/-- Different gaps. -/
theorem gap_lt {v w x y : 𝔐.N} (hv : v ∈ D) (hw : w ∈ D) (yn : y ≤ n) (xy : x < y) (h1 : ∀ t, t < n → (¬ Less L v (ent b t) ↔ t < x)) (h2 : ∀ t, t < n → (¬ Less L w (ent b t) ↔ t < y)) : Less L v w := by
  have xn := xy.trans_le yn
  have a : Less L v (ent b x) := not_not.mp fun c => RCA0.irrefl _ ((h1 x xn).mp c)
  have c := (h2 x xn).mpr xy
  rcases l.tot _ _ hw (hb.dom x xn) with z | z | z
  exacts [absurd z c, z ▸ a, l.tr _ _ _ hv (hb.dom x xn) hw a z]
/-- **A smaller number gives a smaller exponent.** -/
theorem Mn.lt' {j : 𝔐.N} (hi : i < len e) (hj : j < len e') (k : Less (L2 𝔐) (ent q i) (ent q' j)) (h : Mn L e q e' q' i v) : Less L v (ent e' j) := by
  have hv := h.dom l hb N N' hi
  rcases l2.mp k with c | ⟨c, d⟩
  · exact gap_lt l hb N N' hv (N'.tup.dom j hj) ((lt_succ_le _ _).mp (N'.gap j hj).2.1) c (h.gap l hb N N' hi) (N'.gap j hj).2.2
  · obtain ⟨j0, h0, e0⟩ := N'.ini j hj _ d
    rw [← c, ← (N.gap i hi).1] at e0
    have h1 := h0.trans hj
    have a := h.le' l hb N N' h1 e0
    have z := N'.tup.inc j hj j0 h0
    rcases l.tot _ _ hv (N'.tup.dom j0 h1) with y | y | y
    exacts [l.tr _ _ _ hv (N'.tup.dom j0 h1) (N'.tup.dom j hj) y z, y ▸ z, absurd y a]
theorem Mn.inc {j w : 𝔐.N} (hi : i < len e) (hj : j < i) (h : Mn L e q e' q' i v) (k : Mn L e q e' q' j w) : Less L w v := by
  have hj' := hj.trans hi
  have hw := k.dom l hb N N' hj'
  rcases h with ⟨i', hi', e0, -, rfl⟩ | ⟨-, rfl⟩
  · exact k.lt' l hb N N' hj' hi' (e0 ▸ N.inc i hi j hj)
  · have z := N.tup.inc i hi j hj
    rcases l.tot _ _ hw (N.tup.dom j hj') with y | y | y
    exacts [l.tr _ _ _ hw (N.tup.dom j hj') (N.tup.dom i hi) y z, y ▸ z, absurd y (k.le l hb N N' hj')]
end

/-- From the exponents back to the numbers. -/
theorem lex_back {D' L' : Set 𝔐.N} (l' : Lin D' L') {X Y : 𝔐.N → 𝔐.N → Prop} (h : ∀ y v y' v', X y v → Y y' v' → (y = y' → ¬ Less L v' v) ∧ (Less L' y y' → Less L v v')) {a p a' s : 𝔐.N} (ha : a ∈ Pw D' L') (ha' : a' ∈ Pw D' L')
    (hp : p ∈ Pw D L) (hs : s ∈ Pw D L) (x : SeqR X a p) (y : SeqR Y a' s) (q : LexS L s p) : LexS L' a' a := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  obtain ⟨-, -, x1, x2⟩ := x; obtain ⟨-, -, y1, y2⟩ := y
  obtain ⟨j, j1, j2⟩ := sig_least (P := fun j => j = k ∨ (j < k ∧ ¬ ent a' j = ent a j)) (Sig0.sig1 (by bdd [Fn0.ent])) (.inl rfl)
  have jk : j ≤ k := j1.elim le_of_eq fun h => h.1.le
  have ag (i : 𝔐.N) (hi : i < j) : ent a' i = ent a i := by by_contra c; exact j2 i hi (.inr ⟨hi.trans_le jk, c⟩)
  have ja : j < len a := x1 ▸ jk.trans_lt k1
  have ja' : j ≤ len a' := y1 ▸ jk.trans k2
  refine ⟨j, ja, ja', ag, ?_⟩
  rcases j1 with rfl | ⟨jl, ne⟩
  · refine k4.imp (fun e => e.trans y1.symm) fun ⟨c, d⟩ => ?_
    have c' := y1 ▸ c
    obtain ⟨h1, h2⟩ := h _ _ _ _ (x2 j ja) (y2 j c')
    refine ⟨c', ?_⟩
    rcases l'.tot _ _ (ha'.2.1 j c') (ha.2.1 j ja) with z | z | z
    exacts [z, absurd d (h1 z.symm), absurd (h2 z) (l.asymm (hs.2.1 j c) (hp.2.1 j k1) d)]
  · have c' := jl.trans_le (y1 ▸ k2)
    obtain ⟨-, h2⟩ := h _ _ _ _ (x2 j ja) (y2 j c')
    refine .inr ⟨c', ?_⟩
    rcases l'.tot _ _ (ha'.2.1 j c') (ha.2.1 j ja) with z | z | z
    · exact z
    · exact absurd z ne
    · have := h2 z; rw [k3 j jl] at this; exact absurd this (l.irr _ (hp.2.1 j (jl.trans k1)))

/-- **If the canonical tuple of r is below that of s, a tuple of the type of r is below s.** -/
theorem cano_low (hb : Tup D L n b) {B : 𝔐.N} (hB : B ∈ Pw D L) (eB : ∀ k, k < len B → ∃ t, t < n ∧ ent b t = ent B k) {m r s κ κ' : 𝔐.N} (hr : Pts D L m r) (hs : Pts D L m s) (h : Cano D L n b m r κ) (h' : Cano D L n b m s κ') (a : Abv (L2 𝔐) m κ κ') :
    ∃ p, Pts D L m p ∧ Abv L m p s ∧ ∀ t, TypB D L B r t → TypB D L B p t := by
  have hL := l.graph
  have K := (h.pts l hr).1; have K' := (h'.pts l hs).1
  obtain ⟨e, q, N, -, -, h3⟩ := h; obtain ⟨e', q', N', -, -, h3'⟩ := h'
  classical
  obtain ⟨f, -, -, f3⟩ := exists_seq (R := fun i v => Mn L e q e' q' i v) (by unfold Mn; bdd [Fn0.less hL, Fn0.len, Fn0.ent]) (len e) fun i _ => by
    by_cases c : ∃ j, j < len e' ∧ (ent q' j = ent q i ∧ Less L (ent e' j) (ent e i))
    · obtain ⟨j, h1, h2, h3⟩ := c; exact ⟨_, .inl ⟨j, h1, h2, h3, rfl⟩⟩
    · exact ⟨_, .inr ⟨fun j h1 h2 h3 => c ⟨j, h1, h2, h3⟩, rfl⟩⟩
  have fi {i j : 𝔐.N} (hi : i < len e) (hj : j < i) : Less L (ent f j) (ent f i) := (f3 i hi).inc l hb N N' hi hj (f3 j (hj.trans hi))
  have fd {i : 𝔐.N} (hi : i < len e) : ent f i ∈ D := (f3 i hi).dom l hb N N' hi
  have P : PI L L (Cod e f) := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
    rcases lt_trichotomy i j with c | rfl | c
    · have x := N.tup.inc j hj i c; have y := fi hj c
      exact ⟨iff_of_true x y, iff_of_false (fun z => l.irr _ (N.tup.dom j hj) (z ▸ x)) fun z => l.irr _ (fd hj) (z ▸ y)⟩
    · exact ⟨iff_of_false (l.irr _ (N.tup.dom i hi)) (l.irr _ (fd hi)), Iff.rfl.trans (iff_of_true rfl rfl)⟩
    · have x := N.tup.inc i hi j c; have y := fi hi c
      exact ⟨iff_of_false (l.asymm (N.tup.dom j hj) (N.tup.dom i hi) x) (l.asymm (fd hj) (fd hi) y), iff_of_false (fun z => l.irr _ (N.tup.dom i hi) (z ▸ x)) fun z => l.irr _ (fd hi) (z ▸ y)⟩
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cod e f (v 0) (v 1) := by unfold Cod; bdd [Fn0.len, Fn0.ent]
  have rB : SeqR (Cod e f) B B := ⟨hB.1, hB.1, rfl, fun k hk => by
    obtain ⟨t, ht, e1⟩ := eB k hk
    obtain ⟨i, hi, e2⟩ := N.has t ht
    exact ⟨i, hi, e2.trans e1, ((f3 i hi).mark l hb N N' hi ht e2).trans e1⟩⟩
  obtain ⟨p, p1, p2, p3⟩ := exists_seq (R := fun i z => SeqR (Cod e f) (ent r i) z) (by bdd [Fn0.seqR hR, Fn0.ent]) m fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => Cod e f (ent (ent r i) j) v) (by bdd [hR.app2, Fn0.ent]) (len (ent r i)) fun j hj => by
      obtain ⟨x, hx, ex, -⟩ := (h3 i hi).2.2.2 j hj; exact ⟨_, x, hx, ex, rfl⟩
    exact ⟨z, (hr.2.2 i hi).1, z1, z2.symm, z3⟩
  have hp : Pts D L m p := ⟨p1, p2, fun i hi => PI.pw P (p3 i hi) (hr.2.2 i hi) fun j hj => by
    obtain ⟨x, hx, -, ex⟩ := (p3 i hi).2.2.2 j ((p3 i hi).2.2.1 ▸ hj); exact ex ▸ fd hx⟩
  refine ⟨p, hp, fun i hi c => a i hi ?_, fun t => typB_ren l hB hR P rB hr hp p3⟩
  refine lex_back l e2_lin (X := fun y v => ∃ j, j < len e ∧ (ent q j = y ∧ ent f j = v)) (Y := fun y v => Cod e' q' v y) ?_ (K.2.2 i hi) (K'.2.2 i hi) (hp.2.2 i hi) (hs.2.2 i hi) ?_ (h3' i hi).symm c
  · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
    exact ⟨fun z => (f3 j hj).le' l hb N N' hj' z.symm, fun z => (f3 j hj).lt' l hb N N' hj hj' z⟩
  · obtain ⟨-, x1, x2, x3⟩ := h3 i hi; obtain ⟨-, y1, y2, y3⟩ := p3 i hi
    refine ⟨x1, y1, x2.symm.trans y2, fun k hk => ?_⟩
    obtain ⟨j, hj, u1, u2⟩ := x3 k (x2 ▸ hk); obtain ⟨j', hj', w1, w2⟩ := y3 k (x2 ▸ hk)
    obtain rfl := (N.tup.eq_iff l hj hj').mp (u1.trans w1.symm)
    exact ⟨j, hj, u2, w2⟩
end

end LogicUnity.CrossRepo.WeakBase.Reb
