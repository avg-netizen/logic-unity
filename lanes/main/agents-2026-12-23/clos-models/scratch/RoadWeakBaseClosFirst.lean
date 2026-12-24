import RoadWeakBaseClosRec

/-!
# WEAK BASE: the first m elements of a well-order, for each m and as one function

In every model of RCA₀. `Tup D L m e`: e is a code of an increasing m-tuple of the order (D, L); m may be nonstandard. `LeastTup`: no increasing m-tuple is anywhere below e.

* `first_tuple`: **a well-order with an increasing m-tuple has a least one**, for each m. This needs no more than RCA₀.
* `ca_iff_first`: **one function that gives the least m-tuple for each m, for every infinite well-order, is equivalent to ACA₀.**
  `ca_of_first` uses the order `Mk T`: for each n the pair (n, 0), and (n, s+1) if s is the least number with T s n.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- e codes an increasing m-tuple of (D, L). -/
structure Tup (D L : Set 𝔐.N) (m e : 𝔐.N) : Prop where
  seq : IsSeq e
  len : len e = m
  dom : ∀ i, i < m → ent e i ∈ D
  inc : ∀ i, i < m → ∀ j, j < i → Less L (ent e j) (ent e i)

/-- e is pointwise least among the increasing m-tuples. -/
def LeastTup (D L : Set 𝔐.N) (m e : 𝔐.N) : Prop := Tup D L m e ∧ ∀ e', Tup D L m e' → ∀ i, i < m → ¬ Less L (ent e' i) (ent e i)

theorem tup_iff {D L : Set 𝔐.N} {m e : 𝔐.N} : Tup D L m e ↔ IsSeq e ∧ len e = m ∧ (∀ i, i < m → ent e i ∈ D) ∧ ∀ i, i < m → ∀ j, j < i → Less L (ent e j) (ent e i) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem Fn0.tup {D L : Set 𝔐.N} (l : Lin D L) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Tup D L (a v) (b v) := by
  have hD := l.dom; have hL := l.graph
  refine Sig0.app2 (P := Tup D L) ?_ ha hb
  simp only [tup_iff]
  bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less]

theorem LeastTup.unique {D L : Set 𝔐.N} (l : Lin D L) {m e e' : 𝔐.N} (h : LeastTup D L m e) (k : LeastTup D L m e') : e = e' := by
  refine seq_ext h.1.seq k.1.seq (h.1.len.trans k.1.len.symm) fun i hi => ?_
  have hi := h.1.len ▸ hi
  rcases l.tot _ _ (h.1.dom i hi) (k.1.dom i hi) with q | q | q
  exacts [absurd q (k.2 e h.1 i hi), q, absurd q (h.2 e' k.1 i hi)]

/-- **A least value of a function on a nonempty set of the model.** -/
theorem WO.min_val {D L : Set 𝔐.N} (w : WO D L) {S : 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0)) {g : 𝔐.N → 𝔐.N} (hg : Fn0 fun v : Fin 1 → 𝔐.N => g (v 0)) (sub : ∀ x, S x → g x ∈ D)
    {a : 𝔐.N} (ha : S a) : ∃ x, S x ∧ ∀ y, S y → ¬ Less L (g y) (g x) := by
  by_contra c
  push Not at c
  obtain ⟨F, f, -, h⟩ := rec_ex (R := fun _ y y' => Less L (g y') (g y)) (by have := w.graph; bdd [Fn0.less, hg.app1]) hS ha fun _ y hy => c y hy
  obtain ⟨f', e⟩ := fun0 hg
  obtain ⟨k, hk⟩ := f.comp f'
  have E (n) : k.val n = g (f.val n) := (hk n).trans (e _)
  exact w.nd ⟨_, k, fun n => E n ▸ sub _ (h n).1, fun n => by rw [E, E]; exact (h n).2⟩

/-- **The first m elements**, for each m, in RCA₀. -/
theorem first_tuple {D L : Set 𝔐.N} (w : WO D L) {m a : 𝔐.N} (ha : Tup D L m a) : ∃ e, LeastTup D L m e := by
  rcases zero_or_succ m with rfl | ⟨k, rfl⟩
  · exact ⟨a, ha, fun _ _ i h => absurd h (not_lt_zero i)⟩
  have hD := w.dom
  have top : k < k + 1 := lt_succ_self k
  obtain ⟨e, he, me⟩ := w.min_val (S := Tup D L (k + 1)) (Fn0.tup w.toLin (.const _) (.var 0)) (g := fun e => ent e k) (Fn0.ent (.var _) (.const _)) (fun x h => h.dom k top) ha
  refine ⟨e, he, fun f hf i hi l => ?_⟩
  have ik : i ≤ k := (lt_succ_le _ _).mp hi
  obtain ⟨g, g1, g2, g3⟩ := exists_seq (R := fun j y => (j ≤ i ∧ y = ent f j) ∨ ∃ p, p < j ∧ j = p + 1 ∧ i ≤ p ∧ y = ent e p) (by bdd [Fn0.ent]) (k + 1) (fun j _ => by
    rcases le_or_gt j i with h | h
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · rcases zero_or_succ j with rfl | ⟨p, rfl⟩
      · exact absurd h (not_lt_zero i)
      · exact ⟨_, .inr ⟨p, lt_succ_self p, rfl, (lt_succ_le _ _).mp h, rfl⟩⟩)
  have lk {p : 𝔐.N} (h : p + 1 < k + 1) : p < k + 1 := (lt_succ_self p).trans h
  have G : Tup D L (k + 1) g := by
    refine ⟨g1, g2, fun j hj => ?_, fun j hj j' hj' => ?_⟩
    · rcases g3 j hj with ⟨-, e'⟩ | ⟨p, -, rfl, -, e'⟩
      · rw [e']; exact hf.dom j hj
      · rw [e']; exact he.dom p (lk hj)
    · rcases g3 j hj with ⟨a1, a2⟩ | ⟨p, -, rfl, a1, a2⟩ <;> rcases g3 j' (hj'.trans hj) with ⟨b1, b2⟩ | ⟨p', -, rfl, b1, b2⟩ <;> rw [a2, b2]
      · exact hf.inc j hj j' hj'
      · exact absurd (hj'.trans_le a1) (not_lt.mpr (b1.trans (lt_succ_self p').le))
      · -- a value of f before a value of e
        have x1 : ent f j' = ent f i ∨ Less L (ent f j') (ent f i) := by
          rcases b1.eq_or_lt with rfl | q
          exacts [.inl rfl, .inr (hf.inc i hi j' q)]
        have x2 : Less L (ent f j') (ent e i) := by
          rcases x1 with q | q
          · rw [q]; exact l
          · exact w.tr _ _ _ (hf.dom j' (hj'.trans hj)) (hf.dom i hi) (he.dom i hi) q l
        rcases a1.eq_or_lt with rfl | q
        · exact x2
        · exact w.tr _ _ _ (hf.dom j' (hj'.trans hj)) (he.dom i hi) (he.dom p (lk hj)) x2 (he.inc p (lk hj) i q)
      · exact he.inc p (lk hj) p' (lt_of_add_lt_add_right hj')
  refine me g G ?_
  rcases g3 k top with ⟨a1, a2⟩ | ⟨p, a0, rfl, a1, a2⟩ <;> rw [a2]
  · obtain rfl := le_antisymm a1 ik; exact l
  · exact he.inc _ top p a0

/-! ### One function for all m gives ACA₀ -/

/-- The points: (n, 0), and (n, s+1) for the least s with T s n. -/
def MkP (T : 𝔐.N → 𝔐.N → Prop) (p : 𝔐.N) : Prop := p = pair (fst p) (snd p) ∧ (snd p = 0 ∨ ∃ s, s < snd p ∧ snd p = s + 1 ∧ T s (fst p) ∧ ∀ s', s' < s → ¬ T s' (fst p))
/-- The lexicographic order. -/
def LexR (p q : 𝔐.N) : Prop := fst p < fst q ∨ fst p = fst q ∧ snd p < snd q

theorem mk_wo {T : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) : WO {p | MkP T p} (relSet LexR) where
  dom := set0 (by unfold MkP; bdd [Fn0.fst, Fn0.snd, h.app2])
  graph := relSet_mem (by unfold LexR; bdd [Fn0.fst, Fn0.snd])
  irr x _ l := by rcases mem_relSet.mp l with k | k; exacts [RCA0.irrefl _ k, RCA0.irrefl _ k.2]
  tr x y z _ _ _ h k := by
    refine mem_relSet.mpr ?_
    rcases mem_relSet.mp h with h | h <;> rcases mem_relSet.mp k with k | k
    exacts [.inl (h.trans k), .inl (k.1 ▸ h), .inl (h.1 ▸ k), .inr ⟨h.1.trans k.1, h.2.trans k.2⟩]
  tot x y hx hy := by
    rcases lt_trichotomy (fst x) (fst y) with h | h | h
    · exact .inl (mem_relSet.mpr (.inl h))
    · rcases lt_trichotomy (snd x) (snd y) with k | k | k
      · exact .inl (mem_relSet.mpr (.inr ⟨h, k⟩))
      · exact .inr (.inl (by rw [hx.1, hy.1, h, k]))
      · exact .inr (.inr (mem_relSet.mpr (.inr ⟨h.symm, k⟩)))
    · exact .inr (.inr (mem_relSet.mpr (.inl h)))
  nd := lex_noDescent fun _ _ _ _ h => mem_relSet.mp h

theorem mk_inf {T : 𝔐.N → 𝔐.N → Prop} (m : 𝔐.N) : ∃ e, Tup {p | MkP T p} (relSet LexR) m e := by
  obtain ⟨e, h1, h2, h3⟩ := seq_fn (g := fun i : 𝔐.N => pair i 0) (by bdd) m
  refine ⟨e, h1, h2, fun i hi => ?_, fun i hi j hj => mem_relSet.mpr ?_⟩
  · rw [h3 i hi]; exact ⟨by rw [fst_pair, snd_pair], .inl (snd_pair _ _)⟩
  · rw [h3 i hi, h3 j (hj.trans hi)]; exact .inl (by rwa [fst_pair, fst_pair])

/-- **Reading**: T s n for some s iff one of the first 2n+3 points has first part n and second part not 0. -/
theorem mk_read {T : 𝔐.N → 𝔐.N → Prop} (hT : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) {k e : 𝔐.N} (h : LeastTup {p | MkP T p} (relSet LexR) (2 * k + 2 + 1) e) :
    (∃ s, T s k) ↔ ∃ i, i < 2 * k + 2 + 1 ∧ (fst (ent e i) = k ∧ snd (ent e i) ≠ 0) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s, hs, ls⟩ := sig_least (P := fun s => T s k) (Sig0.sig1 (by bdd [hT.app2])) hs
    set q := pair k (s + 1)
    have hq : MkP T q := ⟨by rw [fst_pair, snd_pair], .inr ⟨s, by rw [snd_pair]; exact lt_succ_self s, by rw [snd_pair], by rw [fst_pair]; exact hs, by rw [fst_pair]; exact ls⟩⟩
    -- the i-th point is not among the first i places
    have grow : ∀ i, i < 2 * k + 2 + 1 → i < 2 * fst (ent e i) + 1 ∨ (i < 2 * fst (ent e i) + 2 ∧ snd (ent e i) ≠ 0) := by
      refine indF (by bdd [Fn0.ent, Fn0.fst, Fn0.snd]) (fun _ => .inl ((lt_succ_le _ _).mpr zero_le)) fun i ih hi => ?_
      have hi' := (lt_succ_self i).trans hi
      have two {x y : 𝔐.N} (h : x < y) : 2 * x + 2 ≤ 2 * y := by obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h; exact (le_iff _ _).mpr ⟨2 * d, by ring⟩
      have ab : ent e i ≠ ent e (i + 1) ∧ LexR (ent e i) (ent e (i + 1)) := by
        have := h.1.inc (i + 1) hi i (lt_succ_self i)
        exact ⟨fun q => (mk_wo hT).irr _ (h.1.dom _ hi) (q ▸ this), mem_relSet.mp this⟩
      rcases ab.2 with l | ⟨l1, l2⟩
      · refine .inl (add_lt_add_left ?_ 1)
        rcases ih hi' with j | j
        · exact j.trans_le ((add_le_add_right one_le_two _).trans (two l))
        · exact j.1.trans_le (two l)
      · refine .inr ?_
        rw [← l1]
        rcases ih hi' with j | j
        · exact ⟨by have := add_lt_add_left j 1; rwa [add_assoc, one_add_one_eq_two] at this, fun z => not_lt_zero _ (z ▸ l2)⟩
        · -- two different points over the same n that are both not (n, 0)
          exfalso
          obtain ⟨-, a | ⟨s1, -, a1, a2, a3⟩⟩ := h.1.dom i hi'
          · exact j.2 a
          obtain ⟨-, b | ⟨s2, -, b1, b2, b3⟩⟩ := h.1.dom (i + 1) hi
          · exact not_lt_zero _ (b ▸ l2)
          rw [← l1] at b2 b3
          rcases lt_trichotomy s1 s2 with c | c | c
          exacts [b3 _ c a2, irrefl _ (by rwa [a1, b1, c] at l2), a3 _ c b2]
    by_contra no
    push Not at no
    have ne (i) (hi : i < 2 * k + 2 + 1) : ent e i ≠ q := fun c => by
      have := no i hi (by rw [c, fst_pair]); rw [c, snd_pair] at this; exact succ_ne_zero _ this
    -- q is below the last point
    have last : Less (relSet LexR) q (ent e (2 * k + 2)) := by
      refine mem_relSet.mpr (.inl ?_)
      rw [fst_pair]
      by_contra c
      have c := not_lt.mp c
      have : 2 * fst (ent e (2 * k + 2)) + 2 ≤ 2 * k + 2 := add_le_add_left (mul_le _ _ _ _ le_rfl c) 2
      rcases grow _ (lt_succ_self _) with j | j
      · exact not_lt.mpr this (j.trans_le (add_le_add_right one_le_two _))
      · exact not_lt.mpr this j.1
    -- the first point above q is not first
    obtain ⟨i, ⟨hi, li⟩, mi⟩ := sig_least (P := fun i => i < 2 * k + 2 + 1 ∧ Less (relSet LexR) q (ent e i)) (Sig0.sig1 (by have := (mk_wo hT).graph; bdd [Fn0.less, Fn0.ent])) ⟨lt_succ_self _, last⟩
    obtain ⟨g, g1, g2, g3⟩ := exists_seq (R := fun j y => (j = i ∧ y = q) ∨ (j ≠ i ∧ y = ent e j)) (by simp only [ne_eq]; bdd [Fn0.ent]) (2 * k + 2 + 1) fun j _ => by
      by_cases c : j = i
      exacts [⟨_, .inl ⟨c, rfl⟩⟩, ⟨_, .inr ⟨c, rfl⟩⟩]
    refine h.2 g ⟨g1, g2, fun j hj => ?_, fun j hj j' hj' => ?_⟩ i hi ?_
    · rcases g3 j hj with ⟨-, c⟩ | ⟨-, c⟩ <;> rw [c]
      exacts [hq, h.1.dom j hj]
    · have hj'' := hj'.trans hj
      rcases g3 j hj with ⟨a, c⟩ | ⟨a, c⟩ <;> rcases g3 j' hj'' with ⟨a', c'⟩ | ⟨a', c'⟩ <;> rw [c, c']
      · exact absurd (a'.trans a.symm) hj'.ne
      · rcases (mk_wo hT).tot _ _ (h.1.dom j' hj'') hq with z | z | z
        exacts [z, absurd z (ne _ hj''), absurd ⟨hj'', z⟩ (mi j' (a ▸ hj'))]
      · exact (mk_wo hT).tr _ _ _ hq (h.1.dom i hi) (h.1.dom j hj) li (h.1.inc j hj i (a' ▸ hj'))
      · exact h.1.inc j hj j' hj'
    · rcases g3 i hi with ⟨-, c⟩ | ⟨c, -⟩
      exacts [c ▸ li, absurd rfl c]
  · rintro ⟨i, hi, h1, h2⟩
    obtain ⟨-, a | ⟨s, -, -, a, -⟩⟩ := h.1.dom i hi
    exacts [absurd a h2, ⟨s, h1 ▸ a⟩]

/-- **From one function to ACA₀.** Only the orders `Mk` are used. -/
theorem ca_of_first (H : ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ F, ∃ f : IsFun F, ∀ m, LeastTup D L m (f.val m)) : SigmaCA 𝔐 := by
  intro P hP
  obtain ⟨T, hT, e⟩ := hP.mat1
  obtain ⟨F, f, hf⟩ := H _ _ (mk_wo hT) mk_inf
  have mf := f.mem
  have key (y : 𝔐.N) := (e y).trans (mk_read hT (hf (2 * y + 2 + 1)))
  refine comprehension P hP ((Pi1.mk (R := fun v c => pair (2 * v 0 + 2 + 1) c ∈ F → ∃ i, i < 2 * v 0 + 2 + 1 ∧ (fst (ent c i) = v 0 ∧ ¬ snd (ent c i) = 0)) (by bdd [Fn0.fst, Fn0.snd, Fn0.ent])).of_iff fun v => ?_)
  rw [key]
  exact ⟨fun h c hc => f.val_eq.mpr hc ▸ h, fun h => h _ (f.pair_val _)⟩

/-- With ACA₀ a relation that is met by exactly one number for each x is a function of the model. -/
theorem first_of_ca (A : SigmaCA 𝔐) {D L : Set 𝔐.N} (w : WO D L) (t : ∀ m, ∃ e, Tup D L m e) : ∃ F, ∃ f : IsFun F, ∀ m, LeastTup D L m (f.val m) := by
  have b : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => LeastTup D L (v 0) (v 1) := by
    unfold LeastTup
    refine .and (Fn0.tup w.toLin (.var _) (.var _)) (all_sig0 A ?_)
    have := w.graph
    bdd [Fn0.tup w.toLin, Fn0.less, Fn0.ent]
  obtain ⟨f, hf⟩ := fun1 b.sig1 (fun m => (t m).elim fun _ h => first_tuple w h) fun m x y h k => h.unique w.toLin k
  exact ⟨_, f, hf⟩

/-- **One function for the first m elements, for all m, is equivalent to ACA₀**, in every model of RCA₀. -/
theorem ca_iff_first : SigmaCA 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ F, ∃ f : IsFun F, ∀ m, LeastTup D L m (f.val m) :=
  ⟨fun A _ _ w t => first_of_ca A w t, ca_of_first⟩

#print axioms first_tuple
#print axioms ca_iff_first
end LogicUnity.CrossRepo.WeakBase
