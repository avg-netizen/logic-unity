import LogicUnity.CrossRepo.RoadWeakBaseClosMain

/-!
# WEAK BASE: the laws of sums and products of names, in every model of RCA₀

`SnocR p a t`: p is a with one more entry t. `LastR p a b`: b has one term, and p is a with this term at the end (the last cut of p). `FacR p x j`: p and x have one term, and p is x with one more exponent j
(the last factoring of p). The laws say how the order, the sum `AddR` and the product `TimesR` follow from last cuts and last factorings.
All sequences are nonincreasing (`Pw`); no induction is used, only the definitions.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sequences -/

/-- p is the sequence a with one more entry t. -/
def SnocR (p a t : 𝔐.N) : Prop := len p = len a + 1 ∧ (∀ i, i < len a → ent a i = ent p i) ∧ ent p (len a) = t

theorem sig_snocR {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => SnocR (a v) (b v) (c v) := by
  refine Sig0.app3 (P := SnocR) ?_ ha hb hc; unfold SnocR; bdd [Fn0.len, Fn0.ent]

theorem SnocR.ne {p a t : 𝔐.N} (h : SnocR p a t) : len p ≠ 0 := by rw [h.1]; exact succ_ne_zero _
theorem SnocR.uniq {p a t a' t' : 𝔐.N} (h : SnocR p a t) (k : SnocR p a' t') (ha : IsSeq a) (ha' : IsSeq a') : a = a' ∧ t = t' := by
  have e : len a = len a' := succ_inj _ _ (h.1.symm.trans k.1)
  exact ⟨seq_ext ha ha' e fun i hi => (h.2.1 i hi).trans (k.2.1 i (e ▸ hi)).symm, by rw [← h.2.2, ← k.2.2, e]⟩
theorem SnocR.inj {p q a t : 𝔐.N} (h : SnocR p a t) (k : SnocR q a t) (hp : IsSeq p) (hq : IsSeq q) : p = q := by
  refine seq_ext hp hq (h.1.trans k.1.symm) fun i hi => ?_
  rcases (lt_succ _ _).mp (h.1 ▸ hi) with c | rfl
  exacts [(h.2.1 i c).symm.trans (k.2.1 i c), h.2.2.trans k.2.2.symm]
theorem SnocR.lex {L : Set 𝔐.N} {p a t : 𝔐.N} (h : SnocR p a t) : LexS L a p := lexS_prefix h.1 rfl h.2.1

section
variable {D L : Set 𝔐.N} (l : Lin D L)

theorem pw_seq {p : 𝔐.N} (h : p ∈ Pw D L) : IsSeq p := h.1
theorem pw_nil : (0 : 𝔐.N) ∈ Pw D L := ⟨isSeq_zero, fun i h => absurd (len_zero (𝔐 := 𝔐) ▸ h) (not_lt_zero i), fun i h => absurd (len_zero (𝔐 := 𝔐) ▸ h) (not_lt_zero i)⟩
theorem eq_nil {p : 𝔐.N} (h : IsSeq p) (e : len p = 0) : p = 0 := seq_ext h isSeq_zero (e.trans len_zero.symm) fun i hi => absurd (e ▸ hi) (not_lt_zero i)

theorem SnocR.dom {p a t : 𝔐.N} (h : SnocR p a t) (hp : p ∈ Pw D L) : t ∈ D := h.2.2 ▸ hp.2.1 _ (h.1 ▸ lt_succ_self _)
/-- The entries before the last one are not below it. -/
theorem SnocR.ge {p a t : 𝔐.N} (h : SnocR p a t) (hp : p ∈ Pw D L) {i : 𝔐.N} (hi : i < len a) : ¬ Less L (ent a i) t := by
  rw [h.2.1 i hi, ← h.2.2]; exact hp.2.2 _ (h.1 ▸ lt_succ_self _) i hi

theorem pw_pre {p a : 𝔐.N} (ha : IsSeq a) (hp : p ∈ Pw D L) (e : len a ≤ len p) (h : ∀ i, i < len a → ent a i = ent p i) : a ∈ Pw D L :=
  ⟨ha, fun i hi => h i hi ▸ hp.2.1 i (hi.trans_le e), fun i hi j hj => by rw [h i hi, h j (hj.trans hi)]; exact hp.2.2 i (hi.trans_le e) j hj⟩

/-- Every nonempty sequence has a last entry. -/
theorem snoc_ex {p : 𝔐.N} (hp : p ∈ Pw D L) (ne : len p ≠ 0) : ∃ a t, a ∈ Pw D L ∧ SnocR p a t := by
  obtain ⟨k, hk⟩ := (zero_or_succ (len p)).resolve_left ne
  obtain ⟨a, a1, a2, a3⟩ := seq_fn (g := fun i => ent p i) (.ent (.const _) (.var _)) k
  have a4 : ∀ i, i < len a → ent a i = ent p i := fun i hi => a3 i (a2 ▸ hi)
  exact ⟨a, _, pw_pre a1 hp (by rw [a2, hk]; exact (lt_succ_self k).le) a4, by rw [hk, a2], a4, rfl⟩

/-- An entry that is not above any entry may be added. -/
theorem snoc_mk {a t : 𝔐.N} (ha : a ∈ Pw D L) (ht : t ∈ D) (h : ∀ i, i < len a → ¬ Less L (ent a i) t) : ∃ p, p ∈ Pw D L ∧ SnocR p a t := by
  obtain ⟨p0, h1, h2, h3⟩ := snoc a (len a) t
  obtain ⟨p, p1, p2, p3⟩ := seq_code p0
  have e : len p = len a + 1 := p2.trans h1
  have e1 (i) (hi : i < len a) : ent p i = ent a i := (p3 i (h1 ▸ hi.trans (lt_succ_self _))).trans (h3 i hi)
  have e2 : ent p (len a) = t := (p3 _ (h1 ▸ lt_succ_self _)).trans h2
  refine ⟨p, ⟨p1, fun i hi => ?_, fun i hi j hj => ?_⟩, e, fun i hi => (e1 i hi).symm, e2⟩
  · rcases (lt_succ _ _).mp (e ▸ hi) with c | rfl
    exacts [e1 i c ▸ ha.2.1 i c, e2 ▸ ht]
  · rcases (lt_succ _ _).mp (e ▸ hi) with c | rfl
    · rw [e1 i c, e1 j (hj.trans c)]; exact ha.2.2 i c j hj
    · rw [e2, e1 j hj]; exact h j hj

/-- It is enough to compare with the last entry. -/
theorem SnocR.all {a a' e t : 𝔐.N} (l : Lin D L) (h : SnocR a a' e) (ha : a ∈ Pw D L) (ht : t ∈ D) (k : ¬ Less L e t) : ∀ i, i < len a → ¬ Less L (ent a i) t := by
  intro i hi c
  have he := h.dom ha
  have hd := ha.2.1 i hi
  rcases l.tot _ _ ht he with q | rfl | q
  · rcases (lt_succ _ _).mp (h.1 ▸ hi) with z | rfl
    · exact h.ge ha z (by rw [h.2.1 i z]; exact l.tr _ _ _ hd ht he c q)
    · rw [h.2.2] at c; exact k c
  · rcases (lt_succ _ _).mp (h.1 ▸ hi) with z | rfl
    · exact h.ge ha z (by rw [h.2.1 i z]; exact c)
    · rw [h.2.2] at c; exact k c
  · exact k q

/-- **The order of two sequences with different beginnings.** -/
theorem snoc_lt {a t p c d q : 𝔐.N} (h : SnocR p a t) (k : SnocR q c d) (ha : ∀ i, i < len a → ¬ Less L (ent a i) (ent a i)) (l1 : LexS L a c) (l2 : LexS L c p) : LexS L q p := by
  obtain ⟨i, i1, i2, i3, i4⟩ := l1
  obtain ⟨j, j1, j2, j3, j4⟩ := l2
  have jc : j < len c := by
    refine j4.elim (fun e => ?_) And.left
    subst e
    exfalso
    have ia : i < len a := i1.trans_le ((lt_succ_le _ _).mp (h.1 ▸ j1))
    rcases i4 with z | ⟨-, z⟩
    · exact ia.ne z
    · rw [j3 i i1, ← h.2.1 i ia] at z; exact ha i ia z
  have z := (j4.resolve_left jc.ne).2
  refine ⟨j, j1, by rw [k.1]; exact (jc.trans (lt_succ_self _)).le, fun i hi => (k.2.1 i (hi.trans jc)).symm.trans (j3 i hi), .inr ⟨by rw [k.1]; exact jc.trans (lt_succ_self _), ?_⟩⟩
  rw [← k.2.1 j jc]; exact z

/-- **The order of two sequences with the same beginning.** -/
theorem snoc_same {a t p d q : 𝔐.N} (h : SnocR p a t) (k : SnocR q a d) (hp : ∀ i, i < len a → ¬ Less L (ent a i) (ent a i)) : LexS L p q ↔ Less L t d := by
  constructor
  · rintro ⟨i, i1, i2, i3, i4⟩
    rcases i4 with z | ⟨z1, z2⟩
    · exact absurd i1 (by rw [z, h.1, k.1]; exact RCA0.irrefl _)
    rcases (lt_succ _ _).mp (h.1 ▸ z1) with c | rfl
    · rw [← h.2.1 i c, ← k.2.1 i c] at z2; exact absurd z2 (hp i c)
    · rwa [h.2.2, k.2.2] at z2
  · intro z
    exact ⟨len a, k.1 ▸ lt_succ_self _, h.1 ▸ (lt_succ_self _).le, fun i hi => (h.2.1 i hi).symm.trans (k.2.1 i hi), .inr ⟨h.1 ▸ lt_succ_self _, by rw [h.2.2, k.2.2]; exact z⟩⟩

/-- A sequence is not below its last entry. -/
theorem snoc_right {p a t b : 𝔐.N} (l : Lin D L) (h : SnocR p a t) (hp : p ∈ Pw D L) (b1 : len b = 1) (b2 : ent b 0 = t) : ¬ LexS L p b := by
  rintro ⟨i, i1, -, -, i4⟩
  obtain rfl := lt_one (b1 ▸ i1)
  rcases i4 with z | ⟨-, z⟩
  · exact h.ne z.symm
  · rw [b2] at z
    rcases zero_or_succ (len a) with c | ⟨k, c⟩
    · have := h.2.2; rw [c] at this; rw [this] at z; exact l.irr t (h.dom hp) z
    · have z0 : 0 < len a := by rw [c]; exact (lt_succ_le _ _).mpr zero_le
      rw [← h.2.1 0 z0] at z; exact h.ge hp z0 z

/-- One entry against the first entry. -/
theorem one_le {a b : 𝔐.N} (b1 : len b = 1) (ne : len a ≠ 0) (h : ¬ Less L (ent a 0) (ent b 0)) : ¬ LexS L a b := by
  rintro ⟨i, i1, -, -, i4⟩
  obtain rfl := lt_one (b1 ▸ i1)
  exact i4.elim (fun z => ne z.symm) fun z => h z.2

/-! ### Adding one entry with a cut -/

theorem put_nil {a j c : 𝔐.N} (e : len a = 0) : PutR L a j c ↔ SnocR c a j := by
  constructor
  · rintro ⟨k, -, k1, k2, k3, k4⟩
    have : k = len a := le_antisymm k1.1 (e ▸ zero_le)
    subst this
    exact ⟨k2, fun i hi => (k3 i hi).symm, k4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨len a, lt_succ_self _, ⟨le_rfl, fun i hi => absurd (e ▸ hi) (not_lt_zero i), fun i hi => absurd (e ▸ hi) (not_lt_zero i)⟩, h1, fun i hi => (h2 i hi).symm, h3⟩

/-- An entry that is not larger than the last one is added at the end. -/
theorem put_glue {a j c : 𝔐.N} (h : ∀ i, i < len a → ¬ Less L (ent a i) j) : PutR L a j c ↔ SnocR c a j := by
  have C : Cut L a j (len a) := ⟨le_rfl, h, fun i hi hk => absurd hi (not_lt.mpr hk)⟩
  constructor
  · rintro ⟨k, -, k1, k2, k3, k4⟩
    obtain rfl := cut_unique k1 C
    exact ⟨k2, fun i hi => (k3 i hi).symm, k4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨len a, lt_succ_self _, C, h1, fun i hi => (h2 i hi).symm, h3⟩

/-- An entry that is smaller than the next one disappears. -/
theorem put_absorb {a a' e j c : 𝔐.N} (h : SnocR a a' e) (k : Less L e j) : PutR L a j c ↔ PutR L a' j c := by
  have le : len a' ≤ len a := h.1 ▸ (lt_succ_self _).le
  constructor
  · rintro ⟨k0, -, k1, k2, k3, k4⟩
    have ka : k0 ≤ len a' := (lt_succ_le _ _).mp (h.1 ▸ lt_of_le_of_ne k1.1 fun z => k1.2.1 (len a') (by rw [z, h.1]; exact lt_succ_self _) (by rw [h.2.2]; exact k))
    exact ⟨k0, (lt_succ_le _ _).mpr ka, ⟨ka, fun i hi => by rw [h.2.1 i (hi.trans_le ka)]; exact k1.2.1 i hi, fun i hi hk => by rw [h.2.1 i hi]; exact k1.2.2 i (hi.trans_le le) hk⟩, k2,
      fun i hi => (k3 i hi).trans (h.2.1 i (hi.trans_le ka)).symm, k4⟩
  · rintro ⟨k0, -, k1, k2, k3, k4⟩
    have ka := k1.1
    refine ⟨k0, (lt_succ_le _ _).mpr (ka.trans le), ⟨ka.trans le, fun i hi => by rw [← h.2.1 i (hi.trans_le ka)]; exact k1.2.1 i hi, fun i hi hk => ?_⟩, k2, fun i hi => (k3 i hi).trans (h.2.1 i (hi.trans_le ka)), k4⟩
    rcases (lt_succ _ _).mp (h.1 ▸ hi) with c | rfl
    · rw [← h.2.1 i c]; exact k1.2.2 i c hk
    · rw [h.2.2]; exact k

/-- The result ends with the new entry, and the rest is a beginning of a. -/
theorem put_last {a j c c' t : 𝔐.N} (h : PutR L a j c) (k : SnocR c c' t) : t = j ∧ len c' ≤ len a ∧ ∀ i, i < len c' → ent c' i = ent a i := by
  obtain ⟨k0, -, k1, k2, k3, k4⟩ := h
  have e : len c' = k0 := succ_inj _ _ (k.1.symm.trans k2)
  exact ⟨by rw [← k.2.2, e, k4], e ▸ k1.1, fun i hi => (k.2.1 i hi).trans (k3 i (e ▸ hi))⟩

/-- The sum with one term. -/
theorem add_one {a b c : 𝔐.N} (b1 : len b = 1) : AddR L a b c ↔ PutR L a (ent b 0) c := by
  constructor
  · rintro (⟨z, -⟩ | ⟨-, k, k0, k1, k2, k3, k4⟩)
    · exact absurd (z.symm.trans b1) zero_lt_one'.ne
    · exact ⟨k, k0, k1, by rw [k2, b1], k3, by have := k4 0 (b1 ▸ zero_lt_one'); rwa [RCA0.add_zero] at this⟩
  · rintro ⟨k, k0, k1, k2, k3, k4⟩
    refine .inr ⟨by rw [b1]; exact zero_lt_one'.ne', k, k0, k1, by rw [k2, b1], k3, fun i hi => ?_⟩
    obtain rfl := lt_one (b1 ▸ hi)
    rw [RCA0.add_zero, k4]

theorem add_nil {a b c : 𝔐.N} (e : len b = 0) : AddR L a b c ↔ c = a := ⟨fun h => h.elim And.right fun h => absurd e h.1, fun h => .inl ⟨e, h⟩⟩

theorem nil_add {a b c : 𝔐.N} (e : len a = 0) (ha : IsSeq a) (hb : IsSeq b) (hc : IsSeq c) : AddR L a b c ↔ c = b := by
  by_cases z : len b = 0
  · rw [add_nil z, eq_nil ha e, eq_nil hb z]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, k, k0, k1, k2, k3, k4⟩)
    · exact absurd h z
    · obtain rfl : k = 0 := le_antisymm (e ▸ k1.1) zero_le
      rw [zero_add] at k2
      exact seq_ext hc hb k2 fun i hi => by have := k4 i (k2 ▸ hi); rwa [zero_add] at this
  · rintro rfl
    exact .inr ⟨z, 0, (lt_succ_le _ _).mpr zero_le, ⟨zero_le, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd (e ▸ hi) (not_lt_zero i)⟩, (zero_add _).symm, fun i hi => absurd hi (not_lt_zero i), fun i _ => by rw [zero_add]⟩

/-- **The sum by the last entry of the second part.** -/
theorem add_snoc {a b b' f c : 𝔐.N} (h : SnocR b b' f) (ne : len b' ≠ 0) (hc : c ∈ Pw D L) : AddR L a b c ↔ ∃ c', c' ∈ Pw D L ∧ SnocR c c' f ∧ AddR L a b' c' := by
  have b0 : 0 < len b' := pos_iff_ne_zero.mpr ne
  have e0 : ent b' 0 = ent b 0 := h.2.1 0 b0
  constructor
  · rintro (⟨z, -⟩ | ⟨-, k, k0, k1, k2, k3, k4⟩)
    · exact absurd z h.ne
    have cl : len c = k + len b' + 1 := by rw [k2, h.1]; ring
    obtain ⟨c', t, hc', s⟩ := snoc_ex hc (by rw [cl]; exact succ_ne_zero _)
    have el : len c' = k + len b' := succ_inj _ _ (s.1.symm.trans cl)
    have ft : t = f := by rw [← s.2.2, el, k4 _ (h.1 ▸ lt_succ_self _), h.2.2]
    subst ft
    refine ⟨c', hc', s, .inr ⟨ne, k, k0, by rw [e0]; exact k1, el, fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [s.2.1 i (by rw [el]; exact hi.trans_le le_self_add)]; exact k3 i hi
    · rw [s.2.1 _ (by rw [el]; exact add_lt_add_right hi k), h.2.1 i hi]; exact k4 i (by rw [h.1]; exact hi.trans (lt_succ_self _))
  · rintro ⟨c', -, s, ⟨z, -⟩ | ⟨-, k, k0, k1, k2, k3, k4⟩⟩
    · exact absurd z ne
    refine .inr ⟨h.ne, k, k0, by rw [← e0]; exact k1, by rw [s.1, k2, h.1]; ring, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← s.2.1 i (by rw [k2]; exact hi.trans_le le_self_add)]; exact k3 i hi
    · rcases (lt_succ _ _).mp (h.1 ▸ hi) with q | rfl
      · rw [← s.2.1 _ (by rw [k2]; exact add_lt_add_right q k), ← h.2.1 i q]; exact k4 i q
      · rw [h.2.2, ← k2, s.2.2]
end

/-! ### Last cuts and last factorings of names -/

/-- (a, b) is the last cut of p. -/
def LastR (p a b : 𝔐.N) : Prop := len b = 1 ∧ SnocR p a (ent b 0)
/-- p is x·(mark number j), and this is its last factoring. -/
def FacR (p x j : 𝔐.N) : Prop := len p = 1 ∧ (len x = 1 ∧ (fst (ent x 0) = fst (ent p 0) ∧ SnocR (snd (ent p 0)) (snd (ent x 0)) j))

theorem sig_lastR {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => LastR (a v) (b v) (c v) := by
  refine Sig0.app3 (P := LastR) ?_ ha hb hc; unfold LastR; bdd [sig_snocR, Fn0.len, Fn0.ent]
theorem sig_facR {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => FacR (a v) (b v) (c v) := by
  refine Sig0.app3 (P := FacR) ?_ ha hb hc; unfold FacR; bdd [sig_snocR, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]

section
variable {D L : Set 𝔐.N} (l : Lin D L) {p a b q c d x y j k : 𝔐.N}

theorem nm_term (hp : p ∈ NmD D L) (e : len p = 1) : ent p 0 ∈ TD D := hp.2.1 0 (e ▸ zero_lt_one')
theorem nm_exp (hp : p ∈ NmD D L) (e : len p = 1) : snd (ent p 0) ∈ Pw Set.univ (NLt 𝔐) := (nm_term hp e).2.2
/-- A name with one term is given by the parts of the term. -/
theorem nm_one (hp : p ∈ NmD D L) (hq : q ∈ NmD D L) (e : len p = 1) (e' : len q = 1) (h1 : fst (ent p 0) = fst (ent q 0)) (h2 : snd (ent p 0) = snd (ent q 0)) : p = q :=
  seq_ext hp.1 hq.1 (e.trans e'.symm) fun i hi => by obtain rfl := lt_one (e ▸ hi); rw [(nm_term hp e).1, (nm_term hq e').1, h1, h2]
theorem one_mk {t : 𝔐.N} (ht : t ∈ TD D) : ∃ z, z ∈ NmD D L ∧ len z = 1 ∧ ent z 0 = t := by
  obtain ⟨z, h1, h2, h3⟩ := one_term t
  exact ⟨z, ⟨h1, fun i hi => by obtain rfl := lt_one (h2 ▸ hi); exact h3 ▸ ht, fun i hi j hj => by obtain rfl := lt_one (h2 ▸ hi); exact absurd hj (not_lt_zero j)⟩, h2, h3⟩

theorem LastR.uniq (h : LastR p a b) (k : LastR p c d) (ha : IsSeq a) (hb : IsSeq b) (hc : IsSeq c) (hd : IsSeq d) : a = c ∧ b = d := by
  obtain ⟨e1, e2⟩ := h.2.uniq k.2 ha hc
  exact ⟨e1, seq_ext hb hd (h.1.trans k.1.symm) fun i hi => by obtain rfl := lt_one (h.1 ▸ hi); exact e2⟩
theorem LastR.left (h : LastR p a b) : Less (NmL L) a p := lexL.mpr h.2.lex
theorem lastR_self (e : len p = 1) (z : len a = 0) : LastR p a p := ⟨e, by rw [e, z, zero_add], fun i hi => absurd (z ▸ hi) (not_lt_zero i), by rw [z]⟩
theorem LastR.nil (h : LastR p a b) (z : len a = 0) (hp : IsSeq p) (hb : IsSeq b) : p = b :=
  seq_ext hp hb (by rw [h.2.1, z, zero_add, h.1]) fun i hi => by
    obtain rfl := lt_one (by rw [h.2.1, z, zero_add] at hi; exact hi)
    have := h.2.2.2; rwa [z] at this

include l
theorem LastR.right (h : LastR p a b) (hp : p ∈ NmD D L) : ¬ Less (NmL L) p b := fun z => snoc_right (td_lin l) h.2 hp h.1 rfl (lexL.mp z)
theorem LastR.step (h : LastR p a b) (k : LastR a c d) (hp : p ∈ NmD D L) : ¬ Less (NmL L) d b := fun z => by
  have := (lexS_one k.1 h.1).mp (lexL.mp z)
  have i : len c < len a := k.2.1 ▸ lt_succ_self _
  rw [← k.2.2.2] at this; exact h.2.ge hp i this
theorem LastR.lt (h : LastR p a b) (k : LastR q c d) (ha : a ∈ NmD D L) (lt : Less (NmL L) a c) (l2 : Less (NmL L) c p) : Less (NmL L) q p :=
  lexL.mpr (snoc_lt h.2 k.2 (fun i hi => (td_lin l).irr _ (ha.2.1 i hi)) (lexL.mp lt) (lexL.mp l2))
theorem LastR.same (h : LastR p a b) (k : LastR q a d) (ha : a ∈ NmD D L) : Less (NmL L) p q ↔ Less (NmL L) b d :=
  lexL.trans ((snoc_same h.2 k.2 fun i hi => (td_lin l).irr _ (ha.2.1 i hi)).trans ((lexS_one h.1 k.1).symm.trans lexL.symm))

/-- s2: a summand smaller than the next one disappears. -/
theorem add_absorb (h : LastR a c d) (b1 : len b = 1) (lt : Less (NmL L) d b) : AddR (TL L) a b p ↔ AddR (TL L) c b p := by
  rw [add_one b1, add_one b1]; exact put_absorb h.2 ((lexS_one h.1 b1).mp (lexL.mp lt))
/-- s3: a summand not larger than the last one is added at the end. -/
theorem add_glue (h : LastR a c d) (ha : a ∈ NmD D L) (hb : b ∈ NmD D L) (b1 : len b = 1) (le : ¬ Less (NmL L) d b) : AddR (TL L) a b p ↔ LastR p a b := by
  rw [add_one b1, put_glue (h.2.all (td_lin l) ha (nm_term hb b1) fun z => le (lexL.mpr ((lexS_one h.1 b1).mpr z)))]
  exact ⟨fun k => ⟨b1, k⟩, And.right⟩
omit l in
theorem LastR.add (h : LastR p a b) (hp : p ∈ NmD D L) : AddR (TL L) a b p := (add_one h.1).mpr ((put_glue fun _ hi => h.2.ge hp hi).mpr h.2)
omit l in
/-- s4. -/
theorem add_last (h : LastR b c d) (ne : len c ≠ 0) (hp : p ∈ NmD D L) : AddR (TL L) a b p ↔ ∃ c', c' ∈ NmD D L ∧ LastR p c' d ∧ AddR (TL L) a c c' :=
  (add_snoc h.2 ne hp).trans (exists_congr fun _ => and_congr_right fun _ => ⟨fun k => ⟨⟨h.1, k.1⟩, k.2⟩, fun k => ⟨k.1.2, k.2⟩⟩)
/-- A sum with one term has this term as last term; its beginning is not after a. -/
theorem add_cut (h : AddR (TL L) a b p) (b1 : len b = 1) (k : LastR p c d) (ha : a ∈ NmD D L) (hb : IsSeq b) (hd : IsSeq d) : d = b ∧ ¬ Less (NmL L) a c := by
  obtain ⟨e1, e2, e3⟩ := put_last ((add_one b1).mp h) k.2
  refine ⟨seq_ext hd hb (k.1.trans b1.symm) fun i hi => by obtain rfl := lt_one (k.1 ▸ hi); exact e1, fun z => ?_⟩
  obtain ⟨i, i1, i2, -, i4⟩ := lexL.mp z
  rcases i4 with q | ⟨q1, q2⟩
  · exact not_lt.mpr e2 (q ▸ i1)
  · rw [e3 i i1] at q2; exact (td_lin l).irr _ (ha.2.1 i q1) q2

/-! ### Products -/

omit l in
theorem FacR.uniq (h : FacR p x j) (k : FacR p y a) (hx : x ∈ NmD D L) (hy : y ∈ NmD D L) : x = y ∧ j = a := by
  obtain ⟨e1, e2⟩ := h.2.2.2.uniq k.2.2.2 (nm_exp hx h.2.1).1 (nm_exp hy k.2.1).1
  exact ⟨nm_one hx hy h.2.1 k.2.1 (h.2.2.1.trans k.2.2.1.symm) e1, e2⟩
omit l in
theorem one_lt {p q : 𝔐.N} (e : len p = 1) (e' : len q = 1) : Less (NmL L) p q ↔ TLt L (ent p 0) (ent q 0) := lexL.trans ((lexS_one e e').trans tl_iff)
omit l in
theorem FacR.left (h : FacR p x j) : Less (NmL L) x p := (one_lt h.2.1 h.1).mpr (.inr ⟨h.2.2.1, lexL.mpr h.2.2.2.lex⟩)
omit l in
theorem FacR.right (h : FacR p x j) (hp : p ∈ NmD D L) (k : Mrk j y) : ¬ Less (NmL L) p y := fun z => by
  rcases (one_lt h.1 k.1).mp z with z | ⟨-, z⟩
  · rw [k.2.1] at z; exact olt_zero _ z
  · exact snoc_right nlt_lin h.2.2.2 (nm_exp hp h.1) k.2.2.1 k.2.2.2 (lexL.mp z)
omit l in
theorem FacR.step (h : FacR p x j) (k : FacR x y a) (hp : p ∈ NmD D L) : j ≤ a := not_lt.mp fun z => by
  have i : len (snd (ent y 0)) < len (snd (ent x 0)) := k.2.2.2.1 ▸ lt_succ_self _
  exact h.2.2.2.ge (nm_exp hp h.1) i (by rw [k.2.2.2.2.2]; exact nlt.mpr z)
omit l in
theorem nlt_irr (s : 𝔐.N) (i : 𝔐.N) : ¬ Less (NLt 𝔐) (ent s i) (ent s i) := fun z => RCA0.irrefl _ (nlt.mp z)
/-- **The order of products with different first factors.** -/
theorem FacR.lt (h : FacR p x j) (k : FacR q y a) (hx : x ∈ NmD D L) (hy : y ∈ NmD D L) (lt : Less (NmL L) x y) (l2 : Less (NmL L) y p) : Less (NmL L) q p := by
  have T := td_lin l
  rcases (one_lt h.2.1 k.2.1).mp lt with z | ⟨z1, z2⟩
  · -- different seeds
    have l2' : Less (NmL L) p y := (one_lt h.1 k.2.1).mpr (.inl (h.2.2.1 ▸ z))
    have hp : p ∈ NmD D L ∨ True := .inr trivial
    rcases (one_lt k.2.1 h.1).mp l2 with w | ⟨w, -⟩
    · rw [← h.2.2.1] at w
      exact absurd (tl_iff.mpr (.inl w)) (T.asymm (nm_term hx h.2.1) (nm_term hy k.2.1) (tl_iff.mpr (.inl z)))
    · rw [w, ← h.2.2.1] at z
      exact absurd (tl_iff.mpr (.inl z)) (T.irr _ (nm_term hx h.2.1))
  · rcases (one_lt k.2.1 h.1).mp l2 with w | ⟨-, w⟩
    · rw [← h.2.2.1, z1] at w; exact absurd (tl_iff.mpr (.inl w)) (T.irr _ (nm_term hy k.2.1))
    · refine (one_lt k.1 h.1).mpr (.inr ⟨by rw [← k.2.2.1, ← z1, h.2.2.1], lexL.mpr ?_⟩)
      exact snoc_lt h.2.2.2 k.2.2.2 (fun i _ => nlt_irr _ i) (lexL.mp z2) (lexL.mp w)
theorem FacR.same (h : FacR p x j) (k : FacR q x a) (hx : x ∈ NmD D L) : Less (NmL L) p q ↔ j < a := by
  refine (one_lt h.1 k.1).trans (Iff.trans ?_ ((snoc_same h.2.2.2 k.2.2.2 fun i _ => nlt_irr _ i).trans nlt))
  unfold TLt
  rw [← h.2.2.1, ← k.2.2.1, lexL]
  exact ⟨fun z => z.elim (fun z => absurd (tl_iff.mpr (.inl z)) ((td_lin l).irr _ (nm_term hx h.2.1))) And.right, fun z => .inr ⟨rfl, z⟩⟩
omit l in
/-- A product and a closed point. -/
theorem FacR.closed (h : FacR p x j) (e : len q = 1) (z : len (snd (ent q 0)) = 0) : Less (NmL L) p q ↔ Less (NmL L) x q := by
  rw [one_lt h.1 e, one_lt h.2.1 e]
  unfold TLt
  rw [h.2.2.1, lexL, lexL]
  exact or_congr_right (iff_of_false (fun k => lexS_nil z k.2) fun k => lexS_nil z k.2)

omit l in
theorem times_iff (hm : Mrk j d) : TimesR x d p ↔ MulR j x p := ⟨fun ⟨_, _, h, k⟩ => hm.uniq h ▸ k, fun h => ⟨j, hm.lt, hm, h⟩⟩
omit l in
/-- t0. -/
theorem times_nil (hm : Mrk j d) (e : len x = 0) : TimesR x d p ↔ len p = 0 := (times_iff hm).trans ⟨fun h => h.elim And.right fun h => absurd e h.1, fun h => .inl ⟨e, h⟩⟩
omit l in
/-- t1: only the first term counts. -/
theorem times_head (hm : Mrk j d) (h : LastR x a b) (ne : len a ≠ 0) : TimesR x d p ↔ TimesR a d p := by
  rw [times_iff hm, times_iff hm]
  unfold MulR
  rw [← h.2.2.1 0 (pos_iff_ne_zero.mpr ne)]
  simp only [h.2.ne, ne, false_and, not_false_eq_true, true_and, false_or]
omit l in
theorem mul_one_iff (e : len x = 1) : MulR j x p ↔ len p = 1 ∧ (fst (ent p 0) = fst (ent x 0) ∧ PutR (NLt 𝔐) (snd (ent x 0)) j (snd (ent p 0))) := by
  have : len x ≠ 0 := by rw [e]; exact zero_lt_one'.ne'
  unfold MulR
  simp only [this, false_and, not_false_eq_true, true_and, false_or]
omit l in
theorem facR_iff (e : len x = 1) : FacR p x j ↔ len p = 1 ∧ (fst (ent p 0) = fst (ent x 0) ∧ SnocR (snd (ent p 0)) (snd (ent x 0)) j) :=
  ⟨fun h => ⟨h.1, h.2.2.1.symm, h.2.2.2⟩, fun h => ⟨h.1, e, h.2.1.symm, h.2.2⟩⟩
omit l in
/-- t2. -/
theorem times_closed (hm : Mrk j d) (e : len x = 1) (z : len (snd (ent x 0)) = 0) : TimesR x d p ↔ FacR p x j := by
  rw [times_iff hm, mul_one_iff e, facR_iff e, put_nil z]
omit l in
/-- t3. -/
theorem times_absorb (hm : Mrk j d) (h : FacR x y a) (lt : a < j) : TimesR x d p ↔ TimesR y d p := by
  rw [times_iff hm, times_iff hm, mul_one_iff h.1, mul_one_iff h.2.1, h.2.2.1, put_absorb h.2.2.2 (nlt.mpr lt)]
omit l in
/-- t4. -/
theorem times_glue (hm : Mrk j d) (h : FacR x y a) (hx : x ∈ NmD D L) (le : j ≤ a) : TimesR x d p ↔ FacR p x j := by
  rw [times_iff hm, mul_one_iff h.1, facR_iff h.1, put_glue (h.2.2.2.all nlt_lin (nm_exp hx h.1) trivial fun z => not_lt.mpr le (nlt.mp z))]
omit l in
theorem FacR.times (h : FacR p x j) (hp : p ∈ NmD D L) (hm : Mrk j d) : TimesR x d p := by
  rw [times_iff hm, mul_one_iff h.2.1, put_glue fun i hi => h.2.2.2.ge (nm_exp hp h.1) hi]
  exact ⟨h.1, h.2.2.1.symm, h.2.2.2⟩
/-- A product with one term has the mark as last factor; the rest is not after x. -/
theorem times_cut (h : TimesR x d p) (hm : Mrk j d) (p1 : len p = 1) (k : FacR p y a) (hx : x ∈ NmD D L) : a = j ∧ ¬ Less (NmL L) x y := by
  rcases (times_iff hm).mp h with ⟨-, z⟩ | ⟨ne, -, h2, h3⟩
  · exact absurd (z.symm.trans p1) zero_lt_one'.ne
  obtain ⟨e1, e2, e3⟩ := put_last h3 k.2.2.2
  refine ⟨e1, fun z => one_le k.2.1 ne (fun w => ?_) (lexL.mp z)⟩
  have t0 := hx.2.1 0 (pos_iff_ne_zero.mpr ne)
  rcases tl_iff.mp w with w | ⟨-, w⟩
  · rw [k.2.2.1, h2] at w; exact (td_lin l).irr _ t0 (tl_iff.mpr (.inl w))
  · obtain ⟨i, i1, i2, -, i4⟩ := lexL.mp w
    rcases i4 with q | ⟨-, q⟩
    · exact not_lt.mpr e2 (q ▸ i1)
    · rw [e3 i i1] at q; exact nlt_irr _ _ q
omit l in
/-- Marks are the products of 1. -/
theorem mrk_fac (h : One x) : FacR p x j ↔ Mrk j p ∧ len (snd (ent p 0)) = 1 := by
  constructor
  · intro k
    have e : len (snd (ent p 0)) = 1 := by rw [k.2.2.2.1, h.2.2, zero_add]
    refine ⟨⟨k.1, k.2.2.1.symm.trans h.2.1, e, ?_⟩, e⟩
    have := k.2.2.2.2.2; rwa [h.2.2] at this
  · rintro ⟨k, -⟩
    exact ⟨k.1, h.1, h.2.1.trans k.2.1.symm, by rw [k.2.2.1, h.2.2, zero_add], fun i hi => absurd (h.2.2 ▸ hi) (not_lt_zero i), by rw [h.2.2]; exact k.2.2.2⟩
end

end LogicUnity.CrossRepo.WeakBase
