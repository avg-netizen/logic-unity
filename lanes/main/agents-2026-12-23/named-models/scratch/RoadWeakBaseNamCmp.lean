import RoadWeakBaseNamMul

/-!
# WEAK BASE: one function that compares the least copies for ξ ↦ β + ξ gives IΣ⁰₂

* `CmpB 𝔐`: for every well-order X of the model and every β there is one set of the model that decides, for closed tuples y, y′ with least copies c, c′ and places p, q, whether c p < c′ q.
* `ISig2 𝔐`: induction for Σ⁰₂ formulas.
* **`isig_of_cmp`**: `CmpB 𝔐 → ISig2 𝔐`.

The proof. X is a sum of blocks: block 2t lists the stages at which the approximation to "∃ y ∀ z, R t y z" gets worse; it is infinite iff this formula fails for t. Block 2t + 1 is one point b t, and β is the sum of the ω^(b t).
The least copy of a chain of k + 1 steps below β shows the element number k of X. The names ω^(b t) are fixed in every copy of one closed tuple. So the comparing set decides whether the element number k lies below b t.
"Infinitely many elements lie below b t" is then Π⁰₁ in this set, and there is a least such t. This is the least t for which the formula fails.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- **One set of the model compares the least copies of all patterns**, for every well-order and every β. -/
def CmpB : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∃ F, F ∈ 𝔐.sets ∧ ∀ y y', ClosedB D L B y → ClosedB D L B y' → ∀ c c', LeastB D L B y c → LeastB D L B y' c' →
  ∀ p, p < len y → ∀ q, q < len y' → (pair (pair y p) (pair y' q) ∈ F ↔ LexS L (ent c p) (ent c' q))
variable (𝔐) in
/-- **IΣ⁰₂**: induction for the formulas ∃ y ∀ z, R x y z, with sets of the model as parameters. -/
def ISig2 : Prop := ∀ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) → (∃ y, ∀ z, R 0 y z) → (∀ x, (∃ y, ∀ z, R x y z) → ∃ y, ∀ z, R (x + 1) y z) → ∀ x, ∃ y, ∀ z, R x y z

/-- Course-of-values induction for Σ⁰₁. -/
theorem sig_strong {P : 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (s : ∀ x, (∀ y, y < x → P y) → P x) (x : 𝔐.N) : P x := by
  obtain ⟨T, hT, e⟩ := h.mat1
  have key : ∀ x, ∃ b, ∀ y, y < x → ∃ c, c < b ∧ T c y := by
    refine induction _ (Sig1.mk (R := fun v b => ∀ y, y < v 0 → ∃ c, c < b ∧ T c y) (by bdd [hT.app2])) ⟨0, fun y hy => absurd hy (not_lt_zero y)⟩ ?_
    rintro x ⟨b, hb⟩
    obtain ⟨c, hc⟩ := (e x).mp (s x fun y hy => (e y).mpr (by obtain ⟨c, -, h⟩ := hb y hy; exact ⟨c, h⟩))
    refine ⟨b + (c + 1), fun y hy => ?_⟩
    rcases (lt_succ _ _).mp hy with q | rfl
    · obtain ⟨c', h1, h2⟩ := hb y q; exact ⟨c', h1.trans_le le_self_add, h2⟩
    · exact ⟨c, (lt_succ_self c).trans_le le_add_self, hc⟩
  obtain ⟨b, hb⟩ := key (x + 1)
  obtain ⟨c, -, h⟩ := hb x (lt_succ_self x)
  exact (e x).mpr ⟨c, h⟩

/-! ### Chains below β -/

/-- y lists the beginnings of one strictly decreasing name with k + 1 terms below t. -/
def ChainY (D L : Set 𝔐.N) (t k y : 𝔐.N) : Prop := IsSeq y ∧ (len y = k + 1 + 1 ∧ ∀ p, p < k + 1 + 1 → IsSeq (ent y p) ∧ (len (ent y p) = p ∧ ∀ i, i < p → (ent (ent y p) i = ent (ent y (k + 1)) i ∧ (ent (ent y p) i ∈ D ∧ (Less L (ent (ent y p) i) t ∧ ∀ j, j < i → Less L (ent (ent y p) i) (ent (ent y p) j))))))

theorem chainY_sig {D L : Set 𝔐.N} (l : Lin D L) (t : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ChainY D L t (v 0) (v 1) := by
  unfold ChainY; bdd [Fn0.memF l.dom, Fn0.less l.graph, Fn0.isSeq, Fn0.len, Fn0.ent]

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B t k y : 𝔐.N}

/-- A decreasing sequence below t gives a chain. -/
theorem chain_mk {s : 𝔐.N} (h : ∀ i, i < k + 1 → ent s i ∈ D ∧ Less L (ent s i) t ∧ ∀ j, j < i → Less L (ent s i) (ent s j)) : ∃ y, ChainY D L t k y ∧ ∀ i, i < k + 1 → ent (ent y (k + 1)) i = ent s i := by
  obtain ⟨y, y1, y2, y3⟩ := exists_seq (R := fun p z => IsSeq z ∧ (len z = p ∧ ∀ i, i < p → ent z i = ent s i)) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (k + 1 + 1) fun p _ => seq_fn (g := fun i => ent s i) (.ent (.const s) (.var 0)) p
  have top := y3 (k + 1) (lt_succ_self _)
  refine ⟨y, ⟨y1, y2, fun p hp => ⟨(y3 p hp).1, (y3 p hp).2.1, fun i hi => ?_⟩⟩, top.2.2⟩
  have ik : i < k + 1 := hi.trans_le ((lt_succ_le _ _).mp hp)
  have v (j : 𝔐.N) (hj : j < p) := (y3 p hp).2.2 j hj
  refine ⟨(v i hi).trans (top.2.2 i ik).symm, v i hi ▸ (h i ik).1, v i hi ▸ (h i ik).2.1, fun j hj => ?_⟩
  rw [v i hi, v j (hj.trans hi)]; exact (h i ik).2.2 j hj

variable (h : ChainY D L t k y)
include l h

theorem ChainY.pw {p : 𝔐.N} (hp : p < k + 1 + 1) : ent y p ∈ Pw D L := by
  obtain ⟨h1, h2, h3⟩ := h.2.2 p hp
  exact ⟨h1, fun i hi => (h3 i (h2 ▸ hi)).2.1, fun i hi j hj => l.asymm (h3 i (h2 ▸ hi)).2.1 (h3 j (hj.trans (h2 ▸ hi))).2.1 ((h3 i (h2 ▸ hi)).2.2.2 j hj)⟩

theorem ChainY.tup : Tup (Pw D L) (LexL L) (len y) y := by
  refine ⟨h.1, rfl, fun p hp => h.pw l (h.2.1 ▸ hp), fun p hp q hq => lexL.mpr ?_⟩
  have hp := h.2.1 ▸ hp
  have a := h.2.2 p hp; have b := h.2.2 q (hq.trans hp)
  exact ⟨q, a.2.1.symm ▸ hq, b.2.1.ge, fun i hi => (b.2.2 i hi).1.trans (a.2.2 i (hi.trans hq)).1.symm, .inl b.2.1.symm⟩

omit l in
theorem ChainY.below (b0 : len B ≠ 0) (bt : ent B 0 = t) {p : 𝔐.N} (hp : p < k + 1 + 1) : LexS L (ent y p) B := by
  obtain ⟨h1, h2, h3⟩ := h.2.2 p hp
  refine ⟨0, pos_iff_ne_zero.mpr b0, zero_le, fun i hi => absurd hi (not_lt_zero i), ?_⟩
  by_cases e : p = 0
  · exact .inl (h2.trans e).symm
  · have := pos_iff_ne_zero.mpr e
    exact .inr ⟨h2.symm ▸ this, bt ▸ (h3 0 this).2.2.1⟩

theorem ChainY.closed (hB : B ∈ Pw D L) (b0 : len B ≠ 0) (bt : ent B 0 = t) : ClosedB D L B y := by
  refine ⟨h.tup l, ⟨0, by rw [h.2.1]; exact pos_iff_ne_zero.mpr (succ_ne_zero _), (h.2.2 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))).2.1⟩, fun p _ q hq z hz s => ?_, fun z hz q hq s => ?_⟩
  · obtain ⟨j, j1, j2, j3⟩ := stop_pre s
    have hq := h.2.1 ▸ hq
    obtain ⟨a1, a2, a3⟩ := h.2.2 q hq
    have jq : j + 1 ≤ q := (succ_le _ _).mpr (a2 ▸ j1)
    have hj := jq.trans_lt hq
    obtain ⟨c1, c2, c3⟩ := h.2.2 (j + 1) hj
    exact ⟨j + 1, h.2.1.symm ▸ hj, seq_ext c1 hz.1 (c2.trans j2.symm) fun i hi => by have hi := c2 ▸ hi; rw [j3 i hi, (c3 i hi).1, (a3 i (hi.trans_le jq)).1]⟩
  · have hq := h.2.1 ▸ hq
    exact absurd (h.below b0 bt hq) ((val_iff l hB (h.pw l hq)).mp ⟨z, hz, s⟩)

/-- All chains with the same number of steps are copies of one pattern. -/
theorem ChainY.cop (hB : B ∈ Pw D L) (b0 : len B ≠ 0) (bt : ent B 0 = t) {y' : 𝔐.N} (h' : ChainY D L t k y') : CopF D L B y y' := by
  have e := h.2.1
  have ex {y : 𝔐.N} (h : ChainY D L t k y) {p i q j : 𝔐.N} (hp : p < k + 1 + 1) (hi : i < p) (hq : q < k + 1 + 1) (hj : j < q) : Less L (ent (ent y p) i) (ent (ent y q) j) ↔ j < i := by
    have T := h.2.2 (k + 1) (lt_succ_self _)
    have ik := hi.trans_le ((lt_succ_le _ _).mp hp); have jk := hj.trans_le ((lt_succ_le _ _).mp hq)
    rw [((h.2.2 p hp).2.2 i hi).1, ((h.2.2 q hq).2.2 j hj).1]
    constructor
    · intro a
      rcases lt_trichotomy j i with z | rfl | z
      · exact z
      · exact absurd a (l.irr _ (T.2.2 j jk).2.1)
      · exact absurd a (l.asymm (T.2.2 j jk).2.1 (T.2.2 i ik).2.1 ((T.2.2 j jk).2.2.2 i z))
    · exact (T.2.2 i ik).2.2.2 j
  have no {y : 𝔐.N} (h : ChainY D L t k y) {p q : 𝔐.N} (hp : p < k + 1 + 1) (hq : q < k + 1 + 1) : ¬ AddR L B (ent y p) (ent y q) := fun a => (val_iff l hB (h.pw l hq)).mp ⟨_, h.pw l hp, a⟩ (h.below b0 bt hq)
  refine ⟨⟨h'.1, h'.2.1.trans e.symm⟩, fun p hp => ?_, fun p hp i hi q hq j hj => ?_, fun p hp q hq => iff_of_false (no h (e ▸ hp) (e ▸ hq)) (no h' (e ▸ hp) (e ▸ hq)), fun q hq => iff_of_true (h.below b0 bt (e ▸ hq)) (h'.below b0 bt (e ▸ hq))⟩
  · obtain ⟨a1, a2, a3⟩ := h.2.2 p (e ▸ hp); obtain ⟨c1, c2, c3⟩ := h'.2.2 p (e ▸ hp)
    exact ⟨c1, c2.trans a2.symm, fun i hi => (c3 i (a2 ▸ hi)).2.1⟩
  · have hi := (h.2.2 p (e ▸ hp)).2.1 ▸ hi; have hj := (h.2.2 q (e ▸ hq)).2.1 ▸ hj
    exact (ex h (e ▸ hp) hi (e ▸ hq) hj).trans (ex h' (e ▸ hp) hi (e ▸ hq) hj).symm

/-- **The least copy of a chain shows the first elements of X.** -/
theorem ChainY.least (hB : B ∈ Pw D L) (b0 : len B ≠ 0) (bt : ent B 0 = t) {e y' : 𝔐.N} (he : LeastTup D L (k + 1) e) (h' : ChainY D L t k y') (ee : ∀ i, i < k + 1 → ∀ j, i + j = k → ent (ent y' (k + 1)) i = ent e j) : LeastB D L B y y' := by
  have hy := h.closed l hB b0 bt
  refine ⟨(h.cop l hB b0 bt h').cop l hy.tup hB, fun c' hc' p hp => ?_⟩
  have F := hc'.form l hB hy
  have P := F.PI l hy.tup
  have hp' := h.2.1 ▸ hp
  have top : k + 1 < len y := by rw [h.2.1]; exact lt_succ_self _
  have T := h.2.2 (k + 1) (lt_succ_self _)
  have C := (F.dom _ top).2.2
  have dec (i : 𝔐.N) (hi : i < k + 1) (j : 𝔐.N) (hj : j < i) : Less L (ent (ent c' (k + 1)) i) (ent (ent c' (k + 1)) j) :=
    (F.exp _ top i (T.2.1.symm ▸ hi) _ top j (T.2.1.symm ▸ hj.trans hi)).mp ((T.2.2 i hi).2.2.2 j hj)
  obtain ⟨r, r1, r2, r3⟩ := exists_seq (R := fun j x => ∃ i, i < k + 1 ∧ (i + j = k ∧ x = ent (ent c' (k + 1)) i)) (by bdd [Fn0.ent]) (k + 1) fun j hj => by
    obtain ⟨i, hi⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hj)
    exact ⟨_, i, (lt_succ_le _ _).mpr (hi ▸ le_add_self), by rw [hi, add_comm], rfl⟩
  have R : Tup D L (k + 1) r := by
    refine ⟨r1, r2, fun j hj => ?_, fun j hj j' hj' => ?_⟩
    · obtain ⟨i, hi, -, q⟩ := r3 j hj; rw [q]; exact C i (T.2.1.symm ▸ hi)
    · obtain ⟨i, hi, q1, q⟩ := r3 j hj; obtain ⟨i', hi', q1', q'⟩ := r3 j' (hj'.trans hj)
      rw [q, q']
      refine dec i' hi' i (not_le.mp fun z => ?_)
      have := add_lt_add_of_le_of_lt z hj'
      rw [q1, q1'] at this; exact RCA0.irrefl _ this
  obtain ⟨a1, a2, a3⟩ := h.2.2 p hp'; obtain ⟨c1, c2, c3⟩ := h'.2.2 p hp'
  refine lex_le ((F.dom p hp).2.1.trans (a2.trans c2.symm)) fun i hi => ?_
  have hi := c2 ▸ hi
  have ik := hi.trans_le ((lt_succ_le _ _).mp hp')
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp ik)
  have jk : j < k + 1 := (lt_succ_le _ _).mpr (hj ▸ le_add_self)
  obtain ⟨i', -, q1, q⟩ := r3 j jk
  obtain rfl : i' = i := add_right_cancel (q1.trans hj)
  have := he.2 r R j jk
  rw [q] at this
  rw [(c3 i' hi).1, ee i' ik j q1, ((P _ _ _ _ ⟨p, hp, i', a2.symm ▸ hi, rfl, rfl⟩ ⟨k + 1, top, i', T.2.1.symm ▸ ik, rfl, rfl⟩).2).mp (a3 i' hi).1]
  exact this
end

/-! ### The names ω^(b t) -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N}

/-- The beginnings of β and the powers ω^b with b an exponent of β. -/
def MemP (B z : 𝔐.N) : Prop := (len z ≤ len B ∧ ∀ i, i < len z → ent z i = ent B i) ∨ (len z = 1 ∧ ∃ k, k < len B ∧ ent z 0 = ent B k)

include l in
/-- **One closed tuple has only one copy and contains all the powers of ω in β.** -/
theorem marks_ex (hB : B ∈ Pw D L) : ∃ y, ClosedB D L B y ∧ LeastB D L B y y ∧ ∀ k, k < len B → ∃ p, p < len y ∧ (len (ent y p) = 1 ∧ ent (ent y p) 0 = ent B k) := by
  have o := pw_lin l
  have hL := l.graph
  have triv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => (fun _ : 𝔐.N => (0 : 𝔐.N) = 0) (v 0) := by bdd
  obtain ⟨b1, hb1⟩ := fam_bd (G := fun _ => (0 : 𝔐.N) = 0) (R := fun k z => IsSeq z ∧ (len z = k ∧ ∀ i, i < k → ent z i = ent B i)) triv (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (len B + 1)
    (fun k _ _ => by obtain ⟨z, h1, h2, h3⟩ := seq_fn (g := fun i => ent B i) (.ent (.const B) (.var 0)) k; exact ⟨z, h1, h2, h3⟩)
    (fun k z z' h h' => seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (h'.2.2 i (h.2.1 ▸ hi)).symm)
  obtain ⟨b2, hb2⟩ := fam_bd (G := fun _ => (0 : 𝔐.N) = 0) (R := fun j z => IsSeq z ∧ (len z = 1 ∧ ent z 0 = ent B j)) triv (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (len B)
    (fun j _ _ => one_term _)
    (fun j z z' h h' => seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); exact h.2.2.trans h'.2.2.symm)
  obtain ⟨y, y1, y2⟩ := sort_ex o (P := fun z => z ∈ Pw D L ∧ MemP B z) (by unfold MemP; bdd [Fn0.memF o.dom, Fn0.len, Fn0.ent]) (fun _ h => h.1) (b1 + b2)
  have mem {z : 𝔐.N} (hz : z ∈ Pw D L) (q : MemP B z) : ∃ p, p < len y ∧ ent y p = z := by
    refine (y2 z).mpr ⟨?_, hz, q⟩
    rcases q with ⟨q1, q2⟩ | ⟨q1, k, hk, q2⟩
    · exact (hb1 (len z) ((lt_succ_le _ _).mpr q1) rfl z ⟨hz.1, rfl, q2⟩).trans_le le_self_add
    · exact (hb2 k hk rfl z ⟨hz.1, q1, q2⟩).trans_le le_add_self
  have bw {p : 𝔐.N} (hp : p < len y) : ent y p ∈ Pw D L ∧ MemP B (ent y p) := ((y2 _).mp ⟨p, hp, rfl⟩).2
  have C : ClosedB D L B y := by
    refine ⟨y1, ?_, fun p hp q hq z hz s => ?_, fun z hz q hq s => ?_⟩
    · obtain ⟨p, hp, e⟩ := mem (z := 0) pw_nil (.inl ⟨len_zero.trans_le zero_le, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩)
      exact ⟨p, hp, by rw [e, len_zero]⟩
    · refine mem hz ?_
      obtain ⟨k, k1, k2, k3⟩ := stop_pre s
      rcases (bw hq).2 with ⟨q1, q2⟩ | ⟨q1, j, hj, q2⟩
      · exact .inl ⟨k2 ▸ ((succ_le _ _).mpr k1).trans q1, fun i hi => (k3 i (k2 ▸ hi)).trans (q2 i ((k2 ▸ hi).trans_le ((succ_le _ _).mpr k1)))⟩
      · obtain rfl := lt_one (q1 ▸ k1)
        exact .inr ⟨by rw [k2, zero_add], j, hj, by rw [k3 0 (lt_succ_self _)]; exact q2⟩
    · refine mem hz ?_
      by_cases z0 : len z = 0
      · exact .inl ⟨z0.trans_le zero_le, fun i hi => absurd (z0 ▸ hi) (not_lt_zero i)⟩
      obtain ⟨-, k, k2, k3, k4, k5, k6⟩ := s.resolve_left fun q => z0 q.1
      have e0 := k6 0 (pos_iff_ne_zero.mpr z0)
      rw [RCA0.add_zero] at e0
      have ky : k < len (ent y q) := by rw [k4]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr z0)
      rcases (bw hq).2 with ⟨q1, q2⟩ | ⟨q1, j, hj, q2⟩
      · have kb : k < len B := ky.trans_le q1
        have := k3.2.2 k kb le_rfl
        rw [← e0, q2 k ky] at this
        exact absurd this (l.irr _ (hB.2.1 k kb))
      · obtain rfl := lt_one (q1 ▸ ky)
        exact .inr ⟨by rw [← q1, k4, zero_add], j, hj, by rw [← e0]; exact q2⟩
  refine ⟨y, C, ⟨(copF_refl y1).cop l y1 hB, fun c' hc' p hp => ?_⟩, fun k hk => ?_⟩
  · -- all exponents stay
    have F := hc'.form l hB C
    have P := F.PI l y1
    obtain ⟨p0, hp0, z0⟩ := C.zero
    obtain ⟨pb, hpb, eb⟩ := mem (z := B) hB (.inl ⟨le_rfl, fun _ _ => rfl⟩)
    have cb : ent c' pb = B := (add_nil ((F.dom p0 hp0).2.1.trans z0)).mp ((F.map p0 hp0 pb hpb).mp (.inl ⟨z0, eb⟩))
    have fix {k v : 𝔐.N} (hk : k < len B) (h : ExpR y c' (ent B k) v) : v = ent B k :=
      ((P _ _ _ _ h ⟨pb, hpb, k, by rw [eb]; exact hk, by rw [eb], by rw [cb]⟩).2).mp rfl
    have : ent c' p = ent y p := by
      refine seq_ext (F.dom p hp).1 (bw hp).1.1 (F.dom p hp).2.1 fun i hi => ?_
      have hi := (F.dom p hp).2.1 ▸ hi
      have r : ExpR y c' (ent (ent y p) i) (ent (ent c' p) i) := ⟨p, hp, i, hi, rfl, rfl⟩
      rcases (bw hp).2 with ⟨q1, q2⟩ | ⟨q1, j, hj, q2⟩
      · rw [q2 i hi] at r ⊢; exact fix (hi.trans_le q1) r
      · obtain rfl := lt_one (q1 ▸ hi)
        rw [q2] at r ⊢; exact fix hj r
    rw [this]; exact fun q => o.irr _ (bw hp).1 (lexL.mpr q)
  · obtain ⟨z, h1, h2, h3⟩ := one_term (ent B k)
    obtain ⟨p, hp, e⟩ := mem (z := z) ⟨h1, fun i hi => by obtain rfl := lt_one (h2 ▸ hi); rw [h3]; exact hB.2.1 k hk, fun i hi j hj => by obtain rfl := lt_one (h2 ▸ hi); exact absurd hj (not_lt_zero j)⟩ (.inr ⟨h2, k, hk, h3⟩)
    exact ⟨p, hp, by rw [e]; exact ⟨h2, h3⟩⟩
end

/-! ### The proof -/

/-- The stage s is new for the number i: the approximation is larger than at all earlier stages. -/
def New (g : 𝔐.N → 𝔐.N → 𝔐.N) (i s : 𝔐.N) : Prop := ∀ u, u < s → g i u < g i s

/-- If the formula fails, there are new stages above every number. -/
theorem new_ex {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) {g : 𝔐.N → 𝔐.N → 𝔐.N} (G : Appr R g) {i : 𝔐.N} (h : ¬ ∃ y, ∀ z, R i y z) (b : 𝔐.N) : ∃ s, b < s ∧ New g i s := by
  push Not at h
  obtain ⟨u, hu⟩ := G.grow hR (i := i) (b := g i b + 1) fun y _ => h y
  obtain ⟨s, s1, s2⟩ := sig_least (P := fun s => g i b < g i s) (Sig0.sig1 (by bdd [G.sig])) ((succ_le _ _).mp hu)
  exact ⟨s, not_le.mp fun q => absurd s1 (not_lt.mpr (G.mono q)), fun u hu => (not_lt.mp (s2 u hu)).trans_lt s1⟩

/-- If the formula holds, the new stages are bounded. -/
theorem new_bd {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {g : 𝔐.N → 𝔐.N → 𝔐.N} (G : Appr R g) {i : 𝔐.N} (h : ∃ y, ∀ z, R i y z) : ∃ b, ∀ s, New g i s → s ≤ b := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (G.bound hy 0)
  obtain ⟨e, ⟨s, s1⟩, e2⟩ := sig_least (P := fun d => ∃ s, y = g i s + d) (Sig1.mk (R := fun v s => y = g i s + v 0) (by bdd [G.sig])) ⟨0, hd⟩
  refine ⟨s, fun s' n => not_lt.mp fun q => ?_⟩
  obtain ⟨d', hd'⟩ := le_iff_exists_add.mp (G.bound hy s')
  refine e2 d' ?_ ⟨s', hd'⟩
  by_contra c
  have := add_lt_add_of_lt_of_le (n s q) (not_lt.mp c)
  rw [← hd', ← s1] at this; exact RCA0.irrefl _ this

/-- **The comparing set gives IΣ⁰₂.** -/
theorem isig_of_cmp (H : CmpB 𝔐) : ISig2 𝔐 := by
  intro R hR h0 hs x
  by_contra hx
  obtain ⟨g, G⟩ := appr_ex hR
  -- the order: first the number of the block, then the stage
  obtain ⟨g0, G0⟩ := appr_ex (R := fun _ _ _ : 𝔐.N => (0 : 𝔐.N) = 0) (by bdd)
  have g00 (i u : 𝔐.N) : g0 i u = 0 := le_antisymm (G0.bound (fun _ => rfl) u) zero_le
  have w0 := ap_wo (a := (x + 1) + (x + 1)) G0 fun _ _ => ⟨0, fun _ => rfl⟩
  let D : Set 𝔐.N := {p | ApX ((x + 1) + (x + 1)) p ∧ ∀ i, i < fst p + 1 → (fst p = i + i + 1 → snd p = 0) ∧ (fst p = i + i → New g i (snd p))}
  let L := relSet (ApL g0)
  have hD : D ∈ 𝔐.sets := set0 (by unfold ApX New; bdd [G.sig, Fn0.fst, Fn0.snd])
  have w : WO D L := w0.sub hD fun x h => h.1
  have l := w.toLin
  have hL := l.graph
  have ltL {p q : 𝔐.N} : Less L p q ↔ fst p < fst q ∨ (fst p = fst q ∧ snd p < snd q) := by
    refine mem_relSet.trans (or_congr Iff.rfl (and_congr_right fun _ => ?_))
    rw [g00, g00]
    exact ⟨fun h => (h.resolve_left (RCA0.irrefl _)).2, fun h => .inr ⟨rfl, h⟩⟩
  have half {i j : 𝔐.N} (hj : j < (x + 1) + (x + 1)) (e : j = i + i ∨ j = i + i + 1) : i < x + 1 := by
    by_contra q
    have := add_le_add (not_lt.mp q) (not_lt.mp q)
    exact absurd hj (not_lt.mpr (this.trans (e.elim (fun e => e.ge) fun e => e ▸ (lt_succ_self _).le)))
  have mb {i : 𝔐.N} (hi : i < x + 1) : pair (i + i + 1) 0 ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact dbl_lt hi⟩, fun j _ => ⟨fun _ => snd_pair _ _, fun e => by rw [fst_pair] at e; exact absurd e.symm dbl_ne⟩⟩
  have mn {i s : 𝔐.N} (hi : i < x + 1) (hs : New g i s) : pair (i + i) s ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact (lt_succ_self _).trans (dbl_lt hi)⟩, fun j _ => ⟨fun e => by rw [fst_pair] at e; exact absurd e dbl_ne, fun e => by rw [fst_pair] at e; rw [snd_pair, ← dbl_inj e]; exact hs⟩⟩
  have odd {p i : 𝔐.N} (hp : p ∈ D) (e : fst p = i + i + 1) : snd p = 0 := (hp.2 i (by rw [e]; exact (lt_succ_le _ _).mpr (le_self_add.trans (lt_succ_self _).le))).1 e
  have evn {p i : 𝔐.N} (hp : p ∈ D) (e : fst p = i + i) : New g i (snd p) := (hp.2 i (by rw [e]; exact (lt_succ_le _ _).mpr le_self_add)).2 e
  have ltb {p i : 𝔐.N} (h : Less L p (pair (i + i + 1) 0)) : fst p < i + i + 1 := by
    rcases ltL.mp h with q | ⟨-, q⟩
    · rwa [fst_pair] at q
    · rw [snd_pair] at q; exact absurd q (not_lt_zero _)
  -- the number β
  obtain ⟨B, B1, B2, B3⟩ := exists_seq (R := fun k p => ∃ c, c < x + 1 ∧ (k + c = x ∧ p = pair (c + c + 1) 0)) (by bdd) (x + 1) fun k hk => by
    obtain ⟨c, hc⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hk)
    exact ⟨_, c, by rw [hc]; exact (lt_succ_le _ _).mpr le_add_self, hc.symm, rfl⟩
  have hB : B ∈ Pw D L := by
    refine ⟨B1, fun i hi => ?_, fun i hi j hj z => ?_⟩
    · obtain ⟨c, hc, -, e⟩ := B3 i (B2 ▸ hi); rw [e]; exact mb hc
    · obtain ⟨c, hc, e1, e⟩ := B3 i (B2 ▸ hi)
      obtain ⟨c', hc', e1', e'⟩ := B3 j (hj.trans (B2 ▸ hi))
      rw [e, e'] at z
      have := ltb z
      rw [fst_pair] at this
      have q : c < c' := by
        by_contra q
        have := add_lt_add_of_lt_of_le hj (not_lt.mp q)
        rw [e1, e1'] at this; exact RCA0.irrefl _ this
      exact absurd ((dbl_lt q).trans (lt_succ_self _)) (not_lt.mpr ((lt_succ_le _ _).mp (this.trans (lt_succ_self _))))
  have Bat {i : 𝔐.N} (hi : i < x + 1) : ∃ k, k < len B ∧ ent B k = pair (i + i + 1) 0 := by
    obtain ⟨k, hk⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hi)
    have ka : k < x + 1 := (lt_succ_le _ _).mpr (hk ▸ le_add_self)
    obtain ⟨c, -, e1, e⟩ := B3 k ka
    obtain rfl : c = i := add_left_cancel (a := k) (e1.trans (hk.trans (add_comm _ _)))
    exact ⟨k, B2.symm ▸ ka, e⟩
  have b0 : len B ≠ 0 := by rw [B2]; exact succ_ne_zero _
  have bt : ent B 0 = pair (x + x + 1) 0 := by
    obtain ⟨c, -, e1, e⟩ := B3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))
    rw [zero_add] at e1; rw [e, e1]
  obtain ⟨F, hF, cmp⟩ := H D L w B hB
  obtain ⟨y', C', M', at'⟩ := marks_ex l hB
  -- tuples in one infinite block
  have tup {t : 𝔐.N} (ht : t < x + 1) (inf : ¬ ∃ y, ∀ z, R t y z) : ∀ k, ∃ e, Tup D L k e ∧ ∀ i, i < k → fst (ent e i) = t + t := by
    refine induction _ (Sig1.mk (R := fun v e => Tup D L (v 0) e ∧ ∀ i, i < v 0 → fst (ent e i) = t + t) (by bdd [Fn0.tup l, Fn0.fst, Fn0.ent])) ⟨0, ⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩, fun i hi => absurd hi (not_lt_zero i)⟩ ?_
    rintro k ⟨e, T, he⟩
    obtain ⟨s, s1, s2⟩ := new_ex hR G inf e
    obtain ⟨e', c1, c2, c3⟩ := exists_seq (R := fun i p => (i < k ∧ p = ent e i) ∨ (i = k ∧ p = pair (t + t) s)) (by bdd [Fn0.ent]) (k + 1) fun i hi => by
      rcases (lt_succ _ _).mp hi with q | q
      exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
    have v1 {i : 𝔐.N} (hi : i < k) : ent e' i = ent e i := ((c3 i (hi.trans (lt_succ_self k))).resolve_right fun q => hi.ne q.1).2
    have v2 : ent e' k = pair (t + t) s := ((c3 k (lt_succ_self k)).resolve_left fun q => RCA0.irrefl _ q.1).2
    refine ⟨e', ⟨c1, c2, fun i hi => ?_, fun i hi j hj => ?_⟩, fun i hi => ?_⟩ <;> rcases (lt_succ _ _).mp hi with q | rfl
    · rw [v1 q]; exact T.dom i q
    · rw [v2]; exact mn ht s2
    · rw [v1 q, v1 (hj.trans q)]; exact T.inc i q j hj
    · rw [v1 hj, v2]; exact ltL.mpr (.inr ⟨by rw [fst_pair]; exact he j hj, by rw [snd_pair]; exact ((snd_le _).trans (ent_le _ _)).trans_lt s1⟩)
    · rw [v1 q]; exact he i q
    · rw [v2, fst_pair]
  have hx1 : x < x + 1 := lt_succ_self x
  -- the first k + 1 elements lie below b x
  have fst_ex (k : 𝔐.N) : ∃ e, LeastTup D L (k + 1) e := by obtain ⟨e, T, -⟩ := tup hx1 hx (k + 1); exact first_tuple w T
  have low {t : 𝔐.N} (ht : t < x + 1) (inf : ¬ ∃ y, ∀ z, R t y z) {k e : 𝔐.N} (he : LeastTup D L (k + 1) e) : Less L (ent e k) (pair (t + t + 1) 0) := by
    obtain ⟨e', T, h⟩ := tup ht inf (k + 1)
    have a : Less L (ent e' k) (pair (t + t + 1) 0) := ltL.mpr (.inl (by rw [h k (lt_succ_self k), fst_pair]; exact lt_succ_self _))
    have d := he.1.dom k (lt_succ_self k); have d' := T.dom k (lt_succ_self k)
    rcases l.tot _ _ d d' with q | q | q
    · exact l.tr _ _ _ d d' (mb ht) q a
    · exact q ▸ a
    · exact absurd q (he.2 e' T k (lt_succ_self k))
  -- a decreasing sequence from an increasing tuple
  have chain {k e : 𝔐.N} (T : Tup D L (k + 1) e) (top : Less L (ent e k) (pair (x + x + 1) 0)) : ∃ y, ChainY D L (pair (x + x + 1) 0) k y ∧ ∀ i, i < k + 1 → ∀ j, i + j = k → ent (ent y (k + 1)) i = ent e j := by
    obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i p => ∃ j, j < k + 1 ∧ (i + j = k ∧ p = ent e j)) (by bdd [Fn0.ent]) (k + 1) fun i hi => by
      obtain ⟨j, hj⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hi)
      exact ⟨_, j, (lt_succ_le _ _).mpr (hj ▸ le_add_self), hj.symm, rfl⟩
    obtain ⟨y, y1, y2⟩ := chain_mk (D := D) (L := L) (t := pair (x + x + 1) 0) (s := s) (k := k) fun i hi => by
      obtain ⟨j, hj, e1, e2⟩ := s3 i hi
      rw [e2]
      refine ⟨T.dom j hj, ?_, fun i' hi' => ?_⟩
      · rcases ((lt_succ_le _ _).mp hj).eq_or_lt with q | q
        · rw [q]; exact top
        · exact l.tr _ _ _ (T.dom j hj) (T.dom k (lt_succ_self k)) (mb hx1) (T.inc k (lt_succ_self k) j q) top
      · obtain ⟨j', hj', e1', e2'⟩ := s3 i' (hi'.trans hi)
        rw [e2']
        refine T.inc j' hj' j (not_le.mp fun q => ?_)
        have := add_lt_add_of_lt_of_le hi' q
        rw [e1, e1'] at this; exact RCA0.irrefl _ this
    refine ⟨y, y1, fun i hi j q => ?_⟩
    obtain ⟨j', -, e1, e2⟩ := s3 i hi
    rw [y2 i hi, e2, add_left_cancel (e1.trans q.symm)]
  -- the question to the comparing set
  let Q (t k y : 𝔐.N) : Prop := ChainY D L (pair (x + x + 1) 0) k y ∧ ∃ q, q < len y' ∧ ((len (ent y' q) = 1 ∧ ent (ent y' q) 0 = pair (t + t + 1) 0) ∧ ¬ pair (pair y 1) (pair y' q) ∈ F)
  have ask {t k e : 𝔐.N} (ht : t < x + 1) (he : LeastTup D L (k + 1) e) : (∃ y, Q t k y) ↔ ¬ Less L (ent e k) (pair (t + t + 1) 0) := by
    obtain ⟨y1, Y1, E1⟩ := chain he.1 (low hx1 hx he)
    have one {y q : 𝔐.N} (Y : ChainY D L (pair (x + x + 1) 0) k y) (hq : q < len y') (a1 : len (ent y' q) = 1) (a2 : ent (ent y' q) 0 = pair (t + t + 1) 0) : pair (pair y 1) (pair y' q) ∈ F ↔ Less L (ent e k) (pair (t + t + 1) 0) := by
      have h1 : (1 : 𝔐.N) < k + 1 + 1 := by have := add_lt_add_left (show (0 : 𝔐.N) < k + 1 from pos_iff_ne_zero.mpr (succ_ne_zero k)) 1; rwa [zero_add] at this
      have hk1 : (0 : 𝔐.N) < k + 1 := pos_iff_ne_zero.mpr (succ_ne_zero k)
      refine (cmp y y' (Y.closed l hB b0 bt) C' y1 y' (Y.least l hB b0 bt he Y1 E1) M' 1 (Y.2.1.symm ▸ h1) q hq).trans ?_
      obtain ⟨-, d2, d3⟩ := Y1.2.2 1 h1
      rw [lexS_one d2 a1, a2, (d3 0 zero_lt_one').1, E1 0 hk1 k (zero_add k)]
    constructor
    · rintro ⟨y, Y, q, hq, ⟨a1, a2⟩, a3⟩ z; exact a3 ((one Y hq a1 a2).mpr z)
    · intro z
      obtain ⟨j, hj, ej⟩ := Bat ht
      obtain ⟨q, hq, a1, a2⟩ := at' j hj
      have a2 := a2.trans ej
      exact ⟨y1, Y1, q, hq, ⟨a1, a2⟩, fun a => z ((one Y1 hq a1 a2).mp a)⟩
  let P (t : 𝔐.N) : Prop := ∃ k, ∃ y, Q t k y
  have hP : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0) := by
    refine (Sig1.mk (R := fun v p => Q (v 0) (fst p) (snd p)) ?_).of_iff fun v => ⟨fun ⟨k, y, h⟩ => ⟨pair k y, by rw [fst_pair, snd_pair]; exact h⟩, fun ⟨p, h⟩ => ⟨_, _, h⟩⟩
    simp only [Q]; bdd [(chainY_sig l _).app2, Fn0.memF hF, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]
  have npx : ¬ P x := by
    rintro ⟨k, h⟩
    obtain ⟨e, he⟩ := fst_ex k
    exact (ask hx1 he).mp h (low hx1 hx he)
  -- the least t with infinitely many elements below b t
  have least : ∃ t, t < x + 1 ∧ ¬ P t ∧ ∀ t', t' < t → P t' := by
    by_contra no
    push Not at no
    have : ∀ t, t < x + 1 → P t := sig_strong (P := fun t => t < x + 1 → P t) (by
      obtain ⟨T, hT, e⟩ := hP.mat1
      exact (Sig1.mk (R := fun v c => v 0 < x + 1 → T c (v 0)) (by bdd [hT.app2])).of_iff fun v => ⟨fun h => by
        by_cases q : v 0 < x + 1
        · obtain ⟨c, hc⟩ := (e _).mp (h q); exact ⟨c, fun _ => hc⟩
        · exact ⟨0, fun z => absurd z q⟩, fun ⟨c, hc⟩ q => (e _).mpr ⟨c, hc q⟩⟩) fun t ih ht => by
      by_contra q
      obtain ⟨t', h1, h2⟩ := no t ht q
      exact h2 (ih t' h1 (h1.trans ht))
    exact npx (this x hx1)
  obtain ⟨t, ht, np, before⟩ := least
  have all {k e : 𝔐.N} (he : LeastTup D L (k + 1) e) : Less L (ent e k) (pair (t + t + 1) 0) := by
    by_contra q; exact np ⟨k, (ask ht he).mpr q⟩
  -- for t the formula fails
  have fail (k₀ : 𝔐.N) (h : ∀ e, LeastTup D L (k₀ + 1) e → ∀ p, p ∈ D → Less L (ent e k₀) p → t + t ≤ fst p) : ¬ ∃ y, ∀ z, R t y z := by
    intro ψ
    obtain ⟨s, hs⟩ := new_bd G ψ
    obtain ⟨e, he⟩ := fst_ex (k₀ + 1 + (s + 1))
    obtain ⟨e₀, he₀⟩ := fst_ex k₀
    have kl : k₀ + 1 ≤ k₀ + 1 + (s + 1) := le_self_add
    -- the first part of e
    obtain ⟨r, r1, r2, r3⟩ := seq_fn (g := fun i => ent e i) (.ent (.const e) (.var 0)) (k₀ + 1)
    have T : Tup D L (k₀ + 1) r := ⟨r1, r2, fun i hi => r3 i hi ▸ he.1.dom i ((hi.trans_le kl).trans (lt_succ_self _)), fun i hi j hj => by
      rw [r3 i hi, r3 j (hj.trans hi)]; exact he.1.inc i ((hi.trans_le kl).trans (lt_succ_self _)) j hj⟩
    have a0 := he₀.2 r T k₀ (lt_succ_self _)
    rw [r3 k₀ (lt_succ_self _)] at a0
    have here (i : 𝔐.N) (hi : i ≤ s + 1) : fst (ent e (k₀ + 1 + i)) = t + t := by
      have hi' : k₀ + 1 + i < k₀ + 1 + (s + 1) + 1 := (lt_succ_le _ _).mpr (add_le_add_right hi _)
      have d := he.1.dom _ hi'
      have k0i : k₀ < k₀ + 1 + i := (lt_succ_self k₀).trans_le le_self_add
      have up : Less L (ent e₀ k₀) (ent e (k₀ + 1 + i)) := by
        have b := he.1.inc _ hi' k₀ k0i
        have d1 := he₀.1.dom k₀ (lt_succ_self _); have d2 := he.1.dom k₀ (k0i.trans hi')
        rcases l.tot _ _ d1 d2 with q | q | q
        · exact l.tr _ _ _ d1 d2 d q b
        · exact q ▸ b
        · exact absurd q a0
      refine le_antisymm ((lt_succ_le _ _).mp (ltb ?_)) (h e₀ he₀ _ d up)
      rcases ((lt_succ_le _ _).mp hi').eq_or_lt with q | q
      · rw [q]; exact all he
      · exact l.tr _ _ _ d (he.1.dom _ (lt_succ_self _)) (mb ht) (he.1.inc _ (lt_succ_self _) _ q) (all he)
    have grow : ∀ i, i ≤ s + 1 → i ≤ snd (ent e (k₀ + 1 + i)) := by
      refine indF (P := fun i => i ≤ s + 1 → i ≤ snd (ent e (k₀ + 1 + i))) (by bdd [Fn0.snd, Fn0.ent]) (fun _ => zero_le) fun i ih hi => ?_
      have hi0 : i ≤ s + 1 := (lt_succ_self i).le.trans hi
      have b := he.1.inc (k₀ + 1 + (i + 1)) ((lt_succ_le _ _).mpr (add_le_add_right hi _)) (k₀ + 1 + i) (add_lt_add_right (lt_succ_self i) _)
      rcases ltL.mp b with q | ⟨-, q⟩
      · rw [here i hi0, here _ hi] at q; exact absurd q (RCA0.irrefl _)
      · exact (succ_le _ _).mpr ((ih hi0).trans_lt q)
    have n := evn (he.1.dom _ (lt_succ_self _)) (here (s + 1) le_rfl)
    exact absurd ((lt_succ_self s).trans_le (grow (s + 1) le_rfl)) (not_lt.mpr (hs _ n))
  rcases zero_or_succ t with rfl | ⟨u, rfl⟩
  · exact fail 0 (fun _ _ _ _ _ => by rw [zero_add]; exact zero_le) h0
  · obtain ⟨k, hk⟩ := before u (lt_succ_self u)
    have hu : u < x + 1 := (lt_succ_self u).trans ht
    refine fail k (fun e he p hp q => ?_) (hs u ?_)
    · have a := (ask hu he).mp hk
      have d := he.1.dom k (lt_succ_self k)
      -- the element k is at least b u, so p is above b u
      have z : Less L (pair (u + u + 1) 0) p := by
        rcases l.tot _ _ d (mb hu) with z | z | z
        · exact absurd z a
        · exact z ▸ q
        · exact l.tr _ _ _ (mb hu) d hp z q
      rw [show u + 1 + (u + 1) = u + u + 1 + 1 by ring]
      rcases ltL.mp z with z | ⟨z1, z2⟩
      · rw [fst_pair] at z; exact (succ_le _ _).mpr z
      · rw [fst_pair] at z1; rw [snd_pair, odd hp z1.symm] at z2; exact absurd z2 (RCA0.irrefl _)
    · by_contra inf
      obtain ⟨e, he⟩ := fst_ex k
      exact (ask hu he).mp hk (low hu inf he)

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.isig_of_cmp
