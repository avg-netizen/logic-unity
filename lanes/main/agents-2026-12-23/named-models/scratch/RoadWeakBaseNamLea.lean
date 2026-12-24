import RoadWeakBaseNamLow

/-!
# WEAK BASE: least copies for ξ ↦ β + ξ are BΣ⁰₂

* `lea_of_bnd`: BΣ⁰₂ gives least copies, for every well-order X, every β and every closed tuple y.
* **`lea_iff`**: in every model of RCA₀, "for every β each pattern with a copy has a least copy" ⇔ BΣ⁰₂.

The proof. At each single place there is a copy with the least exponent, since copies form a set of the model. BΣ⁰₂ gives one bound for these copies, and the least exponents at all places form a sequence.
It is a copy. The one point that needs a thought is S x = y: in all copies y consists of the same number of terms of β and then of the terms of x.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- v is the least exponent at the place (p, i) among all copies. -/
def LeaX (D L : Set 𝔐.N) (B y p i v : 𝔐.N) : Prop := (∃ c, CopF D L B y c ∧ v = ent (ent c p) i) ∧ ∀ c, CopF D L B y c → ¬ Less L (ent (ent c p) i) v

section
variable {D L : Set 𝔐.N} {B y s : 𝔐.N}

theorem copF_refl (hy : Tup (Pw D L) (LexL L) (len y) y) : CopF D L B y y :=
  ⟨⟨hy.seq, rfl⟩, fun p hp => ⟨(hy.dom p hp).1, rfl, (hy.dom p hp).2.1⟩, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Pointwise not smaller entries give a sequence that is not smaller. -/
theorem lex_le {t t' : 𝔐.N} (e : len t' = len t) (h : ∀ i, i < len t → ¬ Less L (ent t' i) (ent t i)) : ¬ LexS L t' t := by
  rintro ⟨k, k1, -, -, z | ⟨-, z⟩⟩
  · rw [z, e] at k1; exact RCA0.irrefl _ k1
  · exact h k k1 z

/-- **The least exponents form a copy.** -/
theorem least_cop (l : Lin D L) (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (h1 : IsSeq s ∧ len s = len y)
    (h2 : ∀ p, p < len y → IsSeq (ent s p) ∧ (len (ent s p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → LeaX D L B y p i (ent (ent s p) i))) : CopF D L B y s := by
  have T := hy.tup
  have dm (p : 𝔐.N) (hp : p < len y) (i : 𝔐.N) (hi : i < len (ent y p)) : ent (ent s p) i ∈ D := by
    obtain ⟨⟨c, hc, e⟩, -⟩ := (h2 p hp).2.2 i hi; rw [e]; exact (hc.dom p hp).2.2 i hi
  have X : CopX D L y s := by
    refine ⟨h1, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1, dm p hp⟩, fun p hp i hi q hq j hj => ?_⟩
    obtain ⟨⟨c, hc, e⟩, mc⟩ := (h2 p hp).2.2 i hi
    obtain ⟨⟨d, hd, f⟩, md⟩ := (h2 q hq).2.2 j hj
    have low {u v w : 𝔐.N} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) (a : ¬ Less L v u) (b : Less L v w) : Less L u w := by
      rcases l.tot u v hu hv with z | z | z
      · exact l.tr _ _ _ hu hv hw z b
      · exact z ▸ b
      · exact absurd z a
    constructor
    · intro z
      have := (hd.exp p hp i hi q hq j hj).mp z
      rw [← f] at this
      exact low (dm p hp i hi) ((hd.dom p hp).2.2 i hi) (dm q hq j hj) (mc d hd) this
    · intro z
      by_contra no
      rcases l.tot _ _ ((T.dom p hp).2.1 i hi) ((T.dom q hq).2.1 j hj) with a | a | a
      · exact no a
      · have := ((hc.PI l T _ _ _ _ ⟨p, hp, i, hi, rfl, rfl⟩ ⟨q, hq, j, hj, rfl, rfl⟩).2).mp a
        rw [e, this] at z; exact md c hc z
      · have := (hc.exp q hq j hj p hp i hi).mp a
        rw [← e] at this
        exact l.asymm (dm q hq j hj) (dm p hp i hi) (low (dm q hq j hj) ((hc.dom q hq).2.2 j hj) (dm p hp i hi) (md c hc) this) z
  have P := X.PI l T
  have W {p : 𝔐.N} (hp : p < len y) := X.pw l T hp
  -- the sum
  have fw (p : 𝔐.N) (hp : p < len y) (q : 𝔐.N) (hq : q < len y) (a : AddR L B (ent y p) (ent y q)) : AddR L B (ent s p) (ent s q) := by
    have all (c : 𝔐.N) (hc : CopF D L B y c) := (hc.map p hp q hq).mp a
    rcases a with ⟨z, e⟩ | ⟨z, k, k1, k2, k3, k4, k5⟩
    · refine .inl ⟨(h2 p hp).2.1.trans z, seq_ext (h2 q hq).1 hB.1 ((h2 q hq).2.1.trans (by rw [e])) fun i hi => ?_⟩
      obtain ⟨⟨c, hc, f⟩, -⟩ := (h2 q hq).2.2 i ((h2 q hq).2.1 ▸ hi)
      rw [f, (add_nil ((hc.dom p hp).2.1.trans z)).mp (all c hc)]
    · have p0 : (0 : 𝔐.N) < len (ent y p) := pos_iff_ne_zero.mpr z
      have form (c : 𝔐.N) (hc : CopF D L B y c) : Cut L B (ent (ent c p) 0) k ∧ ∀ i, i < k → ent (ent c q) i = ent B i := by
        obtain ⟨-, j, j1, j2, j3, j4, j5⟩ := (all c hc).resolve_left fun q => z ((hc.dom p hp).2.1.symm.trans q.1)
        obtain rfl : j = k := add_right_cancel (b := len (ent y p)) (by rw [← k3, ← (hc.dom p hp).2.1, ← j3, (hc.dom q hq).2.1])
        exact ⟨j2, j4⟩
      refine .inr ⟨by rw [(h2 p hp).2.1]; exact z, k, k1, ?_, by rw [(h2 q hq).2.1, (h2 p hp).2.1]; exact k3, fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨⟨c, hc, f⟩, -⟩ := (h2 p hp).2.2 0 p0
        rw [f]; exact (form c hc).1
      · obtain ⟨⟨c, hc, f⟩, -⟩ := (h2 q hq).2.2 i (k3 ▸ hi.trans_le le_self_add)
        rw [f]; exact (form c hc).2 i hi
      · have hi := (h2 p hp).2.1 ▸ hi
        exact ((P _ _ _ _ ⟨q, hq, k + i, k3 ▸ add_lt_add_right hi k, rfl, rfl⟩ ⟨p, hp, i, hi, rfl, rfl⟩).2).mp (k5 i hi)
  have some (q : 𝔐.N) (hq : q < len y) (h : ¬ LexS L (ent y q) B) : ∃ r, r < len y ∧ AddR L B (ent y r) (ent y q) := by
    obtain ⟨z, hz, a⟩ := (val_iff l hB (T.dom q hq)).mpr h
    obtain ⟨r, hr, rfl⟩ := hy.pre z hz q hq a
    exact ⟨r, hr, a⟩
  have vb (q : 𝔐.N) (hq : q < len y) (h : LexS L (ent y q) B) : LexS L (ent s q) B := by
    have o := pw_lin l
    have le := lex_le (h2 q hq).2.1.symm fun i hi => ((h2 q hq).2.2 i ((h2 q hq).2.1 ▸ hi)).2 y (copF_refl T)
    rcases o.tot _ _ (W hq) (T.dom q hq) with z | z | z
    · exact lexL.mp (o.tr _ _ _ (W hq) (T.dom q hq) hB z (lexL.mpr h))
    · exact z ▸ h
    · exact absurd (lexL.mp z) le
  refine ⟨X.seq, X.dom, X.exp, fun p hp q hq => ⟨fw p hp q hq, fun a => ?_⟩, fun q hq => ⟨vb q hq, fun a => ?_⟩⟩
  · obtain ⟨r, hr, b⟩ := some q hq fun z => (val_iff l hB (W hq)).mp ⟨_, W hp, a⟩ (vb q hq z)
    have := add_canc l hB (h2 p hp).1 (h2 r hr).1 a (fw r hr q hq b)
    rw [P.symm.eq (X.rel T hp).symm (X.rel T hr).symm this]; exact b
  · by_contra no
    obtain ⟨r, hr, b⟩ := some q hq no
    exact (val_iff l hB (W hq)).mp ⟨_, W hr, fw r hr q hq b⟩ a
end

/-- **BΣ⁰₂ gives least copies.** -/
theorem lea_of_bnd (H : BPi1 𝔐) : LeaB 𝔐 := by
  intro D L w B hB y hy
  have l := w.toLin
  have T := hy.tup
  have hc := sig_copF l (B := B) (y := y)
  have hL := l.graph
  -- one bound for the copies that are least at one place
  let R (x c c' : 𝔐.N) : Prop := fst x < len y → snd x < len (ent y (fst x)) → CopF D L B y c ∧ (CopF D L B y c' → ¬ Less L (ent (ent c' (fst x)) (snd x)) (ent (ent c (fst x)) (snd x)))
  have hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2) := by simp only [R]; bdd [hc.app1, Fn0.less hL, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]
  obtain ⟨b, hb⟩ := H R hR (pair (len y) (len y + y) + 1) fun x _ => by
    by_cases h1 : fst x < len y
    · by_cases h2 : snd x < len (ent y (fst x))
      · obtain ⟨c, h3, h4⟩ := w.min_val hc (g := fun c => ent (ent c (fst x)) (snd x)) (by bdd [Fn0.ent]) (fun c h => (h.dom _ h1).2.2 _ h2) (copF_refl (B := B) T)
        exact ⟨c, fun c' _ _ => ⟨h3, h4 c'⟩⟩
      · exact ⟨0, fun _ _ h => absurd h h2⟩
    · exact ⟨0, fun _ h => absurd h h1⟩
  have best (p : 𝔐.N) (hp : p < len y) (i : 𝔐.N) (hi : i < len (ent y p)) : ∃ c, c < b ∧ (CopF D L B y c ∧ ∀ c', CopF D L B y c' → ¬ Less L (ent (ent c' p) i) (ent (ent c p) i)) := by
    obtain ⟨c, h1, h2⟩ := hb (pair p i) ((lt_succ_le _ _).mpr (pair_mono hp.le ((hi.le.trans ((len_le _).trans (ent_le _ _))).trans le_add_self)))
    simp only [R, fst_pair, snd_pair] at h2
    exact ⟨c, h1, (h2 0 hp hi).1, fun c' => (h2 c' hp hi).2⟩
  -- the least exponents form a sequence
  let Q (p i v : 𝔐.N) : Prop := ∃ c, c < b ∧ (CopF D L B y c ∧ (v = ent (ent c p) i ∧ ∀ c', c' < b → CopF D L B y c' → ¬ Less L (ent (ent c' p) i) (ent (ent c p) i)))
  have hQ : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Q (v 0) (v 1) (v 2) := by simp only [Q]; bdd [hc.app1, Fn0.less hL, Fn0.ent]
  have real {p i v : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) (q : Q p i v) : LeaX D L B y p i v := by
    obtain ⟨c, h1, h2, rfl, h3⟩ := q
    refine ⟨⟨c, h2, rfl⟩, fun c' hc' z => ?_⟩
    obtain ⟨d, d1, d2, d3⟩ := best p hp i hi
    have V {c : 𝔐.N} (h : CopF D L B y c) := (h.dom p hp).2.2 i hi
    rcases l.tot _ _ (V d2) (V hc') with a | a | a
    · exact h3 d d1 d2 (l.tr _ _ _ (V d2) (V hc') (V h2) a z)
    · exact h3 d d1 d2 (a ▸ z)
    · exact d3 c' hc' a
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p t => IsSeq t ∧ (len t = len (ent y p) ∧ ∀ i, i < len (ent y p) → Q p i (ent t i))) (by bdd [hQ.app3, Fn0.isSeq, Fn0.len, Fn0.ent]) (len y) fun p hp =>
    exists_seq (R := fun i v => Q p i v) (by bdd [hQ.app3]) (len (ent y p)) fun i hi => by
      obtain ⟨c, h1, h2, h3⟩ := best p hp i hi
      exact ⟨_, c, h1, h2, rfl, fun c' _ => h3 c'⟩
  have M (p : 𝔐.N) (hp : p < len y) : IsSeq (ent s p) ∧ (len (ent s p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → LeaX D L B y p i (ent (ent s p) i)) :=
    ⟨(s3 p hp).1, (s3 p hp).2.1, fun i hi => real hp hi ((s3 p hp).2.2 i hi)⟩
  refine ⟨s, (least_cop l hB hy ⟨s1, s2⟩ M).cop l T hB, fun c' h p hp => ?_⟩
  have h := h.form l hB hy
  exact lex_le ((h.dom p hp).2.1.trans (M p hp).2.1.symm) fun i hi => ((M p hp).2.2 i ((M p hp).2.1 ▸ hi)).2 c' h

/-- **For ξ ↦ β + ξ, all β together, "each pattern with a copy has a least copy" is BΣ⁰₂**, in every model of RCA₀. -/
theorem lea_iff : LeaB 𝔐 ↔ BSig2 𝔐 := ⟨fun H => bsig2_iff.mpr (bnd_of_lea H), fun H => lea_of_bnd (bsig2_iff.mp H)⟩

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.lea_iff
