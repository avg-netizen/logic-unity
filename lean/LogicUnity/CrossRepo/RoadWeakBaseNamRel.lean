import LogicUnity.CrossRepo.RoadWeakBaseCltMin

/-!
# WEAK BASE: the level with one named map ξ ↦ β + ξ inside a model of RCA₀

The world is ω^X for a linear order X = (D, L) of the model: the nonincreasing sequences `Pw D L` in the lexicographic order `LexL L`. The number β is a sequence B, possibly of nonstandard length. The map S is ξ ↦ β + ξ, `AddR L B`.
The relations of the level `rep S` in arithmetical form: `EasR` (x′ − x ≤ y′ − y), `TigR` (y = x + ω^e), S x = y, "y is a value of S" (`ValR`); the stop is the next partial sum (`StopR`).

* `ClosedB`: closed sets, as increasing tuples: 0, the stops, the preimages of S. `CopB`: **two tuples have the same relations**, that is, they are copies of one pattern.
* `copB_iff`: for a closed tuple y a tuple c is a copy iff the lengths are the same, the exponents have the same order, S holds at the same places, and the same places lie below β (`CopF`). This is a bounded condition.
* `val_iff`: y is a value of S iff y is not below β.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sums and differences -/

/-- The part of s from the entry k on. -/
def TailR (s k d : 𝔐.N) : Prop := IsSeq d ∧ (k + len d = len s ∧ ∀ i, i < len d → ent d i = ent s (k + i))

theorem tail_ex {s k : 𝔐.N} (h : k ≤ len s) : ∃ d, TailR s k d := by
  obtain ⟨r, hr⟩ := le_iff_exists_add.mp h
  obtain ⟨d, h1, h2, h3⟩ := seq_fn (g := fun i => ent s (k + i)) (by exact .ent (.const s) (.add (.const k) (.var 0))) r
  exact ⟨d, h1, by rw [h2, hr], fun i hi => h3 i (h2 ▸ hi)⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L)

theorem TailR.pw {s k d : 𝔐.N} (h : TailR s k d) (hs : s ∈ Pw D L) : d ∈ Pw D L := by
  have lt {i : 𝔐.N} (hi : i < len d) : k + i < len s := h.2.1 ▸ add_lt_add_right hi k
  refine ⟨h.1, fun i hi => h.2.2 i hi ▸ hs.2.1 _ (lt hi), fun i hi j hj => ?_⟩
  rw [h.2.2 i hi, h.2.2 j (hj.trans hi)]
  exact hs.2.2 _ (lt hi) _ (add_lt_add_right hj k)

/-- Related sequences have related tails. -/
theorem TailR.rel {R : 𝔐.N → 𝔐.N → Prop} {s s' k d d' : 𝔐.N} (h : TailR s k d) (h' : TailR s' k d') (r : SeqR R s s') : SeqR R d d' := by
  have e : len d = len d' := add_left_cancel (h.2.1.trans (r.2.2.1.trans h'.2.1.symm))
  refine ⟨h.1, h'.1, e, fun i hi => ?_⟩
  rw [h.2.2 i hi, h'.2.2 i (e ▸ hi)]
  exact r.2.2.2 _ (h.2.1 ▸ add_lt_add_right hi k)

/-- The second summand is a tail of the sum. -/
theorem add_tail {x d y : 𝔐.N} (h : AddR L x d y) (hd : IsSeq d) : ∃ k, k ≤ len y ∧ TailR y k d := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, k, h2, h3, h4, h5, h6⟩
  · exact ⟨len y, le_rfl, hd, by rw [h1, RCA0.add_zero], fun i hi => absurd (h1 ▸ hi) (not_lt_zero i)⟩
  · exact ⟨k, h4 ▸ le_self_add, hd, h4.symm, fun i hi => (h6 i hi).symm⟩

/-- **Differences go to differences** under a relation that respects the order. -/
theorem add_ren {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L R) {x x' d y y' : 𝔐.N} (hd : IsSeq d) (hx : SeqR R x x') (hy : SeqR R y y') (a : AddR L x d y) : ∃ d', SeqR R d d' ∧ AddR L x' d' y' ∧ (y' ∈ Pw D L → d' ∈ Pw D L) := by
  obtain ⟨k, hk, t⟩ := add_tail a hd
  obtain ⟨d', t'⟩ := tail_ex (s := y') (k := k) (hy.2.2.1 ▸ hk)
  exact ⟨d', t.rel t' hy, (add_PI h hx (t.rel t' hy) hy).mp a, t'.pw⟩

include l

/-- The difference is unique. -/
theorem add_canc {x d d' y : 𝔐.N} (hx : x ∈ Pw D L) (hd : IsSeq d) (hd' : IsSeq d') (a : AddR L x d y) (a' : AddR L x d' y) : d = d' := by
  have irr {i : 𝔐.N} (hi : i < len x) : ¬ Less L (ent x i) (ent x i) := l.irr _ (hx.2.1 i hi)
  have no {e : 𝔐.N} (a : AddR L x e x) : len e = 0 := by
    rcases a with ⟨h, -⟩ | ⟨h1, k, h2, h3, h4, h5, h6⟩
    · exact h
    · exfalso
      have k1 : k < len x := by rw [h4]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr h1)
      have := h3.2.2 k k1 le_rfl
      rw [← h6 0 (pos_iff_ne_zero.mpr h1), RCA0.add_zero] at this
      exact irr k1 this
  have nil {e e' : 𝔐.N} (h : IsSeq e) (h' : IsSeq e') (z : len e = 0) (a : AddR L x e y) (a' : AddR L x e' y) : e = e' := by
    obtain rfl := (add_nil z).mp a
    rw [eq_nil h z, eq_nil h' (no a')]
  by_cases z : len d = 0
  · exact nil hd hd' z a a'
  by_cases z' : len d' = 0
  · exact (nil hd' hd z' a' a).symm
  obtain ⟨-, k, k2, k3, k4, k5, k6⟩ := a.resolve_left fun q => z q.1
  obtain ⟨-, j, j2, j3, j4, j5, j6⟩ := a'.resolve_left fun q => z' q.1
  have key {d d' k j : 𝔐.N} (z : len d ≠ 0) (k3 : Cut L x (ent d 0) k) (k6 : ∀ i, i < len d → ent y (k + i) = ent d i) (j3 : Cut L x (ent d' 0) j) (j5 : ∀ i, i < j → ent y i = ent x i) : ¬ k < j := fun q => by
    have a1 := j5 k q
    have a2 := k6 0 (pos_iff_ne_zero.mpr z)
    rw [RCA0.add_zero] at a2
    have hk := q.trans_le j3.1
    have := k3.2.2 k hk le_rfl
    rw [← a2, a1] at this
    exact irr hk this
  obtain rfl : k = j := le_antisymm (not_lt.mp (key z' j3 j6 k3 k5)) (not_lt.mp (key z k3 k6 j3 j5))
  have e : len d = len d' := add_left_cancel (k4.symm.trans j4)
  exact seq_ext hd hd' e fun i hi => (k6 i hi).symm.trans (j6 i (e ▸ hi))

/-- **The values of ξ ↦ B + ξ are the numbers that are not below B.** -/
theorem val_iff {B y : 𝔐.N} (hB : B ∈ Pw D L) (hy : y ∈ Pw D L) : (∃ z, z ∈ Pw D L ∧ AddR L B z y) ↔ ¬ LexS L y B := by
  constructor
  · rintro ⟨z, hz, ⟨-, rfl⟩ | ⟨h1, k, h2, h3, h4, h5, h6⟩⟩ q
    · exact (pw_lin l).irr _ hB (lexL.mpr q)
    · obtain ⟨j, j1, j2, j3, j4⟩ := q
      have ky : k < len y := by rw [h4]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr h1)
      have e0 : ent y k = ent z 0 := by have := h6 0 (pos_iff_ne_zero.mpr h1); rwa [RCA0.add_zero] at this
      rcases lt_trichotomy j k with c | rfl | c
      · rcases j4 with q | ⟨-, q⟩
        · exact absurd (c.trans ky) (q ▸ RCA0.irrefl _)
        · rw [h5 j c] at q; exact l.irr _ (hB.2.1 j j1) q
      · rcases j4 with q | ⟨-, q⟩
        · exact absurd ky (q ▸ RCA0.irrefl _)
        · have := h3.2.2 j j1 le_rfl
          rw [← e0] at this
          exact l.asymm (hB.2.1 j j1) (hy.2.1 j ky) this q
      · have := h3.2.2 k (c.trans j1) le_rfl
        rw [← e0, j3 k c] at this
        exact l.irr _ (hB.2.1 k (c.trans j1)) this
  · intro h
    rcases (pw_lin l).tot _ _ hB hy with q | rfl | q
    · obtain ⟨j, j1, j2, j3, j4⟩ := lexL.mp q
      obtain ⟨z, hz⟩ := tail_ex (s := y) (k := j) j1.le
      have z0 : len z ≠ 0 := fun e => by have := hz.2.1; rw [e, RCA0.add_zero] at this; exact j1.ne this
      have e0 : ent z 0 = ent y j := by rw [hz.2.2 0 (pos_iff_ne_zero.mpr z0), RCA0.add_zero]
      refine ⟨z, hz.pw hy, .inr ⟨z0, j, (lt_succ_le _ _).mpr j2, ⟨j2, fun i hi => ?_, fun i hi ji => ?_⟩, hz.2.1.symm, fun i hi => (j3 i hi).symm, fun i hi => (hz.2.2 i hi).symm⟩⟩
      · rw [e0, j3 i hi]; exact hy.2.2 j j1 i hi
      · rw [e0]
        have j4 := (j4.resolve_left fun e => by rw [e] at ji; exact absurd hi (not_lt.mpr ji))
        rcases ji.eq_or_lt with rfl | ji
        · exact j4.2
        · have := hB.2.2 i hi j ji
          rcases l.tot _ _ (hB.2.1 i hi) (hB.2.1 j j4.1) with e | e | e
          · exact l.tr _ _ _ (hB.2.1 i hi) (hB.2.1 j j4.1) (hy.2.1 j j1) e j4.2
          · rw [e]; exact j4.2
          · exact absurd e this
    · exact ⟨0, pw_nil, .inl ⟨len_zero, rfl⟩⟩
    · exact absurd (lexL.mp q) h
end

/-! ### The relations of the level -/

/-- **The step from x to x′ is as easy as the one from y to y′**: x′ − x ≤ y′ − y. -/
def EasR (D L : Set 𝔐.N) (x x' y y' : 𝔐.N) : Prop := ∃ d e, d ∈ Pw D L ∧ e ∈ Pw D L ∧ AddR L x d x' ∧ AddR L y e y' ∧ ¬ LexS L e d
/-- **y is tight over x**: y = x + ω^e. -/
def TigR (D L : Set 𝔐.N) (x y : 𝔐.N) : Prop := ∃ e, e ∈ Pw D L ∧ len e = 1 ∧ AddR L x e y
/-- y is a value of ξ ↦ B + ξ. -/
def ValR (D L : Set 𝔐.N) (B y : 𝔐.N) : Prop := ∃ z, z ∈ Pw D L ∧ AddR L B z y
/-- **The stop between x and y**: x and the first term of y − x. -/
def StopR (D L : Set 𝔐.N) (x y z : 𝔐.N) : Prop := ∃ d t, d ∈ Pw D L ∧ len d ≠ 0 ∧ AddR L x d y ∧ t ∈ Pw D L ∧ len t = 1 ∧ ent t 0 = ent d 0 ∧ AddR L x t z

/-- **Closed sets**, listed in increasing order: 0, the stops, and with B + x also x. -/
structure ClosedB (D L : Set 𝔐.N) (B y : 𝔐.N) : Prop where
  tup : Tup (Pw D L) (LexL L) (len y) y
  zero : ∃ p, p < len y ∧ len (ent y p) = 0
  stop : ∀ p, p < len y → ∀ q, q < len y → ∀ z, z ∈ Pw D L → StopR D L (ent y p) (ent y q) z → ∃ r, r < len y ∧ ent y r = z
  pre : ∀ z, z ∈ Pw D L → ∀ q, q < len y → AddR L B z (ent y q) → ∃ r, r < len y ∧ ent y r = z

/-- **c is a copy of the pattern of y**: an increasing tuple with the same relations at the same places. -/
structure CopB (D L : Set 𝔐.N) (B y c : 𝔐.N) : Prop where
  tup : Tup (Pw D L) (LexL L) (len y) c
  zero : ∀ p, p < len y → (len (ent y p) = 0 ↔ len (ent c p) = 0)
  eas : ∀ p, p < len y → ∀ p', p' < len y → ∀ q, q < len y → ∀ q', q' < len y → p ≤ p' → q ≤ q' → (EasR D L (ent y p) (ent y p') (ent y q) (ent y q') ↔ EasR D L (ent c p) (ent c p') (ent c q) (ent c q'))
  tig : ∀ p, p < len y → ∀ q, q < len y → p < q → (TigR D L (ent y p) (ent y q) ↔ TigR D L (ent c p) (ent c q))
  map : ∀ p, p < len y → ∀ q, q < len y → (AddR L B (ent y p) (ent y q) ↔ AddR L B (ent c p) (ent c q))
  val : ∀ q, q < len y → (ValR D L B (ent y q) ↔ ValR D L B (ent c q))

/-- The same condition by exponents. -/
structure CopF (D L : Set 𝔐.N) (B y c : 𝔐.N) : Prop where
  seq : IsSeq c ∧ len c = len y
  dom : ∀ p, p < len y → IsSeq (ent c p) ∧ (len (ent c p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → ent (ent c p) i ∈ D)
  exp : ∀ p, p < len y → ∀ i, i < len (ent y p) → ∀ q, q < len y → ∀ j, j < len (ent y q) → (Less L (ent (ent y p) i) (ent (ent y q) j) ↔ Less L (ent (ent c p) i) (ent (ent c q) j))
  map : ∀ p, p < len y → ∀ q, q < len y → (AddR L B (ent y p) (ent y q) ↔ AddR L B (ent c p) (ent c q))
  val : ∀ q, q < len y → (LexS L (ent y q) B ↔ LexS L (ent c q) B)

theorem copF_def {D L : Set 𝔐.N} {B y c : 𝔐.N} : CopF D L B y c ↔ (IsSeq c ∧ len c = len y) ∧ (∀ p, p < len y → IsSeq (ent c p) ∧ (len (ent c p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → ent (ent c p) i ∈ D)) ∧
    (∀ p, p < len y → ∀ i, i < len (ent y p) → ∀ q, q < len y → ∀ j, j < len (ent y q) → (Less L (ent (ent y p) i) (ent (ent y q) j) ↔ Less L (ent (ent c p) i) (ent (ent c q) j))) ∧
    (∀ p, p < len y → ∀ q, q < len y → (AddR L B (ent y p) (ent y q) ↔ AddR L B (ent c p) (ent c q))) ∧ ∀ q, q < len y → (LexS L (ent y q) B ↔ LexS L (ent c q) B) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

theorem sig_copF {D L : Set 𝔐.N} (l : Lin D L) {B y : 𝔐.N} : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => CopF D L B y (v 0) := by
  have hD := l.dom; have hL := l.graph
  refine Sig0.of_iff (P := fun v : Fin 1 → 𝔐.N => _) ?_ fun v => copF_def
  bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less hL, Fn0.memF hD, Fn0.addR hL, Fn0.lexS hL]

section
variable {D L : Set 𝔐.N} {B y c : 𝔐.N}

/-- The exponents u of y and v of c at the same place. -/
def ExpR (y c u v : 𝔐.N) : Prop := ∃ p, p < len y ∧ ∃ i, i < len (ent y p) ∧ (ent (ent y p) i = u ∧ ent (ent c p) i = v)

/-- The lengths are the same and the exponents have the same order. -/
structure CopX (D L : Set 𝔐.N) (y c : 𝔐.N) : Prop where
  seq : IsSeq c ∧ len c = len y
  dom : ∀ p, p < len y → IsSeq (ent c p) ∧ (len (ent c p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → ent (ent c p) i ∈ D)
  exp : ∀ p, p < len y → ∀ i, i < len (ent y p) → ∀ q, q < len y → ∀ j, j < len (ent y q) → (Less L (ent (ent y p) i) (ent (ent y q) j) ↔ Less L (ent (ent c p) i) (ent (ent c q) j))

theorem CopF.x (h : CopF D L B y c) : CopX D L y c := ⟨h.seq, h.dom, h.exp⟩

section
variable (l : Lin D L) (hy : Tup (Pw D L) (LexL L) (len y) y) (h : CopX D L y c)
include l hy h

theorem CopX.PI : PI L L (ExpR y c) := by
  rintro _ _ _ _ ⟨p, hp, i, hi, rfl, rfl⟩ ⟨q, hq, j, hj, rfl, rfl⟩
  have e1 := h.exp p hp i hi q hq j hj
  have e2 := h.exp q hq j hj p hp i hi
  refine ⟨e1, ⟨fun e => ?_, fun e => ?_⟩⟩
  · have d1 := (h.dom p hp).2.2 i hi; have d2 := (h.dom q hq).2.2 j hj
    rcases l.tot _ _ d1 d2 with z | z | z
    · exact absurd (e1.mpr z) (e ▸ l.irr _ ((hy.dom p hp).2.1 i hi))
    · exact z
    · exact absurd (e2.mpr z) (e ▸ l.irr _ ((hy.dom p hp).2.1 i hi))
  · have d1 := (hy.dom p hp).2.1 i hi; have d2 := (hy.dom q hq).2.1 j hj
    rcases l.tot _ _ d1 d2 with z | z | z
    · exact absurd (e1.mp z) (e ▸ l.irr _ ((h.dom p hp).2.2 i hi))
    · exact z
    · exact absurd (e2.mp z) (e ▸ l.irr _ ((h.dom p hp).2.2 i hi))

omit l in
theorem CopX.rel {p : 𝔐.N} (hp : p < len y) : SeqR (ExpR y c) (ent y p) (ent c p) := ⟨(hy.dom p hp).1, (h.dom p hp).1, (h.dom p hp).2.1.symm, fun i hi => ⟨p, hp, i, hi, rfl, rfl⟩⟩

theorem CopX.pw {p : 𝔐.N} (hp : p < len y) : ent c p ∈ Pw D L := by
  obtain ⟨h1, h2, h3⟩ := h.dom p hp
  refine ⟨h1, fun i hi => h3 i (h2 ▸ hi), fun i hi j hj z => ?_⟩
  have hi := h2 ▸ hi
  exact (hy.dom p hp).2.2 i hi j hj ((h.exp p hp j (hj.trans hi) p hp i hi).mpr z)

/-- If B itself is a member and goes to itself, the exponents decide everything. -/
theorem CopX.form {b : 𝔐.N} (hb : b < len y) (e : ent y b = B) (e' : ent c b = B) : CopF D L B y c := by
  have P := h.PI l hy
  have b0 := h.rel hy hb
  rw [e, e'] at b0
  exact ⟨h.seq, h.dom, h.exp, fun p hp q hq => add_PI P b0 (h.rel hy hp) (h.rel hy hq), fun q hq => ⟨P.lex (h.rel hy hq) b0, P.symm.lex (h.rel hy hq).symm b0.symm⟩⟩
end

section
variable (l : Lin D L) (hy : Tup (Pw D L) (LexL L) (len y) y) (h : CopF D L B y c)
include l hy h

theorem CopF.PI : PI L L (ExpR y c) := h.x.PI l hy
omit l in
theorem CopF.rel {p : 𝔐.N} (hp : p < len y) : SeqR (ExpR y c) (ent y p) (ent c p) := h.x.rel hy hp
theorem CopF.pw {p : 𝔐.N} (hp : p < len y) : ent c p ∈ Pw D L := h.x.pw l hy hp

/-- The lengths and the order of the exponents determine all relations. -/
theorem CopF.cop (hB : B ∈ Pw D L) : CopB D L B y c := by
  have P := h.PI l hy
  have R {p : 𝔐.N} (hp : p < len y) := h.rel hy hp
  have W {p : 𝔐.N} (hp : p < len y) := h.pw l hy hp
  have sym {u v : 𝔐.N} (a : SeqR (ExpR y c) u v) := a.symm
  have lex {d d' e e' : 𝔐.N} (a : SeqR (ExpR y c) d d') (b : SeqR (ExpR y c) e e') : LexS L d e ↔ LexS L d' e' := ⟨P.lex a b, P.symm.lex a.symm b.symm⟩
  refine ⟨⟨h.seq.1, h.seq.2, fun p hp => W hp, fun i hi j hj => ?_⟩, fun p hp => by rw [(h.dom p hp).2.1], fun p hp p' hp' q hq q' hq' _ _ => ⟨?_, ?_⟩, fun p hp q hq _ => ⟨?_, ?_⟩, h.map, fun q hq => ?_⟩
  · exact (P.seq _ _ _ _ (R (hj.trans hi)) (R hi)).1.mp (hy.inc i hi j hj)
  · rintro ⟨d, e, d1, e1, d2, e2, le⟩
    obtain ⟨d', a1, a2, a3⟩ := add_ren (D := D) P d1.1 (R hp) (R hp') d2
    obtain ⟨e', b1, b2, b3⟩ := add_ren (D := D) P e1.1 (R hq) (R hq') e2
    exact ⟨d', e', a3 (W hp'), b3 (W hq'), a2, b2, fun z => le ((lex b1 a1).mpr z)⟩
  · rintro ⟨d, e, d1, e1, d2, e2, le⟩
    obtain ⟨d', a1, a2, a3⟩ := add_ren (D := D) P.symm d1.1 (R hp).symm (R hp').symm d2
    obtain ⟨e', b1, b2, b3⟩ := add_ren (D := D) P.symm e1.1 (R hq).symm (R hq').symm e2
    exact ⟨d', e', a3 (hy.dom _ hp'), b3 (hy.dom _ hq'), a2, b2, fun z => le ((lex b1.symm a1.symm).mp z)⟩
  · rintro ⟨e, e1, e2, e3⟩
    obtain ⟨d', a1, a2, a3⟩ := add_ren (D := D) P e1.1 (R hp) (R hq) e3
    exact ⟨d', a3 (W hq), a1.2.2.1 ▸ e2, a2⟩
  · rintro ⟨e, e1, e2, e3⟩
    obtain ⟨d', a1, a2, a3⟩ := add_ren (D := D) P.symm e1.1 (R hp).symm (R hq).symm e3
    exact ⟨d', a3 (hy.dom _ hq), a1.2.2.1 ▸ e2, a2⟩
  · exact (val_iff l hB (hy.dom q hq)).trans ((not_congr (h.val q hq)).trans (val_iff l hB (W hq)).symm)
end

/-! ### The converse needs that y is closed -/

/-- q is the place of the name of p without its last term. -/
def PreP (y p q : 𝔐.N) : Prop := len (ent y p) = len (ent y q) + 1 ∧ ∀ i, i < len (ent y q) → ent (ent y q) i = ent (ent y p) i

/-- All beginnings of a member of a closed set are members. -/
theorem ClosedB.prefixes (hy : ClosedB D L B y) {p : 𝔐.N} (hp : p < len y) : ∀ k, k ≤ len (ent y p) → ∃ q, q < len y ∧ (len (ent y q) = k ∧ ∀ i, i < k → ent (ent y q) i = ent (ent y p) i) := by
  refine indF (P := fun k => k ≤ len (ent y p) → ∃ q, q < len y ∧ (len (ent y q) = k ∧ ∀ i, i < k → ent (ent y q) i = ent (ent y p) i)) (by bdd [Fn0.len, Fn0.ent]) (fun _ => ?_) fun k ih hk => ?_
  · obtain ⟨q, h1, h2⟩ := hy.zero; exact ⟨q, h1, h2, fun i hi => absurd hi (not_lt_zero i)⟩
  · have kl : k < len (ent y p) := (succ_le _ _).mp hk
    obtain ⟨q, h1, h2, h3⟩ := ih kl.le
    have wp := hy.tup.dom p hp; have wq := hy.tup.dom q h1
    obtain ⟨d, hd⟩ := tail_ex (s := ent y p) (k := k) kl.le
    have d0 : len d ≠ 0 := fun e => by have := hd.2.1; rw [e, RCA0.add_zero] at this; exact kl.ne this
    have e0 : ent d 0 = ent (ent y p) k := by rw [hd.2.2 0 (pos_iff_ne_zero.mpr d0), RCA0.add_zero]
    obtain ⟨t, t1, t2, t3⟩ := one_term (ent (ent y p) k)
    have tw : t ∈ Pw D L := by
      refine ⟨t1, fun i hi => ?_, fun i hi j hj => ?_⟩
      · obtain rfl := lt_one (t2 ▸ hi); rw [t3]; exact wp.2.1 k kl
      · obtain rfl := lt_one (t2 ▸ hi); exact absurd hj (not_lt_zero j)
    have ge (i : 𝔐.N) (hi : i < len (ent y q)) : ¬ Less L (ent (ent y q) i) (ent (ent y p) k) := by rw [h3 i (h2 ▸ hi)]; exact wp.2.2 k kl i (h2 ▸ hi)
    obtain ⟨z, z1, z2⟩ := snoc_mk wq (wp.2.1 k kl) ge
    have cut (u : 𝔐.N) (e : ent u 0 = ent (ent y p) k) : Cut L (ent y q) (ent u 0) k := ⟨h2.ge, fun i hi => e ▸ ge i (h2 ▸ hi), fun i hi j => absurd (h2 ▸ hi) (not_lt.mpr j)⟩
    obtain ⟨r, r1, rfl⟩ := hy.stop q h1 p hp z z1 ⟨d, t, hd.pw wp, d0, .inr ⟨d0, k, h2 ▸ lt_succ_self _, cut d e0, hd.2.1.symm, fun i hi => (h3 i hi).symm, fun i hi => (hd.2.2 i hi).symm⟩, tw, t2, t3.trans e0.symm,
      .inr ⟨t2 ▸ zero_lt_one'.ne', k, h2 ▸ lt_succ_self _, cut t t3, by rw [z2.1, h2, t2], fun i hi => (z2.2.1 i (h2 ▸ hi)).symm, fun i hi => by obtain rfl := lt_one (t2 ▸ hi); rw [RCA0.add_zero, t3]; have := z2.2.2; rwa [h2] at this⟩⟩
    refine ⟨r, r1, by rw [z2.1, h2], fun i hi => ?_⟩
    rcases (lt_succ _ _).mp hi with q | rfl
    · rw [← z2.2.1 i (h2 ▸ q)]; exact h3 i q
    · rw [← h2, z2.2.2, h2]

/-- The step from a beginning to the whole. -/
theorem one_diff {x p e : 𝔐.N} (l : Lin D L) (hp : p ∈ Pw D L) (hx : x ∈ Pw D L) (h1 : len p = len x + 1) (h2 : ∀ i, i < len x → ent x i = ent p i) (he : e ∈ Pw D L) (e1 : len e = 1) : AddR L x e p ↔ ent e 0 = ent p (len x) := by
  have s : SnocR p x (ent p (len x)) := ⟨h1, h2, rfl⟩
  have ge (t : 𝔐.N) (ht : t = ent p (len x)) (i : 𝔐.N) (hi : i < len x) : ¬ Less L (ent x i) t := by rw [ht]; exact s.ge hp hi
  constructor
  · intro a
    obtain ⟨t, t1, t2, t3⟩ := one_term (ent p (len x))
    have : AddR L x t p := (add_one t2).mpr ((put_glue (ge _ t3)).mpr (by rw [t3]; exact s))
    rw [add_canc l hx he.1 t1 a this, t3]
  · intro e0
    exact (add_one e1).mpr ((put_glue (ge _ e0)).mpr (by rw [e0]; exact s))

theorem one_eas {x p x' p' : 𝔐.N} (l : Lin D L) (hp : p ∈ Pw D L) (hx : x ∈ Pw D L) (h1 : len p = len x + 1) (h2 : ∀ i, i < len x → ent x i = ent p i)
    (hp' : p' ∈ Pw D L) (hx' : x' ∈ Pw D L) (h1' : len p' = len x' + 1) (h2' : ∀ i, i < len x' → ent x' i = ent p' i) : EasR D L x p x' p' ↔ ¬ Less L (ent p' (len x')) (ent p (len x)) := by
  have mk {x p : 𝔐.N} (hp : p ∈ Pw D L) (hx : x ∈ Pw D L) (h1 : len p = len x + 1) (h2 : ∀ i, i < len x → ent x i = ent p i) : ∃ t, t ∈ Pw D L ∧ len t = 1 ∧ ent t 0 = ent p (len x) ∧ AddR L x t p := by
    obtain ⟨t, t1, t2, t3⟩ := one_term (ent p (len x))
    have tw : t ∈ Pw D L := by
      refine ⟨t1, fun i hi => ?_, fun i hi j hj => ?_⟩
      · obtain rfl := lt_one (t2 ▸ hi); rw [t3]; exact hp.2.1 _ (h1 ▸ lt_succ_self _)
      · obtain rfl := lt_one (t2 ▸ hi); exact absurd hj (not_lt_zero j)
    exact ⟨t, tw, t2, t3, (one_diff l hp hx h1 h2 tw t2).mpr t3⟩
  obtain ⟨t, a1, a2, a3, a4⟩ := mk hp hx h1 h2
  obtain ⟨s, b1, b2, b3, b4⟩ := mk hp' hx' h1' h2'
  constructor
  · rintro ⟨d, e, d1, e1, d2, e2, le⟩
    obtain rfl := add_canc l hx d1.1 a1.1 d2 a4
    obtain rfl := add_canc l hx' e1.1 b1.1 e2 b4
    rw [lexS_one b2 a2, a3, b3] at le; exact le
  · intro h
    exact ⟨t, s, a1, b1, a4, b4, by rw [lexS_one b2 a2, a3, b3]; exact h⟩

/-- **A copy of a closed tuple is a renaming of its exponents.** -/
theorem CopB.form (l : Lin D L) (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (h : CopB D L B y c) : CopF D L B y c := by
  have W {p : 𝔐.N} (hp : p < len y) := hy.tup.dom p hp
  have V {p : 𝔐.N} (hp : p < len y) := h.tup.dom p hp
  have o := pw_lin l
  have lt {p q : 𝔐.N} (hp : p < len y) (hq : q < len y) (a : PreP y p q) : q < p := (hy.tup.lt_iff o hq hp).mp (lexL.mpr (lexS_prefix a.1 rfl a.2))
  have pred {p k : 𝔐.N} (hp : p < len y) (e : len (ent y p) = k + 1) : ∃ q, q < len y ∧ PreP y p q := by
    obtain ⟨q, h1, h2, h3⟩ := hy.prefixes hp k (e ▸ (lt_succ_self k).le)
    exact ⟨q, h1, by rw [e, h2], fun i hi => h3 i (h2 ▸ hi)⟩
  -- beginnings go to beginnings
  have key : ∀ k, ∀ p, p < len y → ∀ q, q < len y → len (ent y p) = k + 1 → PreP y p q → PreP c p q := by
    refine indF (P := fun k => ∀ p, p < len y → ∀ q, q < len y → len (ent y p) = k + 1 → PreP y p q → PreP c p q) (by unfold PreP; bdd [Fn0.len, Fn0.ent]) ?_ ?_
    · intro p hp q hq e a
      have z : len (ent y q) = 0 := add_right_cancel (a.1.symm.trans e)
      have z' := (h.zero q hq).mp z
      obtain ⟨t, t1, t2, t3⟩ := (h.tig q hq p hp (lt hp hq a)).mp ⟨ent y p, W hp, by rw [e, zero_add], .inr ⟨by rw [e]; exact succ_ne_zero _, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), ⟨zero_le, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd (z ▸ hi) (not_lt_zero i)⟩, (zero_add _).symm, fun i hi => absurd hi (not_lt_zero i), fun i _ => by rw [zero_add]⟩⟩
      have := (put_nil z').mp ((add_one t2).mp t3)
      exact ⟨this.1, this.2.1⟩
    · intro k ih p hp q hq e a
      have eq : len (ent y q) = k + 1 := add_right_cancel (a.1.symm.trans e)
      obtain ⟨r, hr, b⟩ := pred hq eq
      have b' := ih q hq r hr eq b
      obtain ⟨t, t1, t2, t3⟩ := one_term (ent (ent y p) (len (ent y q)))
      have tw : t ∈ Pw D L := by
        refine ⟨t1, fun i hi => ?_, fun i hi j hj => ?_⟩
        · obtain rfl := lt_one (t2 ▸ hi); rw [t3]; exact (W hp).2.1 _ (a.1 ▸ lt_succ_self _)
        · obtain rfl := lt_one (t2 ▸ hi); exact absurd hj (not_lt_zero j)
      obtain ⟨s, s1, s2, s3⟩ := (h.tig q hq p hp (lt hp hq a)).mp ⟨t, tw, t2, (one_diff l (W hp) (W hq) a.1 a.2 tw t2).mpr t3⟩
      -- the new term is not larger than the last one
      have E := (one_eas l (W hp) (W hq) a.1 a.2 (W hq) (W hr) b.1 b.2).mpr (by
        have lr : len (ent y r) < len (ent y q) := by rw [b.1]; exact lt_succ_self _
        have lq : len (ent y q) < len (ent y p) := by rw [a.1]; exact lt_succ_self _
        rw [a.2 _ lr]; exact (W hp).2.2 _ lq _ lr)
      obtain ⟨d, f, d1, f1, d2, f2, le⟩ := (h.eas q hq p hp r hr q hq (lt hp hq a).le (lt hq hr b).le).mp E
      obtain rfl := add_canc l (V hq) d1.1 s1.1 d2 s3
      obtain ⟨g, g1, g2, g3⟩ := one_term (ent (ent c q) (len (ent c r)))
      have gw : g ∈ Pw D L := by
        refine ⟨g1, fun i hi => ?_, fun i hi j hj => ?_⟩
        · obtain rfl := lt_one (g2 ▸ hi); rw [g3]; exact (V hq).2.1 _ (b'.1 ▸ lt_succ_self _)
        · obtain rfl := lt_one (g2 ▸ hi); exact absurd hj (not_lt_zero j)
      obtain rfl := add_canc l (V hr) f1.1 g1 f2 ((one_diff l (V hq) (V hr) b'.1 b'.2 gw g2).mpr g3)
      rw [lexS_one g2 s2, g3] at le
      have S : SnocR (ent c q) (ent c r) (ent (ent c q) (len (ent c r))) := ⟨b'.1, b'.2, rfl⟩
      have := (put_glue (S.all l (V hq) (s1.2.1 0 (s2 ▸ zero_lt_one')) le)).mp ((add_one s2).mp s3)
      exact ⟨this.1, this.2.1⟩
  have key {p q : 𝔐.N} (hp : p < len y) (hq : q < len y) (a : PreP y p q) : PreP c p q := key _ p hp q hq a.1 a
  -- the lengths
  have lens : ∀ k, ∀ p, p < len y → len (ent y p) = k → len (ent c p) = k := by
    refine indF (P := fun k => ∀ p, p < len y → len (ent y p) = k → len (ent c p) = k) (by bdd [Fn0.len, Fn0.ent]) (fun p hp e => (h.zero p hp).mp e) fun k ih p hp e => ?_
    obtain ⟨q, hq, a⟩ := pred hp e
    rw [(key hp hq a).1, ih q hq (add_right_cancel (a.1.symm.trans e))]
  -- each exponent is the last one of some place
  have last : ∀ k, ∀ p, p < len y → len (ent y p) = k → ∀ i, i < k → ∃ q, q < len y ∧ ∃ r, r < len y ∧ (PreP y q r ∧ (len (ent y r) = i ∧ (ent (ent y q) i = ent (ent y p) i ∧ ent (ent c q) i = ent (ent c p) i))) := by
    refine indF (P := fun k => ∀ p, p < len y → len (ent y p) = k → ∀ i, i < k → ∃ q, q < len y ∧ ∃ r, r < len y ∧ (PreP y q r ∧ (len (ent y r) = i ∧ (ent (ent y q) i = ent (ent y p) i ∧ ent (ent c q) i = ent (ent c p) i)))) (by unfold PreP; bdd [Fn0.len, Fn0.ent])
      (fun p hp e i hi => absurd hi (not_lt_zero i)) fun k ih p hp e i hi => ?_
    obtain ⟨q, hq, a⟩ := pred hp e
    have eq : len (ent y q) = k := add_right_cancel (a.1.symm.trans e)
    rcases (lt_succ _ _).mp hi with j | rfl
    · obtain ⟨q', h1, r, h2, h3, h4, h5, h6⟩ := ih q hq eq i j
      exact ⟨q', h1, r, h2, h3, h4, h5.trans (a.2 i (eq ▸ j)), h6.trans ((key hp hq a).2 i ((lens k q hq eq).symm ▸ j))⟩
    · exact ⟨p, hp, q, hq, a, eq, rfl, rfl⟩
  refine ⟨⟨h.tup.seq, h.tup.len⟩, fun p hp => ⟨(V hp).1, lens _ p hp rfl, fun i hi => (V hp).2.1 i ((lens _ p hp rfl).symm ▸ hi)⟩, fun p hp i hi q hq j hj => ?_, h.map, fun q hq => ?_⟩
  · obtain ⟨p₁, hp₁, p₂, hp₂, a, a1, a2, a3⟩ := last _ p hp rfl i hi
    obtain ⟨q₁, hq₁, q₂, hq₂, b, b1, b2, b3⟩ := last _ q hq rfl j hj
    have a' := key hp₁ hp₂ a; have b' := key hq₁ hq₂ b
    have E := (one_eas l (W hq₁) (W hq₂) b.1 b.2 (W hp₁) (W hp₂) a.1 a.2).symm.trans ((h.eas q₂ hq₂ q₁ hq₁ p₂ hp₂ p₁ hp₁ (lt hq₁ hq₂ b).le (lt hp₁ hp₂ a).le).trans (one_eas l (V hq₁) (V hq₂) b'.1 b'.2 (V hp₁) (V hp₂) a'.1 a'.2))
    rw [lens _ q₂ hq₂ rfl, lens _ p₂ hp₂ rfl, a1, b1, a2, a3, b2, b3] at E
    exact not_iff_not.mp E
  · exact not_iff_not.mp ((val_iff l hB (W hq)).symm.trans ((h.val q hq).trans (val_iff l hB (V hq))))

/-- **Copies of a closed tuple**, by exponents. -/
theorem copB_iff (l : Lin D L) (hB : B ∈ Pw D L) (hy : ClosedB D L B y) : CopB D L B y c ↔ CopF D L B y c := ⟨fun h => h.form l hB hy, fun h => h.cop l hy.tup hB⟩
end

end LogicUnity.CrossRepo.WeakBase
