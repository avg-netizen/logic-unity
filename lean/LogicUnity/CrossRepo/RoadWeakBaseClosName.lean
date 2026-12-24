import LogicUnity.CrossRepo.RoadWeakBaseClosFirst

/-!
# WEAK BASE: the order of the names over a linear order of a model

In every model of RCA₀. The names of the calculus with order, sums and marks are the nonincreasing lists of terms; a term is a seed or "no seed" with a nonincreasing list of numbers. Here they are codes
of sequences inside the model; their lengths and exponents may be nonstandard.

* `LexS`, `LexL`: the lexicographic order of sequences. `lex_lin`: it is linear. `Pw D L`: the nonincreasing sequences.
* `TD`, `TL`: the terms and their order. `NmD D L`, `NmL L`: the names over (D, L) and their order. `names_lin`: **for every linear order of the model the names are a set of the model, and their order is a linear order
  of the model.**
* `PI`: a relation that respects order and equality in both directions. `PI.seq`, `PI.term`: it lifts to sequences and to names. `cut_PI`: the sum of names respects it.
* `seq_le`: replacing entries by smaller ones makes a sequence smaller.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Lexicographic order -/

/-- The lexicographic order of sequences; a proper initial part is smaller. -/
def LexS (L : Set 𝔐.N) (s t : 𝔐.N) : Prop := ∃ k, k < len t ∧ (k ≤ len s ∧ (∀ i, i < k → ent s i = ent t i) ∧ (k = len s ∨ k < len s ∧ Less L (ent s k) (ent t k)))
def LexL (L : Set 𝔐.N) : Set 𝔐.N := relSet (LexS L)

theorem lexL {L : Set 𝔐.N} {s t : 𝔐.N} : Less (LexL L) s t ↔ LexS L s t := mem_relSet

theorem Fn0.lexS {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => LexS L (a v) (b v) := by
  refine Sig0.app2 (P := LexS L) ?_ ha hb
  unfold LexS; bdd [Fn0.len, Fn0.ent, Fn0.less]
theorem lexL_mem {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) : LexL L ∈ 𝔐.sets := relSet_mem (Fn0.lexS hL (.var 0) (.var 1))

/-- All sequences with entries in D. -/
def Sq (D : Set 𝔐.N) : Set 𝔐.N := {s | IsSeq s ∧ ∀ i, i < len s → ent s i ∈ D}
/-- **The nonincreasing sequences.** -/
def Pw (D L : Set 𝔐.N) : Set 𝔐.N := {s | IsSeq s ∧ (∀ i, i < len s → ent s i ∈ D) ∧ ∀ i, i < len s → ∀ j, j < i → ¬ Less L (ent s j) (ent s i)}

theorem lex_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (Sq D) (LexL L) where
  dom := by have := l.dom; exact set0 (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent])
  graph := lexL_mem l.graph
  irr s hs h := by
    obtain ⟨k, h1, -, -, h | ⟨-, h⟩⟩ := lexL.mp h
    exacts [h1.ne h, l.irr _ (hs.2 k h1) h]
  tr r s t hr hs ht h h' := by
    obtain ⟨k, h1, h2, h3, h4⟩ := lexL.mp h
    obtain ⟨k', k1, k2, k3, k4⟩ := lexL.mp h'
    refine lexL.mpr ?_
    rcases lt_trichotomy k k' with c | rfl | c
    · refine ⟨k, c.trans k1, h2, fun i hi => (h3 i hi).trans (k3 i (hi.trans c)), h4.imp_right fun q => ⟨q.1, ?_⟩⟩
      rw [← k3 k c]; exact q.2
    · refine ⟨k, k1, h2, fun i hi => (h3 i hi).trans (k3 i hi), h4.imp_right fun q => ⟨q.1, ?_⟩⟩
      rcases k4 with z | z
      · exact absurd h1 (z ▸ RCA0.irrefl _)
      · exact l.tr _ _ _ (hr.2 k q.1) (hs.2 k h1) (ht.2 k k1) q.2 z.2
    · rcases k4 with z | z
      · exact absurd (c.trans h1) (z ▸ RCA0.irrefl _)
      · refine ⟨k', k1, c.le.trans h2, fun i hi => (h3 i (hi.trans c)).trans (k3 i hi), .inr ⟨c.trans_le h2, ?_⟩⟩
        rw [h3 k' c]; exact z.2
  tot s t hs ht := by
    by_cases c : ∃ k, ¬ (k < len s ∧ k < len t ∧ ent s k = ent t k)
    · obtain ⟨k, hk, mk⟩ : ∃ k, ¬ (k < len s ∧ k < len t ∧ ent s k = ent t k) ∧ ∀ y, y < k → ¬ ¬ (y < len s ∧ y < len t ∧ ent s y = ent t y) :=
        c.elim fun a ha => sig_least (P := fun k => ¬ (k < len s ∧ k < len t ∧ ent s k = ent t k)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) ha
      have mk (y) (h : y < k) := not_not.mp (mk y h)
      have ks : k ≤ len s := not_lt.mp fun h => RCA0.irrefl _ (mk _ h).1
      have kt : k ≤ len t := not_lt.mp fun h => RCA0.irrefl _ (mk _ h).2.1
      rcases ks.eq_or_lt with e | ls <;> rcases kt.eq_or_lt with e' | lt'
      · exact .inr (.inl (seq_ext hs.1 ht.1 (e.symm.trans e') fun i hi => (mk i (e ▸ hi)).2.2))
      · exact .inl (lexL.mpr ⟨k, lt', ks, fun i hi => (mk i hi).2.2, .inl e⟩)
      · exact .inr (.inr (lexL.mpr ⟨k, ls, kt, fun i hi => (mk i hi).2.2.symm, .inl e'⟩))
      · rcases l.tot _ _ (hs.2 k ls) (ht.2 k lt') with z | z | z
        · exact .inl (lexL.mpr ⟨k, lt', ks, fun i hi => (mk i hi).2.2, .inr ⟨ls, z⟩⟩)
        · exact absurd ⟨ls, lt', z⟩ hk
        · exact .inr (.inr (lexL.mpr ⟨k, ls, kt, fun i hi => (mk i hi).2.2.symm, .inr ⟨lt', z⟩⟩))
    · push Not at c
      exact absurd (c (len s)).1 (RCA0.irrefl _)

theorem Lin.sub {D D' L : Set 𝔐.N} (l : Lin D L) (h : D' ∈ 𝔐.sets) (s : ∀ x, x ∈ D' → x ∈ D) : Lin D' L :=
  ⟨h, l.graph, fun x hx => l.irr x (s x hx), fun x y z hx hy hz => l.tr x y z (s x hx) (s y hy) (s z hz), fun x y hx hy => l.tot x y (s x hx) (s y hy)⟩

theorem pw_mem {D L : Set 𝔐.N} (l : Lin D L) : Pw D L ∈ 𝔐.sets := by have := l.dom; have := l.graph; exact set0 (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less])
theorem pw_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (Pw D L) (LexL L) := (lex_lin l).sub (pw_mem l) fun _ h => ⟨h.1, h.2.1⟩

/-! ### Terms and names -/

variable (𝔐) in
/-- The order of the numbers of the model. -/
def NLt : Set 𝔐.N := relSet fun x y => x < y
theorem nlt {x y : 𝔐.N} : Less (NLt 𝔐) x y ↔ x < y := mem_relSet
theorem nlt_lin : Lin (Set.univ : Set 𝔐.N) (NLt 𝔐) where
  dom := (Set.setOf_true (α := 𝔐.N)) ▸ (by have := set0 (𝔐 := 𝔐) (P := fun x => x = x) (by bdd); simpa using this)
  graph := relSet_mem (by bdd)
  irr _ _ h := RCA0.irrefl _ (nlt.mp h)
  tr _ _ _ _ _ _ h k := nlt.mpr ((nlt.mp h).trans (nlt.mp k))
  tot x y _ _ := by rcases lt_trichotomy x y with h | h | h; exacts [.inl (nlt.mpr h), .inr (.inl h), .inr (.inr (nlt.mpr h))]

/-- Seeds with a new least element: 0 is "no seed", x + 1 is the seed x. -/
def OLt (L : Set 𝔐.N) (a b : 𝔐.N) : Prop := (a = 0 ∧ ¬ b = 0) ∨ ∃ x, x < a ∧ ∃ y, y < b ∧ (a = x + 1 ∧ b = y + 1 ∧ Less L x y)
def ODom (D : Set 𝔐.N) (a : 𝔐.N) : Prop := a = 0 ∨ ∃ x, x < a ∧ (a = x + 1 ∧ x ∈ D)

/-- The terms: a seed or none, and a nonincreasing list of numbers. -/
def TD (D : Set 𝔐.N) : Set 𝔐.N := {t | t = pair (fst t) (snd t) ∧ ODom D (fst t) ∧ snd t ∈ Pw Set.univ (NLt 𝔐)}
def TLt (L : Set 𝔐.N) (t t' : 𝔐.N) : Prop := OLt L (fst t) (fst t') ∨ fst t = fst t' ∧ Less (LexL (NLt 𝔐)) (snd t) (snd t')
def TL (L : Set 𝔐.N) : Set 𝔐.N := relSet (TLt L)
theorem tl_iff {L : Set 𝔐.N} {t t' : 𝔐.N} : Less (TL L) t t' ↔ TLt L t t' := mem_relSet

theorem olt_succ {L : Set 𝔐.N} {x y : 𝔐.N} : OLt L (x + 1) (y + 1) ↔ Less L x y := by
  constructor
  · rintro (⟨h, -⟩ | ⟨a, -, b, -, h1, h2, h⟩)
    · exact absurd h (succ_ne_zero _)
    · rw [succ_inj _ _ h1, succ_inj _ _ h2]; exact h
  · exact fun h => .inr ⟨x, lt_succ_self x, y, lt_succ_self y, rfl, rfl, h⟩
theorem olt_zero {L : Set 𝔐.N} (a : 𝔐.N) : ¬ OLt L a 0 := by
  rintro (⟨-, h⟩ | ⟨x, -, y, h, -⟩)
  exacts [h rfl, not_lt_zero _ h]
theorem zero_olt {L : Set 𝔐.N} (y : 𝔐.N) : OLt L 0 (y + 1) := .inl ⟨rfl, succ_ne_zero _⟩

theorem td_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (TD D) (TL L) := by
  have hD := l.dom; have hL := l.graph
  have p := pw_lin (nlt_lin (𝔐 := 𝔐))
  have hp := p.dom; have hq := p.graph
  have irrO {a : 𝔐.N} (h : ODom D a) : ¬ OLt L a a := by
    rcases h with rfl | ⟨x, -, rfl, hx⟩
    exacts [olt_zero _, fun k => l.irr x hx (olt_succ.mp k)]
  refine ⟨set0 (by unfold ODom; bdd [Fn0.memF hp, Fn0.fst, Fn0.snd]), relSet_mem (by unfold TLt OLt; bdd [Fn0.less hq, Fn0.fst, Fn0.snd, Fn0.less]), fun t ht h => ?_, fun r s t hr hs ht h k => tl_iff.mpr ?_, fun s t hs ht => ?_⟩
  · rcases tl_iff.mp h with h | h
    exacts [irrO ht.2.1 h, p.irr _ ht.2.2 h.2]
  · rcases tl_iff.mp h with h | h <;> rcases tl_iff.mp k with k | k
    · refine .inl ?_
      obtain ⟨-, hr, -⟩ := hr; obtain ⟨-, hs, -⟩ := hs; obtain ⟨-, ht, -⟩ := ht
      rcases ht with e | ⟨z, -, ez, hz⟩
      · rw [e] at k; exact absurd k (olt_zero _)
      rcases hs with e | ⟨y, -, ey, hy⟩
      · rw [e] at h; exact absurd h (olt_zero _)
      rcases hr with e | ⟨x, -, ex, hx⟩
      · rw [e, ez]; exact zero_olt _
      rw [ex, ey] at h; rw [ey, ez] at k; rw [ex, ez]
      exact olt_succ.mpr (l.tr _ _ _ hx hy hz (olt_succ.mp h) (olt_succ.mp k))
    · exact .inl (k.1 ▸ h)
    · exact .inl (h.1 ▸ k)
    · exact .inr ⟨h.1.trans k.1, p.tr _ _ _ hr.2.2 hs.2.2 ht.2.2 h.2 k.2⟩
  · have : OLt L (fst s) (fst t) ∨ fst s = fst t ∨ OLt L (fst t) (fst s) := by
      obtain ⟨-, hs, -⟩ := hs; obtain ⟨-, ht, -⟩ := ht
      rcases hs with e | ⟨x, -, ex, hx⟩ <;> rcases ht with e' | ⟨y, -, ey, hy⟩
      · exact .inr (.inl (e.trans e'.symm))
      · rw [e, ey]; exact .inl (zero_olt _)
      · rw [ex, e']; exact .inr (.inr (zero_olt _))
      · rw [ex, ey]
        rcases l.tot x y hx hy with h | h | h
        exacts [.inl (olt_succ.mpr h), .inr (.inl (by rw [h])), .inr (.inr (olt_succ.mpr h))]
    rcases this with h | h | h
    · exact .inl (tl_iff.mpr (.inl h))
    · rcases p.tot _ _ hs.2.2 ht.2.2 with k | k | k
      exacts [.inl (tl_iff.mpr (.inr ⟨h, k⟩)), .inr (.inl (by rw [hs.1, ht.1, h, k])), .inr (.inr (tl_iff.mpr (.inr ⟨h.symm, k⟩)))]
    · exact .inr (.inr (tl_iff.mpr (.inl h)))

/-- **The names over (D, L)** and their order. -/
def NmD (D L : Set 𝔐.N) : Set 𝔐.N := Pw (TD D) (TL L)
def NmL (L : Set 𝔐.N) : Set 𝔐.N := LexL (TL L)

/-- **For every linear order of a model of RCA₀ the names over it are a linear order of the model.** -/
theorem names_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (NmD D L) (NmL L) := pw_lin (td_lin l)

/-! ### Relations that respect the order -/

/-- R respects order and equality, in both directions. -/
def PI (L L' : Set 𝔐.N) (R : 𝔐.N → 𝔐.N → Prop) : Prop := ∀ x x' y y', R x x' → R y y' → ((Less L x y ↔ Less L' x' y') ∧ (x = y ↔ x' = y'))

theorem PI.symm {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) : PI L' L fun x y => R y x := fun _ _ _ _ a b => ⟨(h _ _ _ _ a b).1.symm, (h _ _ _ _ a b).2.symm⟩

/-- The same length, and R between the entries. -/
def SeqR (R : 𝔐.N → 𝔐.N → Prop) (s s' : 𝔐.N) : Prop := IsSeq s ∧ IsSeq s' ∧ len s = len s' ∧ ∀ i, i < len s → R (ent s i) (ent s' i)

theorem SeqR.symm {R : 𝔐.N → 𝔐.N → Prop} {s s' : 𝔐.N} (h : SeqR R s s') : SeqR (fun x y => R y x) s' s := ⟨h.2.1, h.1, h.2.2.1.symm, fun i hi => h.2.2.2 i (h.2.2.1 ▸ hi)⟩

theorem Fn0.seqR {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => SeqR R (a v) (b v) := by
  refine Sig0.app2 (P := SeqR R) ?_ ha hb
  unfold SeqR; bdd [Fn0.isSeq, Fn0.len, Fn0.ent, h.app2]

theorem PI.lex {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {s s' t t' : 𝔐.N} (a : SeqR R s s') (b : SeqR R t t') (k : LexS L s t) : LexS L' s' t' := by
  obtain ⟨-, -, a1, a2⟩ := a; obtain ⟨-, -, b1, b2⟩ := b
  obtain ⟨k, k1, k2, k3, k4⟩ := k
  refine ⟨k, b1 ▸ k1, a1 ▸ k2, fun i hi => (h _ _ _ _ (a2 i (hi.trans_le k2)) (b2 i (hi.trans k1))).2.mp (k3 i hi), ?_⟩
  exact k4.imp (fun z => z.trans a1) fun z => ⟨a1 ▸ z.1, (h _ _ _ _ (a2 k z.1) (b2 k k1)).1.mp z.2⟩
theorem PI.eq {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {s s' t t' : 𝔐.N} (a : SeqR R s s') (b : SeqR R t t') (k : s = t) : s' = t' := by
  subst k
  exact seq_ext a.2.1 b.2.1 (a.2.2.1.symm.trans b.2.2.1) fun i hi => (h _ _ _ _ (a.2.2.2 i (a.2.2.1 ▸ hi)) (b.2.2.2 i (a.2.2.1 ▸ hi))).2.mp rfl

/-- **Lifting to sequences.** -/
theorem PI.seq {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) : PI (LexL L) (LexL L') (SeqR R) := fun _ _ _ _ a b =>
  ⟨⟨fun k => lexL.mpr (h.lex a b (lexL.mp k)), fun k => lexL.mpr (h.symm.lex a.symm b.symm (lexL.mp k))⟩, ⟨h.eq a b, h.symm.eq a.symm b.symm⟩⟩

/-- Seeds are related by S, the numbers of the lists by M. -/
def TR (S M : 𝔐.N → 𝔐.N → Prop) (t t' : 𝔐.N) : Prop :=
  t = pair (fst t) (snd t) ∧ t' = pair (fst t') (snd t') ∧ ((fst t = 0 ∧ fst t' = 0) ∨ ∃ s, s < fst t ∧ ∃ x, x < fst t' ∧ (fst t = s + 1 ∧ fst t' = x + 1 ∧ S s x)) ∧ SeqR M (snd t) (snd t')

theorem Fn0.tr {S M : 𝔐.N → 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) (hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => M (v 0) (v 1)) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) :
    Sig0 𝔐 fun v => TR S M (a v) (b v) := by
  refine Sig0.app2 (P := TR S M) ?_ ha hb
  unfold TR; bdd [Fn0.fst, Fn0.snd, hS.app2, Fn0.seqR hM]

theorem PI.term {L L' : Set 𝔐.N} {S M : 𝔐.N → 𝔐.N → Prop} (h : PI L L' S) (k : PI (NLt 𝔐) (NLt 𝔐) M) : PI (TL L) (TL L') (TR S M) := by
  intro t t' r r' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  obtain ⟨m1, m2⟩ := k.seq _ _ _ _ a4 b4
  have O : (OLt L (fst t) (fst r) ↔ OLt L' (fst t') (fst r')) ∧ (fst t = fst r ↔ fst t' = fst r') := by
    rcases a3 with ⟨e, e'⟩ | ⟨s, -, x, -, e, e', q⟩ <;> rcases b3 with ⟨d, d'⟩ | ⟨s2, -, x2, -, d, d', q2⟩ <;> rw [e, e', d, d']
    · exact ⟨iff_of_false (olt_zero _) (olt_zero _), Iff.rfl⟩
    · exact ⟨iff_of_true (zero_olt _) (zero_olt _), iff_of_false (succ_ne_zero _).symm (succ_ne_zero _).symm⟩
    · exact ⟨iff_of_false (olt_zero _) (olt_zero _), iff_of_false (succ_ne_zero _) (succ_ne_zero _)⟩
    · obtain ⟨h1, h2⟩ := h _ _ _ _ q q2
      exact ⟨olt_succ.trans (h1.trans olt_succ.symm), ⟨fun z => by rw [h2.mp (succ_inj _ _ z)], fun z => by rw [h2.mpr (succ_inj _ _ z)]⟩⟩
  refine ⟨tl_iff.trans (Iff.trans ?_ tl_iff.symm), ?_⟩
  · unfold TLt; rw [O.1, O.2, m1]
  · constructor
    · intro e; rw [a2, b2, O.2.mp (congrArg fst e), m2.mp (congrArg snd e)]
    · intro e; rw [a1, b1, O.2.mpr (congrArg fst e), m2.mpr (congrArg snd e)]

/-- **Smaller entries, smaller sequence.** -/
theorem seq_le {L : Set 𝔐.N} {R R' : 𝔐.N → 𝔐.N → Prop} (h : ∀ x u v, R x u → R' x v → ¬ Less L v u) {s t t' : 𝔐.N} (a : SeqR R s t) (b : SeqR R' s t') : ¬ Less (LexL L) t' t := by
  intro k
  obtain ⟨k, k1, -, -, z | ⟨-, z⟩⟩ := lexL.mp k
  · rw [z, ← b.2.2.1, a.2.2.1] at k1; exact RCA0.irrefl _ k1
  · have hk : k < len s := a.2.2.1 ▸ k1
    exact h _ _ _ (a.2.2.2 k hk) (b.2.2.2 k hk) z
theorem term_le {L : Set 𝔐.N} {S S' M M' : 𝔐.N → 𝔐.N → Prop} (h : ∀ x u v, S x u → S' x v → ¬ Less L v u) (k : ∀ x u v, M x u → M' x v → ¬ v < u) (t u v : 𝔐.N) (a : TR S M t u) (b : TR S' M' t v) :
    ¬ Less (TL L) v u := by
  obtain ⟨-, -, a3, a4⟩ := a; obtain ⟨-, -, b3, b4⟩ := b
  intro z
  rcases tl_iff.mp z with z | z
  · rcases a3 with ⟨-, e'⟩ | ⟨s, -, x, -, e, e', q⟩
    · rw [e'] at z; exact olt_zero _ z
    · rcases b3 with ⟨d, -⟩ | ⟨s2, -, x2, -, d, d', q2⟩
      · exact succ_ne_zero _ (e.symm.trans d)
      · rw [e', d'] at z
        obtain rfl := succ_inj _ _ (e.symm.trans d)
        exact h _ _ _ q q2 (olt_succ.mp z)
  · exact seq_le (fun x u v p q r => k x u v p q (nlt.mp r)) a4 b4 z.2

/-! ### Sums -/

/-- The entries of the nonincreasing sequence a that are not below t are the first k. -/
def Cut (L : Set 𝔐.N) (a t k : 𝔐.N) : Prop := k ≤ len a ∧ (∀ i, i < k → ¬ Less L (ent a i) t) ∧ ∀ i, i < len a → k ≤ i → Less L (ent a i) t
/-- **c = a + b** for nonincreasing sequences: keep the entries of a that are not below the first one of b, then b. -/
def AddR (L : Set 𝔐.N) (a b c : 𝔐.N) : Prop :=
  (len b = 0 ∧ c = a) ∨ (¬ len b = 0 ∧ ∃ k, k < len a + 1 ∧ (Cut L a (ent b 0) k ∧ len c = k + len b ∧ (∀ i, i < k → ent c i = ent a i) ∧ ∀ i, i < len b → ent c (k + i) = ent b i))
/-- c = a + [j]. -/
def PutR (L : Set 𝔐.N) (a j c : 𝔐.N) : Prop := ∃ k, k < len a + 1 ∧ (Cut L a j k ∧ len c = k + 1 ∧ (∀ i, i < k → ent c i = ent a i) ∧ ent c k = j)

theorem Fn0.cut {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Cut L (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Cut L) ?_ ha hb hc
  unfold Cut; bdd [Fn0.len, Fn0.ent, Fn0.less]
theorem Fn0.addR {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => AddR L (a v) (b v) (c v) := by
  refine Sig0.app3 (P := AddR L) ?_ ha hb hc
  unfold AddR; bdd [Fn0.len, Fn0.ent, Fn0.cut]
theorem Fn0.putR {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => PutR L (a v) (b v) (c v) := by
  refine Sig0.app3 (P := PutR L) ?_ ha hb hc
  unfold PutR; bdd [Fn0.len, Fn0.ent, Fn0.cut]

theorem cut_PI {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {a a' t t' k : 𝔐.N} (ha : SeqR R a a') (ht : R t t') (c : Cut L a t k) : Cut L' a' t' k := by
  obtain ⟨-, -, a1, a2⟩ := ha
  exact ⟨a1 ▸ c.1, fun i hi z => c.2.1 i hi ((h _ _ _ _ (a2 i (hi.trans_le c.1)) ht).1.mpr z), fun i hi z => (h _ _ _ _ (a2 i (a1 ▸ hi)) ht).1.mp (c.2.2 i (a1 ▸ hi) z)⟩

theorem add_mp {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {a a' b b' c c' : 𝔐.N} (ha : SeqR R a a') (hb : SeqR R b b') (hc : SeqR R c c') (k : AddR L a b c) : AddR L' a' b' c' := by
  rcases k with ⟨k1, k2⟩ | ⟨k1, k, k2, k3, k4, k5, k6⟩
  · exact .inl ⟨hb.2.2.1 ▸ k1, h.eq hc ha k2⟩
  · have b0 : 0 < len b := pos_iff_ne_zero.mpr k1
    refine .inr ⟨hb.2.2.1 ▸ k1, k, ha.2.2.1 ▸ k2, cut_PI h ha (hb.2.2.2 0 b0) k3, by rw [← hc.2.2.1, k4, hb.2.2.1], fun i hi => ?_, fun i hi => ?_⟩
    · exact (h _ _ _ _ (hc.2.2.2 i (k4 ▸ hi.trans_le le_self_add)) (ha.2.2.2 i (hi.trans_le k3.1))).2.mp (k5 i hi)
    · have hi := hb.2.2.1 ▸ hi
      exact (h _ _ _ _ (hc.2.2.2 (k + i) (k4 ▸ add_lt_add_right hi k)) (hb.2.2.2 i hi)).2.mp (k6 i hi)
/-- **Sums respect the relations.** -/
theorem add_PI {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {a a' b b' c c' : 𝔐.N} (ha : SeqR R a a') (hb : SeqR R b b') (hc : SeqR R c c') : AddR L a b c ↔ AddR L' a' b' c' :=
  ⟨add_mp h ha hb hc, add_mp h.symm ha.symm hb.symm hc.symm⟩

theorem put_mp {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {a a' j j' c c' : 𝔐.N} (ha : SeqR R a a') (hj : R j j') (hc : SeqR R c c') (k : PutR L a j c) : PutR L' a' j' c' := by
  obtain ⟨k, k2, k3, k4, k5, k6⟩ := k
  refine ⟨k, ha.2.2.1 ▸ k2, cut_PI h ha hj k3, hc.2.2.1 ▸ k4, fun i hi => ?_, ?_⟩
  · exact (h _ _ _ _ (hc.2.2.2 i (k4 ▸ hi.trans (lt_succ_self k))) (ha.2.2.2 i (hi.trans_le k3.1))).2.mp (k5 i hi)
  · exact (h _ _ _ _ (hc.2.2.2 k (k4 ▸ lt_succ_self k)) hj).2.mp k6
theorem put_PI {L L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (h : PI L L' R) {a a' j j' c c' : 𝔐.N} (ha : SeqR R a a') (hj : R j j') (hc : SeqR R c c') : PutR L a j c ↔ PutR L' a' j' c' :=
  ⟨put_mp h ha hj hc, put_mp h.symm ha.symm hj hc.symm⟩

end LogicUnity.CrossRepo.WeakBase
