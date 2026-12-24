import LogicUnity.CrossRepo.RoadWeakBaseClosName

/-!
# WEAK BASE: copies of closed tuples of names, in every model of RCA₀

The relations of the level of closed sets on names (compare `fsN` in `RoadCrossRootMainMeasStrName`): a + b = c, closed, 1, indecomposable, x·m = y for a mark m, mark, consecutive marks.

* `Pat D L y`: y is a finite increasing tuple of names over (D, L) whose set is closed. **A pattern is given by such a tuple**; `Same`: two tuples have the same relations; `Cop`: c is a copy of y.
* `copy_ren`: **every copy arises by renaming the seeds and the marks**: a copy is determined by its seeds and marks. Induction over the places, for a bounded formula.
* `ren_copy`: **every renaming that respects the order of the seeds, the order of the marks, successive marks and the first mark gives a copy.** `ren_le`: smaller seeds and marks give smaller names.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The relations -/

/-- The name of 1. -/
def One (x : 𝔐.N) : Prop := len x = 1 ∧ (fst (ent x 0) = 0 ∧ len (snd (ent x 0)) = 0)
/-- 0, 1 and the seeds. -/
def ClP (x : 𝔐.N) : Prop := len x = 0 ∨ (len x = 1 ∧ len (snd (ent x 0)) = 0)
/-- The name of the mark number j: ω^(ω^j). -/
def Mrk (j x : 𝔐.N) : Prop := len x = 1 ∧ (fst (ent x 0) = 0 ∧ (len (snd (ent x 0)) = 1 ∧ ent (snd (ent x 0)) 0 = j))
/-- The name of the seed s. -/
def SeedAt (s x : 𝔐.N) : Prop := len x = 1 ∧ (fst (ent x 0) = s + 1 ∧ len (snd (ent x 0)) = 0)
def IsM (x : 𝔐.N) : Prop := ∃ j, j < x + 1 ∧ Mrk j x
/-- c = a·(mark number j). -/
def MulR (j a c : 𝔐.N) : Prop := (len a = 0 ∧ len c = 0) ∨ (¬ len a = 0 ∧ (len c = 1 ∧ (fst (ent c 0) = fst (ent a 0) ∧ PutR (NLt 𝔐) (snd (ent a 0)) j (snd (ent c 0)))))
def TimesR (a x c : 𝔐.N) : Prop := ∃ j, j < x + 1 ∧ (Mrk j x ∧ MulR j a c)
def Nxt (a b : 𝔐.N) : Prop := (One a ∧ Mrk 0 b) ∨ ∃ j, j < a + 1 ∧ (Mrk j a ∧ Mrk (j + 1) b)

theorem Mrk.lt {j x : 𝔐.N} (h : Mrk j x) : j < x + 1 := by rw [← h.2.2.2]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans ((snd_le _).trans (ent_le _ _)))
theorem Mrk.uniq {i j x : 𝔐.N} (h : Mrk i x) (k : Mrk j x) : i = j := h.2.2.2.symm.trans k.2.2.2
theorem SeedAt.uniq {i j x : 𝔐.N} (h : SeedAt i x) (k : SeedAt j x) : i = j := succ_inj _ _ (h.2.1.symm.trans k.2.1)
theorem SeedAt.lt {j x : 𝔐.N} (h : SeedAt j x) : j < x + 1 := (lt_succ_self j).trans_le (by rw [← h.2.1]; exact (fst_le _).trans ((ent_le _ _).trans (lt_succ_self x).le))

section
variable {a b c d : (Fin n → 𝔐.N) → 𝔐.N}
theorem Fn0.one (ha : Fn0 a) : Sig0 𝔐 fun v => One (a v) := by refine Sig0.app1 (P := One) ?_ ha; unfold One; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Fn0.clP (ha : Fn0 a) : Sig0 𝔐 fun v => ClP (a v) := by refine Sig0.app1 (P := ClP) ?_ ha; unfold ClP; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Fn0.mrk (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Mrk (a v) (b v) := by refine Sig0.app2 (P := Mrk) ?_ ha hb; unfold Mrk; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Fn0.seedAt (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => SeedAt (a v) (b v) := by refine Sig0.app2 (P := SeedAt) ?_ ha hb; unfold SeedAt; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Fn0.isM (ha : Fn0 a) : Sig0 𝔐 fun v => IsM (a v) := by refine Sig0.app1 (P := IsM) ?_ ha; unfold IsM; bdd [Fn0.mrk]
theorem Fn0.timesR (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => TimesR (a v) (b v) (c v) := by
  refine Sig0.app3 (P := TimesR) ?_ ha hb hc
  have := (nlt_lin (𝔐 := 𝔐)).graph
  unfold TimesR MulR; bdd [Fn0.mrk, Fn0.putR, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Fn0.nxt (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Nxt (a v) (b v) := by refine Sig0.app2 (P := Nxt) ?_ ha hb; unfold Nxt; bdd [Fn0.mrk, Fn0.one]
end

/-- **The first n entries of c and of c' have the same relations.** -/
structure Same (L L' : Set 𝔐.N) (n c c' : 𝔐.N) : Prop where
  sum : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (AddR (TL L) (ent c a) (ent c b) (ent c d) ↔ AddR (TL L') (ent c' a) (ent c' b) (ent c' d))
  closed : ∀ a, a < n → (ClP (ent c a) ↔ ClP (ent c' a))
  one : ∀ a, a < n → (One (ent c a) ↔ One (ent c' a))
  ind : ∀ a, a < n → (len (ent c a) = 1 ↔ len (ent c' a) = 1)
  times : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (TimesR (ent c a) (ent c b) (ent c d) ↔ TimesR (ent c' a) (ent c' b) (ent c' d))
  mark : ∀ a, a < n → (IsM (ent c a) ↔ IsM (ent c' a))
  next : ∀ a, a < n → ∀ b, b < n → (Nxt (ent c a) (ent c b) ↔ Nxt (ent c' a) (ent c' b))

/-- **The set of the entries is closed**: it contains 0 and 1, with A + t also A and t, and with t·m also t and the mark m. -/
structure Closed (n c : 𝔐.N) : Prop where
  zero : ∃ p, p < n ∧ len (ent c p) = 0
  one : ∃ p, p < n ∧ One (ent c p)
  sum : ∀ p, p < n → ∀ k, k < len (ent c p) → len (ent c p) = k + 1 →
    (∃ a, a < n ∧ (len (ent c a) = k ∧ ∀ i, i < k → ent (ent c a) i = ent (ent c p) i)) ∧ ∃ b, b < n ∧ (len (ent c b) = 1 ∧ ent (ent c b) 0 = ent (ent c p) k)
  mul : ∀ p, p < n → len (ent c p) = 1 → ∀ k, k < len (snd (ent (ent c p) 0)) → len (snd (ent (ent c p) 0)) = k + 1 →
    (∃ a, a < n ∧ (len (ent c a) = 1 ∧ (fst (ent (ent c a) 0) = fst (ent (ent c p) 0) ∧ (len (snd (ent (ent c a) 0)) = k ∧ ∀ i, i < k → ent (snd (ent (ent c a) 0)) i = ent (snd (ent (ent c p) 0)) i)))) ∧
      ∃ m, m < n ∧ Mrk (ent (snd (ent (ent c p) 0)) k) (ent c m)

/-- **A pattern**, given by a closed increasing tuple of names over (D, L). -/
def Pat (D L : Set 𝔐.N) (y : 𝔐.N) : Prop := Tup (NmD D L) (NmL L) (len y) y ∧ Closed (len y) y
/-- **c is a copy of y over (D, L)**: an increasing tuple of names with the same relations. L₀ is the order for y. -/
def Cop (L₀ D L : Set 𝔐.N) (y c : 𝔐.N) : Prop := Tup (NmD D L) (NmL L) (len y) c ∧ Same L₀ L (len y) y c

theorem sig_same {L L' : Set 𝔐.N} (h : TL L ∈ 𝔐.sets) (h' : TL L' ∈ 𝔐.sets) {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Same L L' (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Same L L') ?_ ha hb hc
  have e (n c c' : 𝔐.N) : Same L L' n c c' ↔
      (∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (AddR (TL L) (ent c a) (ent c b) (ent c d) ↔ AddR (TL L') (ent c' a) (ent c' b) (ent c' d))) ∧
      (∀ a, a < n → (ClP (ent c a) ↔ ClP (ent c' a))) ∧ (∀ a, a < n → (One (ent c a) ↔ One (ent c' a))) ∧ (∀ a, a < n → (len (ent c a) = 1 ↔ len (ent c' a) = 1)) ∧
      (∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (TimesR (ent c a) (ent c b) (ent c d) ↔ TimesR (ent c' a) (ent c' b) (ent c' d))) ∧
      (∀ a, a < n → (IsM (ent c a) ↔ IsM (ent c' a))) ∧ (∀ a, a < n → ∀ b, b < n → (Nxt (ent c a) (ent c b) ↔ Nxt (ent c' a) (ent c' b))) :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
  simp only [e]
  bdd [Fn0.addR h, Fn0.addR h', Fn0.clP, Fn0.one, Fn0.isM, Fn0.timesR, Fn0.nxt, Fn0.len, Fn0.ent]
theorem sig_closed {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Closed (a v) (b v) := by
  refine Sig0.app2 (P := Closed) ?_ ha hb
  have e (n c : 𝔐.N) : Closed n c ↔ (∃ p, p < n ∧ len (ent c p) = 0) ∧ (∃ p, p < n ∧ One (ent c p)) ∧ (∀ p, p < n → ∀ k, k < len (ent c p) → len (ent c p) = k + 1 →
      (∃ a, a < n ∧ (len (ent c a) = k ∧ ∀ i, i < k → ent (ent c a) i = ent (ent c p) i)) ∧ ∃ b, b < n ∧ (len (ent c b) = 1 ∧ ent (ent c b) 0 = ent (ent c p) k)) ∧
      ∀ p, p < n → len (ent c p) = 1 → ∀ k, k < len (snd (ent (ent c p) 0)) → len (snd (ent (ent c p) 0)) = k + 1 →
        (∃ a, a < n ∧ (len (ent c a) = 1 ∧ (fst (ent (ent c a) 0) = fst (ent (ent c p) 0) ∧ (len (snd (ent (ent c a) 0)) = k ∧ ∀ i, i < k → ent (snd (ent (ent c a) 0)) i = ent (snd (ent (ent c p) 0)) i)))) ∧
          ∃ m, m < n ∧ Mrk (ent (snd (ent (ent c p) 0)) k) (ent c m) :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  simp only [e]
  bdd [Fn0.one, Fn0.mrk, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem sig_pat {D L : Set 𝔐.N} (l : Lin D L) {a : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Sig0 𝔐 fun v => Pat D L (a v) := (Fn0.tup (names_lin l) ha.len ha).and (sig_closed ha.len ha)
theorem sig_cop {L₀ D L : Set 𝔐.N} (h : TL L₀ ∈ 𝔐.sets) (l : Lin D L) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Cop L₀ D L (a v) (b v) :=
  (Fn0.tup (names_lin l) ha.len hb).and (sig_same h (td_lin l).graph ha.len ha hb)

/-! ### The order of short names -/

theorem Tup.lt_iff {D L : Set 𝔐.N} (l : Lin D L) {m e i j : 𝔐.N} (h : Tup D L m e) (hi : i < m) (hj : j < m) : Less L (ent e i) (ent e j) ↔ i < j := by
  constructor
  · intro k
    rcases lt_trichotomy i j with c | rfl | c
    exacts [c, absurd k (l.irr _ (h.dom i hi)), absurd k (l.asymm (h.dom j hj) (h.dom i hi) (h.inc i hi j c))]
  · exact h.inc j hj i
theorem Tup.eq_iff {D L : Set 𝔐.N} (l : Lin D L) {m e i j : 𝔐.N} (h : Tup D L m e) (hi : i < m) (hj : j < m) : ent e i = ent e j ↔ i = j := by
  refine ⟨fun k => ?_, fun k => by rw [k]⟩
  rcases lt_trichotomy i j with c | c | c
  · exact absurd (k ▸ h.inc j hj i c) (l.irr _ (h.dom j hj))
  · exact c
  · exact absurd (k ▸ h.inc i hi j c) (l.irr _ (h.dom j hj))

theorem lexS_nil {L : Set 𝔐.N} {s t : 𝔐.N} (h : len t = 0) : ¬ LexS L s t := fun ⟨_, k, _⟩ => not_lt_zero _ (h ▸ k)
theorem lt_one {x : 𝔐.N} (h : x < 1) : x = 0 := by rw [← zero_add (1 : 𝔐.N), lt_succ_le] at h; exact le_antisymm h zero_le
theorem zero_lt_one' : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
theorem lexS_one {L : Set 𝔐.N} {s t : 𝔐.N} (h : len s = 1) (k : len t = 1) : LexS L s t ↔ Less L (ent s 0) (ent t 0) := by
  constructor
  · rintro ⟨i, h1, -, -, h4⟩
    obtain rfl := lt_one (k ▸ h1)
    rcases h4 with c | c
    · exact absurd (c.trans h) zero_lt_one'.ne
    · exact c.2
  · exact fun q => ⟨0, k ▸ zero_lt_one', zero_le, fun i hi => absurd hi (not_lt_zero i), .inr ⟨h ▸ zero_lt_one', q⟩⟩

theorem seedAt_lt {L : Set 𝔐.N} {s t a b : 𝔐.N} (h : SeedAt s a) (k : SeedAt t b) : Less (NmL L) a b ↔ Less L s t := by
  refine lexL.trans ((lexS_one h.1 k.1).trans (tl_iff.trans ?_))
  unfold TLt
  rw [h.2.1, k.2.1, olt_succ]
  exact or_iff_left fun c => lexS_nil k.2.2 (lexL.mp c.2)
theorem mrk_lt {L : Set 𝔐.N} {i j a b : 𝔐.N} (h : Mrk i a) (k : Mrk j b) : Less (NmL L) a b ↔ i < j := by
  refine lexL.trans ((lexS_one h.1 k.1).trans (tl_iff.trans ?_))
  unfold TLt
  rw [h.2.1, k.2.1, lexL, lexS_one h.2.2.1 k.2.2.1, h.2.2.2, k.2.2.2, nlt]
  exact ⟨fun c => c.elim (fun c => absurd c (olt_zero _)) And.right, fun c => .inr ⟨rfl, c⟩⟩

/-! ### Renaming -/

/-- Names related entry by entry. -/
def NR (S M : 𝔐.N → 𝔐.N → Prop) : 𝔐.N → 𝔐.N → Prop := SeqR (TR S M)
/-- Conditions on marks: the first mark, and successive marks. -/
def MC (M : 𝔐.N → 𝔐.N → Prop) : Prop := ∀ j j' i i', M j j' → M i i' → ((j = 0 ↔ j' = 0) ∧ (j = i + 1 ↔ j' = i' + 1))

theorem TR.symm {S M : 𝔐.N → 𝔐.N → Prop} {t t' : 𝔐.N} (h : TR S M t t') : TR (fun x y => S y x) (fun x y => M y x) t' t :=
  ⟨h.2.1, h.1, h.2.2.1.imp (fun h => ⟨h.2, h.1⟩) fun ⟨s, a, x, b, c, d, e⟩ => ⟨x, b, s, a, d, c, e⟩, h.2.2.2.symm⟩
theorem NR.symm {S M : 𝔐.N → 𝔐.N → Prop} {s s' : 𝔐.N} (h : NR S M s s') : NR (fun x y => S y x) (fun x y => M y x) s' s := ⟨h.2.1, h.1, h.2.2.1.symm, fun i hi => (h.2.2.2 i (h.2.2.1 ▸ hi)).symm⟩
theorem MC.symm {M : 𝔐.N → 𝔐.N → Prop} (h : MC M) : MC fun x y => M y x := fun _ _ _ _ a b => ⟨(h _ _ _ _ a b).1.symm, (h _ _ _ _ a b).2.symm⟩

section
variable {S M : 𝔐.N → 𝔐.N → Prop} {x x' : 𝔐.N}
theorem TR.fst0 {t t' : 𝔐.N} (h : TR S M t t') : fst t = 0 → fst t' = 0 := fun e => by
  rcases h.2.2.1 with ⟨-, k⟩ | ⟨s, -, -, -, k, -⟩
  exacts [k, absurd (k.symm.trans e) (succ_ne_zero _)]
theorem NR.first (h : NR S M x x') (k : len x = 1) : TR S M (ent x 0) (ent x' 0) := h.2.2.2 0 (k ▸ zero_lt_one')
theorem NR.one (h : NR S M x x') (k : One x) : One x' := ⟨h.2.2.1 ▸ k.1, (h.first k.1).fst0 k.2.1, (h.first k.1).2.2.2.2.2.1 ▸ k.2.2⟩
theorem NR.clP (h : NR S M x x') (k : ClP x) : ClP x' := by
  rcases k with k | k
  · exact .inl (h.2.2.1 ▸ k)
  · exact .inr ⟨h.2.2.1 ▸ k.1, (h.first k.1).2.2.2.2.2.1 ▸ k.2⟩
theorem NR.mrk (h : NR S M x x') {j : 𝔐.N} (k : Mrk j x) : ∃ j', Mrk j' x' ∧ M j j' := by
  have q := (h.first k.1).2.2.2
  exact ⟨_, ⟨h.2.2.1 ▸ k.1, (h.first k.1).fst0 k.2.1, q.2.2.1 ▸ k.2.2.1, rfl⟩, by have := q.2.2.2 0 (k.2.2.1 ▸ zero_lt_one'); rwa [k.2.2.2] at this⟩
theorem NR.seed (h : NR S M x x') {s : 𝔐.N} (k : SeedAt s x) : ∃ s', SeedAt s' x' ∧ S s s' := by
  have q := h.first k.1
  rcases q.2.2.1 with ⟨e, -⟩ | ⟨s', -, z, -, e1, e2, r⟩
  · exact absurd (k.2.1.symm.trans e) (succ_ne_zero _)
  · obtain rfl := succ_inj _ _ (k.2.1.symm.trans e1)
    exact ⟨z, ⟨h.2.2.1 ▸ k.1, e2, q.2.2.2.2.2.1 ▸ k.2.2⟩, r⟩
theorem NR.isM (h : NR S M x x') (k : IsM x) : IsM x' := by obtain ⟨j, -, k⟩ := k; obtain ⟨j', k', -⟩ := h.mrk k; exact ⟨j', k'.lt, k'⟩
theorem NR.nxt (hM : MC M) {y y' : 𝔐.N} (h : NR S M x x') (h' : NR S M y y') (k : Nxt x y) : Nxt x' y' := by
  rcases k with ⟨k1, k2⟩ | ⟨j, -, k1, k2⟩
  · obtain ⟨j', a, b⟩ := h'.mrk k2
    exact .inl ⟨h.one k1, (hM _ _ _ _ b b).1.mp rfl ▸ a⟩
  · obtain ⟨i, a, b⟩ := h.mrk k1; obtain ⟨i', a', b'⟩ := h'.mrk k2
    exact .inr ⟨i, a.lt, a, (hM _ _ _ _ b' b).2.mp rfl ▸ a'⟩
theorem TR.fst_eq {L L' : Set 𝔐.N} (kS : PI L L' S) {t t' r r' : 𝔐.N} (h : TR S M t t') (k : TR S M r r') (e : fst t = fst r) : fst t' = fst r' := by
  rcases h.2.2.1 with ⟨a, a'⟩ | ⟨s, -, u, -, a, a', q⟩ <;> rcases k.2.2.1 with ⟨b, b'⟩ | ⟨s2, -, u2, -, b, b', q2⟩
  · rw [a', b']
  · exact absurd (b.symm.trans (e.symm.trans a)) (succ_ne_zero _)
  · exact absurd (a.symm.trans (e.trans b)) (succ_ne_zero _)
  · rw [a', b', (kS _ _ _ _ q q2).2.mp (succ_inj _ _ (a.symm.trans (e.trans b)))]
theorem NR.times {L L' : Set 𝔐.N} (kS : PI L L' S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) {y y' z z' : 𝔐.N} (h : NR S M x x') (h' : NR S M y y') (h'' : NR S M z z') (k : TimesR x y z) : TimesR x' y' z' := by
  obtain ⟨j, -, k1, k2⟩ := k
  obtain ⟨j', a, b⟩ := h'.mrk k1
  refine ⟨j', a.lt, a, ?_⟩
  rcases k2 with ⟨k2, k3⟩ | ⟨k2, k3, k4, k5⟩
  · exact .inl ⟨h.2.2.1 ▸ k2, h''.2.2.1 ▸ k3⟩
  · have t := h.2.2.2 0 (pos_iff_ne_zero.mpr k2)
    have t' := h''.first k3
    exact .inr ⟨h.2.2.1 ▸ k2, h''.2.2.1 ▸ k3, t'.fst_eq kS t k4, put_mp kM t.2.2.2 b t'.2.2.2 k5⟩
end

/-- **Renaming keeps the relations.** -/
theorem same_of_ren {L L' : Set 𝔐.N} {S M : 𝔐.N → 𝔐.N → Prop} (kS : PI L L' S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) (hM : MC M) {n y c : 𝔐.N} (h : ∀ p, p < n → NR S M (ent y p) (ent c p)) : Same L L' n y c where
  sum a ha b hb d hd := add_PI (kS.term kM) (h a ha) (h b hb) (h d hd)
  closed a ha := ⟨(h a ha).clP, (h a ha).symm.clP⟩
  one a ha := ⟨(h a ha).one, (h a ha).symm.one⟩
  ind a ha := by rw [(h a ha).2.2.1]
  times a ha b hb d hd := ⟨NR.times kS kM (h a ha) (h b hb) (h d hd), NR.times kS.symm kM.symm (h a ha).symm (h b hb).symm (h d hd).symm⟩
  mark a ha := ⟨(h a ha).isM, (h a ha).symm.isM⟩
  next a ha b hb := ⟨NR.nxt hM (h a ha) (h b hb), NR.nxt hM.symm (h a ha).symm (h b hb).symm⟩

/-- The seeds of y and the seeds of c at the same places. -/
def SR (y c s x : 𝔐.N) : Prop := ∃ p, p < len y ∧ (SeedAt s (ent y p) ∧ SeedAt x (ent c p))
/-- The marks of y and the marks of c at the same places. -/
def MR (y c j j' : 𝔐.N) : Prop := ∃ p, p < len y ∧ (Mrk j (ent y p) ∧ Mrk j' (ent c p))

theorem sig_SR (y c : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => SR y c (v 0) (v 1) := by unfold SR; bdd [Fn0.seedAt, Fn0.ent]
theorem sig_MR (y c : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => MR y c (v 0) (v 1) := by unfold MR; bdd [Fn0.mrk, Fn0.ent]

/-- A relation between seeds that is given at the places of y. -/
theorem seed_ok {D₀ L₀ L : Set 𝔐.N} (l₀ : Lin D₀ L₀) {y : 𝔐.N} (hy : Tup (NmD D₀ L₀) (NmL L₀) (len y) y) {W : 𝔐.N → 𝔐.N → Prop} (irr : ∀ q s x, q < len y → SeedAt s (ent y q) → W q x → ¬ Less L x x)
    (asy : ∀ q r s t x z, q < r → r < len y → SeedAt s (ent y q) → SeedAt t (ent y r) → W q x → W r z → ¬ Less L z x) (uni : ∀ q s x z, q < len y → SeedAt s (ent y q) → W q x → W q z → x = z)
    (inc : ∀ q r s t x z, q < r → r < len y → SeedAt s (ent y q) → SeedAt t (ent y r) → W q x → W r z → Less L x z) : PI L₀ L fun s x => ∃ q, q < len y ∧ (SeedAt s (ent y q) ∧ W q x) := by
  have o := names_lin l₀
  rintro s x t z ⟨q, hq, a, a'⟩ ⟨r, hr, b, b'⟩
  rw [← seedAt_lt a b, hy.lt_iff o hq hr]
  rcases lt_trichotomy q r with h | rfl | h
  · have g := inc q r s t x z h hr a b a' b'
    refine ⟨iff_of_true h g, iff_of_false (fun e => ?_) fun e => irr r t z hr b b' (by rwa [e] at g)⟩
    subst e
    exact (o.irr _ (hy.dom q hq)) ((seedAt_lt a a).mpr ((seedAt_lt a b).mp (hy.inc r hr q h)))
  · obtain rfl := a.uniq b
    obtain rfl := uni q s x z hq a a' b'
    exact ⟨iff_of_false (RCA0.irrefl _) (irr q s x hq a a'), iff_of_true rfl rfl⟩
  · have g := inc r q t s z x h hq b a b' a'
    refine ⟨iff_of_false (lt_asymm h) fun c => asy r q t s z x h hq b a b' a' c, iff_of_false (fun e => ?_) fun e => irr r t z hr b b' (by rwa [e] at g)⟩
    subst e
    exact (o.irr _ (hy.dom r hr)) ((seedAt_lt b b).mpr ((seedAt_lt b a).mp (hy.inc q hq r h)))

/-- A relation between marks that is given at the places of y. -/
theorem mark_ok {D₀ L₀ : Set 𝔐.N} (l₀ : Lin D₀ L₀) {y : 𝔐.N} (hy : Tup (NmD D₀ L₀) (NmL L₀) (len y) y) {W : 𝔐.N → 𝔐.N → Prop} (uni : ∀ q j b b', q < len y → Mrk j (ent y q) → W q b → W q b' → b = b')
    (inc : ∀ q r i j b b', q < r → r < len y → Mrk i (ent y q) → Mrk j (ent y r) → W q b → W r b' → b < b' ∧ (j = i + 1 ↔ b' = b + 1)) (zero : ∀ q j b, q < len y → Mrk j (ent y q) → W q b → (j = 0 ↔ b = 0)) :
    PI (NLt 𝔐) (NLt 𝔐) (fun j b => ∃ q, q < len y ∧ (Mrk j (ent y q) ∧ W q b)) ∧ MC fun j b => ∃ q, q < len y ∧ (Mrk j (ent y q) ∧ W q b) := by
  have o := names_lin l₀
  have up {q r i j : 𝔐.N} (h : q < r) (hr : r < len y) (a : Mrk i (ent y q)) (b : Mrk j (ent y r)) : i < j := (mrk_lt a b).mp (hy.inc r hr q h)
  constructor
  · rintro i b j b' ⟨q, hq, a, a'⟩ ⟨r, hr, c, c'⟩
    rw [nlt, nlt]
    rcases lt_trichotomy q r with h | rfl | h
    · have g := (inc q r i j b b' h hr a c a' c').1
      exact ⟨iff_of_true (up h hr a c) g, iff_of_false (up h hr a c).ne g.ne⟩
    · obtain rfl := a.uniq c
      obtain rfl := uni q i b b' hq a a' c'
      exact ⟨iff_of_false (RCA0.irrefl _) (RCA0.irrefl _), iff_of_true rfl rfl⟩
    · have g := (inc r q j i b' b h hq c a c' a').1
      exact ⟨iff_of_false (lt_asymm (up h hq c a)) (lt_asymm g), iff_of_false (up h hq c a).ne' g.ne'⟩
  · rintro j b' i b ⟨r, hr, c, c'⟩ ⟨q, hq, a, a'⟩
    refine ⟨zero r j b' hr c c', ?_⟩
    rcases lt_trichotomy q r with h | rfl | h
    · exact (inc q r i j b b' h hr a c a' c').2
    · obtain rfl := a.uniq c
      obtain rfl := uni q i b b' hq a a' c'
      exact iff_of_false (lt_succ_self _).ne (lt_succ_self _).ne
    · have g := (inc r q j i b' b h hq c a c' a').1
      exact iff_of_false ((up h hq c a).trans (lt_succ_self _)).ne (g.trans (lt_succ_self _)).ne

section
variable {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (l : Lin D L) {y c : 𝔐.N} (hy : Tup (NmD D₀ L₀) (NmL L₀) (len y) y) (hc : Cop L₀ D L y c)
include l₀ l hy hc

theorem Cop.seed_dom {p x : 𝔐.N} (hp : p < len y) (h : SeedAt x (ent c p)) : x ∈ D := by
  have t := (hc.1.dom p hp).2.1 0 (h.1 ▸ zero_lt_one')
  rcases t.2.1 with e | ⟨x', -, e, hx⟩
  · exact absurd (h.2.1.symm.trans e) (succ_ne_zero _)
  · exact succ_inj _ _ (h.2.1.symm.trans e) ▸ hx

/-- At a place of a seed of y the copy has a seed. -/
theorem Cop.seed {p s : 𝔐.N} (hp : p < len y) (h : SeedAt s (ent y p)) : ∃ x, x ∈ D ∧ SeedAt x (ent c p) := by
  have h1 : len (ent c p) = 1 := (hc.2.ind p hp).mp h.1
  have h2 : len (snd (ent (ent c p) 0)) = 0 := by
    rcases (hc.2.closed p hp).mp (.inr ⟨h.1, h.2.2⟩) with k | k
    · exact absurd (k.symm.trans h1) zero_lt_one'.ne
    · exact k.2
  have t := (hc.1.dom p hp).2.1 0 (h1 ▸ zero_lt_one')
  rcases t.2.1 with e | ⟨x, -, e, hx⟩
  · have := (hc.2.one p hp).mpr ⟨h1, e, h2⟩
    exact absurd (h.2.1.symm.trans this.2.1) (succ_ne_zero _)
  · exact ⟨x, hx, h1, e, h2⟩

theorem Cop.seed_PI : PI L₀ L (SR y c) :=
  seed_ok l₀ hy (W := fun q x => SeedAt x (ent c q)) (fun _ _ x hq _ h => l.irr x (hc.seed_dom l₀ l hy hq h)) (fun q r _ _ _ _ h hr _ _ a b k => (names_lin l).asymm (hc.1.dom q (h.trans hr)) (hc.1.dom r hr) (hc.1.inc r hr q h) ((seedAt_lt b a).mpr k)) (fun _ _ _ _ _ _ h k => h.uniq k)
    fun q r _ _ _ _ h hr _ _ a b => (seedAt_lt a b).mp (hc.1.inc r hr q h)

theorem Cop.mark_facts : (∀ q r i j b b', q < r → r < len y → Mrk i (ent y q) → Mrk j (ent y r) → Mrk b (ent c q) → Mrk b' (ent c r) → b < b' ∧ (j = i + 1 ↔ b' = b + 1)) ∧
    ((∃ o, o < len y ∧ One (ent y o)) → ∀ q j b, q < len y → Mrk j (ent y q) → Mrk b (ent c q) → (j = 0 ↔ b = 0)) := by
  have nx {a b i j : 𝔐.N} (h : Mrk i a) (k : Mrk j b) : Nxt a b ↔ j = i + 1 := by
    constructor
    · rintro (⟨h', -⟩ | ⟨i', -, h', k'⟩)
      · exact absurd (h'.2.2.symm.trans h.2.2.1) zero_lt_one'.ne
      · rw [h.uniq h', k.uniq k']
    · rintro rfl; exact .inr ⟨i, h.lt, h, k⟩
  have nz {a b j : 𝔐.N} (h : One a) (k : Mrk j b) : Nxt a b ↔ j = 0 := by
    constructor
    · rintro (⟨-, h'⟩ | ⟨i', -, h', k'⟩)
      · exact k.uniq h'
      · exact absurd (h.2.2.symm.trans h'.2.2.1) zero_lt_one'.ne
    · rintro rfl; exact .inl ⟨h, k⟩
  constructor
  · intro q r i j b b' h hr a a' k k'
    exact ⟨(mrk_lt k k').mp (hc.1.inc r hr q h), (nx a a').symm.trans ((hc.2.next q (h.trans hr) r hr).trans (nx k k'))⟩
  · rintro ⟨o, ho, h1⟩ q j b hq a k
    exact (nz h1 a).symm.trans ((hc.2.next o ho q hq).trans (nz ((hc.2.one o ho).mp h1) k))

theorem Cop.mark {p j : 𝔐.N} (hp : p < len y) (h : Mrk j (ent y p)) : ∃ j', Mrk j' (ent c p) := by
  obtain ⟨j', -, k⟩ := (hc.2.mark p hp).mp ⟨j, h.lt, h⟩; exact ⟨j', k⟩

theorem Cop.mark_ok (one : ∃ o, o < len y ∧ One (ent y o)) : PI (NLt 𝔐) (NLt 𝔐) (MR y c) ∧ MC (MR y c) := by
  obtain ⟨f1, f2⟩ := hc.mark_facts l₀ l hy
  exact WeakBase.mark_ok l₀ hy (W := fun q b => Mrk b (ent c q)) (fun _ _ _ _ _ _ h k => h.uniq k) f1 (f2 one)
end

end LogicUnity.CrossRepo.WeakBase
