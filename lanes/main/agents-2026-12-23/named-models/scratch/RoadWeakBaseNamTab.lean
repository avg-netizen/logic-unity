import RoadWeakBaseNamSbd

/-!
# WEAK BASE: one set compares the least copies for ξ ↦ β + ξ iff IΣ⁰₂

* `used_ini`: in the least copy of a closed tuple, an element of X that lies in the same gap between two exponents of β as an exponent of the copy, and below it, is an exponent of the copy too.
* `cmp_of_isig`: IΣ⁰₂ gives the comparing set, for every well-order X and every β.
* **`cmp_iff`**: in every model of RCA₀, `CmpB 𝔐 ↔ ISig2 𝔐`.

The proof. IΣ⁰₂ gives the finite list of the gaps with finitely many elements, and one bound M for these elements. With this table one finds, for each m, finitely many elements of X that contain all elements of the finite gaps and at least m elements of every other gap.
Among the copies with exponents in this finite set there is a least one, and it is found by a bounded search. It need not be the least copy, but a map that respects the order and fixes the exponents of β carries it to the least copy, by `used_ini`. So comparisons have the same answer.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- x is an exponent of β. -/
def InB (B x : 𝔐.N) : Prop := ∃ k, k < len B ∧ ent B k = x
/-- The gap number j: the elements of X below the first j exponents of β and above the others. -/
def GapS (D L : Set 𝔐.N) (B j : 𝔐.N) : Set 𝔐.N := {x | x ∈ D ∧ (¬ InB B x ∧ Cut L B x j)}
/-- x is an exponent of c. -/
def Used (y c x : 𝔐.N) : Prop := ∃ p, p < len y ∧ ∃ i, i < len (ent y p) ∧ ent (ent c p) i = x
/-- c is the least copy of y, by exponents. -/
def LeastF (D L : Set 𝔐.N) (B y c : 𝔐.N) : Prop := CopF D L B y c ∧ ∀ c', CopF D L B y c' → ∀ p, p < len y → ¬ LexS L (ent c' p) (ent c p)

theorem InB.sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => InB (a v) (b v) := by
  refine Sig0.app2 (P := InB) ?_ ha hb; unfold InB; bdd [Fn0.len, Fn0.ent]
theorem Used.sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Used (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Used) ?_ ha hb hc; unfold Used; bdd [Fn0.len, Fn0.ent]
theorem Cut.sig {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Cut L (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Cut L) ?_ ha hb hc; unfold Cut; bdd [Fn0.less hL, Fn0.len, Fn0.ent]
theorem sig_copF2 {D L : Set 𝔐.N} (l : Lin D L) (B : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => CopF D L B (v 0) (v 1) := by
  have hD := l.dom; have hL := l.graph
  refine Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => _) ?_ fun v => copF_def
  bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less hL, Fn0.memF hD, Fn0.addR hL, Fn0.lexS hL]

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N} (hB : B ∈ Pw D L)
include l

theorem gap_mem (j : 𝔐.N) : GapS D L B j ∈ 𝔐.sets := set0 (by have := l.dom; bdd [InB.sig, Cut.sig l.graph])
theorem gap_lin (j : 𝔐.N) : Lin (GapS D L B j) L := l.sub (gap_mem l j) fun _ h => h.1

include hB
theorem gap_ex {x : 𝔐.N} (hx : x ∈ D) (nb : ¬ InB B x) : ∃ j, j < len B + 1 ∧ x ∈ GapS D L B j := by
  have hL := l.graph
  obtain ⟨j, j1, j2⟩ := sig_least (P := fun j => j = len B ∨ (j < len B ∧ Less L (ent B j) x)) (Sig0.sig1 (by bdd [Fn0.less hL, Fn0.ent, Fn0.len])) (.inl rfl)
  have jl : j ≤ len B := j1.elim le_of_eq fun h => h.1.le
  refine ⟨j, (lt_succ_le _ _).mpr jl, hx, nb, jl, fun i hi q => j2 i hi (.inr ⟨hi.trans_le jl, q⟩), fun i hi ji => ?_⟩
  obtain ⟨a1, a2⟩ := j1.resolve_left (ji.trans_lt hi).ne
  rcases ji.eq_or_lt with rfl | ji
  · exact a2
  · rcases l.tot _ _ (hB.2.1 i hi) (hB.2.1 j a1) with z | z | z
    · exact l.tr _ _ _ (hB.2.1 i hi) (hB.2.1 j a1) hx z a2
    · exact z ▸ a2
    · exact absurd z (hB.2.2 i hi j ji)

theorem gap_up {x j k : 𝔐.N} (h : x ∈ GapS D L B j) (hk : k < j) : Less L x (ent B k) := by
  have kl := hk.trans_le h.2.2.1
  rcases l.tot _ _ h.1 (hB.2.1 k kl) with z | z | z
  · exact z
  · exact absurd ⟨k, kl, z.symm⟩ h.2.1
  · exact absurd z (h.2.2.2.1 k hk)
omit l hB in
theorem gap_dn {x j k : 𝔐.N} (h : x ∈ GapS D L B j) (hk : k < len B) (jk : j ≤ k) : Less L (ent B k) x := h.2.2.2.2 k hk jk

theorem gap_lt {x x' j j' : 𝔐.N} (h : x ∈ GapS D L B j) (h' : x' ∈ GapS D L B j') (q : j < j') : Less L x' x := by
  have jl := q.trans_le h'.2.2.1
  exact l.tr _ _ _ h'.1 (hB.2.1 j jl) h.1 (gap_up l hB h' q) (gap_dn h jl le_rfl)

/-- **Renaming the exponents with β fixed gives a copy.** -/
theorem ren_cop {y c c' : 𝔐.N} (h : CopF D L B y c) {ρ : 𝔐.N → 𝔐.N → Prop} (P : PI L L ρ) (b : ∀ k, k < len B → ρ (ent B k) (ent B k)) (d : ∀ u v, ρ u v → v ∈ D)
    (h1 : IsSeq c' ∧ len c' = len y) (h2 : ∀ p, p < len y → SeqR ρ (ent c p) (ent c' p)) : CopF D L B y c' := by
  have b0 : SeqR ρ B B := ⟨hB.1, hB.1, rfl, b⟩
  have at' {p : 𝔐.N} (hp : p < len y) {i : 𝔐.N} (hi : i < len (ent y p)) : ρ (ent (ent c p) i) (ent (ent c' p) i) := (h2 p hp).2.2.2 i ((h.dom p hp).2.1.symm ▸ hi)
  refine ⟨h1, fun p hp => ⟨(h2 p hp).2.1, (h2 p hp).2.2.1.symm.trans (h.dom p hp).2.1, fun i hi => d _ _ (at' hp hi)⟩, fun p hp i hi q hq j hj => (h.exp p hp i hi q hq j hj).trans (P _ _ _ _ (at' hp hi) (at' hq hj)).1,
    fun p hp q hq => (h.map p hp q hq).trans (add_PI P b0 (h2 p hp) (h2 q hq)), fun q hq => (h.val q hq).trans ⟨P.lex (h2 q hq) b0, P.symm.lex (h2 q hq).symm b0.symm⟩⟩

omit hB in
/-- Pointwise not larger and once smaller. -/
theorem lex_lt {t t' : 𝔐.N} (e : len t' = len t) (dt : ∀ i, i < len t → ent t i ∈ D ∧ ent t' i ∈ D) (h : ∀ i, i < len t → ¬ Less L (ent t i) (ent t' i)) {i₀ : 𝔐.N} (h0 : i₀ < len t) (s : Less L (ent t' i₀) (ent t i₀)) : LexS L t' t := by
  obtain ⟨i, ⟨i1, i2⟩, i3⟩ := sig_least (P := fun i => i < len t ∧ ¬ ent t' i = ent t i) (Sig0.sig1 (by bdd [Fn0.ent])) ⟨h0, fun q => l.irr _ (dt _ h0).1 (q ▸ s)⟩
  refine ⟨i, i1, e ▸ i1.le, fun k hk => ?_, .inr ⟨e.symm ▸ i1, ?_⟩⟩
  · by_contra q; exact i3 k hk ⟨hk.trans i1, q⟩
  · rcases l.tot _ _ (dt i i1).2 (dt i i1).1 with z | z | z
    exacts [z, absurd z i2, absurd z (h i i1)]
end

/-- **In the least copy the exponents in a gap are the first elements of the gap.** -/
theorem used_ini {D L : Set 𝔐.N} (w : WO D L) {B y c x e₁ j : 𝔐.N} (hB : B ∈ Pw D L) (hc : LeastF D L B y c) (hx : x ∈ GapS D L B j) (he : e₁ ∈ GapS D L B j) (u : Used y c e₁) (xe : Less L x e₁) : Used y c x := by
  have l := w.toLin
  have hL := l.graph; have hD := l.dom
  have dm {z : 𝔐.N} (h : Used y c z) : z ∈ D := by obtain ⟨p, hp, i, hi, rfl⟩ := h; exact (hc.1.dom p hp).2.2 i hi
  by_contra nu
  -- the least exponent above x
  obtain ⟨e, ⟨e2, e3⟩, e4⟩ := w.min (S := fun z => Used y c z ∧ Less L x z) (by bdd [Used.sig, Fn0.less hL]) (fun z h => dm h.1) ⟨u, xe⟩
  have eD := dm e2
  have le := e4 e₁ ⟨u, xe⟩
  -- the exponents of β do not lie between x and e
  have side (k : 𝔐.N) (hk : k < len B) : (Less L x (ent B k) ∧ Less L e (ent B k)) ∨ (Less L (ent B k) x ∧ Less L (ent B k) e) ∨ (Less L x (ent B k) ∧ ent B k = e) := by
    have kD := hB.2.1 k hk
    rcases lt_or_ge k j with q | q
    · left
      refine ⟨gap_up l hB hx q, ?_⟩
      rcases l.tot _ _ eD he.1 with z | z | z
      · exact l.tr _ _ _ eD he.1 kD z (gap_up l hB he q)
      · exact z ▸ gap_up l hB he q
      · exact absurd z le
    · exact .inr (.inl ⟨gap_dn hx hk q, l.tr _ _ _ kD hx.1 eD (gap_dn hx hk q) e3⟩)
  have enb (k : 𝔐.N) (hk : k < len B) : ent B k ≠ e := fun q => by
    rcases side k hk with z | z | z
    · exact l.irr _ eD (q ▸ z.2)
    · exact l.irr _ eD (q ▸ z.2)
    · rcases lt_or_ge k j with r | r
      · have := gap_up l hB he r
        rw [q] at this; exact le this
      · exact l.asymm hx.1 eD e3 (q ▸ gap_dn hx hk r)
  let ρ (a b : 𝔐.N) : Prop := (a = e ∧ b = x) ∨ (¬ a = e ∧ (a = b ∧ (a ∈ D ∧ (Used y c a ∨ InB B a))))
  have hρ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ρ (v 0) (v 1) := by simp only [ρ]; bdd [Used.sig, InB.sig]
  -- x and e lie at the same place among the other exponents
  have same {a : 𝔐.N} (ne : ¬ a = e) (aD : a ∈ D) (h : Used y c a ∨ InB B a) : (Less L a e ↔ Less L a x) ∧ (Less L e a ↔ Less L x a) ∧ a ≠ x := by
    rcases h with h | ⟨k, hk, rfl⟩
    · have ax : a ≠ x := fun q => nu (q ▸ h)
      refine ⟨⟨fun q => ?_, fun q => l.tr _ _ _ aD hx.1 eD q e3⟩, ⟨fun q => l.tr _ _ _ hx.1 eD aD e3 q, fun q => ?_⟩, ax⟩
      · rcases l.tot _ _ aD hx.1 with z | z | z
        exacts [z, absurd z ax, absurd q (e4 a ⟨h, z⟩)]
      · rcases l.tot _ _ eD aD with z | z | z
        exacts [z, absurd z.symm ne, absurd z (e4 a ⟨h, q⟩)]
    · rcases side k hk with ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨-, z⟩
      · exact ⟨iff_of_false (l.asymm eD aD z2) (l.asymm hx.1 aD z1), iff_of_true z2 z1, fun q => l.irr _ hx.1 (q ▸ z1)⟩
      · exact ⟨iff_of_true z2 z1, iff_of_false (l.asymm aD eD z2) (l.asymm aD hx.1 z1), fun q => l.irr _ hx.1 (q ▸ z1)⟩
      · exact absurd z (enb k hk)
  have P : PI L L ρ := by
    rintro a a' b b' (⟨rfl, rfl⟩ | ⟨h1, rfl, h2, h3⟩) (⟨rfl, rfl⟩ | ⟨k1, rfl, k2, k3⟩)
    · exact ⟨iff_of_false (l.irr _ eD) (l.irr _ hx.1), iff_of_true rfl rfl⟩
    · obtain ⟨-, s2, s3⟩ := same k1 k2 k3; exact ⟨s2, iff_of_false (fun q => k1 q.symm) fun q => s3 q.symm⟩
    · obtain ⟨s1, -, s3⟩ := same h1 h2 h3; exact ⟨s1, iff_of_false h1 s3⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨c', c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR ρ (ent c p) z) (by bdd [Fn0.seqR hρ, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨a1, a2, a3⟩ := hc.1.dom p hp
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => ρ (ent (ent c p) i) b) (by bdd [hρ.app2, Fn0.ent]) (len (ent c p)) fun i hi => by
      have hi := a2 ▸ hi
      by_cases q : ent (ent c p) i = e
      · exact ⟨x, .inl ⟨q, rfl⟩⟩
      · exact ⟨_, .inr ⟨q, rfl, a3 i hi, .inl ⟨p, hp, i, hi, rfl⟩⟩⟩
    exact ⟨z, a1, z1, z2.symm, z3⟩
  have C := ren_cop l hB hc.1 P (fun k hk => .inr ⟨enb k hk, rfl, hB.2.1 k hk, .inr ⟨k, hk, rfl⟩⟩) (by rintro a b (⟨-, rfl⟩ | ⟨-, rfl, h, -⟩); exacts [hx.1, h]) ⟨c1, c2⟩ c3
  obtain ⟨p, hp, i, hi, q⟩ := e2
  have S := c3 p hp
  have hl := (hc.1.dom p hp).2.1
  refine hc.2 c' C p hp (lex_lt l S.2.2.1.symm (fun i hi => ⟨(hc.1.dom p hp).2.2 i (hl ▸ hi), (C.dom p hp).2.2 i (hl ▸ hi)⟩) (fun i hi z => ?_) (hl.symm ▸ hi) ?_)
  · rcases S.2.2.2 i hi with ⟨a, b⟩ | ⟨-, a, d, -⟩
    · rw [a, b] at z; exact l.asymm hx.1 eD e3 z
    · rw [← a] at z; exact l.irr _ d z
  · rcases S.2.2.2 i (hl.symm ▸ hi) with ⟨a, b⟩ | ⟨a, -⟩
    · rw [a, b]; exact e3
    · exact absurd q a

/-! ### The finite sets with enough elements in every gap -/

/-- j is in the list s of the finite gaps. -/
def InL (s j : 𝔐.N) : Prop := ∃ i, i < len s ∧ ent s i = j
/-- Z lists for each gap finitely many elements: all, if the gap is finite, and at least a if not. -/
def Good (D L : Set 𝔐.N) (B s M a Z : 𝔐.N) : Prop := ∀ j, j < len B + 1 → Tup (GapS D L B j) L (len (ent Z j)) (ent Z j) ∧ ((InL s j → ∀ x, x < M → x ∈ GapS D L B j → ∃ i, i < len (ent Z j) ∧ ent (ent Z j) i = x) ∧ (¬ InL s j → a ≤ len (ent Z j)))
/-- a is larger than the number of the exponents of y. -/
def Cnt (D L : Set 𝔐.N) (y a : 𝔐.N) : Prop := ∃ t, t < a ∧ (Tup D L (len t) t ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → ∃ k, k < len t ∧ ent t k = ent (ent y p) i)
/-- x is an exponent of β or is listed in Z. -/
def InE (B Z x : 𝔐.N) : Prop := InB B x ∨ ∃ j, j < len B + 1 ∧ ∃ i, i < len (ent Z j) ∧ ent (ent Z j) i = x
/-- c is a copy of y with exponents in the finite set of Z. -/
def CopE (D L : Set 𝔐.N) (B Z y c : 𝔐.N) : Prop := CopF D L B y c ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → InE B Z (ent (ent c p) i)
/-- w gives a bound for these copies. -/
def BdE (B Z y w : 𝔐.N) : Prop := Cert y (Z + B + 1) (fst w) ∧ Cert y (fst w) (snd w)
/-- c is the least of these copies. -/
def Rep (D L : Set 𝔐.N) (B Z y w c : 𝔐.N) : Prop := CopE D L B Z y c ∧ ∀ c', c' < snd w → CopE D L B Z y c' → ∀ p, p < len y → ¬ LexS L (ent c' p) (ent c p)

theorem InL.sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => InL (a v) (b v) := by
  refine Sig0.app2 (P := InL) ?_ ha hb; unfold InL; bdd [Fn0.len, Fn0.ent]
theorem InE.sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => InE (a v) (b v) (c v) := by
  refine Sig0.app3 (P := InE) ?_ ha hb hc; unfold InE; bdd [InB.sig, Fn0.len, Fn0.ent]
theorem BdE.sig {k : ℕ} {a b c d : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => BdE (a v) (b v) (c v) (d v) := by
  unfold BdE; bdd [Cert.sig, Fn0.fst, Fn0.snd]

section
variable {D L : Set 𝔐.N} (l : Lin D L) (B : 𝔐.N)
include l
theorem mem_gap_sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => a v ∈ GapS D L B (b v) := by
  refine Sig0.app2 (P := fun x j => x ∈ GapS D L B j) ?_ ha hb
  have := l.dom
  show Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 0 ∈ D ∧ (¬ InB B (v 0) ∧ Cut L B (v 0) (v 1))
  bdd [InB.sig, Cut.sig l.graph]
theorem gap_tup_sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Tup (GapS D L B (a v)) L (len (b v)) (b v) := by
  refine Sig0.app2 (P := fun j e => Tup (GapS D L B j) L (len e) e) ?_ ha hb
  refine Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => _) ?_ fun v => tup_iff
  bdd [mem_gap_sig l B, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less l.graph]
theorem good_sig (s M : 𝔐.N) {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Good D L B s M (a v) (b v) := by
  refine Sig0.app2 (P := Good D L B s M) ?_ ha hb; unfold Good; bdd [gap_tup_sig l B, mem_gap_sig l B, InL.sig, Fn0.len, Fn0.ent]
theorem cnt_sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Cnt D L (a v) (b v) := by
  refine Sig0.app2 (P := Cnt D L) ?_ ha hb; unfold Cnt; bdd [Fn0.tup l, Fn0.len, Fn0.ent]
theorem copE_sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => CopE D L B (a v) (b v) (c v) := by
  refine Sig0.app3 (P := CopE D L B) ?_ ha hb hc; unfold CopE; bdd [(sig_copF2 l B).app2, InE.sig, Fn0.len, Fn0.ent]
theorem rep_sig {k : ℕ} {a b c d : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => Rep D L B (a v) (b v) (c v) (d v) := by
  refine Sig0.app4 (P := Rep D L B) ?_ ha hb hc hd; unfold Rep; bdd [copE_sig l B, Fn0.lexS l.graph, Fn0.len, Fn0.ent, Fn0.snd]
end

theorem Cnt.mono {D L : Set 𝔐.N} {y a b : 𝔐.N} (h : Cnt D L y a) (q : a ≤ b) : Cnt D L y b := by obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h1.trans_le q, h2⟩
theorem cnt_ex {D L : Set 𝔐.N} (l : Lin D L) {y : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) : ∃ a, Cnt D L y a := by
  obtain ⟨t, t1, t2⟩ := sort_ex l (P := fun z => Used y y z) (by bdd [Used.sig]) (by rintro z ⟨p, hp, i, hi, rfl⟩; exact (hy.dom p hp).2.1 i hi) (y + 1)
  exact ⟨t + 1, t, lt_succ_self t, t1, fun p hp i hi => (t2 _).mpr ⟨(lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), p, hp, i, hi, rfl⟩⟩
theorem bdE_ex (B Z y : 𝔐.N) : ∃ w, BdE B Z y w := by
  obtain ⟨a, ha⟩ := cert_ex (Z + B + 1) y; obtain ⟨b, hb⟩ := cert_ex a y
  exact ⟨pair a b, by unfold BdE; rw [fst_pair, snd_pair]; exact ⟨ha, hb⟩⟩
theorem CopE.bd {D L : Set 𝔐.N} {B Z y w c : 𝔐.N} (h : CopE D L B Z y c) (hw : BdE B Z y w) : c < snd w := by
  refine hw.2.bd h.1.seq.1 (h.1.seq.2.trans_le (len_le y)) fun p hp => ?_
  have hp := h.1.seq.2 ▸ hp
  obtain ⟨h1, h2, -⟩ := h.1.dom p hp
  refine hw.1.bd h1 (h2.trans_le ((len_le _).trans (ent_le _ _))) fun i hi => (lt_succ_le _ _).mpr ?_
  rcases h.2 p hp i (h2 ▸ hi) with ⟨k, -, q⟩ | ⟨j, -, k, -, q⟩
  · rw [← q]; exact (ent_le _ _).trans le_add_self
  · rw [← q]; exact ((ent_le _ _).trans (ent_le _ _)).trans le_self_add

section
variable {D L : Set 𝔐.N} (w : WO D L) {B s M a Z : 𝔐.N} (hB : B ∈ Pw D L)
  (tab : ∀ j, j < len B + 1 → (InL s j ↔ ∃ b, ∀ x, x ∈ GapS D L B j → x < b) ∧ (InL s j → ∀ x, x ∈ GapS D L B j → x < M))
include w hB tab

omit hB in
theorem good_ex (a : 𝔐.N) : ∃ Z, Good D L B s M a Z := by
  have l := w.toLin
  obtain ⟨Z, -, -, h⟩ := exists_seq (R := fun j e => Tup (GapS D L B j) L (len e) e ∧ ((InL s j → ∀ x, x < M → x ∈ GapS D L B j → ∃ i, i < len e ∧ ent e i = x) ∧ (¬ InL s j → a ≤ len e)))
    (by bdd [gap_tup_sig l B, mem_gap_sig l B, InL.sig, Fn0.len, Fn0.ent]) (len B + 1) fun j hj => by
      by_cases q : InL s j
      · obtain ⟨e, e1, e2⟩ := sort_ex (gap_lin l (B := B) j) (P := fun x => x ∈ GapS D L B j) (mem_gap_sig l B (.var 0) (.const j)) (fun _ h => h) M
        exact ⟨e, e1, fun _ x hx h => (e2 x).mpr ⟨hx, h⟩, fun h => absurd q h⟩
      · obtain ⟨e, T⟩ := unb_tup (gap_lin l (B := B) j) (fun b => by
          by_contra no
          push Not at no
          exact q ((tab j hj).1.mpr ⟨b + 1, fun x hx => (lt_succ_le _ _).mpr (no x hx)⟩)) a
        exact ⟨e, T.len.symm ▸ T, fun h => absurd h q, fun _ => T.len.ge⟩
  exact ⟨Z, h⟩

variable (H : BPi1 𝔐) (G : Good D L B s M a Z)
include H G

omit hB tab in
/-- The first elements of the gaps, as many as Z lists. -/
theorem star_ex : ∃ V, ∀ j, j < len B + 1 → LeastTup (GapS D L B j) L (len (ent Z j)) (ent V j) := by
  have l := w.toLin
  have hL := l.graph
  have T' : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Tup (GapS D L B (v 0)) L (len (ent Z (v 0))) (v 1) := by
    refine Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => _) ?_ fun v => tup_iff
    bdd [mem_gap_sig l B, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.less hL]
  obtain ⟨b, hb⟩ := H (fun j f f' => Tup (GapS D L B j) L (len (ent Z j)) f ∧ (Tup (GapS D L B j) L (len (ent Z j)) f' → ∀ i, i < len (ent Z j) → ¬ Less L (ent f' i) (ent f i)))
    (by bdd [T'.app2 (P := fun j e => Tup (GapS D L B j) L (len (ent Z j)) e), Fn0.less hL, Fn0.len, Fn0.ent]) (len B + 1) fun j hj => by
      obtain ⟨f, f1, f2⟩ := first_tuple (w.sub (gap_mem l (B := B) j) fun _ h => h.1) (G j hj).1
      exact ⟨f, fun f' => ⟨f1, f2 f'⟩⟩
  obtain ⟨V, -, -, h⟩ := exists_seq (R := fun j f => Tup (GapS D L B j) L (len (ent Z j)) f ∧ ∀ f', f' < b → Tup (GapS D L B j) L (len (ent Z j)) f' → ∀ i, i < len (ent Z j) → ¬ Less L (ent f' i) (ent f i))
    (by bdd [T'.app2 (P := fun j e => Tup (GapS D L B j) L (len (ent Z j)) e), Fn0.less hL, Fn0.len, Fn0.ent]) (len B + 1) fun j hj => by
      obtain ⟨f, -, h⟩ := hb j hj; exact ⟨f, (h 0).1, fun f' _ => (h f').2⟩
  refine ⟨V, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h j hj
  obtain ⟨f, fb, hf⟩ := hb j hj
  have F : LeastTup (GapS D L B j) L (len (ent Z j)) f := ⟨(hf 0).1, fun f' => (hf f').2⟩
  have : ent V j = f := by
    refine seq_ext h1.seq F.1.seq (h1.len.trans F.1.len.symm) fun i hi => ?_
    have hi := h1.len ▸ hi
    rcases l.tot _ _ (h1.dom i hi).1 (F.1.dom i hi).1 with q | q | q
    exacts [absurd q (F.2 _ h1 i hi), q, absurd q (h2 f fb F.1 i hi)]
  rw [this]; exact F

variable {V : 𝔐.N} (hV : ∀ j, j < len B + 1 → LeastTup (GapS D L B j) L (len (ent Z j)) (ent V j))

omit w hB tab H G in
/-- The map from the finite set of Z to the first elements; it fixes the exponents of β. -/
def Th (B Z V x x' : 𝔐.N) : Prop := (InB B x ∧ x' = x) ∨ ∃ j, j < len B + 1 ∧ ∃ i, i < len (ent Z j) ∧ (ent (ent Z j) i = x ∧ ent (ent V j) i = x')
omit w hB tab H G in
theorem th_sig (B Z V : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Th B Z V (v 0) (v 1) := by unfold Th; bdd [InB.sig, Fn0.len, Fn0.ent]

omit w hB tab H in
include hV in
theorem th_dom (hB : B ∈ Pw D L) {x x' : 𝔐.N} (h : Th B Z V x x') : x ∈ D ∧ x' ∈ D := by
  rcases h with ⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨j, hj, i, hi, rfl, rfl⟩
  · exact ⟨hB.2.1 k hk, hB.2.1 k hk⟩
  · exact ⟨((G j hj).1.dom i hi).1, ((hV j hj).1.dom i hi).1⟩

omit tab H in
include hV in
theorem th_PI : PI L L (Th B Z V) := by
  have l := w.toLin
  -- an exponent of β against a listed element
  have mix {k j i : 𝔐.N} (hk : k < len B) (hj : j < len B + 1) (hi : i < len (ent Z j)) :
      (Less L (ent B k) (ent (ent Z j) i) ↔ Less L (ent B k) (ent (ent V j) i)) ∧ (Less L (ent (ent Z j) i) (ent B k) ↔ Less L (ent (ent V j) i) (ent B k)) ∧ ent B k ≠ ent (ent Z j) i ∧ ent B k ≠ ent (ent V j) i := by
    have a := (G j hj).1.dom i hi; have b := (hV j hj).1.dom i hi
    have kD := hB.2.1 k hk
    refine ⟨?_, ?_, fun q => a.2.1 ⟨k, hk, q⟩, fun q => b.2.1 ⟨k, hk, q⟩⟩ <;> rcases lt_or_ge k j with q | q
    · exact iff_of_false (l.asymm a.1 kD (gap_up l hB a q)) (l.asymm b.1 kD (gap_up l hB b q))
    · exact iff_of_true (gap_dn a hk q) (gap_dn b hk q)
    · exact iff_of_true (gap_up l hB a q) (gap_up l hB b q)
    · exact iff_of_false (l.asymm kD a.1 (gap_dn a hk q)) (l.asymm kD b.1 (gap_dn b hk q))
  rintro _ _ _ _ (⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨j, hj, i, hi, rfl, rfl⟩) (⟨⟨k', hk', rfl⟩, rfl⟩ | ⟨j', hj', i', hi', rfl, rfl⟩)
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨m1, m2, m3, m4⟩ := mix hk hj' hi'; exact ⟨m1, iff_of_false m3 m4⟩
  · obtain ⟨m1, m2, m3, m4⟩ := mix hk' hj hi; exact ⟨m2, iff_of_false (Ne.symm m3) (Ne.symm m4)⟩
  · have a := (G j hj).1.dom i hi; have b := (hV j hj).1.dom i hi
    have a' := (G j' hj').1.dom i' hi'; have b' := (hV j' hj').1.dom i' hi'
    rcases lt_trichotomy j j' with q | rfl | q
    · have z1 := gap_lt l hB a a' q; have z2 := gap_lt l hB b b' q
      exact ⟨iff_of_false (l.asymm a'.1 a.1 z1) (l.asymm b'.1 b.1 z2), iff_of_false (fun e => l.irr _ a'.1 (e ▸ z1)) fun e => l.irr _ b'.1 (e ▸ z2)⟩
    · have g := gap_lin l (B := B) j
      exact ⟨((G j hj).1.lt_iff g hi hi').trans ((hV j hj).1.lt_iff g hi hi').symm, ((G j hj).1.eq_iff g hi hi').trans ((hV j hj).1.eq_iff g hi hi').symm⟩
    · have z1 := gap_lt l hB a' a q; have z2 := gap_lt l hB b' b q
      exact ⟨iff_of_true z1 z2, iff_of_false (fun e => l.irr _ a'.1 (e ▸ z1)) fun e => l.irr _ b'.1 (e ▸ z2)⟩

omit H in
include hV in
/-- **The exponents of the least copy are values of this map.** -/
theorem th_used {y c : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hc : LeastF D L B y c) (hn : Cnt D L y a) {e : 𝔐.N} (u : Used y c e) : ∃ x, Th B Z V x e := by
  have l := w.toLin
  have eD : e ∈ D := by obtain ⟨p, hp, i, hi, rfl⟩ := u; exact (hc.1.dom p hp).2.2 i hi
  by_cases nb : InB B e
  · exact ⟨e, .inl ⟨nb, rfl⟩⟩
  obtain ⟨j, hj, ej⟩ := gap_ex l hB eD nb
  have g := gap_lin l (B := B) j
  obtain ⟨T1, T2, T3⟩ := G j hj
  have hW := hV j hj
  suffices h : ∃ i, i < len (ent Z j) ∧ ent (ent V j) i = e by obtain ⟨i, hi, q⟩ := h; exact ⟨_, .inr ⟨j, hj, i, hi, rfl, q⟩⟩
  by_cases fin : InL s j
  · -- a finite gap is listed completely
    obtain ⟨i, hi, q⟩ := T2 fin e ((tab j hj).2 fin e ej) ej
    refine ⟨i, hi, ?_⟩
    have all (i : 𝔐.N) (hi : i < len (ent Z j)) (i' : 𝔐.N) (h : i' < i + 1) : ∃ k, k < len (ent Z j) ∧ ent (ent Z j) k = ent (ent V j) i' := by
      have hi' := h.trans_le ((succ_le _ _).mpr hi)
      have := hW.1.dom i' hi'; exact T2 fin _ ((tab j hj).2 fin _ this) this
    obtain ⟨k, hk, r⟩ := all i hi i (lt_succ_self i)
    have ik := idx g hW.1 T1 ((succ_le _ _).mpr hi) (all i hi) i (lt_succ_self i) k hk r
    rcases ik.eq_or_lt with z | z
    · rw [← r, ← z]; exact q
    · have := T1.inc k hk i z
      rw [r] at this; exact absurd this (hW.2 _ T1 i hi)
  · -- in an infinite gap there are enough elements
    obtain ⟨t, ta, t1, t2⟩ := hn
    have P := hc.1.PI l hy
    -- the exponents of c in increasing order
    obtain ⟨r, r1, r2⟩ := sort_ex l (P := fun z => Used y c z) (by bdd [Used.sig]) (by rintro z ⟨p, hp, i, hi, rfl⟩; exact (hc.1.dom p hp).2.2 i hi) (c + 1)
    have rU (z : 𝔐.N) (h : Used y c z) : ∃ i, i < len r ∧ ent r i = z := (r2 z).mpr ⟨by obtain ⟨p, hp, i, hi, rfl⟩ := h; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), h⟩
    -- its length is at most that of t
    obtain ⟨r', a1, a2, a3⟩ := exists_seq (R := fun i u => ExpR y c u (ent r i)) (by unfold ExpR; bdd [Fn0.len, Fn0.ent]) (len r) fun i hi => by
      obtain ⟨-, p, hp, k, hk, q⟩ := (r2 _).mp ⟨i, hi, rfl⟩; exact ⟨_, p, hp, k, hk, rfl, q⟩
    have T' : Tup D L (len r) r' := ⟨a1, a2, fun i hi => by obtain ⟨p, hp, k, hk, q, -⟩ := a3 i hi; rw [← q]; exact (hy.dom p hp).2.1 k hk, fun i hi i' hi' => (P _ _ _ _ (a3 i' (hi'.trans hi)) (a3 i hi)).1.mpr (r1.inc i hi i' hi')⟩
    have inT (i : 𝔐.N) (hi : i < len r) : ∃ k, k < len t ∧ ent t k = ent r' i := by
      obtain ⟨p, hp, k, hk, q, -⟩ := a3 i hi; rw [← q]; exact t2 p hp k hk
    obtain ⟨i, hi, q⟩ := rU e u
    have iZ : i < len (ent Z j) := by
      obtain ⟨k, hk, z⟩ := inT i hi
      exact (((idx l T' t1 le_rfl inT i hi k hk z).trans_lt hk).trans_le ((len_le t).trans ta.le)).trans_le (T3 fin)
    -- if e is not among the first elements, these are exponents of c below e
    have ed := hW.1.dom i iZ
    rcases l.tot _ _ eD ed.1 with z | z | z
    · obtain ⟨k, hk, z⟩ := hW.ini g iZ ej z; exact ⟨k, hk.trans iZ, z⟩
    · exact ⟨i, iZ, z.symm⟩
    · exfalso
      have sm (k : 𝔐.N) (hk : k < i + 1) : ∃ i', i' < len r ∧ ent r i' = ent (ent V j) k := by
        have kZ := hk.trans_le ((succ_le _ _).mpr iZ)
        have kd := hW.1.dom k kZ
        refine rU _ (used_ini w hB hc kd ej u ?_)
        rcases ((lt_succ_le _ _).mp hk).eq_or_lt with rfl | r
        · exact z
        · exact l.tr _ _ _ kd.1 ed.1 eD (hW.1.inc i iZ k r) z
      have VD : Tup D L (len (ent Z j)) (ent V j) := ⟨hW.1.seq, hW.1.len, fun k hk => (hW.1.dom k hk).1, hW.1.inc⟩
      obtain ⟨k, hk, r⟩ := sm i (lt_succ_self i)
      have := idx l VD r1 ((succ_le _ _).mpr iZ) sm i (lt_succ_self i) k hk r
      rw [← r, ← q] at z
      exact absurd ((r1.lt_iff l hk hi).mp z) (not_lt.mpr this)

omit H in
include hV in
/-- **The least copy with exponents in the finite set exists and goes to the least copy.** -/
theorem rep_th {y c v : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hc : LeastF D L B y c) (hn : Cnt D L y a) (hv : BdE B Z y v) :
    (∃ c₁, Rep D L B Z y v c₁) ∧ ∀ c₁, Rep D L B Z y v c₁ → ∀ p, p < len y → SeqR (Th B Z V) (ent c₁ p) (ent c p) := by
  have l := w.toLin
  have o := pw_lin l
  have P := th_PI w hB G hV
  have hT := th_sig B Z V
  have dm {x x' : 𝔐.N} (h : Th B Z V x x') := th_dom G hV hB h
  -- images of copies
  have im {c₁ : 𝔐.N} (h : CopE D L B Z y c₁) : ∃ d, CopF D L B y d ∧ ∀ p, p < len y → SeqR (Th B Z V) (ent c₁ p) (ent d p) := by
    obtain ⟨d, d1, d2, d3⟩ := exists_seq (R := fun p z => SeqR (Th B Z V) (ent c₁ p) z) (by bdd [Fn0.seqR hT, Fn0.ent]) (len y) fun p hp => by
      obtain ⟨a1, a2, a3⟩ := h.1.dom p hp
      obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => Th B Z V (ent (ent c₁ p) i) b) (by bdd [hT.app2, Fn0.ent]) (len (ent c₁ p)) fun i hi => by
        rcases h.2 p hp i (a2 ▸ hi) with q | ⟨j, hj, k, hk, q⟩
        · exact ⟨_, .inl ⟨q, rfl⟩⟩
        · exact ⟨_, .inr ⟨j, hj, k, hk, q, rfl⟩⟩
      exact ⟨z, a1, z1, z2.symm, z3⟩
    exact ⟨d, ren_cop l hB h.1 P (fun k hk => .inl ⟨⟨k, hk, rfl⟩, rfl⟩) (fun _ _ h => (dm h).2) ⟨d1, d2⟩ d3, d3⟩
  -- the preimage of the least copy
  obtain ⟨c₀, C0, R0⟩ : ∃ c₀, CopE D L B Z y c₀ ∧ ∀ p, p < len y → SeqR (Th B Z V) (ent c₀ p) (ent c p) := by
    obtain ⟨d, d1, d2, d3⟩ := exists_seq (R := fun p z => SeqR (Th B Z V) z (ent c p)) (by bdd [Fn0.seqR hT, Fn0.ent]) (len y) fun p hp => by
      obtain ⟨a1, a2, a3⟩ := hc.1.dom p hp
      obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => Th B Z V b (ent (ent c p) i)) (by bdd [hT.app2, Fn0.ent]) (len (ent c p)) fun i hi => th_used w hB tab G hV hy hc hn ⟨p, hp, i, a2 ▸ hi, rfl⟩
      exact ⟨z, z1, a1, z2, fun i hi => z3 i (z2 ▸ hi)⟩
    refine ⟨d, ⟨ren_cop l hB hc.1 P.symm (fun k hk => .inl ⟨⟨k, hk, rfl⟩, rfl⟩) (fun _ _ h => (dm h).1) ⟨d1, d2⟩ fun p hp => (d3 p hp).symm, fun p hp i hi => ?_⟩, d3⟩
    rcases (d3 p hp).2.2.2 i (by rw [(d3 p hp).2.2.1, (hc.1.dom p hp).2.1]; exact hi) with ⟨q, -⟩ | ⟨j, hj, k, hk, q, -⟩
    exacts [.inl q, .inr ⟨j, hj, k, hk, q⟩]
  refine ⟨⟨c₀, C0, fun c' _ C' p hp q => ?_⟩, fun c₁ h p hp => ?_⟩
  · obtain ⟨d, D1, D2⟩ := im C'
    exact hc.2 d D1 p hp (P.lex (D2 p hp) (R0 p hp) q)
  · obtain ⟨d, D1, D2⟩ := im h.1
    have n1 := hc.2 d D1 p hp
    have n2 := h.2 c₀ (C0.bd hv) C0 p hp
    have : ent c p = ent d p := by
      rcases o.tot _ _ (hc.1.pw l hy hp) (D1.pw l hy hp) with z | z | z
      · exact absurd (P.symm.lex (R0 p hp).symm (D2 p hp).symm (lexL.mp z)) n2
      · exact z
      · exact absurd (lexL.mp z) n1
    rw [this]; exact D2 p hp
end

/-! ### The comparing set -/

/-- "y is closed" is Π⁰₁. -/
theorem closed_pi {D L : Set 𝔐.N} (l : Lin D L) (B : 𝔐.N) : ∃ T : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ ∀ y, ClosedB D L B y ↔ ∀ x, T x y := by
  have o := pw_lin l
  have hW := o.dom; have hL := l.graph
  refine ⟨fun x y => (Tup (Pw D L) (LexL L) (len y) y ∧ ∃ p, p < len y ∧ len (ent y p) = 0) ∧ (fst x ∈ Pw D L →
    (∀ p, p < len y → ∀ q, q < len y → (fst (snd x) ∈ Pw D L ∧ (¬ len (fst (snd x)) = 0 ∧ (AddR L (ent y p) (fst (snd x)) (ent y q) ∧ (snd (snd x) ∈ Pw D L ∧ (len (snd (snd x)) = 1 ∧ (ent (snd (snd x)) 0 = ent (fst (snd x)) 0 ∧ AddR L (ent y p) (snd (snd x)) (fst x))))))) → ∃ r, r < len y ∧ ent y r = fst x) ∧
    ∀ q, q < len y → AddR L B (fst x) (ent y q) → ∃ r, r < len y ∧ ent y r = fst x), by bdd [Fn0.tup o, Fn0.memF hW, Fn0.addR hL, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent], fun y => ⟨fun h x => ⟨⟨h.tup, h.zero⟩, fun hz => ⟨fun p hp q hq ⟨d1, d2, d3, d4, d5, d6, d7⟩ => h.stop p hp q hq _ hz ⟨_, _, d1, d2, d3, d4, d5, d6, d7⟩, fun q hq => h.pre _ hz q hq⟩⟩, fun h => ⟨(h 0).1.1, (h 0).1.2, ?_, ?_⟩⟩⟩
  · rintro p hp q hq z hz ⟨d, t, h1⟩
    have := (h (pair z (pair d t))).2
    simp only [fst_pair, snd_pair] at this
    exact (this hz).1 p hp q hq h1
  · intro z hz q hq a
    have := (h (pair z 0)).2
    simp only [fst_pair] at this
    exact (this hz).2 q hq a

/-- **IΣ⁰₂ gives the comparing set.** -/
theorem cmp_of_isig (H : ISig2 𝔐) : CmpB 𝔐 := by
  intro D L w B hB
  have l := w.toLin
  have hL := l.graph
  have H1 := bnd_of_isig H
  -- the table of the finite gaps
  obtain ⟨s, M, tb⟩ := sbd H (R := fun j b x => x ∈ GapS D L B j → x < b) (by bdd [mem_gap_sig l B]) (len B + 1)
  have tab (j : 𝔐.N) (hj : j < len B + 1) : (InL s j ↔ ∃ b, ∀ x, x ∈ GapS D L B j → x < b) ∧ (InL s j → ∀ x, x ∈ GapS D L B j → x < M) :=
    ⟨(tb j hj).1, fun h x hx => by obtain ⟨b, hb, k⟩ := (tb j hj).2 h; exact (k x hx).trans hb⟩
  obtain ⟨T, hT, cl⟩ := closed_pi l B
  -- the data for one question
  let OK (y y' d : 𝔐.N) : Prop := Good D L B s M (fst (fst d)) (snd (fst d)) ∧ ((Cnt D L y (fst (fst d)) ∧ Cnt D L y' (fst (fst d))) ∧ ((BdE B (snd (fst d)) y (fst (fst (snd d))) ∧ Rep D L B (snd (fst d)) y (fst (fst (snd d))) (snd (fst (snd d)))) ∧ (BdE B (snd (fst d)) y' (fst (snd (snd d))) ∧ Rep D L B (snd (fst d)) y' (fst (snd (snd d))) (snd (snd (snd d))))))
  have hOK : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => OK (v 0) (v 1) (v 2) := by simp only [OK]; bdd [good_sig l B, cnt_sig l, BdE.sig, rep_sig l B, Fn0.fst, Fn0.snd]
  have least {y : 𝔐.N} (hy : ClosedB D L B y) : ∃ c, LeastB D L B y c := lea_of_bnd H1 D L w B hB y hy
  have toF {y c : 𝔐.N} (hy : ClosedB D L B y) (h : LeastB D L B y c) : LeastF D L B y c := ⟨h.1.form l hB hy, fun c' h' => h.2 c' (h'.cop l hy.tup hB)⟩
  have ok_ex {y y' : 𝔐.N} (hy : ClosedB D L B y) (hy' : ClosedB D L B y') : ∃ d, OK y y' d := by
    obtain ⟨a, ha⟩ := cnt_ex l hy.tup; obtain ⟨a', ha'⟩ := cnt_ex l hy'.tup
    obtain ⟨Z, G⟩ := good_ex w tab (a + a')
    obtain ⟨V, hV⟩ := star_ex w H1 G
    obtain ⟨v, hv⟩ := bdE_ex B Z y; obtain ⟨v', hv'⟩ := bdE_ex B Z y'
    obtain ⟨c, hc⟩ := least hy; obtain ⟨c', hc'⟩ := least hy'
    obtain ⟨⟨e, he⟩, -⟩ := rep_th w hB tab G hV hy.tup (toF hy hc) (ha.mono le_self_add) hv
    obtain ⟨⟨e', he'⟩, -⟩ := rep_th w hB tab G hV hy'.tup (toF hy' hc') (ha'.mono le_add_self) hv'
    refine ⟨pair (pair (a + a') Z) (pair (pair v e) (pair v' e')), ?_⟩
    simp only [OK, fst_pair, snd_pair]
    exact ⟨G, ⟨ha.mono le_self_add, ha'.mono le_add_self⟩, ⟨hv, he⟩, hv', he'⟩
  -- the answer does not depend on the data
  have ans {y y' d c c' p q : 𝔐.N} (hy : ClosedB D L B y) (hy' : ClosedB D L B y') (h : OK y y' d) (hc : LeastB D L B y c) (hc' : LeastB D L B y' c') (hp : p < len y) (hq : q < len y') :
      LexS L (ent (snd (fst (snd d))) p) (ent (snd (snd (snd d))) q) ↔ LexS L (ent c p) (ent c' q) := by
    obtain ⟨G, ⟨n1, n2⟩, ⟨v1, r1⟩, v2, r2⟩ := h
    obtain ⟨V, hV⟩ := star_ex w H1 G
    have P := th_PI w hB G hV
    have a := (rep_th w hB tab G hV hy.tup (toF hy hc) n1 v1).2 _ r1 p hp
    have b := (rep_th w hB tab G hV hy'.tup (toF hy' hc') n2 v2).2 _ r2 q hq
    exact ⟨P.lex a b, P.symm.lex a.symm b.symm⟩
  -- one choice of data for all questions
  let Q (x z : 𝔐.N) : Prop := (fst z = 0 ∧ OK (fst (fst x)) (fst (snd x)) (snd z)) ∨ (¬ fst z = 0 ∧ (¬ T (snd z) (fst (fst x)) ∨ ¬ T (snd z) (fst (snd x))))
  have hQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by simp only [Q]; bdd [hOK.app3, hT.app2, Fn0.fst, Fn0.snd]
  have one0 : ¬ (1 : 𝔐.N) = 0 := zero_lt_one'.ne'
  obtain ⟨K, f, -, hf⟩ := rec_ex (R := fun x _ z => Q x z) (by bdd [hQ.app2]) (P := fun _ => (0 : 𝔐.N) = 0) (by bdd) (a := 0) rfl fun x _ _ => by
    by_cases h1 : ClosedB D L B (fst (fst x))
    · by_cases h2 : ClosedB D L B (fst (snd x))
      · obtain ⟨d, hd⟩ := ok_ex h1 h2; exact ⟨pair 0 d, rfl, .inl ⟨fst_pair _ _, by rw [snd_pair]; exact hd⟩⟩
      · obtain ⟨d, hd⟩ := not_forall.mp fun h => h2 ((cl _).mpr h); exact ⟨pair 1 d, rfl, .inr ⟨by rw [fst_pair]; exact one0, .inr (by rw [snd_pair]; exact hd)⟩⟩
    · obtain ⟨d, hd⟩ := not_forall.mp fun h => h1 ((cl _).mpr h); exact ⟨pair 1 d, rfl, .inr ⟨by rw [fst_pair]; exact one0, .inl (by rw [snd_pair]; exact hd)⟩⟩
  have hK := f.mem
  let A (x z : 𝔐.N) : Prop := LexS L (ent (snd (fst (snd (snd z)))) (snd (fst x))) (ent (snd (snd (snd (snd z)))) (snd (snd x)))
  have hA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A]; bdd [Fn0.lexS hL, Fn0.fst, Fn0.snd, Fn0.ent]
  have mem := comprehension (fun x => A x (f.val (x + 1)))
    ((Sig1.mk (R := fun v z => pair (v 0 + 1) z ∈ K ∧ A (v 0) z) (by bdd [Fn0.memF hK, hA.app2])).of_iff fun v => ⟨fun h => ⟨_, f.pair_val _, h⟩, fun ⟨z, h1, h2⟩ => by rw [f.val_eq.mpr h1]; exact h2⟩)
    ((Pi1.mk (R := fun v z => pair (v 0 + 1) z ∈ K → A (v 0) z) (by bdd [Fn0.memF hK, hA.app2])).of_iff fun v => ⟨fun h z k => f.val_eq.mpr k ▸ h, fun h => h _ (f.pair_val _)⟩)
  refine ⟨_, mem, fun y y' hy hy' c c' hc hc' p hp q hq => ?_⟩
  have h := (hf (pair (pair y p) (pair y' q))).2
  show A _ _ ↔ _
  simp only [Q, A, fst_pair, snd_pair] at h ⊢
  rcases h with ⟨-, h⟩ | ⟨-, h | h⟩
  · exact ans hy hy' h hc hc' hp hq
  · exact absurd ((cl y).mp hy _) h
  · exact absurd ((cl y').mp hy' _) h

/-- **For ξ ↦ β + ξ, one set that compares the least copies of all patterns exists, for all well-orders and all β, iff IΣ⁰₂ holds**, in every model of RCA₀. -/
theorem cmp_iff : CmpB 𝔐 ↔ ISig2 𝔐 := ⟨isig_of_cmp, cmp_of_isig⟩

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.cmp_iff
