import LogicUnity.CrossRepo.RoadWeakBaseCltDat

/-!
# WEAK BASE: every finite set of names lies in a closed one, in every model of RCA₀

* `sort_ex`: a bounded definable set of points of a linear order is enumerated by an increasing tuple. One Σ⁰₁ induction with insertion.
* `hull`: **every finite set of names, given by a coded sequence v, lies in a closed set of names**: 0, 1, the beginnings of the names of v, the beginnings of their terms, and the marks that occur. All seeds of the closed set occur in v.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sorting -/

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

/-- One new point can be inserted into an increasing tuple. -/
theorem tup_insert {n e z : 𝔐.N} (h : Tup D L n e) (hz : z ∈ D) (new : ∀ i, i < n → ent e i ≠ z) : ∃ e', Tup D L (n + 1) e' ∧ ∀ w, (∃ i, i < n + 1 ∧ ent e' i = w) ↔ w = z ∨ ∃ i, i < n ∧ ent e i = w := by
  have hL := l.graph
  obtain ⟨k, hk, mk⟩ := sig_least (P := fun k => k = n ∨ (k < n ∧ Less L z (ent e k))) (Sig0.sig1 (by bdd [Fn0.less, Fn0.ent])) (.inl rfl)
  have kn : k ≤ n := hk.elim le_of_eq fun h => h.1.le
  have lo {i} (hi : i < k) : Less L (ent e i) z := by
    have i' := hi.trans_le kn
    rcases l.tot _ _ (h.dom i i') hz with q | q | q
    exacts [q, absurd q (new i i'), absurd (.inr ⟨i', q⟩) (mk i hi)]
  have hi' {i} (hi : i < n) (ki : k ≤ i) : Less L z (ent e i) := by
    rcases hk with rfl | ⟨k1, k2⟩
    · exact absurd hi (not_lt.mpr ki)
    · rcases ki.eq_or_lt with rfl | c
      · exact k2
      · exact l.tr _ _ _ hz (h.dom k k1) (h.dom i hi) k2 (h.inc i hi k c)
  obtain ⟨e', h1, h2, h3⟩ := exists_seq (R := fun i y => (i < k ∧ y = ent e i) ∨ ((i = k ∧ y = z) ∨ ∃ j, j < i ∧ (i = j + 1 ∧ (k ≤ j ∧ y = ent e j)))) (by bdd [Fn0.ent]) (n + 1) fun i _ => by
    rcases lt_trichotomy i k with c | c | c
    · exact ⟨_, .inl ⟨c, rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨c, rfl⟩)⟩
    · obtain ⟨j, rfl⟩ := (zero_or_succ i).resolve_left fun h => not_lt_zero k (h ▸ c)
      exact ⟨_, .inr (.inr ⟨j, lt_succ_self j, rfl, (lt_succ_le _ _).mp c, rfl⟩)⟩
  have a1 {i} (hi : i < k) : ent e' i = ent e i := by
    rcases h3 i (hi.trans_le (kn.trans (lt_succ_self n).le)) with q | q | ⟨j, q, -, q', -⟩
    exacts [q.2, absurd q.1 hi.ne, absurd (hi.trans_le q') (lt_asymm q)]
  have a2 : ent e' k = z := by
    rcases h3 k ((lt_succ_le _ _).mpr kn) with q | q | ⟨j, q, -, q', -⟩
    exacts [absurd q.1 (RCA0.irrefl k), q.2, absurd q (not_lt.mpr q')]
  have a3 {i} (hi : i < n) (ki : k ≤ i) : ent e' (i + 1) = ent e i := by
    have c := ki.trans_lt (lt_succ_self i)
    rcases h3 (i + 1) (add_lt_add_left hi 1) with q | q | ⟨j, -, q, -, q'⟩
    · exact absurd q.1 (lt_asymm c)
    · exact absurd q.1 c.ne'
    · rw [q', succ_inj _ _ q]
  have cs {i} (hi : i < n + 1) : (i < k ∧ i < n) ∨ i = k ∨ ∃ j, i = j + 1 ∧ j < n ∧ k ≤ j := by
    rcases lt_trichotomy i k with c | c | c
    · exact .inl ⟨c, c.trans_le kn⟩
    · exact .inr (.inl c)
    · obtain ⟨j, rfl⟩ := (zero_or_succ i).resolve_left fun h => not_lt_zero k (h ▸ c)
      exact .inr (.inr ⟨j, rfl, lt_of_add_lt_add_right hi, (lt_succ_le _ _).mp c⟩)
  refine ⟨e', ⟨h1, h2, fun i hi => ?_, fun i hi j hj => ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · rcases cs hi with ⟨c, c'⟩ | rfl | ⟨j, rfl, c, c'⟩
    · rw [a1 c]; exact h.dom i c'
    · rw [a2]; exact hz
    · rw [a3 c c']; exact h.dom j c
  · rcases cs hi with ⟨c, c'⟩ | rfl | ⟨i, rfl, c, c'⟩
    · rw [a1 c, a1 (hj.trans c)]; exact h.inc i c' j hj
    · rw [a2, a1 hj]; exact lo hj
    · rw [a3 c c']
      rcases cs (hj.trans hi) with ⟨d, -⟩ | rfl | ⟨j, rfl, d, d'⟩
      · rw [a1 d]; exact h.inc i c j (d.trans_le c')
      · rw [a2]; exact hi' c c'
      · rw [a3 d d']; exact h.inc i c j (lt_of_add_lt_add_right hj)
  · rintro ⟨i, hi, rfl⟩
    rcases cs hi with ⟨c, c'⟩ | rfl | ⟨j, rfl, c, c'⟩
    · exact .inr ⟨i, c', (a1 c).symm⟩
    · exact .inl a2
    · exact .inr ⟨j, c, (a3 c c').symm⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨k, (lt_succ_le _ _).mpr kn, a2⟩
    · rcases lt_or_ge i k with c | c
      · exact ⟨i, hi.trans (lt_succ_self n), a1 c⟩
      · exact ⟨i + 1, add_lt_add_left hi 1, a3 hi c⟩

/-- **Sorting**: the points below b with a bounded property P are enumerated in increasing order. -/
theorem sort_ex {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (sub : ∀ x, P x → x ∈ D) (b : 𝔐.N) : ∃ e, Tup D L (len e) e ∧ ∀ z, (∃ i, i < len e ∧ ent e i = z) ↔ z < b ∧ P z := by
  have key : ∀ b, ∃ e, Tup D L (len e) e ∧ (∀ i, i < len e → ent e i < b ∧ P (ent e i)) ∧ ∀ z, z < b → P z → ∃ i, i < len e ∧ ent e i = z := by
    refine induction _ (Sig1.mk (R := fun v e => Tup D L (len e) e ∧ (∀ i, i < len e → ent e i < v 0 ∧ P (ent e i)) ∧ ∀ z, z < v 0 → P z → ∃ i, i < len e ∧ ent e i = z) (by bdd [Fn0.tup l, hP.app1, Fn0.len, Fn0.ent])) ?_ ?_
    · have no {i : 𝔐.N} (h : i < len (0 : 𝔐.N)) : False := not_lt_zero i (len_zero (𝔐 := 𝔐) ▸ h)
      exact ⟨0, ⟨isSeq_zero, rfl, fun i h => (no h).elim, fun i h => (no h).elim⟩, fun i h => (no h).elim, fun z h => absurd h (not_lt_zero z)⟩
    · rintro b ⟨e, h1, h2, h3⟩
      by_cases p : P b
      · obtain ⟨e', k1, k2⟩ := tup_insert l h1 (sub b p) fun i hi c => (h2 i hi).1.ne c
        have k0 := k1.len
        rw [← k0] at k1 k2
        refine ⟨e', k1, fun i hi => ?_, fun z hz q => (k2 z).mpr ?_⟩
        · rcases (k2 (ent e' i)).mp ⟨i, hi, rfl⟩ with c | ⟨j, hj, c⟩
          · rw [c]; exact ⟨lt_succ_self b, p⟩
          · rw [← c]; exact ⟨(h2 j hj).1.trans (lt_succ_self b), (h2 j hj).2⟩
        · rcases (lt_succ _ _).mp hz with c | c
          exacts [.inr (h3 z c q), .inl c]
      · refine ⟨e, h1, fun i hi => ⟨(h2 i hi).1.trans (lt_succ_self b), (h2 i hi).2⟩, fun z hz q => ?_⟩
        rcases (lt_succ _ _).mp hz with c | rfl
        exacts [h3 z c q, absurd q p]
  obtain ⟨e, h1, h2, h3⟩ := key b
  exact ⟨e, h1, fun z => ⟨fun ⟨i, hi, c⟩ => c ▸ h2 i hi, fun h => h3 z h.1 h.2⟩⟩
end

/-- A family of numbers with a bounded definition has a bound. -/
theorem fam_bd {G : 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → Prop} (hG : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => G (v 0)) (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (a : 𝔐.N) (t : ∀ x, x < a → G x → ∃ y, R x y) (u : ∀ x y y', R x y → R x y' → y = y') :
    ∃ b, ∀ x, x < a → G x → ∀ y, R x y → y < b := by
  obtain ⟨b, hb⟩ := bounding (R := fun x y => G x → R x y) (Sig0.sig1 (by bdd [hG.app1, hR.app2])) a fun x hx => (Classical.em (G x)).elim (fun g => by obtain ⟨y, h⟩ := t x hx g; exact ⟨y, fun _ => h⟩) fun g => ⟨0, fun h => absurd h g⟩
  refine ⟨b, fun x hx g y h => ?_⟩
  obtain ⟨y', h1, h2⟩ := hb x hx
  exact u x y y' h (h2 g) ▸ h1

/-- A beginning of a sequence. -/
theorem pre_ex (s k : 𝔐.N) : ∃ a, IsSeq a ∧ len a = k ∧ ∀ i, i < k → ent a i = ent s i := seq_fn (g := fun i => ent s i) (.ent (.const _) (.var _)) k

/-! ### The closed set of a finite set of names -/

/-- z is a beginning of length k of a. -/
def PreR (a k z : 𝔐.N) : Prop := len z = k ∧ ∀ i, i < k → ent z i = ent a i
/-- z has one term, and this is a beginning of length k of the term t. -/
def TrmR (t k z : 𝔐.N) : Prop := len z = 1 ∧ (fst (ent z 0) = fst t ∧ PreR (snd t) k (snd (ent z 0)))
theorem sig_preR {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => PreR (a v) (b v) (c v) := by refine Sig0.app3 (P := PreR) ?_ ha hb hc; unfold PreR; bdd [Fn0.len, Fn0.ent]
theorem sig_trmR {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => TrmR (a v) (b v) (c v) := by refine Sig0.app3 (P := TrmR) ?_ ha hb hc; unfold TrmR; bdd [sig_preR, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]

/-- The names of the closed set. -/
def HullP (v z : 𝔐.N) : Prop :=
  One z ∨ ((∃ q, q < len v ∧ ∃ k, k < len (ent v q) + 1 ∧ PreR (ent v q) k z) ∨ ((∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ ∃ k, k < len (snd (ent (ent v q) i)) + 1 ∧ TrmR (ent (ent v q) i) k z) ∨
    ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ ∃ k, k < len (snd (ent (ent v q) i)) ∧ Mrk (ent (snd (ent (ent v q) i)) k) z))

section
variable {D L : Set 𝔐.N} (l : Lin D L) {v : 𝔐.N} (hv : ∀ q, q < len v → ent v q ∈ NmD D L)

theorem preR_mem {a k z : 𝔐.N} (ha : a ∈ NmD D L) (hk : k ≤ len a) (hz : IsSeq z) (h : PreR a k z) : z ∈ NmD D L := pw_pre hz ha (h.1 ▸ hk) fun i hi => h.2 i (h.1 ▸ hi)

/-- A name with one term, with a given beginning of a term. -/
theorem trmR_ex {t k : 𝔐.N} (ht : t ∈ TD D) (hk : k ≤ len (snd t)) : ∃ z, z ∈ NmD D L ∧ TrmR t k z := by
  obtain ⟨w, w1, w2, w3⟩ := pre_ex (snd t) k
  have hw : w ∈ Pw Set.univ (NLt 𝔐) := pw_pre w1 ht.2.2 (w2 ▸ hk) fun i hi => w3 i (w2 ▸ hi)
  obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair (fst t) w) (show pair (fst t) w ∈ TD D from ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact ht.2.1, by rw [snd_pair]; exact hw⟩)
  exact ⟨z, h1, h2, by rw [h3, fst_pair], by rw [h3, snd_pair]; exact ⟨w2, w3⟩⟩
theorem mrk_ex (j : 𝔐.N) : ∃ z, z ∈ NmD D L ∧ Mrk j z := by
  obtain ⟨w, w1, w2, w3⟩ := one_term j
  have hw : w ∈ Pw Set.univ (NLt 𝔐) := ⟨w1, fun _ _ => trivial, fun i hi i' hi' => absurd (lt_one (w2 ▸ hi) ▸ hi') (not_lt_zero i')⟩
  obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair 0 w) (show pair 0 w ∈ TD D from ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rw [snd_pair]; exact hw⟩)
  exact ⟨z, h1, h2, by rw [h3, fst_pair], by rw [h3, snd_pair]; exact w2, by rw [h3, snd_pair]; exact w3⟩
theorem one_ex : ∃ z, z ∈ NmD D L ∧ One z := by
  obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair 0 0) (show pair 0 0 ∈ TD D from ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rw [snd_pair]; exact pw_nil⟩)
  exact ⟨z, h1, h2, by rw [h3, fst_pair], by rw [h3, snd_pair, len_zero]⟩
theorem trmR_uniq {t k z z' : 𝔐.N} (hz : z ∈ NmD D L) (hz' : z' ∈ NmD D L) (h : TrmR t k z) (h' : TrmR t k z') : z = z' :=
  nm_one hz hz' h.1 h'.1 (h.2.1.trans h'.2.1.symm) (seq_ext (nm_exp hz h.1).1 (nm_exp hz' h'.1).1 (h.2.2.1.trans h'.2.2.1.symm) fun i hi => (h.2.2.2 i (h.2.2.1 ▸ hi)).trans (h'.2.2.2 i (h.2.2.1 ▸ hi)).symm)
theorem mrk_uniq {j z z' : 𝔐.N} (hz : z ∈ NmD D L) (hz' : z' ∈ NmD D L) (h : Mrk j z) (h' : Mrk j z') : z = z' :=
  nm_one hz hz' h.1 h'.1 (h.2.1.trans h'.2.1.symm) (seq_ext (nm_exp hz h.1).1 (nm_exp hz' h'.1).1 (h.2.2.1.trans h'.2.2.1.symm) fun i hi => by obtain rfl := lt_one (h.2.2.1 ▸ hi); exact h.2.2.2.trans h'.2.2.2.symm)
theorem one_uniq {z z' : 𝔐.N} (hz : z ∈ NmD D L) (hz' : z' ∈ NmD D L) (h : One z) (h' : One z') : z = z' :=
  nm_one hz hz' h.1 h'.1 (h.2.1.trans h'.2.1.symm) (by rw [eq_nil (nm_exp hz h.1).1 h.2.2, eq_nil (nm_exp hz' h'.1).1 h'.2.2])

include l hv

/-- All these names are below one bound. -/
theorem hull_bd : ∃ b, ∀ z, z ∈ NmD D L → HullP v z → z < b := by
  have hD := (names_lin l).dom
  have B {q i k x : 𝔐.N} (hq : q < len v) (hi : i ≤ x) (hx : x ≤ v) (hk : k ≤ v) : pair q (pair i k) < pair v (pair v v) + 1 := (lt_succ_le _ _).mpr (pair_mono (hq.le.trans (len_le v)) (pair_mono (hi.trans hx) hk))
  have e1 (q : 𝔐.N) : len (ent v q) ≤ v := (len_le _).trans (ent_le _ _)
  have e2 (q i : 𝔐.N) : len (snd (ent (ent v q) i)) ≤ v := (len_le _).trans ((snd_le _).trans ((ent_le _ _).trans (ent_le _ _)))
  obtain ⟨o, o1, o2⟩ := one_ex (D := D) (L := L)
  obtain ⟨b1, h1⟩ := fam_bd (G := fun x => fst x < len v ∧ snd (snd x) < len (ent v (fst x)) + 1) (R := fun x z => z ∈ NmD D L ∧ PreR (ent v (fst x)) (snd (snd x)) z) (by bdd [Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent])
    (by bdd [Fn0.memF hD, sig_preR, Fn0.fst, Fn0.snd, Fn0.ent]) (pair v (pair v v) + 1) (fun x _ g => by
      obtain ⟨z, z1, z2, z3⟩ := pre_ex (ent v (fst x)) (snd (snd x)); exact ⟨z, preR_mem (hv _ g.1) ((lt_succ_le _ _).mp g.2) z1 ⟨z2, z3⟩, z2, z3⟩)
    fun x y y' h h' => seq_ext h.1.1 h'.1.1 (h.2.1.trans h'.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (h'.2.2 i (h.2.1 ▸ hi)).symm
  obtain ⟨b2, h2⟩ := fam_bd (G := fun x => fst x < len v ∧ (fst (snd x) < len (ent v (fst x)) ∧ snd (snd x) < len (snd (ent (ent v (fst x)) (fst (snd x)))) + 1)) (R := fun x z => z ∈ NmD D L ∧ TrmR (ent (ent v (fst x)) (fst (snd x))) (snd (snd x)) z)
    (by bdd [Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]) (by bdd [Fn0.memF hD, sig_trmR, Fn0.fst, Fn0.snd, Fn0.ent]) (pair v (pair v v) + 1)
    (fun x _ g => trmR_ex ((hv _ g.1).2.1 _ g.2.1) ((lt_succ_le _ _).mp g.2.2)) fun x y y' h h' => trmR_uniq h.1 h'.1 h.2 h'.2
  obtain ⟨b3, h3⟩ := fam_bd (G := fun x => (0 : 𝔐.N) = 0) (R := fun x z => z ∈ NmD D L ∧ Mrk (ent (snd (ent (ent v (fst x)) (fst (snd x)))) (snd (snd x))) z)
    (by bdd) (by bdd [Fn0.memF hD, Fn0.mrk, Fn0.fst, Fn0.snd, Fn0.ent]) (pair v (pair v v) + 1)
    (fun x _ _ => mrk_ex _) fun x y y' h h' => mrk_uniq h.1 h'.1 h.2 h'.2
  have s1 : o + 1 ≤ o + 1 + b1 + b2 + b3 := by rw [add_assoc, add_assoc]; exact le_self_add
  have s2 : b1 ≤ o + 1 + b1 + b2 + b3 := by rw [add_assoc]; exact (le_add_self (a := b1) (b := o + 1)).trans le_self_add
  have s3 : b2 ≤ o + 1 + b1 + b2 + b3 := (le_add_self (a := b2) (b := o + 1 + b1)).trans le_self_add
  refine ⟨o + 1 + b1 + b2 + b3, fun z hz h => ?_⟩
  rcases h with h | ⟨q, hq, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩
  · rw [one_uniq hz o1 h o2]; exact (lt_succ_self o).trans_le s1
  · refine (h1 (pair q (pair 0 k)) (B hq zero_le le_rfl (((lt_succ_le _ _).mp hk).trans (e1 q))) ?_ z ?_).trans_le s2 <;> simp only [fst_pair, snd_pair]
    exacts [⟨hq, hk⟩, ⟨hz, h⟩]
  · refine (h2 (pair q (pair i k)) (B hq hi.le (e1 q) (((lt_succ_le _ _).mp hk).trans (e2 q i))) ?_ z ?_).trans_le s3 <;> simp only [fst_pair, snd_pair]
    exacts [⟨hq, hi, hk⟩, ⟨hz, h⟩]
  · refine (h3 (pair q (pair i k)) (B hq hi.le (e1 q) (hk.le.trans (e2 q i))) rfl z ?_).trans_le le_add_self
    simp only [fst_pair, snd_pair]; exact ⟨hz, h⟩

/-- **Every finite set of names lies in a closed set of names**; its seeds occur in the given names. -/
theorem hull : ∃ y, Pat D L y ∧ (∀ q, q < len v → ∃ p, p < len y ∧ ent y p = ent v q) ∧ ∀ p s, p < len y → SeedAt s (ent y p) → ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ fst (ent (ent v q) i) = s + 1 := by
  have o := names_lin l
  have hD := o.dom
  obtain ⟨b, hb⟩ := hull_bd l hv
  obtain ⟨y, T, h⟩ := sort_ex o (P := fun z => z ∈ NmD D L ∧ HullP v z) (by unfold HullP; bdd [Fn0.memF hD, Fn0.one, sig_preR, sig_trmR, Fn0.mrk, Fn0.snd, Fn0.len, Fn0.ent]) (fun _ h => h.1) b
  have put {z : 𝔐.N} (hz : z ∈ NmD D L) (q : HullP v z) : ∃ p, p < len y ∧ ent y p = z := (h z).mpr ⟨hb z hz q, hz, q⟩
  have get {p : 𝔐.N} (hp : p < len y) : ent y p ∈ NmD D L ∧ HullP v (ent y p) := ((h _).mp ⟨p, hp, rfl⟩).2
  obtain ⟨u, u1, u2⟩ := one_ex (D := D) (L := L)
  by_cases v0 : ∃ q, q < len v
  swap
  · -- no names at all: the closed set {0, 1}
    obtain ⟨c, hc⟩ := flat_ex (0 : 𝔐.N) 0
    have t0 : Tup D L 0 0 := ⟨isSeq_zero, len_zero, fun i h => absurd h (not_lt_zero i), fun i h => absurd h (not_lt_zero i)⟩
    refine ⟨c, flat_pat t0 hc, fun q hq => absurd ⟨q, hq⟩ v0, fun p s hp hs => ?_⟩
    exfalso
    rcases place_lt (hc.2.1 ▸ hp) with rfl | rfl | ⟨k, hk, -⟩
    · exact zero_lt_one'.ne (hc.zero.symm.trans hs.1)
    · exact succ_ne_zero s (hs.2.1.symm.trans hc.one.2.1)
    · exact not_lt_zero k hk
  obtain ⟨q0, hq0⟩ := v0
  have nil : ∃ p, p < len y ∧ len (ent y p) = 0 := by
    obtain ⟨p, hp, e⟩ := put pw_nil (.inr (.inl ⟨q0, hq0, 0, (lt_succ_le _ _).mpr zero_le, len_zero, fun i hi => absurd hi (not_lt_zero i)⟩))
    exact ⟨p, hp, by rw [e, len_zero]⟩
  have un : ∃ p, p < len y ∧ One (ent y p) := by obtain ⟨p, hp, e⟩ := put u1 (.inl u2); exact ⟨p, hp, e ▸ u2⟩
  refine ⟨y, ⟨T, nil, un, fun p hp k _ ek => ?_, fun p hp e k _ ek => ?_⟩, fun q hq => ?_, fun p s hp hs => ?_⟩
  · -- beginnings and last terms
    obtain ⟨hz, H⟩ := get hp
    have short (e : len (ent y p) = 1) : (∃ a, a < len y ∧ (len (ent y a) = k ∧ ∀ i, i < k → ent (ent y a) i = ent (ent y p) i)) ∧ ∃ b, b < len y ∧ (len (ent y b) = 1 ∧ ent (ent y b) 0 = ent (ent y p) k) := by
      obtain rfl : k = 0 := succ_inj _ _ (by rw [← ek, e, zero_add])
      obtain ⟨a, ha, a1⟩ := nil
      exact ⟨⟨a, ha, a1, fun i hi => absurd hi (not_lt_zero i)⟩, p, hp, e, rfl⟩
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact short c.1
    · obtain rfl : k' = k + 1 := c.1.symm.trans ek
      have kq : k < len (ent v q) := (succ_le _ _).mp ((lt_succ_le _ _).mp hk')
      constructor
      · obtain ⟨a, a1, a2, a3⟩ := pre_ex (ent v q) k
        obtain ⟨p', hp', e'⟩ := put (preR_mem (hv q hq) kq.le a1 ⟨a2, a3⟩) (.inr (.inl ⟨q, hq, k, kq.trans (lt_succ_self _), a2, a3⟩))
        exact ⟨p', hp', e' ▸ a2, fun i hi => by rw [e', a3 i hi, c.2 i (hi.trans (lt_succ_self k))]⟩
      · have ht := (hv q hq).2.1 k kq
        obtain ⟨z, z1, z2, z3, z4, z5⟩ := trmR_ex (L := L) ht le_rfl
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inl ⟨q, hq, k, kq, _, lt_succ_self _, z2, z3, z4, z5⟩)))
        refine ⟨p', hp', e' ▸ z2, ?_⟩
        rw [e', c.2 k (lt_succ_self k), (nm_term z1 z2).1, ht.1, z3, seq_ext (nm_exp z1 z2).1 ht.2.2.1 z4 fun i hi => z5 i (z4 ▸ hi)]
    · exact short c.1
    · exact short c.1
  · -- products
    obtain ⟨hz, H⟩ := get hp
    have done {t k' : 𝔐.N} {q i : 𝔐.N} (hq : q < len v) (hi : i < len (ent v q)) (et : t = ent (ent v q) i) (hk' : k' ≤ len (snd t)) (c : TrmR t k' (ent y p)) :
        (∃ a, a < len y ∧ (len (ent y a) = 1 ∧ (fst (ent (ent y a) 0) = fst (ent (ent y p) 0) ∧ (len (snd (ent (ent y a) 0)) = k ∧ ∀ i, i < k → ent (snd (ent (ent y a) 0)) i = ent (snd (ent (ent y p) 0)) i)))) ∧
          ∃ m, m < len y ∧ Mrk (ent (snd (ent (ent y p) 0)) k) (ent y m) := by
      subst et
      obtain rfl : k' = k + 1 := c.2.2.1.symm.trans ek
      have kt : k < len (snd (ent (ent v q) i)) := (succ_le _ _).mp hk'
      have ht := (hv q hq).2.1 i hi
      constructor
      · obtain ⟨z, z1, z2, z3, z4, z5⟩ := trmR_ex (L := L) ht kt.le
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inl ⟨q, hq, i, hi, k, kt.trans (lt_succ_self _), z2, z3, z4, z5⟩)))
        exact ⟨p', hp', e' ▸ z2, by rw [e', z3, c.2.1], by rw [e', z4], fun i hi => by rw [e', z5 i hi, c.2.2.2 i (hi.trans (lt_succ_self k))]⟩
      · obtain ⟨z, z1, z2⟩ := mrk_ex (D := D) (L := L) (ent (snd (ent (ent v q) i)) k)
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inr ⟨q, hq, i, hi, k, kt, z2⟩)))
        exact ⟨p', hp', by rw [e', c.2.2.2 k (lt_succ_self k)]; exact z2⟩
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact absurd (c.2.2.symm.trans ek) (succ_ne_zero k).symm
    · obtain rfl : k' = 1 := c.1.symm.trans e
      have q1 : 0 < len (ent v q) := (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk')
      have t := c.2 0 zero_lt_one'
      exact done hq q1 rfl le_rfl ⟨e, by rw [t], by rw [t], fun i _ => by rw [t]⟩
    · exact done hq hi rfl ((lt_succ_le _ _).mp hk') c
    · obtain rfl : k = 0 := succ_inj _ _ (by rw [← ek, c.2.2.1, zero_add])
      obtain ⟨a, ha, a1, a2, a3⟩ := un
      exact ⟨⟨a, ha, a1, a2.trans c.2.1.symm, a3, fun i hi => absurd hi (not_lt_zero i)⟩, p, hp, by rw [c.2.2.2]; exact c⟩
  · exact put (hv q hq) (.inr (.inl ⟨q, hq, _, lt_succ_self _, rfl, fun _ _ => rfl⟩))
  · obtain ⟨hz, H⟩ := get hp
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)
    · obtain rfl : k' = 1 := c.1.symm.trans hs.1
      exact ⟨q, hq, 0, (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk'), by rw [← c.2 0 zero_lt_one', hs.2.1]⟩
    · exact ⟨q, hq, i, hi, c.2.1.symm.trans hs.2.1⟩
    · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)
end

end LogicUnity.CrossRepo.WeakBase
