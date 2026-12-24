import LogicUnity.CrossRepo.RoadWeakBaseOccLow

/-!
# WEAK BASE: one set decides occurrence for ξ ↦ β + ξ iff IΣ⁰₂, in every model of RCA₀

* `inj_le`: a coded injection from the numbers below a into those below b gives a ≤ b. `few_exp`, `mem_len`: a closed tuple with m members has at most m exponents, and its members have less than m terms.
* `occ_emb_ex`: with the table of the finite gaps of β, each closed tuple with m members has a copy with exponents in a finite set that depends only on m.
* `occ_of_isig`: IΣ⁰₂ gives the deciding set. **`occ_iff`: `OccF 𝔐 ↔ ISig2 𝔐`** in every model of RCA₀.

The proof. IΣ⁰₂ gives the list of the gaps of β with finitely many elements, and one bound for these elements (`sbd`). If P occurs, then with m the number of places of P it occurs with exponents of β, elements of finite gaps, and the first m listed elements of each infinite gap.
So "P does not occur" is Σ⁰₁: there is a list with enough elements in every gap, a bound for the tuples over it, and no tuple below the bound is closed with datum P. As "P occurs" is Σ⁰₁ too, the set exists.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Counting -/

/-- **A coded injection.** -/
theorem inj_le {r a b : 𝔐.N} (h : ∀ i, i < a → ent r i < b) (inj : ∀ i, i < a → ∀ j, j < a → ent r i = ent r j → i = j) : a ≤ b := by
  have key : ∀ k, ∃ e, k ≤ a → Tup Set.univ (NLt 𝔐) k e ∧ ∀ i, i < k → ∃ j, j < k ∧ ent r j = ent e i := by
    refine induction _ (Sig1.mk (R := fun v e => v 0 ≤ a → Tup Set.univ (NLt 𝔐) (v 0) e ∧ ∀ i, i < v 0 → ∃ j, j < v 0 ∧ ent r j = ent e i) (by bdd [Fn0.tup nlt_lin, Fn0.ent]))
      ⟨0, fun _ => ⟨⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩, fun i hi => absurd hi (not_lt_zero i)⟩⟩ ?_
    rintro k ⟨e, he⟩
    by_cases hk : k + 1 ≤ a
    · have ka := (succ_le _ _).mp hk
      obtain ⟨E, he⟩ := he ka.le
      obtain ⟨e', E', h'⟩ := tup_insert nlt_lin E (Set.mem_univ (ent r k)) fun i hi q => by
        obtain ⟨j, hj, q'⟩ := he i hi
        exact hj.ne (inj j (hj.trans ka) k ka (q'.trans q))
      refine ⟨e', fun _ => ⟨E', fun i hi => ?_⟩⟩
      rcases (h' _).mp ⟨i, hi, rfl⟩ with q | ⟨i', hi', q⟩
      · exact ⟨k, lt_succ_self k, q.symm⟩
      · obtain ⟨j, hj, q'⟩ := he i' hi'; exact ⟨j, hj.trans (lt_succ_self k), q'.trans q⟩
    · exact ⟨0, fun h => absurd h hk⟩
  obtain ⟨e, he⟩ := key a
  obtain ⟨E, he⟩ := he le_rfl
  have grow : ∀ i, i < a → i ≤ ent e i := by
    refine indF (P := fun i => i < a → i ≤ ent e i) (by bdd [Fn0.ent]) (fun _ => zero_le) fun i ih hi => ?_
    exact (succ_le _ _).mpr ((ih ((lt_succ_self i).trans hi)).trans_lt (nlt.mp (E.inc _ hi i (lt_succ_self i))))
  rcases zero_or_succ a with rfl | ⟨k, rfl⟩
  · exact zero_le
  · obtain ⟨j, hj, q⟩ := he k (lt_succ_self k)
    exact (succ_le _ _).mpr ((grow k (lt_succ_self k)).trans_lt (q ▸ h j hj))

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B y : 𝔐.N} (hy : ClosedB D L B y)
include l hy

/-- **There are at most as many exponents as members.** -/
theorem few_exp {t : 𝔐.N} (T : Tup D L (len t) t) (h : ∀ i, i < len t → Used y y (ent t i)) : len t ≤ len y := by
  obtain ⟨r, -, -, r1⟩ := exists_seq (R := fun i q => q < len y ∧ ∃ k, k < len (ent y q) ∧ (len (ent y q) = k + 1 ∧ ent (ent y q) k = ent t i)) (by bdd [Fn0.len, Fn0.ent]) (len t) fun i hi => by
    obtain ⟨p, hp, k, hk, e⟩ := h i hi
    obtain ⟨q, hq, q1, q2⟩ := hy.prefixes hp (k + 1) ((succ_le _ _).mpr hk)
    exact ⟨q, hq, k, q1 ▸ lt_succ_self k, q1, (q2 k (lt_succ_self k)).trans e⟩
  refine inj_le (r := r) (fun i hi => (r1 i hi).1) fun i hi j hj e => (T.eq_iff l hi hj).mp ?_
  obtain ⟨-, k, -, k1, k2⟩ := r1 i hi; obtain ⟨-, k', -, k1', k2'⟩ := r1 j hj
  rw [e] at k1 k2
  obtain rfl : k = k' := add_right_cancel (k1.symm.trans k1')
  exact k2.symm.trans k2'

/-- **The members have fewer terms than there are members.** -/
theorem mem_len {p : 𝔐.N} (hp : p < len y) : len (ent y p) < len y := by
  have key : ∀ k, k ≤ len (ent y p) → ∃ q, q < len y ∧ (k ≤ q ∧ (len (ent y q) = k ∧ ∀ i, i < k → ent (ent y q) i = ent (ent y p) i)) := by
    refine indF (P := fun k => k ≤ len (ent y p) → ∃ q, q < len y ∧ (k ≤ q ∧ (len (ent y q) = k ∧ ∀ i, i < k → ent (ent y q) i = ent (ent y p) i))) (by bdd [Fn0.len, Fn0.ent]) (fun _ => ?_) fun k ih hk => ?_
    · obtain ⟨q, hq, e⟩ := hy.zero; exact ⟨q, hq, zero_le, e, fun i hi => absurd hi (not_lt_zero i)⟩
    · obtain ⟨q, hq, a, b, c⟩ := ih ((lt_succ_self k).le.trans hk)
      obtain ⟨q', hq', b', c'⟩ := hy.prefixes hp (k + 1) hk
      refine ⟨q', hq', (succ_le _ _).mpr (a.trans_lt ((hy.tup.lt_iff (pw_lin l) hq hq').mp (lexL.mpr (lexS_prefix b' b fun i hi => ?_)))), b', c'⟩
      rw [c i hi, c' i (hi.trans (lt_succ_self k))]
  obtain ⟨q, hq, a, -⟩ := key _ le_rfl
  exact a.trans_lt hq
end

/-! ### A copy with exponents in a finite set -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B W V : 𝔐.N} (hB : B ∈ Pw D L)
  (T1 : ∀ j, j < len B + 1 → Tup (GapS D L B j) L (len (ent W j)) (ent W j)) (T2 : ∀ j, j < len B + 1 → Tup (GapS D L B j) L (len (ent W j)) (ent V j))
include l hB T1 T2

/-- The map from the lists W to the lists V respects the order and fixes the exponents of β. -/
theorem th_PI_of : PI L L (Th B W V) := by
  have mix {k j i : 𝔐.N} (hk : k < len B) (hj : j < len B + 1) (hi : i < len (ent W j)) :
      (Less L (ent B k) (ent (ent W j) i) ↔ Less L (ent B k) (ent (ent V j) i)) ∧ (Less L (ent (ent W j) i) (ent B k) ↔ Less L (ent (ent V j) i) (ent B k)) ∧ ent B k ≠ ent (ent W j) i ∧ ent B k ≠ ent (ent V j) i := by
    have a := (T1 j hj).dom i hi; have b := (T2 j hj).dom i hi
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
  · have a := (T1 j hj).dom i hi; have b := (T2 j hj).dom i hi
    have a' := (T1 j' hj').dom i' hi'; have b' := (T2 j' hj').dom i' hi'
    rcases lt_trichotomy j j' with q | rfl | q
    · have z1 := gap_lt l hB a a' q; have z2 := gap_lt l hB b b' q
      exact ⟨iff_of_false (l.asymm a'.1 a.1 z1) (l.asymm b'.1 b.1 z2), iff_of_false (fun e => l.irr _ a'.1 (e ▸ z1)) fun e => l.irr _ b'.1 (e ▸ z2)⟩
    · have g := gap_lin l (B := B) j
      exact ⟨((T1 j hj).lt_iff g hi hi').trans ((T2 j hj).lt_iff g hi hi').symm, ((T1 j hj).eq_iff g hi hi').trans ((T2 j hj).eq_iff g hi hi').symm⟩
    · have z1 := gap_lt l hB a' a q; have z2 := gap_lt l hB b' b q
      exact ⟨iff_of_true z1 z2, iff_of_false (fun e => l.irr _ a'.1 (e ▸ z1)) fun e => l.irr _ b'.1 (e ▸ z2)⟩
end

/-- **Each closed tuple has a copy with exponents in the finite set of Z**, if Z lists enough elements. -/
theorem occ_emb_ex {D L : Set 𝔐.N} (l : Lin D L) {B s M Z y : 𝔐.N} (hB : B ∈ Pw D L)
    (tab : ∀ j, j < len B + 1 → InL s j → ∀ x, x ∈ GapS D L B j → x < M) (G : Good D L B s M (len y) Z) (hy : ClosedB D L B y) :
    ∃ c, CopB D L B y c ∧ ∀ p, p < len y → ∀ i, i < len (ent c p) → InE B Z (ent (ent c p) i) := by
  -- the exponents of y in each gap
  obtain ⟨W, -, -, hW⟩ := exists_seq (R := fun j e => Tup (GapS D L B j) L (len e) e ∧ ((∀ i, i < len e → Used y y (ent e i)) ∧ ∀ z, z < y + 1 → z ∈ GapS D L B j → Used y y z → ∃ i, i < len e ∧ ent e i = z))
    (by bdd [gap_tup_sig l B, mem_gap_sig l B, Used.sig, Fn0.len, Fn0.ent]) (len B + 1) fun j _ => by
      obtain ⟨e, e1, e2⟩ := sort_ex (gap_lin l (B := B) j) (P := fun x => x ∈ GapS D L B j ∧ Used y y x) (by bdd [mem_gap_sig l B, Used.sig]) (fun _ h => h.1) (y + 1)
      exact ⟨e, e1, fun i hi => ((e2 _).mp ⟨i, hi, rfl⟩).2.2, fun z h1 h2 h3 => (e2 z).mpr ⟨h1, h2, h3⟩⟩
  have T1 (j : 𝔐.N) (hj : j < len B + 1) := (hW j hj).1
  have few {j : 𝔐.N} (hj : j < len B + 1) : len (ent W j) ≤ len y :=
    few_exp l hy ⟨(T1 j hj).seq, rfl, fun i hi => ((T1 j hj).dom i hi).1, (T1 j hj).inc⟩ (hW j hj).2.1
  -- where they go: nothing moves in the finite gaps
  obtain ⟨V, -, -, hV⟩ := exists_seq (R := fun j e => (InL s j ∧ e = ent W j) ∨ (¬ InL s j ∧ (IsSeq e ∧ (len e = len (ent W j) ∧ ∀ i, i < len (ent W j) → ent e i = ent (ent Z j) i))))
    (by bdd [InL.sig, Fn0.isSeq, Fn0.len, Fn0.ent]) (len B + 1) fun j _ => by
      by_cases q : InL s j
      · exact ⟨_, .inl ⟨q, rfl⟩⟩
      · obtain ⟨e, h1, h2, h3⟩ := seq_fn (g := fun i => ent (ent Z j) i) (.ent (.const _) (.var 0)) (len (ent W j)); exact ⟨e, .inr ⟨q, h1, h2, h3⟩⟩
  have T2 (j : 𝔐.N) (hj : j < len B + 1) : Tup (GapS D L B j) L (len (ent W j)) (ent V j) := by
    rcases hV j hj with ⟨-, e⟩ | ⟨q, h1, h2, h3⟩
    · rw [e]; exact T1 j hj
    · obtain ⟨g1, -, g3⟩ := G j hj
      have le := (few hj).trans (g3 q)
      refine ⟨h1, h2, fun i hi => ?_, fun i hi i' hi' => ?_⟩
      · rw [h3 i hi]; exact g1.dom i (hi.trans_le le)
      · rw [h3 i hi, h3 i' (hi'.trans hi)]; exact g1.inc i (hi.trans_le le) i' hi'
  have P := th_PI_of l hB T1 T2
  have hT := th_sig B W V
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR (Th B W V) (ent y p) z) (by bdd [Fn0.seqR hT, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => Th B W V (ent (ent y p) i) b) (by bdd [hT.app2, Fn0.ent]) (len (ent y p)) fun i hi => by
      have xD := (hy.tup.dom p hp).2.1 i hi
      by_cases nb : InB B (ent (ent y p) i)
      · exact ⟨_, .inl ⟨nb, rfl⟩⟩
      · obtain ⟨j, hj, g⟩ := gap_ex l hB xD nb
        obtain ⟨k, hk, e⟩ := (hW j hj).2.2 _ ((lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _))) g ⟨p, hp, i, hi, rfl⟩
        exact ⟨_, .inr ⟨j, hj, k, hk, e, rfl⟩⟩
    exact ⟨z, (hy.tup.dom p hp).1, z1, z2.symm, z3⟩
  have C := ren_cop l hB (copF_refl hy.tup) P (fun k hk => .inl ⟨⟨k, hk, rfl⟩, rfl⟩) (by rintro _ _ (⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨j, hj, i, hi, rfl, rfl⟩); exacts [hB.2.1 k hk, ((T2 j hj).dom i hi).1]) ⟨c1, c2⟩ c3
  refine ⟨c, C.cop l hy.tup hB, fun p hp i hi => ?_⟩
  rcases (c3 p hp).2.2.2 i ((c3 p hp).2.2.1.symm ▸ hi) with ⟨q, r⟩ | ⟨j, hj, k, hk, -, r⟩
  · rw [r]; exact .inl q
  · obtain ⟨-, g2, g3⟩ := G j hj
    rcases hV j hj with ⟨f, e⟩ | ⟨f, h1, h2, h3⟩
    · have g := (T2 j hj).dom k hk
      obtain ⟨i', hi', e'⟩ := g2 f _ (tab j hj f _ g) g
      exact .inr ⟨j, hj, i', hi', e'.trans r⟩
    · exact .inr ⟨j, hj, k, hk.trans_le ((few hj).trans (g3 f)), (h3 k hk).symm.trans r⟩

/-! ### The deciding set -/

/-- **IΣ⁰₂ gives the deciding set.** -/
theorem occ_of_isig (H : ISig2 𝔐) : OccF 𝔐 := by
  intro D L w B hB
  have l := w.toLin
  obtain ⟨s, M, tb⟩ := sbd H (R := fun j b x => x ∈ GapS D L B j → x < b) (by bdd [mem_gap_sig l B]) (len B + 1)
  have tab (j : 𝔐.N) (hj : j < len B + 1) : (InL s j ↔ ∃ b, ∀ x, x ∈ GapS D L B j → x < b) ∧ (InL s j → ∀ x, x ∈ GapS D L B j → x < M) :=
    ⟨(tb j hj).1, fun h x hx => by obtain ⟨b, hb, k⟩ := (tb j hj).2 h; exact (k x hx).trans hb⟩
  obtain ⟨T, hT, dT⟩ := dat_sig l hB
  have occ (P : 𝔐.N) : OccB D L B P ↔ ∃ y, ClsF D L B y ∧ T P y :=
    exists_congr fun y => ⟨fun ⟨a, b⟩ => ⟨(closed_iff l hB).mp a, (dT y a.tup.dom P).mp b⟩, fun ⟨a, b⟩ => ⟨(closed_iff l hB).mpr a, (dT y a.1.dom P).mpr b⟩⟩
  -- a proof that P does not occur
  let Rf (P z : 𝔐.N) : Prop := Good D L B s M (fst P) (fst z) ∧ ((Cert (fst P) (fst z + B + 1) (fst (snd z)) ∧ Cert (fst P) (fst (snd z)) (snd (snd z))) ∧
    ∀ c, c < snd (snd z) → (∀ p, p < len c → ∀ i, i < len (ent c p) → InE B (fst z) (ent (ent c p) i)) → ¬ (ClsF D L B c ∧ T P c))
  have hRf : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rf (v 0) (v 1) := by simp only [Rf]; bdd [good_sig l B, Cert.sig, InE.sig, clsF_sig l B, hT.app2, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]
  have nocc (P : 𝔐.N) : OccB D L B P ↔ ∀ z, ¬ Rf P z := by
    constructor
    · rintro ⟨y, y1, y2⟩ z ⟨G, ⟨v1, v2⟩, h⟩
      have e : fst P = len y := by rw [y2.1, fst_pair]
      rw [e] at G v1 v2
      obtain ⟨c, c1, c2⟩ := occ_emb_ex l hB (fun j hj => (tab j hj).2) G y1
      obtain ⟨k1, k2⟩ := (occ_copy l hB y1 y2).mpr c1
      have cl := c1.tup.len
      refine h c (v2.bd c1.tup.seq cl.le fun p hp => v1.bd (k1.tup.dom p hp).1 (cl ▸ (mem_len l k1 hp).le) fun i hi => (lt_succ_le _ _).mpr ?_) (fun p hp i hi => c2 p (cl ▸ hp) i hi) ⟨(closed_iff l hB).mp k1, (dT c k1.tup.dom P).mp k2⟩
      rcases c2 p (cl ▸ hp) i hi with ⟨k, -, q⟩ | ⟨j, -, k, -, q⟩
      · rw [← q]; exact (ent_le _ _).trans le_add_self
      · rw [← q]; exact ((ent_le _ _).trans (ent_le _ _)).trans le_self_add
    · intro h
      by_contra no
      obtain ⟨Z, G⟩ := good_ex w tab (fst P)
      obtain ⟨v1, h1⟩ := cert_ex (Z + B + 1) (fst P)
      obtain ⟨v2, h2⟩ := cert_ex v1 (fst P)
      refine h (pair Z (pair v1 v2)) ?_
      simp only [Rf, fst_pair, snd_pair]
      exact ⟨G, ⟨h1, h2⟩, fun c _ _ k => no ((occ P).mpr ⟨c, k⟩)⟩
  refine ⟨{P | OccB D L B P}, comprehension _ ?_ ?_, fun P => Iff.rfl⟩
  · exact (Sig1.mk (R := fun v y => ClsF D L B y ∧ T (v 0) y) (by bdd [clsF_sig l B, hT.app2])).of_iff fun v => occ _
  · exact (Pi1.mk (R := fun v z => ¬ Rf (v 0) z) (by bdd [hRf.app2])).of_iff fun v => nocc _

/-- **For ξ ↦ β + ξ, for all well-orders and all β together: one set decides which data occur iff IΣ⁰₂ holds**, in every model of RCA₀. -/
theorem occ_iff : OccF 𝔐 ↔ ISig2 𝔐 := ⟨isig_of_occ, occ_of_isig⟩

/-- So deciding occurrence and comparing least copies are equivalent. -/
theorem occ_iff_cmp : OccF 𝔐 ↔ CmpB 𝔐 := occ_iff.trans cmp_iff.symm

end LogicUnity.CrossRepo.WeakBase
