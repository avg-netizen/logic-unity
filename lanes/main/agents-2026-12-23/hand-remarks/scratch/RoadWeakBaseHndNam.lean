import LogicUnity.CrossRepo.RoadWeakBaseOccCmp
import RoadWeakBaseHndFst

/-!
# WEAK BASE: the map ξ ↦ β + ξ for β with a fixed number of terms

For all β together least copies need BΣ⁰₂ (`lea_iff`), and one comparing set and one deciding set need IΣ⁰₂ (`cmp_iff`, `occ_iff`, `cmpP_iff`). The reason is the number of terms of β, which may be nonstandard:

* **`lea_fix`, `cmp_fix`, `occ_fix`, `cmpP_fix`**: let k be a standard number. In every model of RCA₀, for every well-order X and every β with k terms, every pattern has a least copy, one set of the model compares the least copies of all patterns (given as closed tuples, or as data), and one set decides which data occur.

The number k is fixed outside of the model; the patterns, their number of members and the well-order are arbitrary. For k = 0 the map is the identity, so this is the level without a named map.

The proof. The exponents of β divide X into k + 1 gaps. Finitely many choices, for a standard number k + 1, need no collection and no induction inside the model (`seq_fix`): so there is a table of the finite gaps with a bound (`tab_fix`), and a list of the first elements of all gaps (`star_fix`). Every copy can be pushed down, gap by gap, into the first elements of the gaps, as many as the pattern has members; so the best copy for each exponent is below one bound.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Every pattern has a least copy, for the one well-order (D, L) and the one β. -/
def LeaAt (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∀ y, ClosedB D L B y → ∃ c, LeastB D L B y c
/-- One set compares the least copies of all patterns, for the one well-order and the one β. -/
def CmpAt (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ y y', ClosedB D L B y → ClosedB D L B y' → ∀ c c', LeastB D L B y c → LeastB D L B y' c' →
  ∀ p, p < len y → ∀ q, q < len y' → (pair (pair y p) (pair y' q) ∈ F ↔ LexS L (ent c p) (ent c' q))
/-- One set decides which data occur. -/
def OccAt (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ P, P ∈ F ↔ OccB D L B P
/-- One set compares the least copies of all patterns given as data. -/
def CmpPAt (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ P Q p q, pair (pair P p) (pair Q q) ∈ F ↔
  ∃ c c', (LeaP D L B P c ∧ LeaP D L B Q c') ∧ (p < len c ∧ q < len c') ∧ ¬ LexS L (ent c' q) (ent c p)

theorem leaB_iff_at : LeaB 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → LeaAt D L B := Iff.rfl
theorem cmpB_iff_at : CmpB 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → CmpAt D L B := Iff.rfl
theorem occF_iff_at : OccF 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → OccAt D L B := Iff.rfl
theorem cmpP_iff_at : CmpP 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → CmpPAt D L B := Iff.rfl

/-! ### Finitely many choices, a standard number of them -/

/-- **Choice for a standard number of cases**, for any relation, by induction outside of the model. -/
theorem seq_fix (k : ℕ) {R : 𝔐.N → 𝔐.N → Prop} (h : ∀ j, j < (k : 𝔐.N) → ∃ y, R j y) : ∃ V, ∀ j, j < (k : 𝔐.N) → R j (ent V j) := by
  induction k with
  | zero => exact ⟨0, fun j hj => absurd (Nat.cast_zero (R := 𝔐.N) ▸ hj) (not_lt_zero j)⟩
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨V, hV⟩ := ih fun j hj => h j (hj.trans (lt_succ_self _))
    obtain ⟨y, hy⟩ := h _ (lt_succ_self _)
    obtain ⟨V', -, h1, h2⟩ := snoc V (k : 𝔐.N) y
    refine ⟨V', fun j hj => ?_⟩
    rcases (lt_succ _ _).mp hj with q | rfl
    · rw [h2 j q]; exact hV j q
    · rw [h1]; exact hy

theorem gap_seq (k : ℕ) {B : 𝔐.N} (hk : len B = (k : 𝔐.N)) {R : 𝔐.N → 𝔐.N → Prop} (h : ∀ j, j < len B + 1 → ∃ y, R j y) : ∃ V, ∀ j, j < len B + 1 → R j (ent V j) := by
  have e : len B + 1 = ((k + 1 : ℕ) : 𝔐.N) := by rw [hk, Nat.cast_succ]
  rw [e] at h ⊢; exact seq_fix _ h

/-- **The table of the finite gaps**, with a bound for their elements. -/
theorem tab_fix (k : ℕ) {D L : Set 𝔐.N} {B : 𝔐.N} (hk : len B = (k : 𝔐.N)) :
    ∃ s M, ∀ j, j < len B + 1 → (InL s j ↔ ∃ b, ∀ x, x ∈ GapS D L B j → x < b) ∧ (InL s j → ∀ x, x ∈ GapS D L B j → x < M) := by
  have one0 : ¬ (0 : 𝔐.N) = 1 := zero_lt_one'.ne
  obtain ⟨Y, hY⟩ := gap_seq k hk (R := fun j z => (fst z = 0 ∧ ¬ ∃ b, ∀ x, x ∈ GapS D L B j → x < b) ∨ (fst z = 1 ∧ ∀ x, x ∈ GapS D L B j → x < snd z)) fun j _ => by
    by_cases q : ∃ b, ∀ x, x ∈ GapS D L B j → x < b
    · obtain ⟨b, hb⟩ := q; exact ⟨pair 1 b, .inr (by rw [fst_pair, snd_pair]; exact ⟨rfl, hb⟩)⟩
    · exact ⟨pair 0 0, .inl (by rw [fst_pair]; exact ⟨rfl, q⟩)⟩
  obtain ⟨s, -, hs⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun j => fst (ent Y j) = 1) (by bdd [Fn0.ent, Fn0.fst]) (fun _ _ => trivial) (len B + 1)
  have key {j : 𝔐.N} (hj : j < len B + 1) (h : InL s j) : ∀ x, x ∈ GapS D L B j → x < snd (ent Y j) := by
    have e := ((hs j).mp h).2
    rcases hY j hj with q | q
    · exact absurd (q.1.symm.trans e) one0
    · exact q.2
  refine ⟨s, Y + 1, fun j hj => ⟨⟨fun h => ⟨_, key hj h⟩, fun h => (hs j).mpr ⟨hj, ?_⟩⟩, fun h x hx => (key hj h x hx).trans_le (((snd_le _).trans (ent_le _ _)).trans (lt_succ_self Y).le)⟩⟩
  rcases hY j hj with q | q
  · exact absurd h q.2
  · exact q.1

/-- The first elements of all gaps, as many as Z lists. -/
theorem star_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B s M a Z : 𝔐.N} (hk : len B = (k : 𝔐.N)) (G : Good D L B s M a Z) : ∃ V, ∀ j, j < len B + 1 → LeastTup (GapS D L B j) L (len (ent Z j)) (ent V j) :=
  gap_seq k hk (R := fun j t => LeastTup (GapS D L B j) L (len (ent Z j)) t) fun j hj => first_tuple (w.sub (gap_mem w.toLin (B := B) j) fun _ h => h.1) (G j hj).1

/-! ### Least copies -/

/-- **Least copies, for β with a standard number of terms.** -/
theorem lea_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hk : len B = (k : 𝔐.N)) : LeaAt D L B := by
  intro y hy
  have l := w.toLin
  have T := hy.tup
  have hc := sig_copF l (B := B) (y := y)
  have hL := l.graph
  -- in each gap the first elements, as many as there are up to the number of members
  obtain ⟨V, hV⟩ := gap_seq k hk (R := fun j t => LeastTup (GapS D L B j) L (len t) t ∧ ∀ m, m ≤ len y → (∃ e, Tup (GapS D L B j) L m e) → m ≤ len t) fun j _ => by
    obtain ⟨M, t, h1, h2⟩ := Mif.top_tup (gap_lin l (B := B) j) (w.sub (gap_mem l (B := B) j) fun _ h => h.1).good (len y)
    exact ⟨t, by rw [h1.1.len]; exact ⟨h1, h2⟩⟩
  -- every copy can be pushed down into them
  have low {c' : 𝔐.N} (h : CopF D L B y c') : ∃ c, CopE D L B V y c ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → ¬ Less L (ent (ent c' p) i) (ent (ent c p) i) := by
    have cl := copB_closed l hB hy (h.cop l T hB)
    obtain ⟨W, -, -, hW⟩ := exists_seq (R := fun j e => Tup (GapS D L B j) L (len e) e ∧ ((∀ i, i < len e → Used c' c' (ent e i)) ∧ ∀ z, z < c' + 1 → z ∈ GapS D L B j → Used c' c' z → ∃ i, i < len e ∧ ent e i = z))
      (by bdd [gap_tup_sig l B, mem_gap_sig l B, Used.sig, Fn0.len, Fn0.ent]) (len B + 1) fun j _ => by
        obtain ⟨e, e1, e2⟩ := sort_ex (gap_lin l (B := B) j) (P := fun x => x ∈ GapS D L B j ∧ Used c' c' x) (by bdd [mem_gap_sig l B, Used.sig]) (fun _ h => h.1) (c' + 1)
        exact ⟨e, e1, fun i hi => ((e2 _).mp ⟨i, hi, rfl⟩).2.2, fun z h1 h2 h3 => (e2 z).mpr ⟨h1, h2, h3⟩⟩
    have T1 (j : 𝔐.N) (hj : j < len B + 1) := (hW j hj).1
    have le {j : 𝔐.N} (hj : j < len B + 1) : len (ent W j) ≤ len (ent V j) :=
      (hV j hj).2 _ ((few_exp l cl ⟨(T1 j hj).seq, rfl, fun i hi => ((T1 j hj).dom i hi).1, (T1 j hj).inc⟩ (hW j hj).2.1).trans h.seq.2.le) ⟨_, T1 j hj⟩
    obtain ⟨V', -, -, hV'⟩ := exists_seq (R := fun j e => IsSeq e ∧ (len e = len (ent W j) ∧ ∀ i, i < len (ent W j) → ent e i = ent (ent V j) i)) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (len B + 1) fun j _ =>
      seq_fn (g := fun i => ent (ent V j) i) (.ent (.const _) (.var 0)) (len (ent W j))
    have T2 (j : 𝔐.N) (hj : j < len B + 1) : Tup (GapS D L B j) L (len (ent W j)) (ent V' j) := by
      obtain ⟨h1, h2, h3⟩ := hV' j hj
      have t := (hV j hj).1.1
      refine ⟨h1, h2, fun i hi => ?_, fun i hi i' hi' => ?_⟩
      · rw [h3 i hi]; exact t.dom i (hi.trans_le (le hj))
      · rw [h3 i hi, h3 i' (hi'.trans hi)]; exact t.inc i (hi.trans_le (le hj)) i' hi'
    have P := th_PI_of l hB T1 T2
    have hT := th_sig B W V'
    have dc {p : 𝔐.N} (hp : p < len y) := h.dom p hp
    obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR (Th B W V') (ent c' p) z) (by bdd [Fn0.seqR hT, Fn0.ent]) (len y) fun p hp => by
      obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => Th B W V' (ent (ent c' p) i) b) (by bdd [hT.app2, Fn0.ent]) (len (ent c' p)) fun i hi => by
        have xD := (dc hp).2.2 i ((dc hp).2.1 ▸ hi)
        by_cases nb : InB B (ent (ent c' p) i)
        · exact ⟨_, .inl ⟨nb, rfl⟩⟩
        · obtain ⟨j, hj, g⟩ := gap_ex l hB xD nb
          obtain ⟨n, hn, e⟩ := (hW j hj).2.2 _ ((lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _))) g ⟨p, h.seq.2.symm ▸ hp, i, hi, rfl⟩
          exact ⟨_, .inr ⟨j, hj, n, hn, e, rfl⟩⟩
      exact ⟨z, (dc hp).1, z1, z2.symm, z3⟩
    refine ⟨c, ⟨ren_cop l hB h P (fun k hk => .inl ⟨⟨k, hk, rfl⟩, rfl⟩) (by rintro _ _ (⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨j, hj, i, hi, rfl, rfl⟩); exacts [hB.2.1 k hk, ((T2 j hj).dom i hi).1]) ⟨c1, c2⟩ c3, fun p hp i hi => ?_⟩, fun p hp i hi => ?_⟩
    · rcases (c3 p hp).2.2.2 i ((dc hp).2.1.symm ▸ hi) with ⟨q, r⟩ | ⟨j, hj, n, hn, -, r⟩
      · rw [r]; exact .inl q
      · exact .inr ⟨j, hj, n, hn.trans_le (le hj), ((hV' j hj).2.2 n hn).symm.trans r⟩
    · rcases (c3 p hp).2.2.2 i ((dc hp).2.1.symm ▸ hi) with ⟨-, r⟩ | ⟨j, hj, n, hn, r', r⟩
      · rw [r]; exact l.irr _ ((dc hp).2.2 i hi)
      · rw [← r, ← r', (hV' j hj).2.2 n hn]; exact le_first (gap_lin l (B := B) j) (hV j hj).1 (T1 j hj) (le hj) n hn
  -- so the copies that are least at one place are below one bound
  obtain ⟨b, hb⟩ : ∃ b, ∀ c, CopE D L B V y c → c < b := by obtain ⟨v, hv⟩ := bdE_ex B V y; exact ⟨_, fun c h => h.bd hv⟩
  have best (p : 𝔐.N) (hp : p < len y) (i : 𝔐.N) (hi : i < len (ent y p)) : ∃ c, c < b ∧ (CopF D L B y c ∧ ∀ c', CopF D L B y c' → ¬ Less L (ent (ent c' p) i) (ent (ent c p) i)) := by
    obtain ⟨c₀, h₀, -⟩ := low (copF_refl (B := B) T)
    obtain ⟨c, h1, h2⟩ := w.min_val (S := fun c => CopE D L B V y c) (copE_sig l B (.const _) (.const _) (.var 0)) (g := fun c => ent (ent c p) i) (by bdd [Fn0.ent]) (fun c h => (h.1.dom p hp).2.2 i hi) h₀
    refine ⟨c, hb c h1, h1.1, fun c' h' q => ?_⟩
    obtain ⟨d, d1, d2⟩ := low h'
    have a := h2 d d1; have b := d2 p hp i hi
    have V {c : 𝔐.N} (h : CopF D L B y c) := (h.dom p hp).2.2 i hi
    rcases l.tot _ _ (V d1.1) (V h') with z | z | z
    · exact a (l.tr _ _ _ (V d1.1) (V h') (V h1.1) z q)
    · exact a (z ▸ q)
    · exact b z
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

/-! ### One comparing set -/

/-- **One comparing set, for β with a standard number of terms.** -/
theorem cmp_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hk : len B = (k : 𝔐.N)) : CmpAt D L B := by
  have l := w.toLin
  have hL := l.graph
  obtain ⟨s, M, tab⟩ := tab_fix k (D := D) (L := L) hk
  obtain ⟨T, hT, cl⟩ := closed_pi l B
  -- the data for one question
  let OK (y y' d : 𝔐.N) : Prop := Good D L B s M (fst (fst d)) (snd (fst d)) ∧ ((Cnt D L y (fst (fst d)) ∧ Cnt D L y' (fst (fst d))) ∧ ((BdE B (snd (fst d)) y (fst (fst (snd d))) ∧ Rep D L B (snd (fst d)) y (fst (fst (snd d))) (snd (fst (snd d)))) ∧ (BdE B (snd (fst d)) y' (fst (snd (snd d))) ∧ Rep D L B (snd (fst d)) y' (fst (snd (snd d))) (snd (snd (snd d))))))
  have hOK : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => OK (v 0) (v 1) (v 2) := by simp only [OK]; bdd [good_sig l B, cnt_sig l, BdE.sig, rep_sig l B, Fn0.fst, Fn0.snd]
  have least {y : 𝔐.N} (hy : ClosedB D L B y) : ∃ c, LeastB D L B y c := lea_fix k w hB hk y hy
  have toF {y c : 𝔐.N} (hy : ClosedB D L B y) (h : LeastB D L B y c) : LeastF D L B y c := ⟨h.1.form l hB hy, fun c' h' => h.2 c' (h'.cop l hy.tup hB)⟩
  have ok_ex {y y' : 𝔐.N} (hy : ClosedB D L B y) (hy' : ClosedB D L B y') : ∃ d, OK y y' d := by
    obtain ⟨a, ha⟩ := cnt_ex l hy.tup; obtain ⟨a', ha'⟩ := cnt_ex l hy'.tup
    obtain ⟨Z, G⟩ := good_ex w tab (a + a')
    obtain ⟨V, hV⟩ := star_fix k w hk G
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
    obtain ⟨V, hV⟩ := star_fix k w hk G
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

/-! ### One deciding set -/

/-- **One deciding set, for β with a standard number of terms.** -/
theorem occ_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hk : len B = (k : 𝔐.N)) : OccAt D L B := by
  have l := w.toLin
  obtain ⟨s, M, tab⟩ := tab_fix k (D := D) (L := L) hk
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
      obtain ⟨c, c1, c2⟩ := emb_ex l hB (fun j hj => (tab j hj).2) G y1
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

/-! ### Patterns given as data -/

/-- **One comparing set for data, for β with a standard number of terms.** -/
theorem cmpP_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hk : len B = (k : 𝔐.N)) : CmpPAt D L B := by
  have l := w.toLin
  obtain ⟨O, hO, o⟩ := occ_fix k w hB hk
  obtain ⟨G, hG, g⟩ := cmp_fix k w hB hk
  have lea := lea_fix k w hB hk
  obtain ⟨T, hT, dT⟩ := dat_sig l hB
  let S (P Q p q y y' : 𝔐.N) : Prop := ((ClsF D L B y ∧ T P y) ∧ (ClsF D L B y' ∧ T Q y')) ∧ (p < len y ∧ q < len y') ∧ ¬ pair (pair y' q) (pair y p) ∈ G
  have cl (P y : 𝔐.N) : (ClsF D L B y ∧ T P y) ↔ ClosedB D L B y ∧ DatB D L B P y :=
    ⟨fun ⟨a, b⟩ => ⟨(closed_iff l hB).mpr a, (dT y a.1.dom P).mpr b⟩, fun ⟨a, b⟩ => ⟨(closed_iff l hB).mp a, (dT y a.tup.dom P).mp b⟩⟩
  let Sp (P Q p q : 𝔐.N) : Prop := ∃ c c', (LeaP D L B P c ∧ LeaP D L B Q c') ∧ (p < len c ∧ q < len c') ∧ ¬ LexS L (ent c' q) (ent c p)
  -- the tuples that represent P and Q do not matter
  have key {P Q p q y y' : 𝔐.N} (h : ClosedB D L B y ∧ DatB D L B P y) (h' : ClosedB D L B y' ∧ DatB D L B Q y') : Sp P Q p q ↔ (p < len y ∧ q < len y') ∧ ¬ pair (pair y' q) (pair y p) ∈ G := by
    constructor
    · rintro ⟨c, c', ⟨a, a'⟩, ⟨b, b'⟩, e⟩
      have a := (leaP_iff l hB h.1 h.2).mp a; have a' := (leaP_iff l hB h'.1 h'.2).mp a'
      have b := a.1.tup.len ▸ b; have b' := a'.1.tup.len ▸ b'
      exact ⟨⟨b, b'⟩, fun k => e ((g y' y h'.1 h.1 c' c a' a q b' p b).mp k)⟩
    · rintro ⟨⟨b, b'⟩, e⟩
      obtain ⟨c, a⟩ := lea y h.1; obtain ⟨c', a'⟩ := lea y' h'.1
      exact ⟨c, c', ⟨(leaP_iff l hB h.1 h.2).mpr a, (leaP_iff l hB h'.1 h'.2).mpr a'⟩, ⟨a.1.tup.len.symm ▸ b, a'.1.tup.len.symm ▸ b'⟩, fun k => e ((g y' y h'.1 h.1 c' c a' a q b' p b).mpr k)⟩
  have s1 (P Q p q : 𝔐.N) : Sp P Q p q ↔ ∃ z, S P Q p q (fst z) (snd z) := by
    constructor
    · intro h
      obtain ⟨c, c', ⟨a, a'⟩, -⟩ := id h
      exact ⟨pair c c', by simp only [S, fst_pair, snd_pair]; exact ⟨⟨(cl _ _).mpr a.1, (cl _ _).mpr a'.1⟩, (key a.1 a'.1).mp h⟩⟩
    · rintro ⟨z, ⟨a, a'⟩, b⟩; exact (key ((cl _ _).mp a) ((cl _ _).mp a')).mpr b
  have s2 (P Q p q : 𝔐.N) : Sp P Q p q ↔ ∀ z, (P ∈ O ∧ Q ∈ O) ∧ ((ClsF D L B (fst z) ∧ T P (fst z)) ∧ (ClsF D L B (snd z) ∧ T Q (snd z)) → (p < len (fst z) ∧ q < len (snd z)) ∧ ¬ pair (pair (snd z) q) (pair (fst z) p) ∈ G) := by
    constructor
    · intro h z
      obtain ⟨c, c', ⟨a, a'⟩, -⟩ := id h
      exact ⟨⟨(o P).mpr ⟨c, a.1⟩, (o Q).mpr ⟨c', a'.1⟩⟩, fun ⟨b, b'⟩ => (key ((cl _ _).mp b) ((cl _ _).mp b')).mp h⟩
    · intro h
      obtain ⟨⟨h1, h2⟩, -⟩ := h 0
      obtain ⟨y, a⟩ := (o P).mp h1; obtain ⟨y', a'⟩ := (o Q).mp h2
      have := (h (pair y y')).2
      simp only [fst_pair, snd_pair] at this
      exact (key a a').mpr (this ⟨(cl _ _).mpr a, (cl _ _).mpr a'⟩)
  refine ⟨{w | Sp (fst (fst w)) (fst (snd w)) (snd (fst w)) (snd (snd w))}, comprehension _ ?_ ?_, fun P Q p q => ?_⟩
  · exact (Sig1.mk (R := fun v z => S (fst (fst (v 0))) (fst (snd (v 0))) (snd (fst (v 0))) (snd (snd (v 0))) (fst z) (snd z)) (by simp only [S]; bdd [clsF_sig l B, hT.app2, Fn0.memF hG, Fn0.len, Fn0.fst, Fn0.snd])).of_iff fun v => s1 _ _ _ _
  · exact (Pi1.mk (R := fun v z => (fst (fst (v 0)) ∈ O ∧ fst (snd (v 0)) ∈ O) ∧ ((ClsF D L B (fst z) ∧ T (fst (fst (v 0))) (fst z)) ∧ (ClsF D L B (snd z) ∧ T (fst (snd (v 0))) (snd z)) →
      (snd (fst (v 0)) < len (fst z) ∧ snd (snd (v 0)) < len (snd z)) ∧ ¬ pair (pair (snd z) (snd (snd (v 0)))) (pair (fst z) (snd (fst (v 0)))) ∈ G))
      (by bdd [clsF_sig l B, hT.app2, Fn0.memF hG, Fn0.memF hO, Fn0.len, Fn0.fst, Fn0.snd])).of_iff fun v => s2 _ _ _ _
  · simp only [Set.mem_setOf_eq, fst_pair, snd_pair]; rfl

/-- **The level with ξ ↦ β + ξ, for β with a standard number k of terms, in RCA₀.** -/
theorem all_fix (k : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hk : len B = (k : 𝔐.N)) : LeaAt D L B ∧ CmpAt D L B ∧ OccAt D L B ∧ CmpPAt D L B :=
  ⟨lea_fix k w hB hk, cmp_fix k w hB hk, occ_fix k w hB hk, cmpP_fix k w hB hk⟩

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.all_fix
