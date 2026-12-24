import RoadWeakBaseClosLeast

/-!
# WEAK BASE: one function to all least copies is ACA₀, in every model of RCA₀

* `Flat m e c`: c is the closed tuple 0, 1, (seed e 0), …, (seed e (m-1)). `flat_pat`: it is a pattern. `flat_cop`, `cop_flat`: its copies along (D, L) are the tuples of this form for increasing m-tuples e of D.
* `ClosFun`: for every well-order of the model there is **one** function of the model that maps every pattern with a copy to its least copy. The patterns are given by closed tuples of names over the numbers of the model.
* `ca_iff_clos`: **`ClosFun` is equivalent to ACA₀**, in every model of RCA₀, nonstandard ones included. `ca_of_clos`: from the function to ACA₀. `clos_of_ca`: from ACA₀ to the function, by `least_copy`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The entry number i of the tuple 0, 1, seeds. -/
def FlR (e i z : 𝔐.N) : Prop := IsSeq z ∧ ((i = 0 ∧ len z = 0) ∨ (i = 1 ∧ (len z = 1 ∧ ent z 0 = pair 0 0)) ∨ ∃ k, k < i ∧ (i = k + 1 + 1 ∧ (len z = 1 ∧ ent z 0 = pair (ent e k + 1) 0)))
def Flat (m e c : 𝔐.N) : Prop := IsSeq c ∧ (len c = m + 1 + 1 ∧ ∀ i, i < m + 1 + 1 → FlR e i (ent c i))

theorem sig_flR {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => FlR (a v) (b v) (c v) := by
  refine Sig0.app3 (P := FlR) ?_ ha hb hc; unfold FlR; bdd [Fn0.isSeq, Fn0.len, Fn0.ent]
theorem sig_flat {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Flat (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Flat) ?_ ha hb hc; unfold Flat; bdd [Fn0.isSeq, Fn0.len, Fn0.ent, sig_flR]

theorem len_zero : len (0 : 𝔐.N) = 0 := le_antisymm (len_le 0) zero_le
theorem isSeq_zero : IsSeq (0 : 𝔐.N) := fun t h => absurd h (not_lt_zero t)

theorem one_term (t : 𝔐.N) : ∃ z, IsSeq z ∧ (len z = 1 ∧ ent z 0 = t) := by
  obtain ⟨z, h1, h2, h3⟩ := seq_fn (g := fun _ => t) (.const t) 1
  exact ⟨z, h1, h2, h3 0 zero_lt_one'⟩

theorem place_cases (i : 𝔐.N) : i = 0 ∨ i = 1 ∨ ∃ k, i = k + 1 + 1 := by
  rcases zero_or_succ i with h | ⟨j, rfl⟩
  · exact .inl h
  · rcases zero_or_succ j with rfl | ⟨k, rfl⟩
    exacts [.inr (.inl (zero_add _)), .inr (.inr ⟨k, rfl⟩)]

theorem flat_ex (m e : 𝔐.N) : ∃ c, Flat m e c := by
  obtain ⟨c, h1, h2, h3⟩ := exists_seq (R := FlR e) (sig_flR (.const _) (.var _) (.var _)) (m + 1 + 1) fun i _ => by
    rcases place_cases i with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨0, isSeq_zero, .inl ⟨rfl, len_zero⟩⟩
    · obtain ⟨z, h, h'⟩ := one_term (pair (0 : 𝔐.N) 0); exact ⟨z, h, .inr (.inl ⟨rfl, h'⟩)⟩
    · obtain ⟨z, h, h'⟩ := one_term (pair (ent e k + 1) 0); exact ⟨z, h, .inr (.inr ⟨k, (lt_succ_self k).trans (lt_succ_self _), rfl, h'⟩)⟩
  exact ⟨c, h1, h2, h3⟩

section
variable {m e c : 𝔐.N} (h : Flat m e c)
include h
theorem Flat.zero : len (ent c 0) = 0 := by
  rcases (h.2.2 0 ((lt_succ_le _ _).mpr zero_le)).2 with q | q | ⟨k, k1, -⟩
  exacts [q.2, absurd q.1 zero_lt_one'.ne, absurd k1 (not_lt_zero k)]
theorem Flat.one_ent : len (ent c 1) = 1 ∧ ent (ent c 1) 0 = pair 0 0 := by
  rcases (h.2.2 1 (by have : (0 : 𝔐.N) + 1 < m + 1 + 1 := add_lt_add_left ((lt_succ_le _ _).mpr zero_le) 1; rwa [zero_add] at this)).2 with q | q | ⟨k, -, k1, -⟩
  · exact absurd q.1 zero_lt_one'.ne'
  · exact q.2
  · rw [← zero_add (1 : 𝔐.N)] at k1; exact absurd (succ_inj _ _ (by rw [k1, zero_add])).symm (succ_ne_zero k)
theorem Flat.one : One (ent c 1) := ⟨h.one_ent.1, by rw [h.one_ent.2, fst_pair], by rw [h.one_ent.2, snd_pair, len_zero]⟩
theorem Flat.seed_ent {k : 𝔐.N} (hk : k < m) : len (ent c (k + 1 + 1)) = 1 ∧ ent (ent c (k + 1 + 1)) 0 = pair (ent e k + 1) 0 := by
  rcases (h.2.2 (k + 1 + 1) (add_lt_add_left (add_lt_add_left hk 1) 1)).2 with q | q | ⟨k', -, k1, q⟩
  · exact absurd q.1 (succ_ne_zero _)
  · exact absurd (succ_inj (k + 1) 0 (by rw [q.1, zero_add])) (succ_ne_zero _)
  · obtain rfl := succ_inj _ _ (succ_inj _ _ k1); exact q
theorem Flat.seed {k : 𝔐.N} (hk : k < m) : SeedAt (ent e k) (ent c (k + 1 + 1)) := ⟨(h.seed_ent hk).1, by rw [(h.seed_ent hk).2, fst_pair], by rw [(h.seed_ent hk).2, snd_pair, len_zero]⟩
end

theorem place_lt {i m : 𝔐.N} (h : i < m + 1 + 1) : i = 0 ∨ i = 1 ∨ ∃ k, k < m ∧ i = k + 1 + 1 :=
  (place_cases i).imp_right (Or.imp_right fun ⟨k, e⟩ => ⟨k, lt_of_add_lt_add_right (lt_of_add_lt_add_right (e ▸ h)), e⟩)

theorem nil_pw : (0 : 𝔐.N) ∈ Pw Set.univ (NLt 𝔐) := ⟨isSeq_zero, fun _ _ => trivial, fun i h => absurd (len_zero (𝔐 := 𝔐) ▸ h) (not_lt_zero i)⟩

/-- The flat tuples of increasing tuples are increasing tuples of names. -/
theorem flat_tup {D L : Set 𝔐.N} {m e c : 𝔐.N} (he : Tup D L m e) (h : Flat m e c) : Tup (NmD D L) (NmL L) (len c) c := by
  have single {z t : 𝔐.N} (hz : IsSeq z) (z1 : len z = 1) (z2 : ent z 0 = t) (ht : t ∈ TD D) : z ∈ NmD D L :=
    ⟨hz, fun i hi => by obtain rfl := lt_one (z1 ▸ hi); rw [z2]; exact ht, fun i hi j hj => by obtain rfl := lt_one (z1 ▸ hi); exact absurd hj (not_lt_zero j)⟩
  rw [h.2.1]
  refine ⟨h.1, h.2.1, fun i hi => ?_, fun i hi j hj => lexL.mpr ?_⟩
  · have s := (h.2.2 i hi).1
    rcases place_lt hi with rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨s, fun i hi => absurd (h.zero ▸ hi) (not_lt_zero i), fun i hi => absurd (h.zero ▸ hi) (not_lt_zero i)⟩
    · exact single s h.one_ent.1 h.one_ent.2 ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rw [snd_pair]; exact nil_pw⟩
    · exact single s (h.seed_ent hk).1 (h.seed_ent hk).2 ⟨by rw [fst_pair, snd_pair], .inr ⟨ent e k, by rw [fst_pair]; exact lt_succ_self _, fst_pair _ _, he.dom k hk⟩, by rw [snd_pair]; exact nil_pw⟩
  · have z {j : 𝔐.N} (e : len (ent c j) = 1) : LexS (TL L) (ent c 0) (ent c j) := ⟨0, e ▸ zero_lt_one', zero_le, fun i hi => absurd hi (not_lt_zero i), .inl h.zero.symm⟩
    rcases place_lt hi with rfl | rfl | ⟨k, hk, rfl⟩
    · exact absurd hj (not_lt_zero j)
    · obtain rfl := lt_one hj; exact z h.one_ent.1
    · rcases place_lt (hj.trans hi) with rfl | rfl | ⟨k', hk', rfl⟩
      · exact z (h.seed_ent hk).1
      · refine (lexS_one h.one_ent.1 (h.seed_ent hk).1).mpr (tl.mpr (.inl ?_))
        rw [h.one_ent.2, (h.seed_ent hk).2, fst_pair, fst_pair]; exact zero_olt _
      · exact lexL.mp ((seedAt_lt (h.seed hk') (h.seed hk)).mpr (he.inc k hk k' (lt_of_add_lt_add_right (lt_of_add_lt_add_right hj))))

theorem flat_closed {m e c : 𝔐.N} (h : Flat m e c) : Closed (len c) c := by
  rw [h.2.1]
  have p0 : (0 : 𝔐.N) < m + 1 + 1 := (lt_succ_le _ _).mpr zero_le
  have p1 : (1 : 𝔐.N) < m + 1 + 1 := by have : (0 : 𝔐.N) + 1 < m + 1 + 1 := add_lt_add_left ((lt_succ_le _ _).mpr zero_le) 1; rwa [zero_add] at this
  have le (p) (hp : p < m + 1 + 1) (z : len (ent c p) ≠ 0) : len (ent c p) = 1 ∧ len (snd (ent (ent c p) 0)) = 0 := by
    rcases place_lt hp with rfl | rfl | ⟨k, hk, rfl⟩
    exacts [absurd h.zero z, ⟨h.one.1, h.one.2.2⟩, ⟨(h.seed hk).1, (h.seed hk).2.2⟩]
  refine ⟨⟨0, p0, h.zero⟩, ⟨1, p1, h.one⟩, fun p hp k hk ek => ?_, fun p hp e k hk _ => ?_⟩
  · have q := (le p hp (by rw [ek]; exact succ_ne_zero k)).1
    obtain rfl : k = 0 := succ_inj _ _ (by rw [← ek, q, zero_add])
    exact ⟨⟨0, p0, h.zero, fun i hi => absurd hi (not_lt_zero i)⟩, p, hp, q, rfl⟩
  · exact absurd ((le p hp (by rw [e]; exact zero_lt_one'.ne')).2 ▸ hk) (not_lt_zero k)

theorem flat_pat {D L : Set 𝔐.N} {m e c : 𝔐.N} (he : Tup D L m e) (h : Flat m e c) : Pat D L c := ⟨flat_tup he h, flat_closed h⟩

/-- **Flat tuples are copies of each other.** -/
theorem flat_cop {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (l : Lin D L) {m e e' y c : 𝔐.N} (he : Tup D₀ L₀ m e) (he' : Tup D L m e') (h : Flat m e y) (h' : Flat m e' c) : Cop L₀ D L y c := by
  have ln : len y = len c := h.2.1.trans h'.2.1.symm
  refine ⟨ln ▸ flat_tup he' h', same_of_ren (S := fun s x => ∃ k, k < m ∧ (s = ent e k ∧ x = ent e' k)) (M := fun _ _ => False) ?_ (fun _ _ _ _ a => a.elim) (fun _ _ _ _ a => a.elim) ?_⟩
  · rintro s x t z ⟨k, hk, rfl, rfl⟩ ⟨k', hk', rfl, rfl⟩
    exact ⟨(he.lt_iff l₀ hk hk').trans (he'.lt_iff l hk hk').symm, (he.eq_iff l₀ hk hk').trans (he'.eq_iff l hk hk').symm⟩
  · rw [h.2.1]
    intro p hp
    have a := (h.2.2 p hp).1; have b := (h'.2.2 p hp).1
    have nil {M : 𝔐.N → 𝔐.N → Prop} : SeqR M (0 : 𝔐.N) 0 := ⟨isSeq_zero, isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
    rcases place_lt hp with rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨a, b, h.zero.trans h'.zero.symm, fun i hi => absurd (h.zero ▸ hi) (not_lt_zero i)⟩
    · refine ⟨a, b, h.one_ent.1.trans h'.one_ent.1.symm, fun i hi => ?_⟩
      obtain rfl := lt_one (h.one_ent.1 ▸ hi)
      rw [h.one_ent.2, h'.one_ent.2]
      exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair, snd_pair], .inl ⟨fst_pair _ _, fst_pair _ _⟩, by rw [snd_pair]; exact nil⟩
    · refine ⟨a, b, (h.seed_ent hk).1.trans (h'.seed_ent hk).1.symm, fun i hi => ?_⟩
      obtain rfl := lt_one ((h.seed_ent hk).1 ▸ hi)
      rw [(h.seed_ent hk).2, (h'.seed_ent hk).2]
      exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair, snd_pair], .inr ⟨ent e k, by rw [fst_pair]; exact lt_succ_self _, ent e' k, by rw [fst_pair]; exact lt_succ_self _, fst_pair _ _, fst_pair _ _, k, hk, rfl, rfl⟩,
        by rw [snd_pair, snd_pair]; exact nil⟩

/-- **Every copy of a flat tuple is flat.** -/
theorem cop_flat {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (l : Lin D L) {m e y c : 𝔐.N} (he : Tup D₀ L₀ m e) (h : Flat m e y) (hc : Cop L₀ D L y c) : ∃ e', Tup D L m e' ∧ Flat m e' c := by
  have hy := flat_tup he h
  have ln := h.2.1
  have p1 : (1 : 𝔐.N) < m + 1 + 1 := by have : (0 : 𝔐.N) + 1 < m + 1 + 1 := add_lt_add_left ((lt_succ_le _ _).mpr zero_le) 1; rwa [zero_add] at this
  have pk {k : 𝔐.N} (hk : k < m) : k + 1 + 1 < m + 1 + 1 := add_lt_add_left (add_lt_add_left hk 1) 1
  obtain ⟨e', e1, e2, e3⟩ := exists_seq (R := fun k x => SeedAt x (ent c (k + 1 + 1))) (by bdd [Fn0.seedAt, Fn0.ent]) m fun k hk => by
    obtain ⟨x, -, hx⟩ := hc.seed l₀ l hy (ln ▸ pk hk) (h.seed hk); exact ⟨x, hx⟩
  have term {p x : 𝔐.N} (hp : p < m + 1 + 1) (q : len (ent c p) = 1) (q1 : fst (ent (ent c p) 0) = x) (q2 : len (snd (ent (ent c p) 0)) = 0) : ent (ent c p) 0 = pair x 0 := by
    have t := (hc.1.dom p (ln ▸ hp)).2.1 0 (q ▸ zero_lt_one')
    rw [t.1, q1, seq_ext t.2.2.1 isSeq_zero (q2.trans len_zero.symm) fun i hi => absurd (q2 ▸ hi) (not_lt_zero i)]
  refine ⟨e', ⟨e1, e2, fun k hk => hc.seed_dom l₀ l hy (ln ▸ pk hk) (e3 k hk), fun k hk j hj => ?_⟩, hc.1.seq, hc.1.len.trans ln, fun i hi => ⟨(hc.1.dom i (ln ▸ hi)).1, ?_⟩⟩
  · exact (seedAt_lt (e3 j (hj.trans hk)) (e3 k hk)).mp (hc.1.inc _ (ln ▸ pk hk) _ (add_lt_add_left (add_lt_add_left hj 1) 1))
  · rcases place_lt hi with rfl | rfl | ⟨k, hk, rfl⟩
    · refine .inl ⟨rfl, ?_⟩
      rcases (hc.2.closed 0 (ln ▸ hi)).mp (.inl h.zero) with q | q
      · exact q
      · exact absurd (h.zero.symm.trans ((hc.2.ind 0 (ln ▸ hi)).mpr q.1)) zero_lt_one'.ne
    · have q := (hc.2.one 1 (ln ▸ p1)).mp h.one
      exact .inr (.inl ⟨rfl, q.1, term p1 q.1 q.2.1 q.2.2⟩)
    · have q := e3 k hk
      exact .inr (.inr ⟨k, (lt_succ_self k).trans (lt_succ_self _), rfl, q.1, term (pk hk) q.1 q.2.1 q.2.2⟩)

/-! ### The equivalence -/

variable (𝔐) in
/-- **One function to all least copies**, for every well-order of the model. -/
def ClosFun : Prop := ∀ D L : Set 𝔐.N, WO D L → ∃ F, ∃ f : IsFun F, ∀ y, Pat Set.univ (NLt 𝔐) y → (∃ c, Cop (NLt 𝔐) D L y c) → LeastCop (NLt 𝔐) D L y (f.val y)

/-- With ACA₀ the function exists. -/
theorem clos_of_ca (A : SigmaCA 𝔐) : ClosFun 𝔐 := by
  intro D L w
  have l := w.toLin
  have l₀ := nlt_lin (𝔐 := 𝔐)
  have hT := (td_lin l₀).graph
  have hN := (names_lin l).graph
  let G (y : 𝔐.N) : Prop := Pat Set.univ (NLt 𝔐) y ∧ ∃ c, Cop (NLt 𝔐) D L y c
  have hG : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => G (v 0) := (sig_pat l₀ (.var _)).and (ex_sig0 A (sig_cop hT l (.var _) (.var _)))
  have hC : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => LeastCop (NLt 𝔐) D L (v 0) (v 1) := by
    refine (sig_cop hT l (.var _) (.var _)).and (all_sig0 A (.imp (sig_cop hT l (.var _) (.var _)) ?_))
    bdd [Fn0.len, Fn0.ent, Fn0.less]
  obtain ⟨f, hf⟩ := fun1 (R := fun y c => (G y ∧ LeastCop (NLt 𝔐) D L y c) ∨ (¬ G y ∧ c = 0)) (Sig0.sig1 (by bdd [hG.app1, hC.app2]))
    (fun y => by
      by_cases g : G y
      · obtain ⟨c, hc⟩ := g.2.elim fun _ h => least_copy l₀ w g.1 h; exact ⟨c, .inl ⟨g, hc⟩⟩
      · exact ⟨0, .inr ⟨g, rfl⟩⟩)
    fun y c c' h h' => by
      rcases h with ⟨g, h⟩ | ⟨g, h⟩ <;> rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
      exacts [h.unique l h', absurd g g', absurd g' g, h.trans h'.symm]
  exact ⟨_, f, fun y hy hc => (hf y).elim And.right fun h => absurd ⟨hy, hc⟩ h.1⟩

/-- **From the function to ACA₀.** Only the patterns 0, 1, m seeds are used. -/
theorem ca_of_clos (H : ClosFun 𝔐) : SigmaCA 𝔐 := by
  refine ca_of_first fun D L w inf => ?_
  have l := w.toLin
  have l₀ := nlt_lin (𝔐 := 𝔐)
  obtain ⟨F, f, hf⟩ := H D L w
  -- the pattern for m
  have idt {m e : 𝔐.N} (h : IsSeq e ∧ len e = m ∧ ∀ i, i < m → ent e i = i) : Tup Set.univ (NLt 𝔐) m e :=
    ⟨h.1, h.2.1, fun _ _ => trivial, fun i hi j hj => nlt.mpr (by rw [h.2.2 i hi, h.2.2 j (hj.trans hi)]; exact hj)⟩
  obtain ⟨g, hg⟩ := fun1 (R := fun m y => ∃ e, (IsSeq e ∧ len e = m ∧ ∀ i, i < m → ent e i = i) ∧ Flat m e y) (Sig1.mk (𝔐 := 𝔐) (R := fun v e => (IsSeq e ∧ len e = v 0 ∧ ∀ i, i < v 0 → ent e i = i) ∧ Flat (v 0) e (v 1))
      (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, sig_flat]))
    (fun m => by
      obtain ⟨e, h1, h2, h3⟩ := seq_fn (g := fun i : 𝔐.N => i) (.var 0) m
      obtain ⟨y, hy⟩ := flat_ex m e
      exact ⟨y, e, ⟨h1, h2, h3⟩, hy⟩)
    (by
      rintro m y z ⟨e, h, hy⟩ ⟨e', h', hz⟩
      obtain rfl := seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (h'.2.2 i (h.2.1 ▸ hi)).symm
      refine seq_ext hy.1 hz.1 (hy.2.1.trans hz.2.1.symm) fun i hi => ?_
      have hi := hy.2.1 ▸ hi
      have a := (hy.2.2 i hi).1; have b := (hz.2.2 i hi).1
      rcases place_lt hi with rfl | rfl | ⟨k, hk, rfl⟩
      · exact seq_ext a b (hy.zero.trans hz.zero.symm) fun i hi => absurd (hy.zero ▸ hi) (not_lt_zero i)
      · exact seq_ext a b (hy.one_ent.1.trans hz.one_ent.1.symm) fun i hi => by obtain rfl := lt_one (hy.one_ent.1 ▸ hi); exact hy.one_ent.2.trans hz.one_ent.2.symm
      · exact seq_ext a b ((hy.seed_ent hk).1.trans (hz.seed_ent hk).1.symm) fun i hi => by obtain rfl := lt_one ((hy.seed_ent hk).1 ▸ hi); exact (hy.seed_ent hk).2.trans (hz.seed_ent hk).2.symm)
  obtain ⟨K, k, hk⟩ : ∃ K, ∃ k : IsFun K, ∀ x, k.val x = f.val (g.val x) := ⟨_, g.comp f⟩
  have mk := k.mem
  -- the least copy shows the least tuple
  have key (m : 𝔐.N) : ∃ e, LeastTup D L m e ∧ Flat m e (k.val m) := by
    obtain ⟨i, hi, hy⟩ := hg m
    obtain ⟨a, ha⟩ := inf m
    obtain ⟨c, hc⟩ := flat_ex m a
    obtain ⟨p1, p2⟩ := hf (g.val m) (flat_pat (idt hi) hy) ⟨c, flat_cop l₀ l (idt hi) ha hy hc⟩
    rw [← hk] at p1 p2
    obtain ⟨e, he, fe⟩ := cop_flat l₀ l (idt hi) hy p1
    refine ⟨e, ⟨he, fun e' he' i' hi' lt => ?_⟩, fe⟩
    obtain ⟨c', hc'⟩ := flat_ex m e'
    exact p2 c' (flat_cop l₀ l (idt hi) he' hy hc') (i' + 1 + 1) (hy.2.1 ▸ add_lt_add_left (add_lt_add_left hi' 1) 1) ((seedAt_lt (hc'.seed hi') (fe.seed hi')).mpr lt)
  obtain ⟨q, hq⟩ := fun1 (R := fun m e => (IsSeq e ∧ len e = m) ∧ ∃ c, pair m c ∈ K ∧ Flat m e c)
    ((Sig1.mk (R := fun v c => (IsSeq (v 1) ∧ len (v 1) = v 0) ∧ (pair (v 0) c ∈ K ∧ Flat (v 0) (v 1) c)) (by bdd [Fn0.isSeq, Fn0.len, sig_flat])).of_iff fun v => by
      constructor
      · rintro ⟨h, c, k⟩; exact ⟨c, h, k⟩
      · rintro ⟨c, h, k⟩; exact ⟨h, c, k⟩)
    (fun m => by obtain ⟨e, h1, h2⟩ := key m; exact ⟨e, ⟨h1.1.seq, h1.1.len⟩, _, k.pair_val m, h2⟩)
    (by
      rintro m e e' ⟨h, c, hc, fc⟩ ⟨h', c', hc', fc'⟩
      obtain rfl := k.unique _ _ _ hc hc'
      exact seq_ext h.1 h'.1 (h.2.trans h'.2.symm) fun i hi => (fc.seed (h.2 ▸ hi)).uniq (fc'.seed (h.2 ▸ hi)))
  refine ⟨_, q, fun m => ?_⟩
  obtain ⟨h, c, hc, fc⟩ := hq m
  obtain ⟨e, h1, h2⟩ := key m
  rw [k.val_eq.mpr hc] at h2
  have : q.val m = e := seq_ext h.1 h1.1.seq (h.2.trans h1.1.len.symm) fun i hi => (fc.seed (h.2 ▸ hi)).uniq (h2.seed (h.2 ▸ hi))
  rw [this]; exact h1

/-- **One function that maps every pattern to its least copy, for every well-order, is equivalent to ACA₀**, in every model of RCA₀. -/
theorem ca_iff_clos : SigmaCA 𝔐 ↔ ClosFun 𝔐 := ⟨clos_of_ca, ca_of_clos⟩

#print axioms ca_iff_clos
end LogicUnity.CrossRepo.WeakBase
