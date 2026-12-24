import LogicUnity.CrossRepo.RoadWeakBaseCltMin

/-!
# WEAK BASE: "N(X) is a well-order for every well-order X" is ACA₀, in every model of RCA₀

* `pw_wo`: with ACA₀ the nonincreasing sequences over a well-order are well-ordered lexicographically. `names_wo`: so N(X) is a well-order if X is.
* `ca_of_wo`: the converse (theorem of Girard, here directly for names). For an injective function f let s ≺ t compare the stages: a later stage lies below s as long as s looks true, that is, no smaller value has appeared after s. A descending sequence gives infinitely many true stages, and so the range of f.
  If there is none, the order is a well-order. But the names made of the stages that look true at t, with the next values as marks, descend.
* **`wo_iff`**: the equivalence.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Descending sequences -/

theorem nat_wo : WO (𝔐 := 𝔐) Set.univ (NLt 𝔐) := by
  refine { toLin := nlt_lin, nd := ?_ }
  rintro ⟨F, f, -, h⟩
  obtain ⟨x, ⟨k, hk⟩, m⟩ := sig_least (P := fun x => ∃ k, f.val k = x) (Sig1.mk (R := fun v k => f.val k = v 0) (by bdd [f.graph])) ⟨0, rfl⟩
  exact m _ (hk ▸ nlt.mp (h k)) ⟨_, rfl⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L) {F : Set 𝔐.N} {f : IsFun F} (hd : ∀ n, f.val n ∈ D) (hl : ∀ n, Less L (f.val (n + 1)) (f.val n))
include l hd hl

theorem desc_lt (n d : 𝔐.N) : Less L (f.val (n + d + 1)) (f.val n) := by
  have hL := l.graph
  have key : ∀ d, ∃ w, f.val (n + d + 1) = fst w ∧ (f.val n = snd w ∧ Less L (fst w) (snd w)) := by
    refine induction _ (Sig1.mk (R := fun v w => f.val (n + v 0 + 1) = fst w ∧ (f.val n = snd w ∧ Less L (fst w) (snd w))) (by bdd [f.graph, Fn0.less hL, Fn0.fst, Fn0.snd])) ?_ ?_
    · exact ⟨pair (f.val (n + 0 + 1)) (f.val n), by rw [fst_pair, snd_pair]; exact ⟨rfl, rfl, by rw [RCA0.add_zero]; exact hl n⟩⟩
    · rintro d ⟨w, h1, h2, h3⟩
      refine ⟨pair (f.val (n + (d + 1) + 1)) (f.val n), ?_⟩
      rw [fst_pair, snd_pair]
      refine ⟨rfl, rfl, ?_⟩
      rw [← h1, ← h2] at h3
      exact l.tr _ _ _ (hd _) (hd _) (hd _) (by have := hl (n + d + 1); rwa [show n + d + 1 + 1 = n + (d + 1) + 1 by ring] at this) h3
  obtain ⟨w, h1, h2, h3⟩ := key d
  rw [h1, h2]; exact h3
theorem desc_of_lt {n k : 𝔐.N} (h : n < k) : Less L (f.val k) (f.val n) := by
  obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h; exact desc_lt l hd hl n d

/-- A descending sequence is not bounded from any point on. -/
theorem desc_unbd (n₀ B : 𝔐.N) (h : ∀ k, n₀ ≤ k → f.val k < B) : False := by
  have hD := l.dom
  obtain ⟨e, he, h2⟩ := sort_ex l (P := fun x => x ∈ D) (by bdd [Fn0.memF hD]) (fun _ h => h) B
  obtain ⟨i₀, hi₀, e₀⟩ := (h2 (f.val n₀)).mpr ⟨h _ le_rfl, hd _⟩
  obtain ⟨i, ⟨w, h3, h4, h5, h6⟩, m⟩ := sig_least (P := fun i => ∃ w, f.val (fst w) = snd w ∧ (n₀ ≤ fst w ∧ (i < len e ∧ ent e i = snd w))) (Sig1.mk (R := fun v w => f.val (fst w) = snd w ∧ (n₀ ≤ fst w ∧ (v 0 < len e ∧ ent e (v 0) = snd w))) (by bdd [f.graph, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]))
    (show ∃ w, f.val (fst w) = snd w ∧ (n₀ ≤ fst w ∧ (i₀ < len e ∧ ent e i₀ = snd w)) from ⟨pair n₀ (f.val n₀), by rw [fst_pair, snd_pair], by rw [fst_pair], hi₀, by rw [snd_pair]; exact e₀⟩)
  have q := h4.trans (lt_succ_self _).le
  obtain ⟨j, hj, e'⟩ := (h2 (f.val (fst w + 1))).mpr ⟨h _ q, hd _⟩
  have := hl (fst w)
  rw [h3, ← h6, ← e'] at this
  exact m j ((he.lt_iff l hj h5).mp this) ⟨pair (fst w + 1) (f.val (fst w + 1)), by rw [fst_pair, snd_pair], by rw [fst_pair]; exact q, hj, by rw [snd_pair]; exact e'⟩
end

/-! ### With ACA₀ the names are well-ordered -/

section
variable (A : SigmaCA 𝔐) {D L : Set 𝔐.N} (w : WO D L)

/-- From the member n on, the sequences agree on the first i entries. -/
def Stb {F : Set 𝔐.N} (f : IsFun F) (n i : 𝔐.N) : Prop := ∀ w, f.val (fst w) = fst (snd w) → f.val n = snd (snd w) → n ≤ fst w → i ≤ len (fst (snd w)) ∧ ∀ j, j < i → ent (fst (snd w)) j = ent (snd (snd w)) j
theorem stb_iff {F : Set 𝔐.N} {f : IsFun F} {n i : 𝔐.N} : Stb f n i ↔ ∀ k, n ≤ k → i ≤ len (f.val k) ∧ ∀ j, j < i → ent (f.val k) j = ent (f.val n) j := by
  constructor
  · intro h k hk
    have := h (pair k (pair (f.val k) (f.val n)))
    simp only [fst_pair, snd_pair] at this
    exact this trivial trivial hk
  · intro h w h1 h2 h3
    rw [← h1, ← h2]; exact h _ h3
include A in
theorem stb_sig {F : Set 𝔐.N} (f : IsFun F) {m : ℕ} {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Stb f (a v) (b v) := by
  refine Sig0.app2 (P := Stb f) ?_ ha hb
  exact all_sig0 A (R := fun v w => f.val (fst w) = fst (snd w) → f.val (v 0) = snd (snd w) → v 0 ≤ fst w → v 1 ≤ len (fst (snd w)) ∧ ∀ j, j < v 1 → ent (fst (snd w)) j = ent (snd (snd w)) j) (by bdd [f.graph, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent])

include A w
/-- **ACA₀: the nonincreasing sequences over a well-order are well-ordered.** -/
theorem pw_wo : WO (Pw D L) (LexL L) := by
  have l := w.toLin
  have lp := pw_lin l
  refine { toLin := lp, nd := ?_ }
  rintro ⟨F, f, hd, hl⟩
  have ds {n k : 𝔐.N} (h : n < k) : LexS L (f.val k) (f.val n) := lexL.mp (desc_of_lt lp hd hl h)
  have irr {k j : 𝔐.N} (hj : j < len (f.val k)) : ¬ Less L (ent (f.val k) j) (ent (f.val k) j) := l.irr _ ((hd k).2.1 j hj)
  -- one more entry becomes constant
  have long {n i k : 𝔐.N} (h : Stb f n i) (hk : n ≤ k) : i < len (f.val k) := by
    have h := stb_iff.mp h
    refine lt_of_le_of_ne (h k hk).1 fun e => ?_
    have hk' := hk.trans (lt_succ_self k).le
    obtain ⟨j, j1, -, -, j4⟩ := ds (lt_succ_self k)
    rw [← e] at j1
    rcases j4 with q | ⟨-, q⟩
    · exact not_le.mpr j1 (q ▸ (h _ hk').1)
    · rw [(h _ hk').2 j j1, ← (h k hk).2 j j1] at q; exact irr (e ▸ j1) q
  have step {n i : 𝔐.N} (h : Stb f n i) : ∃ n', n ≤ n' ∧ Stb f n' (i + 1) := by
    obtain ⟨p, ⟨p1, p2⟩, p3⟩ := w.min_val (S := fun p => f.val (fst p) = snd p ∧ n ≤ fst p) (by bdd [f.graph, Fn0.fst, Fn0.snd]) (g := fun p => ent (snd p) i) (.ent (.snd (.var 0)) (.const i))
      (fun p hp => by rw [← hp.1]; exact (hd _).2.1 i (long h hp.2)) (a := pair n (f.val n)) ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]⟩
    have h' := stb_iff.mp h
    refine ⟨fst p, p2, stb_iff.mpr fun k hk => ⟨(succ_le _ _).mpr (long h (p2.trans hk)), fun j hj => ?_⟩⟩
    rcases (lt_succ _ _).mp hj with q | rfl
    · exact ((h' k (p2.trans hk)).2 j q).trans ((h' _ p2).2 j q).symm
    rcases hk.eq_or_lt with rfl | hk
    · rfl
    obtain ⟨i, i1, i2, i3, i4⟩ := ds hk
    have nk := p2.trans hk.le
    rcases lt_trichotomy i j with q | rfl | q
    · rcases i4 with z | ⟨-, z⟩
      · exact absurd (z ▸ q) (lt_asymm (long h nk))
      · rw [(h' k nk).2 i q, ← (h' _ p2).2 i q] at z; exact absurd z (irr i1)
    · rcases i4 with z | ⟨-, z⟩
      · exact absurd z (long h nk).ne
      · have := p3 (pair k (f.val k)) ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact nk⟩
        rw [snd_pair, ← p1] at this; exact absurd z this
    · exact i3 j q
  have down {n i i' : 𝔐.N} (h : Stb f n i) (q : i' ≤ i) : Stb f n i' := stb_iff.mpr fun k hk => ⟨q.trans ((stb_iff.mp h) k hk).1, fun j hj => ((stb_iff.mp h) k hk).2 j (hj.trans_le q)⟩
  -- the least value that a constant entry takes
  obtain ⟨n₀, -, s₀⟩ := step (n := 0) (i := 0) (stb_iff.mpr fun k _ => ⟨zero_le, fun j hj => absurd hj (not_lt_zero j)⟩)
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := w.min_val (S := fun q => f.val (fst (fst q)) = snd (fst q) ∧ Stb f (fst (fst q)) (snd q + 1)) (by bdd [f.graph, stb_sig A f, Fn0.fst, Fn0.snd]) (g := fun q => ent (snd (fst q)) (snd q)) (.ent (.snd (.fst (.var 0))) (.snd (.var 0)))
    (fun q hq => by rw [← hq.1]; exact (hd _).2.1 _ (lt_of_lt_of_le (lt_succ_self _) ((stb_iff.mp hq.2) _ le_rfl).1)) (a := pair (pair n₀ (f.val n₀)) 0) (by simp only [fst_pair, snd_pair]; exact ⟨trivial, s₀⟩)
  obtain ⟨n, hn⟩ : ∃ n, fst (fst q) = n := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, snd q = i := ⟨_, rfl⟩
  rw [← q1] at q3
  rw [hn, hi] at q2 q3
  have mn {n' j : 𝔐.N} (h : Stb f n' (j + 1)) : ¬ Less L (ent (f.val n') j) (ent (f.val n) i) := by
    have := q3 (pair (pair n' (f.val n')) j) (by simp only [fst_pair, snd_pair]; exact ⟨trivial, h⟩)
    simpa only [fst_pair, snd_pair] using this
  have climb : ∀ m, ∃ n', n ≤ n' ∧ Stb f n' (i + 1 + m) := by
    refine induction _ (Sig1.mk (R := fun v n' => n ≤ n' ∧ Stb f n' (i + 1 + v 0)) (by bdd [stb_sig A f])) ⟨n, le_rfl, by rw [RCA0.add_zero]; exact q2⟩ ?_
    rintro m ⟨n', h1, h2⟩
    obtain ⟨n'', h3, h4⟩ := step h2
    exact ⟨n'', h1.trans h3, by rw [← add_assoc]; exact h4⟩
  obtain ⟨n', h1, h2⟩ := climb (len (f.val n))
  have ln' : len (f.val n) < len (f.val n') := lt_of_lt_of_le (by rw [show i + 1 + len (f.val n) = len (f.val n) + i + 1 by ring]; exact (lt_succ_le _ _).mpr le_self_add) ((stb_iff.mp h2) n' le_rfl).1
  have lt : n < n' := lt_of_le_of_ne h1 fun e => by subst e; exact RCA0.irrefl _ ln'
  obtain ⟨j, j1, -, -, j4⟩ := ds lt
  rcases j4 with z | ⟨-, z⟩
  · exact lt_asymm ln' (z ▸ j1)
  have dj := (hd n').2.1 j (j1.trans ln')
  have dj' := (hd n).2.1 j j1
  have il : i < len (f.val n) := lt_of_lt_of_le (lt_succ_self i) ((stb_iff.mp q2) n le_rfl).1
  have di := (hd n).2.1 i il
  rcases lt_or_ge i j with c | c
  · have a1 := mn (down h2 (show j + 1 ≤ i + 1 + len (f.val n) from (succ_le _ _).mpr (j1.trans_le le_add_self)))
    have a2 := (hd n).2.2 j j1 i c
    rcases l.tot _ _ di dj' with e | e | e
    · exact a2 e
    · rw [← e] at z; exact a1 z
    · exact a1 (l.tr _ _ _ dj dj' di z e)
  · rw [((stb_iff.mp q2) n' h1).2 j ((lt_succ_le _ _).mpr c)] at z; exact irr j1 z

/-- The terms are well-ordered. -/
theorem td_wo : WO (TD D) (TL L) := by
  have l := w.toLin
  have lt := td_lin l
  have w2 := pw_wo A (nat_wo (𝔐 := 𝔐))
  refine { toLin := lt, nd := ?_ }
  rintro ⟨F, f, hd, hl⟩
  -- the least first part
  obtain ⟨o, ⟨n, hn⟩, ho⟩ : ∃ o, (∃ n, fst (f.val n) = o) ∧ ∀ k, ¬ OLt L (fst (f.val k)) o := by
    by_cases z : ∃ n, fst (f.val n) = 0
    · exact ⟨0, z, fun k h => olt_zero _ h⟩
    have sc (k : 𝔐.N) : ∃ s, s ∈ D ∧ fst (f.val k) = s + 1 := by
      rcases (hd k).2.1 with e | ⟨s, -, e, hs⟩
      exacts [absurd ⟨k, e⟩ z, ⟨s, hs, e⟩]
    obtain ⟨p, p1, p2⟩ := w.min_val (S := fun p => f.val (fst p) = snd p) (f.graph (.fst (.var 0)) (.snd (.var 0))) (g := fun p => prd (fst (snd p))) (.prd (.fst (.snd (.var 0))))
      (fun p hp => by obtain ⟨s, hs, e⟩ := sc (fst p); rw [hp] at e; rw [e, prd_succ]; exact hs) (a := pair 0 (f.val 0)) (by rw [fst_pair, snd_pair])
    refine ⟨_, ⟨fst p, rfl⟩, fun k h => ?_⟩
    obtain ⟨s, -, e⟩ := sc (fst p)
    obtain ⟨t, -, e'⟩ := sc k
    have := p2 (pair k (f.val k)) (by rw [fst_pair, snd_pair])
    rw [snd_pair, ← p1, e, e', prd_succ, prd_succ] at this
    rw [e, e', olt_succ] at h; exact this h
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := w2.min_val (S := fun p => f.val (fst p) = snd p ∧ fst (snd p) = o) (by bdd [f.graph, Fn0.fst, Fn0.snd]) (g := fun p => snd (snd p)) (.snd (.snd (.var 0)))
    (fun p hp => by rw [← hp.1]; exact (hd _).2.2) (a := pair n (f.val n)) ⟨by rw [fst_pair, snd_pair], by rw [snd_pair]; exact hn⟩
  rw [← p1] at p2 p3
  rcases tl_iff.mp (hl (fst p)) with h | ⟨h, h'⟩
  · rw [p2] at h; exact ho _ h
  · have := p3 (pair (fst p + 1) (f.val (fst p + 1))) ⟨by rw [fst_pair, snd_pair], by rw [snd_pair]; exact h.trans p2⟩
    rw [snd_pair] at this; exact this h'

/-- **ACA₀: N(X) is a well-order if X is one.** -/
theorem names_wo : WO (NmD D L) (NmL L) := pw_wo A (td_wo A w)
end

/-! ### The converse -/

section
variable {F : Set 𝔐.N} (f : IsFun F)

/-- The values at s and u increase. -/
def Vl (s u : 𝔐.N) : Prop := f.val s < f.val u
theorem vl_mem : relSet (Vl f) ∈ 𝔐.sets := by
  refine comprehension (fun p => p ∈ relSet (Vl f)) ?_ ?_
  · refine (Sig1.mk (R := fun v w => v 0 = pair (fst (v 0)) (snd (v 0)) ∧ (f.val (fst (v 0)) = fst w ∧ (f.val (snd (v 0)) = snd w ∧ fst w < snd w))) (by bdd [f.graph, Fn0.fst, Fn0.snd])).of_iff fun v => ?_
    constructor
    · rintro ⟨x, y, e, h⟩
      refine ⟨pair (f.val x) (f.val y), ?_⟩
      rw [e]; simp only [fst_pair, snd_pair]; exact ⟨trivial, trivial, trivial, h⟩
    · rintro ⟨w, e, h1, h2, h3⟩; exact ⟨_, _, e, by unfold Vl; rw [h1, h2]; exact h3⟩
  · refine (Pi1.mk (R := fun v w => v 0 = pair (fst (v 0)) (snd (v 0)) ∧ (f.val (fst (v 0)) = fst w → f.val (snd (v 0)) = snd w → fst w < snd w)) (by bdd [f.graph, Fn0.fst, Fn0.snd])).of_iff fun v => ?_
    constructor
    · rintro ⟨x, y, e, h⟩ w
      rw [e]; simp only [fst_pair, snd_pair]
      exact ⟨trivial, fun h1 h2 => by rw [← h1, ← h2]; exact h⟩
    · intro h
      have := (h (pair (f.val (fst (v 0))) (f.val (snd (v 0))))).2
      rw [fst_pair, snd_pair] at this
      exact ⟨_, _, (h 0).1, this rfl rfl⟩
theorem vl_sig {m : ℕ} {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Vl f (a v) (b v) := (Fn0.memF (vl_mem f) (ha.pair hb)).of_iff fun _ => mem_relSet.symm

/-- The stage s looks true at the stage t: no smaller value has appeared after s. -/
def App (s t : 𝔐.N) : Prop := ∀ u, u < t + 1 → s < u → Vl f s u
theorem app_sig {m : ℕ} {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => App f (a v) (b v) := by refine Sig0.app2 (P := App f) ?_ ha hb; unfold App; bdd [vl_sig f]
/-- The order of the stages. -/
def Pre (a b : 𝔐.N) : Prop := (b < a ∧ App f b a) ∨ (a < b ∧ ¬ App f a b)
/-- The order of the stages, with the greatest element 0 and the stage s as s + 1. -/
def PrX (p q : 𝔐.N) : Prop := ¬ p = 0 ∧ (q = 0 ∨ (¬ q = 0 ∧ Pre f (prd p) (prd q)))

theorem App.mono {f : IsFun F} {s t t' : 𝔐.N} (h : App f s t) (l : t' ≤ t) : App f s t' := fun u hu => h u (hu.trans_le (add_le_add_left l 1))
theorem App.trans {f : IsFun F} {s t r : 𝔐.N} (h : App f s t) (st : s < t) (k : App f t r) : App f s r := fun u hu su => by
  rcases lt_or_ge t u with q | q
  · exact (h t (lt_succ_self t) st).trans (k u hu q)
  · exact h u ((lt_succ_le _ _).mpr q) su

theorem pre_tr {a b c : 𝔐.N} (h : Pre f a b) (k : Pre f b c) : Pre f a c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact .inl ⟨k1.trans h1, k2.trans k1 h2⟩
  · rcases lt_trichotomy a c with q | rfl | q
    · exact .inr ⟨q, fun z => k2 (h2.trans h1 z)⟩
    · exact absurd h2 k2
    · exact absurd (h2.mono q.le) k2
  · rcases lt_trichotomy a c with q | rfl | q
    · exact .inr ⟨q, fun z => h2 (z.trans q k2)⟩
    · exact absurd k2 h2
    · exact .inl ⟨q, k2.mono h1.le⟩
  · exact .inr ⟨h1.trans k1, fun z => h2 (z.mono k1.le)⟩

theorem prX_lin : Lin (𝔐 := 𝔐) Set.univ (relSet (PrX f)) where
  dom := set0 (P := fun _ => True) ((show Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = v 0 by bdd).of_iff fun _ => by simp)
  graph := relSet_mem (by unfold PrX Pre; bdd [app_sig f, Fn0.prd])
  irr x _ h := by
    rcases (mem_relSet.mp h).2 with q | ⟨-, q | q⟩
    exacts [(mem_relSet.mp h).1 q, RCA0.irrefl _ q.1, RCA0.irrefl _ q.1]
  tr x y z _ _ _ h k := by
    have h := mem_relSet.mp h; have k := mem_relSet.mp k
    refine mem_relSet.mpr ⟨h.1, k.2.imp id fun k' => ⟨k'.1, pre_tr f (h.2.resolve_left k.1).2 k'.2⟩⟩
  tot x y _ _ := by
    by_cases x0 : x = 0
    · by_cases y0 : y = 0
      · exact .inr (.inl (x0.trans y0.symm))
      · exact .inr (.inr (mem_relSet.mpr ⟨y0, .inl x0⟩))
    by_cases y0 : y = 0
    · exact .inl (mem_relSet.mpr ⟨x0, .inl y0⟩)
    obtain ⟨a, rfl⟩ := (zero_or_succ x).resolve_left x0
    obtain ⟨b, rfl⟩ := (zero_or_succ y).resolve_left y0
    have go (h : Pre f a b) : Less (relSet (PrX f)) (a + 1) (b + 1) := mem_relSet.mpr ⟨x0, .inr ⟨y0, by rw [prd_succ, prd_succ]; exact h⟩⟩
    have go' (h : Pre f b a) : Less (relSet (PrX f)) (b + 1) (a + 1) := mem_relSet.mpr ⟨y0, .inr ⟨x0, by rw [prd_succ, prd_succ]; exact h⟩⟩
    rcases lt_trichotomy a b with q | rfl | q
    · by_cases c : App f a b
      exacts [.inr (.inr (go' (.inl ⟨q, c⟩))), .inl (go (.inr ⟨q, c⟩))]
    · exact .inr (.inl rfl)
    · by_cases c : App f b a
      exacts [.inl (go (.inl ⟨q, c⟩)), .inr (.inr (go' (.inr ⟨q, c⟩)))]

/-- **If the range of f is not a set of the model, the order of the stages is a well-order.** -/
theorem prX_wo (no : {y | ∃ x, f.val x = y} ∉ 𝔐.sets) : WO (𝔐 := 𝔐) Set.univ (relSet (PrX f)) := by
  have l := prX_lin f
  refine { toLin := l, nd := ?_ }
  rintro ⟨H, h, hd, hl⟩
  have sc (k : 𝔐.N) : ∃ b, h.val (k + 1) = b + 1 := (zero_or_succ _).resolve_left (mem_relSet.mp (hl k)).1
  choose b hb using sc
  have pr {k a : 𝔐.N} (q : Less (relSet (PrX f)) a (b k + 1)) : a ≠ 0 ∧ Pre f (prd a) (b k) := by
    have q := mem_relSet.mp q
    exact ⟨q.1, by have := (q.2.resolve_left (succ_ne_zero _)).2; rwa [prd_succ] at this⟩
  -- all stages of the sequence are true
  have tru (k u : 𝔐.N) (hu : b k < u) : Vl f (b k) u := by
    by_contra c
    refine desc_unbd l hd hl (k + 1 + 1) (u + 1 + 1) fun j hj => ?_
    have := desc_of_lt l hd hl ((lt_succ_self _).trans_le hj)
    rw [hb k] at this
    obtain ⟨a0, a1⟩ := pr this
    obtain ⟨a, ha⟩ := (zero_or_succ (h.val j)).resolve_left a0
    rw [ha, prd_succ] at a1
    rw [ha]
    refine add_lt_add_left ?_ 1
    rcases a1 with ⟨p, p'⟩ | ⟨p, -⟩
    · by_contra q
      exact c (p' u ((lt_succ_le _ _).mpr ((lt_succ_self u).le.trans (not_lt.mp q))) hu)
    · exact (p.trans hu).trans (lt_succ_self u)
  have up (k : 𝔐.N) : b k < b (k + 1) := by
    have := hl (k + 1)
    rw [hb k, hb (k + 1)] at this
    have := (pr this).2
    rw [prd_succ] at this
    rcases this with q | ⟨-, q⟩
    · exact q.1
    · exact absurd (fun u _ hu => tru (k + 1) u hu) q
  have big (k : 𝔐.N) : k ≤ f.val (b k) := by
    have key : ∀ k, ∃ w, h.val (k + 1) = fst w ∧ (f.val (prd (fst w)) = snd w ∧ k ≤ snd w) := by
      refine induction _ (Sig1.mk (R := fun v w => h.val (v 0 + 1) = fst w ∧ (f.val (prd (fst w)) = snd w ∧ v 0 ≤ snd w)) (by bdd [f.graph, h.graph, Fn0.prd, Fn0.fst, Fn0.snd])) ?_ ?_
      · exact ⟨pair (h.val (0 + 1)) (f.val (prd (h.val (0 + 1)))), by rw [fst_pair, snd_pair]; exact ⟨rfl, rfl, zero_le⟩⟩
      · rintro k ⟨w, h1, h2, h3⟩
        refine ⟨pair (h.val (k + 1 + 1)) (f.val (prd (h.val (k + 1 + 1)))), ?_⟩
        rw [fst_pair, snd_pair]
        refine ⟨rfl, rfl, ?_⟩
        rw [hb (k + 1), prd_succ]
        rw [← h1, hb k, prd_succ] at h2
        rw [← h2] at h3
        exact (succ_le _ _).mpr (h3.trans_lt (tru k _ (up k)))
    obtain ⟨w, h1, h2, h3⟩ := key k
    rw [← h1, hb k, prd_succ] at h2
    rwa [h2]
  refine no ?_
  have e (y : 𝔐.N) : (∃ x, f.val x = y) ↔ ∃ u, u < h.val (y + 1) + 1 ∧ f.val u = y := by
    refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_, hx⟩, fun ⟨u, _, q⟩ => ⟨u, q⟩⟩
    by_contra c
    rw [hb y] at c
    have := tru y x (((lt_succ_self _).trans (lt_succ_self _)).trans_le (not_lt.mp c))
    unfold Vl at this
    rw [hx] at this
    exact not_lt.mpr (big y) this
  refine comprehension (fun y => ∃ x, f.val x = y) ?_ ?_
  · refine (Sig1.mk (R := fun v c => h.val (v 0 + 1) = c ∧ ∃ u, u < c + 1 ∧ f.val u = v 0) (by bdd [f.graph, h.graph])).of_iff fun v => ?_
    exact (e (v 0)).trans ⟨fun q => ⟨_, rfl, q⟩, fun ⟨c, q, q'⟩ => q ▸ q'⟩
  · refine (Pi1.mk (R := fun v c => h.val (v 0 + 1) = c → ∃ u, u < c + 1 ∧ f.val u = v 0) (by bdd [f.graph, h.graph])).of_iff fun v => ?_
    exact (e (v 0)).trans ⟨fun q c z => z ▸ q, fun q => q _ rfl⟩

/-! The descending sequence of names. -/

/-- y is the term with the first part o and the only exponent c. -/
def Trc (o c y : 𝔐.N) : Prop := y = pair (fst y) (snd y) ∧ (fst y = o ∧ (IsSeq (snd y) ∧ (len (snd y) = 1 ∧ ent (snd y) 0 = c)))
theorem trc_ex (o c : 𝔐.N) : ∃ y, Trc o c y := by
  obtain ⟨w, h1, h2, h3⟩ := one_term c
  exact ⟨pair o w, by rw [fst_pair, snd_pair], fst_pair _ _, by rw [snd_pair]; exact ⟨h1, h2, h3⟩⟩
theorem Trc.uniq {o c y y' : 𝔐.N} (h : Trc o c y) (k : Trc o c y') : y = y' := by
  rw [h.1, k.1, h.2.1, k.2.1, seq_ext h.2.2.1 k.2.2.1 (h.2.2.2.1.trans k.2.2.2.1.symm) fun i hi => by obtain rfl := lt_one (h.2.2.2.1 ▸ hi); exact h.2.2.2.2.trans k.2.2.2.2.symm]
/-- The first part of the term number i. -/
def Fp (e i o : 𝔐.N) : Prop := (i = 0 ∧ o = 1) ∨ ∃ j, j < i ∧ (i = j + 1 ∧ o = ent e j + 1 + 1)
/-- The exponent of the term number i: the value of the next stage, at the end one more. -/
def Cf (t e i c : 𝔐.N) : Prop := (i < len e ∧ f.val (ent e i) = c) ∨ (i = len e ∧ ∃ c', c' < c ∧ (c = c' + 1 ∧ f.val (t + 1) = c'))
/-- e lists the stages that look true at t. -/
def Lst (t e : 𝔐.N) : Prop := Tup Set.univ (NLt 𝔐) (len e) e ∧ ((∀ i, i < len e → ent e i < t + 1 ∧ App f (ent e i) t) ∧ ∀ s, s < t + 1 → App f s t → ∃ i, i < len e ∧ ent e i = s)
/-- x is the name of the stage t. -/
def Nam (t e x : 𝔐.N) : Prop := IsSeq x ∧ (len x = len e + 1 ∧ ∀ i, i < len e + 1 → ∃ o, o < ent x i + 1 ∧ ∃ c, c < ent x i + 1 ∧ (Fp e i o ∧ (Cf f t e i c ∧ Trc o c (ent x i))))

theorem Fp.ex (e i : 𝔐.N) : ∃ o, Fp e i o := by
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  exacts [⟨1, .inl ⟨rfl, rfl⟩⟩, ⟨_, .inr ⟨j, lt_succ_self j, rfl, rfl⟩⟩]
theorem Fp.uniq {e e' i o o' : 𝔐.N} (h : Fp e i o) (k : Fp e' i o') (q : ∀ j, j < i → ent e j = ent e' j) : o = o' := by
  rcases h with ⟨h1, h2⟩ | ⟨j, h0, h1, h2⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨j', k0, k1, k2⟩
  · rw [h2, k2]
  · exact absurd (k1.symm.trans h1) (succ_ne_zero _)
  · exact absurd (h1.symm.trans k1) (succ_ne_zero _)
  · obtain rfl := succ_inj _ _ (h1.symm.trans k1); rw [h2, k2, q j h0]
theorem Cf.ex (t e : 𝔐.N) {i : 𝔐.N} (hi : i < len e + 1) : ∃ c, Cf f t e i c := by
  rcases (lt_succ _ _).mp hi with h | h
  exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨h, _, lt_succ_self _, rfl, rfl⟩⟩]
theorem Cf.uniq {f : IsFun F} {t e i c c' : 𝔐.N} (h : Cf f t e i c) (k : Cf f t e i c') : c = c' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, a, -, h2, h3⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, a', -, k2, k3⟩
  exacts [h2.symm.trans k2, absurd k1 h1.ne, absurd h1 k1.ne, by rw [h2, k2, ← h3, ← k3]]

theorem lst_ex (t : 𝔐.N) : ∃ e, Lst f t e := by
  obtain ⟨e, h1, h2⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun s => App f s t) (app_sig f (.var 0) (.const t)) (fun _ _ => trivial) (t + 1)
  exact ⟨e, h1, fun i hi => (h2 _).mp ⟨i, hi, rfl⟩, fun s hs h => (h2 s).mpr ⟨hs, h⟩⟩
theorem Lst.uniq {f : IsFun F} {t e e' : 𝔐.N} (h : Lst f t e) (k : Lst f t e') : e = e' := by
  refine (tup_ext nlt_lin h.1 k.1 fun z => ⟨?_, ?_⟩).2
  · rintro ⟨i, hi, rfl⟩; exact k.2.2 _ (h.2.1 i hi).1 (h.2.1 i hi).2
  · rintro ⟨i, hi, rfl⟩; exact h.2.2 _ (k.2.1 i hi).1 (k.2.1 i hi).2
theorem trc_le {o c y : 𝔐.N} (h : Trc o c y) : o < y + 1 ∧ c < y + 1 :=
  ⟨(lt_succ_le _ _).mpr (h.2.1 ▸ fst_le y), (lt_succ_le _ _).mpr (h.2.2.2.2 ▸ (ent_le _ _).trans (snd_le y))⟩
theorem nam_sig {m : ℕ} {a b c : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Lst f (a v) (b v) ∧ Nam f (a v) (b v) (c v) := by
  refine Sig0.app3 (P := fun t e x => Lst f t e ∧ Nam f t e x) ?_ ha hb hc
  unfold Lst Nam Fp Cf Trc
  bdd [Fn0.tup nlt_lin, app_sig f, f.graph, Fn0.isSeq, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]
theorem nam_ex (t e : 𝔐.N) : ∃ x, Nam f t e x := by
  refine exists_seq (R := fun i y => ∃ o, o < y + 1 ∧ ∃ c, c < y + 1 ∧ (Fp e i o ∧ (Cf f t e i c ∧ Trc o c y))) (by unfold Fp Cf Trc; bdd [f.graph, Fn0.isSeq, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]) (len e + 1) fun i hi => ?_
  obtain ⟨o, ho⟩ := Fp.ex e i
  obtain ⟨c, hc⟩ := Cf.ex f t e hi
  obtain ⟨y, hy⟩ := trc_ex o c
  exact ⟨y, o, (trc_le hy).1, c, (trc_le hy).2, ho, hc, hy⟩
theorem Nam.uniq {f : IsFun F} {t e x x' : 𝔐.N} (h : Nam f t e x) (k : Nam f t e x') : x = x' := by
  refine seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => ?_
  obtain ⟨o, -, c, -, a1, a2, a3⟩ := h.2.2 i (h.2.1 ▸ hi)
  obtain ⟨o', -, c', -, b1, b2, b3⟩ := k.2.2 i (h.2.1 ▸ hi)
  obtain rfl := a1.uniq b1 fun _ _ => rfl
  obtain rfl := a2.uniq b2
  exact a3.uniq b3

/-- Two stages of the list, in the order of the stages. -/
theorem Lst.pre {f : IsFun F} {t e i j : 𝔐.N} (h : Lst f t e) (hi : i < len e) (ij : j < i) : ent e j < ent e i ∧ App f (ent e j) (ent e i) := by
  have q := nlt.mp (h.1.inc i hi j ij)
  exact ⟨q, ((h.2.1 j (ij.trans hi)).2).mono ((lt_succ_le _ _).mp (h.2.1 i hi).1)⟩

/-- These are names over the order of the stages. -/
theorem nam_mem {t e x : 𝔐.N} (h : Lst f t e) (k : Nam f t e x) : x ∈ NmD Set.univ (relSet (PrX f)) := by
  have lt := td_lin (prX_lin f)
  have tm (i : 𝔐.N) (hi : i < len x) : ent x i ∈ TD (𝔐 := 𝔐) Set.univ := by
    obtain ⟨o, -, c, -, a1, -, a3⟩ := k.2.2 i (k.2.1 ▸ hi)
    refine ⟨a3.1, .inr ?_, a3.2.2.1, fun _ _ => trivial, fun j hj j' hj' => ?_⟩
    · rcases a1 with ⟨-, z⟩ | ⟨j, -, -, z⟩
      · exact ⟨0, by rw [a3.2.1, z]; exact zero_lt_one', by rw [a3.2.1, z, zero_add], trivial⟩
      · exact ⟨ent e j + 1, by rw [a3.2.1, z]; exact lt_succ_self _, by rw [a3.2.1, z], trivial⟩
    · obtain rfl := lt_one (a3.2.2.2.1 ▸ hj); exact absurd hj' (not_lt_zero j')
  refine ⟨k.1, tm, fun i hi j ij => ?_⟩
  refine lt.asymm (tm i hi) (tm j (ij.trans hi)) (tl_iff.mpr (.inl ?_))
  obtain ⟨o, -, c, -, a1, -, a3⟩ := k.2.2 i (k.2.1 ▸ hi)
  obtain ⟨o', -, c', -, b1, -, b3⟩ := k.2.2 j (ij.trans (k.2.1 ▸ hi))
  rw [a3.2.1, b3.2.1]
  rcases a1 with ⟨z, -⟩ | ⟨i, -, rfl, rfl⟩
  · subst z; exact absurd ij (not_lt_zero j)
  have il : i < len e := lt_of_add_lt_add_right (k.2.1 ▸ hi)
  rcases b1 with ⟨-, rfl⟩ | ⟨j, -, rfl, rfl⟩
  · rw [← zero_add (1 : 𝔐.N), zero_add (1 : 𝔐.N)]
    have : OLt (relSet (PrX f)) (ent e i + 1 + 1) (0 + 1) := olt_succ.mpr (mem_relSet.mpr ⟨succ_ne_zero _, .inl rfl⟩)
    rwa [zero_add] at this
  · refine olt_succ.mpr (mem_relSet.mpr ⟨succ_ne_zero _, .inr ⟨succ_ne_zero _, ?_⟩⟩)
    rw [prd_succ, prd_succ]; exact .inl (h.pre il (lt_of_add_lt_add_right ij))

/-- **They descend.** -/
theorem nam_desc (inj : Function.Injective f.val) {t e x e' x' : 𝔐.N} (h : Lst f t e) (k : Nam f t e x) (h' : Lst f (t + 1) e') (k' : Nam f (t + 1) e' x') : LexS (TL (relSet (PrX f))) x' x := by
  -- the first stage of the list that the value at t + 1 refutes
  obtain ⟨j, hj, mj⟩ := sig_least (P := fun j => j = len e ∨ (j < len e ∧ ¬ Vl f (ent e j) (t + 1))) (Sig0.sig1 (by bdd [vl_sig f, Fn0.ent])) (.inl rfl)
  have jl : j ≤ len e := hj.elim le_of_eq fun q => q.1.le
  have surv {i : 𝔐.N} (hi : i < j) : App f (ent e i) (t + 1) := fun u hu su => by
    have il := hi.trans_le jl
    rcases (lt_succ _ _).mp hu with q | rfl
    · exact (h.2.1 i il).2 u q su
    · by_contra c; exact mj i hi (.inr ⟨il, c⟩)
  have dead {i : 𝔐.N} (hi : i < len e) (ij : j ≤ i) : ¬ App f (ent e i) (t + 1) := fun q => by
    have q1 := q (t + 1) (lt_succ_self _) (h.2.1 i hi).1
    have c := (hj.resolve_left (ij.trans_lt hi).ne).2
    rcases ij.eq_or_lt with rfl | ij
    · exact c q1
    · obtain ⟨p1, p2⟩ := h.pre hi ij
      exact c ((p2 _ (lt_succ_self _) p1).trans q1)
  -- the new list: the survivors and t + 1
  obtain ⟨d, d1, d2, d3⟩ := snoc e j (t + 1)
  obtain ⟨e'', e1, e2, e3⟩ := seq_code d
  have g1 {i : 𝔐.N} (hi : i < j) : ent e'' i = ent e i := (e3 i (d1 ▸ hi.trans (lt_succ_self j))).trans (d3 i hi)
  have g2 : ent e'' j = t + 1 := (e3 j (d1 ▸ lt_succ_self j)).trans d2
  have g0 : len e'' = j + 1 := e2.trans d1
  have L'' : Lst f (t + 1) e'' := by
    refine ⟨⟨e1, rfl, fun _ _ => trivial, fun i hi r hr => nlt.mpr ?_⟩, fun i hi => ?_, fun s hs as => ?_⟩
    · rcases (lt_succ _ _).mp (g0 ▸ hi) with q | rfl
      · rw [g1 q, g1 (hr.trans q)]; exact nlt.mp (h.1.inc i (q.trans_le jl) r hr)
      · rw [g2, g1 hr]; exact (h.2.1 r (hr.trans_le jl)).1
    · rcases (lt_succ _ _).mp (g0 ▸ hi) with q | rfl
      · rw [g1 q]; exact ⟨(h.2.1 i (q.trans_le jl)).1.trans (lt_succ_self _), surv q⟩
      · rw [g2]; exact ⟨lt_succ_self _, fun u hu su => absurd su (not_lt.mpr ((lt_succ_le _ _).mp hu))⟩
    · rw [g0]
      rcases (lt_succ _ _).mp hs with q | rfl
      · obtain ⟨i, hi, rfl⟩ := h.2.2 s q (as.mono (lt_succ_self t).le)
        have ij : i < j := not_le.mp fun c => dead hi c as
        exact ⟨i, ij.trans (lt_succ_self j), g1 ij⟩
      · exact ⟨j, lt_succ_self j, g2⟩
  obtain rfl := h'.uniq L''
  refine ⟨j, by rw [k.2.1]; exact (lt_succ_le _ _).mpr jl, by rw [k'.2.1, g0]; exact ((lt_succ_self j).trans (lt_succ_self _)).le, fun i hi => ?_, .inr ⟨by rw [k'.2.1, g0]; exact (lt_succ_self j).trans (lt_succ_self _), ?_⟩⟩
  · obtain ⟨o, -, c, -, a1, a2, a3⟩ := k'.2.2 i (by rw [g0]; exact hi.trans ((lt_succ_self j).trans (lt_succ_self _)))
    obtain ⟨o', -, c', -, b1, b2, b3⟩ := k.2.2 i ((lt_succ_le _ _).mpr (hi.le.trans jl))
    obtain rfl := a1.uniq b1 fun r hr => g1 (hr.trans hi)
    have q1 := (a2.resolve_right fun q => (g0 ▸ hi.trans (lt_succ_self j)).ne q.1).2
    have q2 := (b2.resolve_right fun q => (hi.trans_le jl).ne q.1).2
    rw [g1 hi, q2] at q1
    subst q1; exact a3.uniq b3
  · obtain ⟨o, -, c, -, a1, a2, a3⟩ := k'.2.2 j (by rw [g0]; exact (lt_succ_self j).trans (lt_succ_self _))
    obtain ⟨o', -, c', -, b1, b2, b3⟩ := k.2.2 j ((lt_succ_le _ _).mpr jl)
    obtain rfl := a1.uniq b1 fun r hr => g1 hr
    refine tl_iff.mpr (.inr ⟨a3.2.1.trans b3.2.1.symm, lexL.mpr ((lexS_one a3.2.2.2.1 b3.2.2.2.1).mpr (nlt.mpr ?_))⟩)
    rw [a3.2.2.2.2, b3.2.2.2.2]
    have q1 := (a2.resolve_right fun q => (g0 ▸ lt_succ_self j).ne q.1).2
    rw [g2] at q1
    rcases b2 with ⟨jl, q2⟩ | ⟨-, c'', -, rfl, q2⟩
    · have := (hj.resolve_left jl.ne).2
      unfold Vl at this
      rw [q1, q2] at this
      refine lt_of_le_of_ne (not_lt.mp this) fun q => ?_
      rw [← q1, ← q2] at q
      exact (h.2.1 j jl).1.ne' (inj q)
    · rw [← q1, ← q2]; exact lt_succ_self _
end

/-- **If N(X) is a well-order for every well-order X, the model satisfies ACA₀.** -/
theorem ca_of_wo (H : ∀ D L : Set 𝔐.N, WO D L → WO (NmD D L) (NmL L)) : SigmaCA 𝔐 := by
  refine ca_iff_ranges.mpr fun F f inj => ?_
  by_contra no
  have w := H _ _ (prX_wo f no)
  obtain ⟨g, hg⟩ := fun1 (R := fun t x => ∃ e, Lst f t e ∧ Nam f t e x) (Sig1.mk (R := fun v e => Lst f (v 0) e ∧ Nam f (v 0) e (v 1)) (nam_sig f (.var 1) (.var 0) (.var 2)))
    (fun t => by obtain ⟨e, he⟩ := lst_ex f t; obtain ⟨x, hx⟩ := nam_ex f t e; exact ⟨x, e, he, hx⟩) (by
    rintro t x x' ⟨e, h1, h2⟩ ⟨e', k1, k2⟩
    obtain rfl := h1.uniq k1; exact h2.uniq k2)
  refine w.nd ⟨_, g, fun t => ?_, fun t => ?_⟩
  · obtain ⟨e, h1, h2⟩ := hg t; exact nam_mem f h1 h2
  · obtain ⟨e, h1, h2⟩ := hg t
    obtain ⟨e', k1, k2⟩ := hg (t + 1)
    exact lexL.mpr (nam_desc f inj h1 h2 k1 k2)

/-- **"N(X) is a well-order for every well-order X" is equivalent to ACA₀**, in every model of RCA₀. -/
theorem wo_iff : (∀ D L : Set 𝔐.N, WO D L → WO (NmD D L) (NmL L)) ↔ SigmaCA 𝔐 := ⟨ca_of_wo, fun A _ _ w => names_wo A w⟩

end LogicUnity.CrossRepo.WeakBase
