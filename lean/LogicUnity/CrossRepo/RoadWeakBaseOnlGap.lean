import LogicUnity.CrossRepo.RoadWeakBaseOnlSrv

/-!
# WEAK BASE: ξ ↦ β + ξ: which patterns have a copy depends on the gaps between the exponents of β

The terms b₀ ≥ b₁ ≥ … of β cut the well-order into gaps: gap 0, the *top gap*, lies above b₀, and gap j + 1 between b_{j+1} and b_j. (Between equal terms the gap is empty. If β = 0, the top gap is the whole order.)

* `Gp D L B j x`: x lies in gap j. `Many D L B j g`: gap j has g elements, listed in decreasing order. (So a gap that is infinite has g elements for each number g of the model.)
* **`has_of_gaps`**: if β and β′ have the same number of terms, the same terms of them are equal, and each gap of the first world has at most as many elements as that of the second, then every pattern with a copy in the first world has one in the second.
* **`read`**: a type of two points (p, β) shows the number of terms of β, which of them are equal, and the gap of each exponent of p.
* **`samP_iff`**: the same patterns have copies in two worlds iff the number of terms, the equalities and the sizes of all gaps agree.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase Res Reb Ref Omc Omr Lsn
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **x lies in gap j**: below the first j terms of β and above the others. -/
def Gp (D L : Set 𝔐.N) (B j x : 𝔐.N) : Prop := x ∈ D ∧ ∀ k, k < len B → (k < j → Less L x (ent B k)) ∧ (j ≤ k → Less L (ent B k) x)
/-- e lists g elements of gap j in decreasing order. -/
def Lst (D L : Set 𝔐.N) (B j g e : 𝔐.N) : Prop := (IsSeq e ∧ len e = g) ∧ (∀ i, i < g → Gp D L B j (ent e i)) ∧ ∀ i, i < g → ∀ k, k < i → Less L (ent e i) (ent e k)
/-- **Gap j has g elements.** -/
def Many (D L : Set 𝔐.N) (B j g : 𝔐.N) : Prop := ∃ e, Lst D L B j g e
/-- β and β′ have the same number of terms, and the same terms are equal. -/
def SamT (B B' : 𝔐.N) : Prop := len B = len B' ∧ ∀ i, i < len B → ∀ k, k < len B → (ent B i = ent B k ↔ ent B' i = ent B' k)

theorem SamT.symm {B B' : 𝔐.N} (h : SamT B B') : SamT B' B := ⟨h.1.symm, fun i hi k hk => (h.2 i (h.1.symm ▸ hi) k (h.1.symm ▸ hk)).symm⟩

section
variable {D L D' L' : Set 𝔐.N} {B B' j g : 𝔐.N}

theorem Gp.cmp (l : Lin D L) (hB : B ∈ Pw D L) {x k : 𝔐.N} (h : Gp D L B j x) (hk : k < len B) : (Less L x (ent B k) ↔ k < j) ∧ (Less L (ent B k) x ↔ j ≤ k) ∧ x ≠ ent B k := by
  have d := hB.2.1 k hk
  obtain ⟨a, b⟩ := h.2 k hk
  rcases lt_or_ge k j with c | c
  · exact ⟨iff_of_true (a c) c, iff_of_false (l.asymm h.1 d (a c)) (not_le.mpr c), fun e => l.irr _ d (by have := a c; rwa [e] at this)⟩
  · exact ⟨iff_of_false (l.asymm d h.1 (b c)) (not_lt.mpr c), iff_of_true (b c) c, fun e => l.irr _ d (by have := b c; rwa [e] at this)⟩
/-- Higher gaps have smaller numbers. -/
theorem Gp.sep (l : Lin D L) (hB : B ∈ Pw D L) {x z a : 𝔐.N} (h : Gp D L B j x) (k : Gp D L B a z) (q : j < a) (ha : a ≤ len B) : Less L z x :=
  l.tr _ _ _ k.1 (hB.2.1 j (q.trans_le ha)) h.1 ((k.2 j (q.trans_le ha)).1 q) ((h.2 j (q.trans_le ha)).2 le_rfl)

theorem Lst.cmp (l : Lin D L) {e i k : 𝔐.N} (h : Lst D L B j g e) (hi : i < g) (hk : k < g) : (Less L (ent e i) (ent e k) ↔ k < i) ∧ (ent e i = ent e k ↔ i = k) := by
  have di := (h.2.1 i hi).1; have dk := (h.2.1 k hk).1
  rcases lt_trichotomy i k with c | rfl | c
  · have := h.2.2 k hk i c
    exact ⟨iff_of_false (l.asymm dk di this) (not_lt.mpr c.le), iff_of_false (fun e => l.irr _ dk (by rwa [e] at this)) c.ne⟩
  · exact ⟨iff_of_false (l.irr _ di) (lt_irrefl _), iff_of_true rfl rfl⟩
  · have := h.2.2 i hi k c
    exact ⟨iff_of_true this c, iff_of_false (fun e => l.irr _ dk (by rwa [e] at this)) c.ne'⟩
/-- The list of a gap is a name. -/
theorem Lst.pw (l : Lin D L) {e : 𝔐.N} (h : Lst D L B j g e) : e ∈ Pw D L := by
  have en := h.1.2
  exact ⟨h.1.1, fun i hi => (h.2.1 i (en ▸ hi)).1, fun i hi k hk q => l.asymm (h.2.1 i (en ▸ hi)).1 (h.2.1 k (hk.trans (en ▸ hi))).1 (h.2.2 i (en ▸ hi) k hk) q⟩
theorem Many.le {h : 𝔐.N} (k : Many D L B j g) (q : h ≤ g) : Many D L B j h := by
  obtain ⟨e, e1, e2, e3⟩ := k
  obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun i => ent e i) (by bdd [Fn0.ent]) h
  exact ⟨c, ⟨c1, c2⟩, fun i hi => by rw [c3 i hi]; exact e2 i (hi.trans_le q), fun i hi k hk => by rw [c3 i hi, c3 k (hk.trans hi)]; exact e3 i (hi.trans_le q) k hk⟩

theorem ter_lt (l : Lin D L) (hB : B ∈ Pw D L) {i k : 𝔐.N} (hi : i < len B) (hk : k < len B) : Less L (ent B i) (ent B k) ↔ k < i ∧ ent B i ≠ ent B k := by
  have di := hB.2.1 i hi; have dk := hB.2.1 k hk
  constructor
  · intro q
    refine ⟨?_, fun e => l.irr _ dk (by rwa [e] at q)⟩
    rcases lt_trichotomy i k with c | rfl | c
    exacts [absurd q (hB.2.2 k hk i c), absurd q (l.irr _ di), c]
  · rintro ⟨c, ne⟩
    rcases l.tot _ _ di dk with q | q | q
    exacts [q, absurd q ne, absurd q (hB.2.2 i hi k c)]

theorem gp_sig (l : Lin D L) {n : ℕ} {a b : (Fin n → 𝔐.N) → 𝔐.N} (B : 𝔐.N) (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Gp D L B (a v) (b v) := by
  refine Sig0.app2 (P := Gp D L B) ?_ ha hb
  have := l.dom; have := l.graph
  unfold Gp; bdd [Fn0.memF l.dom, Fn0.less, Fn0.ent, Fn0.len]
theorem lst_sig (l : Lin D L) {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (B : 𝔐.N) (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Lst D L B (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Lst D L B) ?_ ha hb hc
  have := l.graph
  unfold Lst; bdd [gp_sig l B, Fn0.less, Fn0.isSeq, Fn0.ent, Fn0.len]

/-- **Every element is a term of β or lies in a gap.** -/
theorem gp_ex (l : Lin D L) (hB : B ∈ Pw D L) {x : 𝔐.N} (hx : x ∈ D) : (∃ k, k < len B ∧ x = ent B k) ∨ ∃ j, j < len B + 1 ∧ Gp D L B j x := by
  by_cases c : ∃ k, k < len B ∧ x = ent B k
  · exact .inl c
  push Not at c
  have := l.graph
  obtain ⟨j, j1, j2⟩ := sig_least (P := fun j => len B ≤ j ∨ ¬ Less L x (ent B j)) (Sig0.sig1 (by bdd [Fn0.less, Fn0.ent])) (a := len B) (.inl le_rfl)
  have jl : j ≤ len B := not_lt.mp fun q => j2 _ q (.inl le_rfl)
  refine .inr ⟨j, (lt_succ_le _ _).mpr jl, hx, fun k hk => ⟨fun q => ?_, fun q => ?_⟩⟩
  · by_contra n; exact j2 k q (.inr n)
  · have jB := q.trans_lt hk
    have n := j1.resolve_left (not_le.mpr jB)
    have dk := hB.2.1 k hk; have dj := hB.2.1 j jB
    have a : Less L (ent B j) x := (l.tot _ _ hx dj).resolve_left n |>.resolve_left (c j jB)
    rcases q.eq_or_lt with rfl | q
    · exact a
    · rcases l.tot _ _ dk hx with z | z | z
      exacts [z, absurd z.symm (c k hk), absurd (l.tr _ _ _ dj hx dk a z) (hB.2.2 k hk j q)]

/-- **The type depends only on the order of the exponents**, for two worlds. -/
theorem typ_ren2 (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (P : PI L L' R) (rB : SeqR R B B') {m s s' t : 𝔐.N} (hs : Pts D L m s)
    (hs' : Pts D' L' m s') (r : ∀ i, i < m → SeqR R (ent s i) (ent s' i)) (h : TypB D L B s t) : TypB D' L' B' s' t := by
  obtain ⟨y, y1, y2, y3⟩ := own_sup l hB hs
  have im (p : 𝔐.N) (hp : p < len y) (j : 𝔐.N) (hj : j < len (ent y p)) : ∃ v, v ∈ D' ∧ R (ent (ent y p) j) v := by
    obtain ⟨i, hi, k, hk, e⟩ := y3 p hp j hj
    have := r i hi
    exact ⟨_, (hs'.2.2 i hi).2.1 k (this.2.2.1 ▸ hk), e ▸ this.2.2.2 k hk⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR R (ent y p) z ∧ ∀ j, j < len z → ent z j ∈ D') (by bdd [Fn0.seqR hR, Fn0.memF l'.dom, Fn0.ent, Fn0.len]) (len y) fun p hp => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => v ∈ D' ∧ R (ent (ent y p) j) v) (by bdd [hR.app2, Fn0.memF l'.dom, Fn0.ent]) (len (ent y p)) (im p hp)
    exact ⟨z, ⟨(y1.tup.dom p hp).1, z1, z2.symm, fun j hj => (z3 j hj).2⟩, fun j hj => (z3 j (z2 ▸ hj)).1⟩
  have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw D' L' := PI.pw P (c3 p hp).1 (y1.tup.dom p hp) (c3 p hp).2
  have m' (p : 𝔐.N) (hp : p < len y) := (c3 p hp).1
  have T := tup_two P y1.tup c1 c2 m' w
  obtain ⟨Q, d⟩ := datB_ex l hB y1.tup.dom
  have d' : DatB D' L' B' Q c := by
    refine ⟨by rw [c2]; exact d.1, d.2.1, fun f => (d.2.2 f).trans ⟨fctB_two P rB c2 m' w, ?_⟩⟩
    exact fctB_two P.symm rB.symm c2.symm (fun p hp => (m' p (c2 ▸ hp)).symm) fun p hp => y1.tup.dom p (c2 ▸ hp)
  have hc := two_closedB l l' hB' y1 d T d'
  obtain ⟨σ, s1, s2, s3⟩ := plc_ex l y2
  have es : len s' = len s := hs'.2.1.trans hs.2.1.symm
  refine typB_two l l' hB hB' y1 hc d d' ⟨s1, s2, s3⟩ ⟨s1, s2.trans es.symm, fun i hi => ?_⟩ h
  have hi := es ▸ hi
  obtain ⟨a, b⟩ := s3 i hi
  exact ⟨c2.symm ▸ a, P.eq (m' _ a) (r i (hs.2.1 ▸ hi)) b⟩

/-- **If no gap becomes smaller, every pattern with a copy keeps one.** -/
theorem has_of_gaps (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (T : SamT B B') (G : ∀ j, j < len B + 1 → ∀ g, Many D L B j g → Many D' L' B' j g) {P : 𝔐.N} (h : Has1 D L B P) : Has1 D' L' B' P := by
  obtain ⟨y, hy, d⟩ := h
  have hL := l.graph; have hL' := l'.graph
  let Op : Set 𝔐.N := relSet fun x z => Less L z x
  have op {x z : 𝔐.N} : Less Op x z ↔ Less L z x := mem_relSet
  have lo : Lin D Op := ⟨l.dom, relSet_mem (by bdd [Fn0.less]), fun x hx q => l.irr x hx (op.mp q), fun x y z hx hy hz p q => op.mpr (l.tr _ _ _ hz hy hx (op.mp q) (op.mp p)),
    fun x y hx hy => (l.tot y x hy hx).imp op.mpr fun q => q.imp Eq.symm op.mpr⟩
  -- E lists the exponents of y in each gap, E′ as many elements of the same gap of the other world
  obtain ⟨E, -, -, hE⟩ := exists_seq (R := fun j e => Lst D L B j (len e) e ∧ ∀ i, i < len y → ∀ k, k < len (ent y i) → Gp D L B j (ent (ent y i) k) → ∃ a, a < len e ∧ ent (ent y i) k = ent e a)
      (by bdd [lst_sig l B, gp_sig l B, Fn0.ent, Fn0.len]) (len B + 1) fun j _ => by
    obtain ⟨e, e1, e2⟩ := sort_ex lo (P := fun x => Gp D L B j x) (gp_sig l B (.const _) (.var 0)) (fun x h => h.1) (y + 1)
    refine ⟨e, ⟨⟨e1.seq, rfl⟩, fun i hi => ((e2 _).mp ⟨i, hi, rfl⟩).2, fun i hi k hk => op.mp (e1.inc i hi k hk)⟩, fun i hi k hk h => ?_⟩
    obtain ⟨a, ha, q⟩ := (e2 _).mpr ⟨(lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), h⟩
    exact ⟨a, ha, q.symm⟩
  obtain ⟨E', -, -, hE'⟩ := exists_seq (R := fun j e => Lst D' L' B' j (len (ent E j)) e) (lst_sig l' B' (.var 0) (by bdd [Fn0.ent, Fn0.len]) (.var 1)) (len B + 1) fun j hj => G j hj _ ⟨_, (hE j hj).1⟩
  let R (x x' : 𝔐.N) : Prop := (∃ k, k < len B ∧ (x = ent B k ∧ x' = ent B' k)) ∨ ∃ j, j < len B + 1 ∧ ∃ i, i < len (ent E j) ∧ (x = ent (ent E j) i ∧ x' = ent (ent E' j) i)
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by simp only [R]; bdd [Fn0.ent, Fn0.len]
  have mx {k a j i : 𝔐.N} (hk : k < len B) (hj : j < len B + 1) (hi : i < len (ent E j)) (_ : a = a) :
      ((Less L (ent B k) (ent (ent E j) i) ↔ Less L' (ent B' k) (ent (ent E' j) i)) ∧ (ent B k = ent (ent E j) i ↔ ent B' k = ent (ent E' j) i)) ∧
      ((Less L (ent (ent E j) i) (ent B k) ↔ Less L' (ent (ent E' j) i) (ent B' k)) ∧ (ent (ent E j) i = ent B k ↔ ent (ent E' j) i = ent B' k)) := by
    obtain ⟨a1, a2, a3⟩ := ((hE j hj).1.2.1 i hi).cmp l hB hk
    obtain ⟨b1, b2, b3⟩ := ((hE' j hj).2.1 i hi).cmp l' hB' (T.1 ▸ hk)
    exact ⟨⟨a2.trans b2.symm, iff_of_false a3.symm b3.symm⟩, a1.trans b1.symm, iff_of_false a3 b3⟩
  have P1 : PI L L' R := by
    rintro x x' z z' (⟨k, hk, rfl, rfl⟩ | ⟨j, hj, i, hi, rfl, rfl⟩) (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, b, hb, rfl, rfl⟩)
    · exact ⟨(ter_lt l hB hk ha).trans ((and_congr_right fun _ => not_congr (T.2 k hk a ha)).trans (ter_lt l' hB' (T.1 ▸ hk) (T.1 ▸ ha)).symm), T.2 k hk a ha⟩
    · exact (mx (a := 0) hk ha hb rfl).1
    · exact (mx (a := 0) ha hj hi rfl).2
    · rcases lt_trichotomy j a with c | rfl | c
      · have q := ((hE j hj).1.2.1 i hi).sep l hB ((hE a ha).1.2.1 b hb) c ((lt_succ_le _ _).mp ha)
        have q' := ((hE' j hj).2.1 i hi).sep l' hB' ((hE' a ha).2.1 b hb) c (T.1 ▸ (lt_succ_le _ _).mp ha)
        have d1 := ((hE j hj).1.2.1 i hi).1; have d2 := ((hE a ha).1.2.1 b hb).1
        have d1' := ((hE' j hj).2.1 i hi).1; have d2' := ((hE' a ha).2.1 b hb).1
        exact ⟨iff_of_false (l.asymm d2 d1 q) (l'.asymm d2' d1' q'), iff_of_false (fun e => l.irr _ d1 (by rwa [← e] at q)) fun e => l'.irr _ d1' (by rwa [← e] at q')⟩
      · exact ⟨((hE j hj).1.cmp l hi hb).1.trans ((hE' j hj).cmp l' hi hb).1.symm, ((hE j hj).1.cmp l hi hb).2.trans ((hE' j hj).cmp l' hi hb).2.symm⟩
      · have q := ((hE a ha).1.2.1 b hb).sep l hB ((hE j hj).1.2.1 i hi) c ((lt_succ_le _ _).mp hj)
        have q' := ((hE' a ha).2.1 b hb).sep l' hB' ((hE' j hj).2.1 i hi) c (T.1 ▸ (lt_succ_le _ _).mp hj)
        have d1 := ((hE j hj).1.2.1 i hi).1; have d1' := ((hE' j hj).2.1 i hi).1
        exact ⟨iff_of_true q q', iff_of_false (fun e => l.irr _ d1 (by rwa [← e] at q)) fun e => l'.irr _ d1' (by rwa [← e] at q')⟩
  have rB : SeqR R B B' := ⟨hB.1, hB'.1, T.1, fun k hk => .inl ⟨k, hk, rfl, rfl⟩⟩
  have dR {x x' : 𝔐.N} (h : R x x') : x' ∈ D' := by
    rcases h with ⟨k, hk, -, rfl⟩ | ⟨j, hj, i, hi, -, rfl⟩
    exacts [hB'.2.1 k (T.1 ▸ hk), ((hE' j hj).2.1 i hi).1]
  -- the image of y
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i z => SeqR R (ent y i) z) (by bdd [Fn0.seqR hR, Fn0.ent]) (len y) fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun k v => R (ent (ent y i) k) v) (by bdd [hR.app2, Fn0.ent]) (len (ent y i)) fun k hk => by
      rcases gp_ex l hB ((hy.tup.dom i hi).2.1 k hk) with ⟨a, ha, e⟩ | ⟨j, hj, h⟩
      · exact ⟨_, .inl ⟨a, ha, e, rfl⟩⟩
      · obtain ⟨a, ha, e⟩ := (hE j hj).2 i hi k hk h
        exact ⟨_, .inr ⟨j, hj, a, ha, e, rfl⟩⟩
    exact ⟨z, (hy.tup.dom i hi).1, z1, z2.symm, z3⟩
  have hs : Pts D' L' (len y) s := ⟨s1, s2, fun i hi => PI.pw P1 (s3 i hi) (hy.tup.dom i hi) fun k hk => dR ((s3 i hi).2.2.2 k ((s3 i hi).2.2.1.symm ▸ hk))⟩
  obtain ⟨σ, hσ⟩ := idn_ex (𝔐 := 𝔐) (len y)
  obtain ⟨c, c1, -, c2, -⟩ := typ_ren2 l l' hB hB' hR P1 rB ⟨hy.tup.seq, rfl, hy.tup.dom⟩ hs s3 (typB_self hy d hσ)
  exact ⟨c, c1.1.1, by rwa [fst_pair] at c2⟩

/-- **What a type of two points (p, β) shows**: the last point of a tuple of this type is β′, the terms of β and β′ correspond, and if the exponents of p list a part of a gap, those of the first point do. -/
theorem read (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') {r r' τ : 𝔐.N} (hr : Pts D L (1 + 1) r) (hr' : Pts D' L' (1 + 1) r') (h : TypB D L B r τ) (h' : TypB D' L' B' r' τ) (e : ent r 1 = B) :
    ent r' 1 = B' ∧ SamT B B' ∧ ∀ j g, Lst D L B j g (ent r 0) → Lst D' L' B' j g (ent r' 0) := by
  have o1 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  have o0 : (0 : 𝔐.N) < 1 + 1 := zero_lt_one'.trans o1
  obtain ⟨s, s1, s2⟩ := snc_back hr
  obtain ⟨s', s1', s2'⟩ := snc_back hr'
  obtain ⟨t, ht⟩ := typB_ex l hB s1
  have e' := (typ_cut l l' hB hB' s1 hr ⟨s2.1, e⟩ hr' s1' s2' h h' ht).1
  obtain ⟨P, ln⟩ := ex_PI l l' hr hr' h h'
  have eB : len B = len B' := by rw [← e, ← e']; exact ln 1 o1
  have ter (k) (hk : k < len B) : Ex (1 + 1) r r' (ent B k) (ent B' k) := ⟨1, o1, k, e.symm ▸ hk, by rw [e], by rw [e']⟩
  have pt (k) (hk : k < len (ent r 0)) : Ex (1 + 1) r r' (ent (ent r 0) k) (ent (ent r' 0) k) := ⟨0, o0, k, hk, rfl, rfl⟩
  refine ⟨e', ⟨eB, fun i hi k hk => (P _ _ _ _ (ter i hi) (ter k hk)).2⟩, fun j g ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
  have p' := hr'.2.2 0 o0
  refine ⟨⟨p'.1, (ln 0 o0).symm.trans h2⟩, fun i hi => ⟨p'.2.1 i (ln 0 o0 ▸ h2.symm ▸ hi), fun k hk => ?_⟩, fun i hi k hk => ?_⟩
  · have hk := eB.symm ▸ hk
    have hi' := h2.symm ▸ hi
    exact ⟨fun q => (P _ _ _ _ (pt i hi') (ter k hk)).1.mp (((h3 i hi).2 k hk).1 q), fun q => (P _ _ _ _ (ter k hk) (pt i hi')).1.mp (((h3 i hi).2 k hk).2 q)⟩
  · exact (P _ _ _ _ (pt i (h2.symm ▸ hi)) (pt k (h2.symm ▸ hk.trans hi))).1.mp (h4 i hi k hk)

/-- The pair (p, β). -/
theorem pair_pts (hB : B ∈ Pw D L) {p : 𝔐.N} (hp : p ∈ Pw D L) : ∃ r, Pts D L (1 + 1) r ∧ ent r 0 = p ∧ ent r 1 = B := by
  obtain ⟨s, s1, s2, s3⟩ := one_term p
  obtain ⟨r, r1, r2, r3⟩ := snc_ex hB (m := 1) (s := s) ⟨s1, s2, fun i hi => by obtain rfl := lt_one hi; rw [s3]; exact hp⟩
  exact ⟨r, r1, (r2 0 zero_lt_one').trans s3, r3⟩

/-- If the patterns of the first world have copies in the second, β and β′ have equal terms at the same places, and no gap becomes smaller. -/
theorem gaps_of_has (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (E : ∀ P, Has1 D L B P → Has1 D' L' B' P) : SamT B B' ∧ ∀ j g, Many D L B j g → Many D' L' B' j g := by
  have key {p : 𝔐.N} (hp : p ∈ Pw D L) : SamT B B' ∧ ∀ j g, Lst D L B j g p → Many D' L' B' j g := by
    obtain ⟨r, r1, r2, r3⟩ := pair_pts hB hp
    obtain ⟨τ, hτ⟩ := typB_ex l hB r1
    obtain ⟨r', a, b⟩ := occ_pts l l' hB hB' E r1 hτ
    obtain ⟨-, k1, k2⟩ := read l l' hB hB' r1 a hτ b r3
    exact ⟨k1, fun j g h => ⟨_, k2 j g (r2.symm ▸ h)⟩⟩
  exact ⟨(key pw_nil).1, fun j g ⟨e, he⟩ => (key (he.pw l)).2 j g he⟩

/-- **The same patterns have copies in two worlds iff the number of terms of β, the equalities between them, and the sizes of all gaps agree.** -/
theorem samP_iff (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') : SamP D L B D' L' B' ↔ SamT B B' ∧ ∀ j, j < len B + 1 → ∀ g, Many D L B j g ↔ Many D' L' B' j g := by
  constructor
  · intro E
    obtain ⟨a, b⟩ := gaps_of_has l l' hB hB' fun P => (E P).mp
    exact ⟨a, fun j _ g => ⟨b j g, (gaps_of_has l' l hB' hB fun P => (E P).mpr).2 j g⟩⟩
  · rintro ⟨T, G⟩ P
    exact ⟨has_of_gaps l l' hB hB' T fun j hj g => (G j hj g).mp, has_of_gaps l' l hB' hB T.symm fun j hj g => (G j (T.1.symm ▸ hj) g).mpr⟩
end
end LogicUnity.CrossRepo.WeakBase.Onl
