import LogicUnity.CrossRepo.RoadWeakBaseOnlGap

/-!
# WEAK BASE: ξ ↦ β + ξ: exactly when one list serves two worlds

* **`srv_top`** (BΣ⁰₂): the top gaps may differ. If the terms and the other gaps agree, a list that serves the world with the larger top gap serves the other one, too.
* **`terms_of_lists`, `gap_of_lists`**: conversely, if for *two* points and each set Θ one list serves both worlds, the terms of β and β′ agree (here β, β′ ≠ 0 and the top gaps are not empty), and all gaps but the top gap have the same sizes.
* **`one_list_iff`**: so, if the restriction theorem holds in the model: one list for both worlds, for each Θ and two points ⇔ the terms and the lower gaps agree. **`one_list_all`**: and then there is one for every number of points.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase Res Reb Ref Omc Omr Lsn
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **All gaps but the top gap have the same sizes.** -/
def LowG (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' : 𝔐.N) : Prop := ∀ j, j < len B → ∀ g, Many D L B (j + 1) g ↔ Many D' L' B' (j + 1) g

section
variable {D L D' L' : Set 𝔐.N} {B B' : 𝔐.N}

theorem one_two : (0 : 𝔐.N) < 1 + 1 ∧ (1 : 𝔐.N) < 1 + 1 := ⟨zero_lt_one'.trans (lt_succ_self 1), lt_succ_self 1⟩
theorem lt_two {i : 𝔐.N} (h : i < 1 + 1) : i = 0 ∨ i = 1 := ((lt_succ _ _).mp h).imp lt_one id

/-! ### The top gap -/

/-- **A list for the world with the larger top gap serves the other one.** -/
theorem srv_top (H : BSig2 𝔐) (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (T : SamT B B') (low : LowG D L B D' L' B') (top : ∀ g, Many D L B 0 g → Many D' L' B' 0 g) {m Θl : 𝔐.N} {Θ : Set 𝔐.N}
    (S : Srv D' L' B' m Θ Θl) : Srv D L B m Θ Θl := by
  have l := w.toLin; have l' := w'.toLin
  have lea := lea_iff.mpr H
  have lowj {j : 𝔐.N} (j0 : j ≠ 0) (hj : j < len B + 1) (g : 𝔐.N) : Many D L B j g ↔ Many D' L' B' j g := by
    obtain ⟨i, rfl⟩ := (zero_or_succ j).resolve_left j0
    exact low i (lt_of_add_lt_add_right hj) g
  by_cases c : ∀ g, Many D' L' B' 0 g → Many D L B 0 g
  · refine (srv_bsig2 H w w' hB hB' ((samP_iff l l' hB hB').mpr ⟨T, fun j hj g => ?_⟩) m Θ Θl).mpr S
    by_cases j0 : j = 0
    · subst j0; exact ⟨top g, c g⟩
    · exact lowj j0 hj g
  push Not at c
  obtain ⟨g₀, -, c2⟩ := c
  -- the top gap of the first world has exactly g elements
  obtain ⟨g, g1, g2⟩ : ∃ g, Many D L B 0 g ∧ ¬ Many D L B 0 (g + 1) := by
    by_contra no
    push Not at no
    exact c2 (induction (fun g => Many D L B 0 g) (Sig1.mk (R := fun v e => Lst D L B 0 (v 0) e) (by bdd [lst_sig l B]))
      ⟨0, ⟨isSeq_zero, len_zero⟩, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩ (fun g h => no g h) g₀)
  -- the least tuple of the type of (p, β′), p a list of g elements of the top gap of the second world
  obtain ⟨p, hp⟩ := top g g1
  obtain ⟨r₀, r1, r2, r3⟩ := pair_pts hB' (hp.pw l')
  obtain ⟨τ, hτ⟩ := typB_ex l' hB' r1
  obtain ⟨r, hr⟩ := leaT_ex l' hB' (lea D' L' w' B' hB') r1 hτ
  obtain ⟨e1, -, rd⟩ := read l' l' hB' hB' r1 hr.1.1 hτ hr.1.2 r3
  have q := rd 0 g (r2.symm ▸ hp)
  have lo := low_of w' hB' hr one_two.2 e1
  have hrp := hr.1.1
  -- the initial segment below it
  have hL' := l'.graph
  let X : Set 𝔐.N := {x | x ∈ D' ∧ ∃ i, i < 1 + 1 ∧ ∃ k, k < len (ent r i) ∧ ¬ Less L' (ent (ent r i) k) x}
  have hX : X ∈ 𝔐.sets := set0 (by bdd [Fn0.memF l'.dom, Fn0.less, Fn0.ent, Fn0.len])
  have sub (x : 𝔐.N) (h : x ∈ X) : x ∈ D' := h.1
  have ini (x y : 𝔐.N) (hx : x ∈ D') (hy : y ∈ X) (k : Less L' x y) : x ∈ X := by
    obtain ⟨y1, i, hi, a, ha, n⟩ := hy
    exact ⟨hx, i, hi, a, ha, fun z => n (l'.tr _ _ _ ((hrp.2.2 i hi).2.1 a ha) hx y1 z k)⟩
  have ter (k : 𝔐.N) (hk : k < len B') : ent B' k ∈ X := ⟨hB'.2.1 k hk, 1, one_two.2, k, e1.symm ▸ hk, by rw [e1]; exact l'.irr _ (hB'.2.1 k hk)⟩
  have hB'' : B' ∈ Pw X L' := pw_back hB' ter
  have wX := w'.sub hX sub
  have gp {j x : 𝔐.N} : Gp X L' B' j x ↔ x ∈ X ∧ Gp D' L' B' j x := ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  -- its top gap consists of the exponents of the first point
  have all {x : 𝔐.N} (h : Gp X L' B' 0 x) : ∃ k, k < g ∧ x = ent (ent r 0) k := by
    obtain ⟨⟨hx, i, hi, a, ha, n⟩, h0⟩ := gp.mp h
    rcases lt_two hi with rfl | rfl
    · have da := (hrp.2.2 0 hi).2.1 a ha
      rcases l'.tot _ _ hx da with z | z | z
      · by_contra no
        push Not at no
        have oc : ¬ Oc (1 + 1) r x := by
          rintro ⟨b, hb, k, hk, e⟩
          rcases lt_two hb with rfl | rfl
          · exact no k (q.1.2 ▸ hk) e
          · rw [e1] at hk e; exact (h0.cmp l' hB' hk).2.2 e
        obtain ⟨k, hk, k1, -⟩ := lo _ x ⟨0, hi, a, ha, rfl⟩ hx oc z
        exact not_lt_zero k ((h0.cmp l' hB' hk).1.mp k1)
      · exact ⟨a, q.1.2 ▸ ha, z⟩
      · exact absurd z n
    · rw [e1] at ha n; exact absurd ((h0.2 a ha).2 _root_.zero_le) n
  have topX : Many X L' B' 0 g := ⟨ent r 0, q.1, fun i hi => gp.mpr ⟨⟨(q.2.1 i hi).1, 0, one_two.1, i, q.1.2.symm ▸ hi, l'.irr _ (q.2.1 i hi).1⟩, q.2.1 i hi⟩, q.2.2⟩
  have E : SamP D L B X L' B' := (samP_iff l wX.toLin hB hB'').mpr ⟨T, fun j hj h => by
    by_cases j0 : j = 0
    · subst j0
      constructor
      · intro k
        exact topX.le (not_lt.mp fun z => g2 (k.le ((succ_le _ _).mpr z)))
      · rintro ⟨e, k1, k2, k3⟩
        obtain ⟨f, -, -, hf⟩ := exists_seq (R := fun i k => k < g ∧ ent e i = ent (ent r 0) k) (by bdd [Fn0.ent]) h fun i hi => all (k2 i hi)
        refine g1.le (inj_le (r := f) (fun i hi => (hf i hi).1) fun i hi k hk z => ?_)
        exact ((show Lst X L' B' 0 h e from ⟨k1, k2, k3⟩).cmp wX.toLin hi hk).2.mp ((hf i hi).2.trans (z ▸ (hf k hk).2.symm))
    · refine (lowj j0 hj h).trans ⟨fun ⟨e, k1, k2, k3⟩ => ⟨e, k1, fun i hi => gp.mpr ⟨?_, k2 i hi⟩, k3⟩, fun ⟨e, k1, k2, k3⟩ => ⟨e, k1, fun i hi => (gp.mp (k2 i hi)).2, k3⟩⟩
      have jp := pos_iff_ne_zero.mpr j0
      have b0 : 0 < len B' := T.1 ▸ jp.trans_le ((lt_succ_le _ _).mp hj)
      exact ini _ _ (k2 i hi).1 (ter 0 b0) (((k2 i hi).2 0 b0).1 jp)⟩
  exact (srv_bsig2 H w wX hB hB'' E m Θ Θl).mpr (srv_ini w' hX sub ini hB'' (lea D' L' w' B' hB') S)

/-! ### The point ω^c, c in the top gap -/

theorem one_pw {c : 𝔐.N} (hc : c ∈ D) : ∃ o, o ∈ Pw D L ∧ len o = 1 ∧ ent o 0 = c := by
  obtain ⟨o, o1, o2, o3⟩ := one_term c
  exact ⟨o, ⟨o1, fun i hi => by obtain rfl := lt_one (o2 ▸ hi); rw [o3]; exact hc, fun i hi j hj => by obtain rfl := lt_one (o2 ▸ hi); exact absurd hj (not_lt_zero j)⟩, o2, o3⟩

/-- The closed tuple (0, ω^c), and the facts about it. -/
theorem top_pair (l : Lin D L) (hB : B ∈ Pw D L) (b0 : len B ≠ 0) {c o y : 𝔐.N} (hc : Gp D L B 0 c) (ho : o ∈ Pw D L) (o1 : len o = 1) (o2 : ent o 0 = c) (y0 : IsSeq y) (y1 : len y = 1 + 1) (y2 : ent y 0 = 0) (y3 : ent y 1 = o) :
    ClosedB D L B y ∧ (∀ p, p < 1 + 1 → ∀ q, q < 1 + 1 → (AddR L B (ent y p) (ent y q) ↔ p = 1 ∧ q = 1)) ∧ ∀ q, q < 1 + 1 → (ValR D L B (ent y q) ↔ q = 1) := by
  have z1 : (0 : 𝔐.N) ≠ 1 := zero_lt_one'.ne
  have bp := pos_iff_ne_zero.mpr b0
  have l0 : len (0 : 𝔐.N) = 0 := len_zero
  have oB : ¬ LexS L o B := by
    rintro ⟨k, k1, k2, k3, k4⟩
    rcases k4 with rfl | ⟨k4, k5⟩
    · have := k3 0 (o1 ▸ zero_lt_one'); rw [o2] at this; exact (hc.cmp l hB bp).2.2 this
    · obtain rfl := lt_one (o1 ▸ k4)
      rw [o2] at k5; exact not_lt_zero _ ((hc.cmp l hB k1).1.mp k5)
  have zB : LexS L 0 B := ⟨0, bp, _root_.zero_le, fun i hi => absurd hi (not_lt_zero i), .inl l0.symm⟩
  have ne : o ≠ B := fun e => by
    have := (hc.cmp l hB bp).2.2; rw [← o2, e] at this; exact this rfl
  have add : AddR L B o o := .inr ⟨by rw [o1]; exact z1.symm, 0, (lt_succ_le _ _).mpr _root_.zero_le,
    ⟨_root_.zero_le, fun i hi => absurd hi (not_lt_zero i), fun i hi _ => by rw [o2]; exact (hc.2 i hi).2 _root_.zero_le⟩, (_root_.zero_add _).symm, fun i hi => absurd hi (not_lt_zero i), fun i _ => by rw [_root_.zero_add]⟩
  have dom (p) (hp : p < 1 + 1) : ent y p ∈ Pw D L := by
    rcases lt_two hp with rfl | rfl
    exacts [y2.symm ▸ pw_nil, y3.symm ▸ ho]
  refine ⟨(closed_iff l hB).mpr ⟨⟨y0, rfl, fun p hp => dom p (y1 ▸ hp), fun i hi j hj => ?_⟩, ⟨0, y1.symm ▸ one_two.1, by rw [y2, l0]⟩, fun p hp k hk => ?_, fun q hq h => ?_⟩, fun p hp q hq => ?_, fun q hq => ?_⟩
  · rcases lt_two (y1 ▸ hi) with rfl | rfl
    · exact absurd hj (not_lt_zero j)
    · obtain rfl := lt_one hj
      rw [y2, y3]; exact lexL.mpr ⟨0, o1 ▸ zero_lt_one', _root_.zero_le, fun i hi => absurd hi (not_lt_zero i), .inl l0.symm⟩
  · rw [y1]
    by_cases k0 : k = 0
    · subst k0; exact ⟨0, one_two.1, by rw [y2, l0], fun i hi => absurd hi (not_lt_zero i)⟩
    · rcases lt_two (y1 ▸ hp) with rfl | rfl
      · rw [y2, l0, _root_.zero_add] at hk; exact absurd (lt_one hk) k0
      · rw [y3, o1] at hk
        obtain rfl := (lt_two hk).resolve_left k0
        exact ⟨1, one_two.2, by rw [y3, o1], fun _ _ => rfl⟩
  · rcases lt_two (y1 ▸ hq) with rfl | rfl
    · rw [y2] at h; exact absurd zB h
    · exact ⟨1, hq, by rw [y3]; exact add⟩
  · rcases lt_two hp with rfl | rfl
    · refine iff_of_false (fun a => ?_) fun e => z1 e.1
      rw [y2] at a
      have a := (add_nil l0).mp a
      rcases lt_two hq with rfl | rfl
      · rw [y2] at a; exact b0 (by rw [← a, l0])
      · rw [y3] at a; exact ne a
    · rcases lt_two hq with rfl | rfl
      · refine iff_of_false (fun a => ?_) fun e => z1 e.2
        rw [y2, y3] at a
        rcases a with ⟨a, -⟩ | ⟨-, k, -, -, a, -⟩
        · rw [o1] at a; exact z1 a.symm
        · rw [l0, o1] at a; exact succ_ne_zero _ a.symm
      · rw [y3]; exact iff_of_true add ⟨rfl, rfl⟩
  · refine (val_iff l hB (dom q hq)).trans ?_
    rcases lt_two hq with rfl | rfl
    · rw [y2]; exact iff_of_false (fun h => h zB) z1
    · rw [y3]; exact iff_of_true oB rfl

/-- Being a value of ξ ↦ β + ξ is seen from the type. -/
theorem typ_val {m r r' τ i : 𝔐.N} (hr : Pts D L m r) (hr' : Pts D' L' m r') (h : TypB D L B r τ) (h' : TypB D' L' B' r' τ) (hi : i < m) : ValR D L B (ent r i) ↔ ValR D' L' B' (ent r' i) := by
  obtain ⟨y, y1, -, y2, y3, y4, y5⟩ := h
  obtain ⟨y', z1, -, z2, z3, z4, z5⟩ := h'
  have a := y5 i (hr.2.1.symm ▸ hi); have b := z5 i (hr'.2.1.symm ▸ hi)
  rw [← a.2, ← b.2]; exact ((dat_sam y2).mp z2).val _ a.1

/-- **The points ω^c and ω^{c′} have one type**, for c and c′ in the top gaps, also if β and β′ are different. -/
theorem top_typ (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (b0 : len B ≠ 0) (b0' : len B' ≠ 0) {c c' : 𝔐.N} (hc : Gp D L B 0 c) (hc' : Gp D' L' B' 0 c') :
    ∃ r r' u, Pts D L (1 + 1) r ∧ Pts D' L' (1 + 1) r' ∧ TypB D L B r u ∧ TypB D' L' B' r' u ∧ ValR D L B (ent r 1) := by
  have mk (x x' : 𝔐.N) : ∃ s, IsSeq s ∧ len s = 1 + 1 ∧ ent s 0 = x ∧ ent s 1 = x' := by
    obtain ⟨t, -, t2, t3⟩ := two_pt x x'
    obtain ⟨s, s1, s2, s3⟩ := seq_fn (g := fun i => ent t i) (by bdd [Fn0.ent]) (1 + 1)
    exact ⟨s, s1, s2, (s3 0 one_two.1).trans t2, (s3 1 one_two.2).trans t3⟩
  obtain ⟨o, ho, o1, o2⟩ := one_pw (L := L) hc.1
  obtain ⟨o', ho', o1', o2'⟩ := one_pw (L := L') hc'.1
  obtain ⟨y, y0, y1, y2, y3⟩ := mk 0 o
  obtain ⟨y', y0', y1', y2', y3'⟩ := mk 0 o'
  obtain ⟨r, r0, r1, r2, r3⟩ := mk o o
  obtain ⟨r', r0', r1', r2', r3'⟩ := mk o' o'
  obtain ⟨σ, s0, s1, s2, s3⟩ := mk (1 : 𝔐.N) 1
  obtain ⟨hy, mp, vl⟩ := top_pair l hB b0 hc ho o1 o2 y0 y1 y2 y3
  obtain ⟨hy', mp', vl'⟩ := top_pair l' hB' b0' hc' ho' o1' o2' y0' y1' y2' y3'
  have P : PI L L' fun x x' => x = c ∧ x' = c' := by
    rintro x x' z z' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨iff_of_false (l.irr _ hc.1) (l'.irr _ hc'.1), iff_of_true rfl rfl⟩
  have sq (p) (hp : p < len y) : SeqR (fun x x' => x = c ∧ x' = c') (ent y p) (ent y' p) := by
    rcases lt_two (y1 ▸ hp) with rfl | rfl
    · rw [y2, y2']; exact ⟨isSeq_zero, isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
    · rw [y3, y3']; exact ⟨ho.1, ho'.1, o1.trans o1'.symm, fun i hi => by obtain rfl := lt_one (o1 ▸ hi); exact ⟨o2, o2'⟩⟩
  have wd (p) (hp : p < len y) := hy.tup.dom p hp
  have wd' (p) (hp : p < len y) := hy'.tup.dom p (y1'.trans y1.symm ▸ hp)
  obtain ⟨Q, d⟩ := datB_ex l hB hy.tup.dom
  have d' : DatB D' L' B' Q y' := (dat_sam d).mpr ⟨y1'.trans y1.symm, fun p hp => by rw [(sq p hp).2.2.1],
    fun p hp p' hp' q hq q' hq' _ _ => ⟨eas_two P (sq p hp) (sq p' hp') (sq q hq) (sq q' hq') (wd' p' hp') (wd' q' hq'), eas_two P.symm (sq p hp).symm (sq p' hp').symm (sq q hq).symm (sq q' hq').symm (wd p' hp') (wd q' hq')⟩,
    fun p hp q hq _ => ⟨tig_two P (sq p hp) (sq q hq) (wd' q hq), tig_two P.symm (sq p hp).symm (sq q hq).symm (wd q hq)⟩,
    fun p hp q hq => (mp p (y1 ▸ hp) q (y1 ▸ hq)).trans (mp' p (y1 ▸ hp) q (y1 ▸ hq)).symm, fun q hq => (vl q (y1 ▸ hq)).trans (vl' q (y1 ▸ hq)).symm⟩
  have pts {D L : Set 𝔐.N} {r o : 𝔐.N} (r0 : IsSeq r) (r1 : len r = 1 + 1) (r2 : ent r 0 = o) (r3 : ent r 1 = o) (ho : o ∈ Pw D L) : Pts D L (1 + 1) r := ⟨r0, r1, fun i hi => by
    rcases lt_two hi with rfl | rfl
    exacts [r2.symm ▸ ho, r3.symm ▸ ho]⟩
  have plc {y r o : 𝔐.N} (y1 : len y = 1 + 1) (y3 : ent y 1 = o) (r1 : len r = 1 + 1) (r2 : ent r 0 = o) (r3 : ent r 1 = o) : Plc y r σ := ⟨s0, s1.trans r1.symm, fun i hi => by
    rcases lt_two (r1 ▸ hi) with rfl | rfl
    · rw [s2, y1, y3, r2]; exact ⟨one_two.2, rfl⟩
    · rw [s3, y1, y3, r3]; exact ⟨one_two.2, rfl⟩⟩
  have hr := pts r0 r1 r2 r3 ho
  obtain ⟨u, hu⟩ := typB_ex l hB hr
  refine ⟨r, r', u, hr, pts r0' r1' r2' r3' ho', hu, typB_two l l' hB hB' hy hy' d d' (plc y1 y3 r1 r2 r3) (plc y1' y3' r1' r2' r3') hu, ?_⟩
  rw [r3, ← y3]; exact (vl 1 one_two.2).mpr rfl

/-! ### What common lists show -/

/-- For each set Θ, one list for two points serves both worlds. -/
def Com2 (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' : 𝔐.N) : Prop := ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B (1 + 1) Θ T ∧ Srv D' L' B' (1 + 1) Θ T
theorem Com2.symm (h : Com2 D L B D' L' B') : Com2 D' L' B' D L B := fun Θ hΘ => (h Θ hΘ).imp fun _ => And.symm

/-- If one list serves both worlds for the types {t, u}, t occurs only in the first world, and u in both, then no tuple of type t is below the least tuple of type u in the first world. -/
theorem two_types (W : Wld D L B) (W' : Wld D' L' B') {m t v r r₁ r' : 𝔐.N} (C : ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B m Θ T ∧ Srv D' L' B' m Θ T) (hr : Pts D L m r) (ht : TypB D L B r t) (no : ∀ q, Pts D' L' m q → ¬ TypB D' L' B' q t)
    (hr₁ : Pts D L m r₁) (hv : TypB D L B r₁ v) (hr' : Pts D' L' m r') (hv' : TypB D' L' B' r' v) (le : ∀ s, LeaT D L B m v s → Abv L m r s) : False := by
  have l := W.wo.toLin; have l' := W'.wo.toLin
  obtain ⟨T, ⟨-, S2, -⟩, -, S2', -⟩ := C {x | x = t ∨ x = v} (set0 (by bdd))
  obtain ⟨s', hs'⟩ := leaT_ex l' W'.nam W'.lea hr' hv'
  obtain ⟨a, ha, k⟩ := (S2' s').mp ⟨⟨hs'.1.1, v, .inr rfl, hs'.1.2⟩, fun q hq ⟨x, hx, tq⟩ q1 => by
    rcases hx with rfl | rfl
    · exact absurd tq (no q hq)
    · exact abv_anti l' hq hs'.1.1 q1 (hs'.2 q hq tq)⟩
  have e := typB_uniq l' k.1.2 hs'.1.2
  obtain ⟨s, hs⟩ := leaT_ex l W.nam W.lea hr₁ hv
  have M := (S2 s).mpr ⟨a, ha, e.symm ▸ hs⟩
  have q := M.2 r hr ⟨t, .inl rfl, ht⟩ (le s hs)
  have := typB_uniq l ht (q ▸ hs.1.2)
  exact no r' hr' (this ▸ hv')

/-- **Common lists for two points show the terms of β.** -/
theorem terms_of_lists (W : Wld D L B) (W' : Wld D' L' B') (b0 : len B ≠ 0) (b0' : len B' ≠ 0) {c c' : 𝔐.N} (hc : Gp D L B 0 c) (hc' : Gp D' L' B' 0 c') (C : Com2 D L B D' L' B') : SamT B B' := by
  have l := W.wo.toLin; have l' := W'.wo.toLin
  obtain ⟨r, r1, r2, r3⟩ := pair_pts W.nam (pw_nil (D := D) (L := L))
  obtain ⟨t, ht⟩ := typB_ex l W.nam r1
  by_contra no
  obtain ⟨q, q', v, h1, h1', h2, h2', h3⟩ := top_typ l l' W.nam W'.nam b0 b0' hc hc'
  refine two_types W W' C r1 ht (fun p hp h => no (read l l' W.nam W'.nam r1 hp ht h r3).2.1) h1 h2 h1' h2' fun s hs i hi => ?_
  rcases lt_two hi with rfl | rfl
  · rw [r2]; exact lexS_nil len_zero
  · rw [r3]; exact (val_iff l W.nam (hs.1.1.2.2 1 hi)).mp ((typ_val h1 hs.1.1 h2 hs.1.2 hi).mp h3)

/-- **Common lists for two points show the sizes of the gaps below the terms of β.** -/
theorem gap_of_lists (W : Wld D L B) (W' : Wld D' L' B') (T : SamT B B') (C : Com2 D L B D' L' B') {i g : 𝔐.N} (hi : i < len B) (h : Many D L B (i + 1) g) : Many D' L' B' (i + 1) g := by
  have l := W.wo.toLin; have l' := W'.wo.toLin
  have hB := W.nam; have hB' := W'.nam
  have hi' := T.1 ▸ hi
  obtain ⟨p, hp⟩ := h
  -- t: the type of (p, β); v: the type of (ω^b, β), b the term above the gap
  obtain ⟨r, r1, r2, r3⟩ := pair_pts hB (hp.pw l)
  obtain ⟨t, ht⟩ := typB_ex l hB r1
  obtain ⟨o, ho, o1, o2⟩ := one_pw (L := L) (hB.2.1 i hi)
  obtain ⟨o', ho', o1', o2'⟩ := one_pw (L := L') (hB'.2.1 i hi')
  obtain ⟨q, q1, q2, q3⟩ := pair_pts hB ho
  obtain ⟨q', q1', q2', q3'⟩ := pair_pts hB' ho'
  obtain ⟨v, hv⟩ := typB_ex l hB q1
  let R (x x' : 𝔐.N) : Prop := ∃ k, k < len B ∧ (x = ent B k ∧ x' = ent B' k)
  have P : PI L L' R := by
    rintro x x' z z' ⟨k, hk, rfl, rfl⟩ ⟨a, ha, rfl, rfl⟩
    exact ⟨(ter_lt l hB hk ha).trans ((and_congr_right fun _ => not_congr (T.2 k hk a ha)).trans (ter_lt l' hB' (T.1 ▸ hk) (T.1 ▸ ha)).symm), T.2 k hk a ha⟩
  have rB : SeqR R B B' := ⟨hB.1, hB'.1, T.1, fun k hk => ⟨k, hk, rfl, rfl⟩⟩
  have hv' := typ_ren2 l l' hB hB' (R := R) (by simp only [R]; bdd [Fn0.ent, Fn0.len]) P rB q1 q1' (fun k hk => by
    rcases lt_two hk with rfl | rfl
    · rw [q2, q2']; exact ⟨ho.1, ho'.1, o1.trans o1'.symm, fun k hk => by obtain rfl := lt_one (o1 ▸ hk); exact ⟨i, hi, o2, o2'⟩⟩
    · rw [q3, q3']; exact rB) hv
  by_contra no
  refine two_types W W' C r1 ht (fun z hz h => no ⟨_, (read l l' hB hB' r1 hz ht h r3).2.2 _ _ (r2.symm ▸ hp)⟩) q1 hv q1' hv' fun s hs a ha => ?_
  have s1 := (read l l hB hB q1 hs.1.1 hv hs.1.2 q3).1
  rcases lt_two ha with rfl | rfl
  · -- the first point of s is ω^b
    obtain ⟨P, ln⟩ := ex_PI l l q1 hs.1.1 hv hs.1.2
    have n1 : len (ent s 0) = 1 := by rw [← ln 0 ha, q2, o1]
    have e : ent (ent s 0) 0 = ent B i := (P _ _ _ _ ⟨0, ha, 0, by rw [q2, o1]; exact zero_lt_one', rfl, rfl⟩ ⟨1, one_two.2, i, q3.symm ▸ hi, rfl, rfl⟩).2.mp (by rw [q2, o2, q3]) |>.trans (by rw [s1])
    rw [r2]
    have low (k) (hk : k < len p) := ((hp.2.1 k (hp.1.2 ▸ hk)).cmp l hB hi)
    rintro ⟨k, k1, k2, k3, k4⟩
    rcases k4 with rfl | ⟨k4, k5⟩
    · have z := k3 0 (n1 ▸ zero_lt_one')
      rw [e] at z; exact (low 0 (lt_of_le_of_lt _root_.zero_le k1)).2.2 z.symm
    · obtain rfl := lt_one (n1 ▸ k4)
      rw [e] at k5
      exact absurd ((low 0 k1).2.1.mp k5) (not_le.mpr (lt_succ_self i))
  · rw [r3, s1]; exact fun k => (pw_lin l).irr _ hB (lexL.mpr k)

/-- **Common lists for two points show everything below the top gap.** -/
theorem low_of_lists (W : Wld D L B) (W' : Wld D' L' B') (T : SamT B B') (C : Com2 D L B D' L' B') : LowG D L B D' L' B' := fun _ hi _ => ⟨gap_of_lists W W' T C hi, gap_of_lists W' W T.symm C.symm (T.1 ▸ hi)⟩

/-- Two top gaps can be compared. -/
theorem top_total : (∀ g, Many D L B 0 g → Many D' L' B' 0 g) ∨ ∀ g, Many D' L' B' 0 g → Many D L B 0 g := by
  by_contra no
  push Not at no
  obtain ⟨⟨g, a, b⟩, h, c, d⟩ := no
  rcases le_total g h with q | q
  exacts [b (c.le q), d (a.le q)]

/-- **If the terms and the lower gaps agree, there is one list for both worlds**, for each Θ and every number of points. -/
theorem one_list_all (R : RebB 𝔐) (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (T : SamT B B') (low : LowG D L B D' L' B') (m : 𝔐.N) {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) : ∃ T, Srv D L B m Θ T ∧ Srv D' L' B' m Θ T := by
  have H := (reb_iff.mp R).1
  rcases top_total (D := D) (L := L) (B := B) (D' := D') (L' := L') (B' := B') with q | q
  · obtain ⟨S, h⟩ := R D' L' w' B' hB' m Θ hΘ
    exact ⟨S, srv_top H w w' hB hB' T low q h, h⟩
  · obtain ⟨S, h⟩ := R D L w B hB m Θ hΘ
    exact ⟨S, h, srv_top H w' w hB' hB T.symm (fun j hj g => (low j (T.1.symm ▸ hj) g).symm) q h⟩

/-- **When one list serves two worlds.** In a model in which the restriction theorem holds, for β, β′ ≠ 0 with nonempty top gaps: for each Θ and two points one list serves both worlds iff β and β′ have the same number of terms, the same terms are equal, and all gaps below the top gap have the same sizes. -/
theorem one_list_iff (R : RebB 𝔐) (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (b0 : len B ≠ 0) (b0' : len B' ≠ 0) (c : ∃ x, Gp D L B 0 x) (c' : ∃ x, Gp D' L' B' 0 x) : Com2 D L B D' L' B' ↔ SamT B B' ∧ LowG D L B D' L' B' := by
  have K := lea_iff.mpr (reb_iff.mp R).1
  have W : Wld D L B := ⟨w, hB, K D L w B hB⟩
  have W' : Wld D' L' B' := ⟨w', hB', K D' L' w' B' hB'⟩
  obtain ⟨x, hx⟩ := c; obtain ⟨x', hx'⟩ := c'
  refine ⟨fun C => ?_, fun h Θ hΘ => one_list_all R w w' hB hB' h.1 h.2 (1 + 1) hΘ⟩
  have T := terms_of_lists W W' b0 b0' hx hx' C
  exact ⟨T, low_of_lists W W' T C⟩
end
end LogicUnity.CrossRepo.WeakBase.Onl
