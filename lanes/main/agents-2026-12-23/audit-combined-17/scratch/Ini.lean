import LogicUnity.CrossRepo.RoadWeakBaseRefDep
/-! `srv_ini` without the hypothesis on least copies: the place-by-place minimum of two copies is a copy. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- w is the smaller one of u and v. -/
def Mn (L : Set 𝔐.N) (u v w : 𝔐.N) : Prop := (Less L v u ∧ w = v) ∨ (¬ Less L v u ∧ w = u)
theorem mn_ex (L : Set 𝔐.N) (u v : 𝔐.N) : ∃ w, Mn L u v w := by
  by_cases h : Less L v u
  exacts [⟨v, .inl ⟨h, rfl⟩⟩, ⟨u, .inr ⟨h, rfl⟩⟩]
theorem mn_fn {L : Set 𝔐.N} {u v w w' : 𝔐.N} (h : Mn L u v w) (h' : Mn L u v w') : w = w' := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h' with ⟨b, rfl⟩ | ⟨b, rfl⟩
  exacts [rfl, absurd a b, absurd b a, rfl]
section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l
theorem mn_lt {u v w x : 𝔐.N} (hu : u ∈ D) (hv : v ∈ D) (hx : x ∈ D) (h : Mn L u v w) : Less L x w ↔ Less L x u ∧ Less L x v := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨fun h => ⟨l.tr _ _ _ hx hv hu h a, h⟩, fun h => h.2⟩
  · exact ⟨fun h => ⟨h, lt_le l hx hu hv h a⟩, fun h => h.1⟩
theorem mn_le {u v w : 𝔐.N} (hu : u ∈ D) (hv : v ∈ D) (h : Mn L u v w) : ¬ Less L u w ∧ ¬ Less L v w :=
  ⟨fun c => l.irr _ hu ((mn_lt l hu hv hu h).mp c).1, fun c => l.irr _ hv ((mn_lt l hu hv hv h).mp c).2⟩
theorem mn_D {u v w : 𝔐.N} (hu : u ∈ D) (hv : v ∈ D) (h : Mn L u v w) : w ∈ D := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [hv, hu]
theorem mn_mono {u v w u' v' w' : 𝔐.N} (hu : u ∈ D) (hv : v ∈ D) (hu' : u' ∈ D) (hv' : v' ∈ D) (h : Mn L u v w) (h' : Mn L u' v' w') (a : Less L u u') (b : Less L v v') : Less L w w' := by
  have k := mn_le l hu hv h
  have hw := mn_D l hu hv h
  exact (mn_lt l hu' hv' hw h').mpr ⟨le_lt l hw hu hu' k.1 a, le_lt l hw hv hv' k.2 b⟩

omit l in
theorem tail_uniq {s k d d' : 𝔐.N} (h : TailR s k d) (h' : TailR s k d') : d = d' :=
  have e : len d = len d' := add_left_cancel (h.2.1.trans h'.2.1.symm)
  seq_ext h.1 h'.1 e fun i hi => (h.2.2 i hi).trans (h'.2.2 i (e ▸ hi)).symm

/-- **The place-by-place minimum of a closed tuple and a copy of it is a copy.** -/
theorem cop_min {B y c : 𝔐.N} (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (F : CopF D L B y c) :
    ∃ z, CopF D L B y z ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → Mn L (ent (ent y p) i) (ent (ent c p) i) (ent (ent z p) i) := by
  have hL := l.graph
  have o := pw_lin l
  have hMn : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Mn L (v 0) (v 1) (v 2) := by unfold Mn; bdd [Fn0.less hL]
  obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun p x => IsSeq x ∧ (len x = len (ent y p) ∧ ∀ i, i < len (ent y p) → Mn L (ent (ent y p) i) (ent (ent c p) i) (ent x i))) (by bdd [hMn.app3, Fn0.isSeq, Fn0.len, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨x, x1, x2, x3⟩ := exists_seq (R := fun i w => Mn L (ent (ent y p) i) (ent (ent c p) i) w) (by bdd [hMn.app3, Fn0.ent]) (len (ent y p)) fun i _ => mn_ex L _ _
    exact ⟨x, x1, x2, x3⟩
  have P := F.PI l hy.tup
  have yD {p : 𝔐.N} (hp : p < len y) := hy.tup.dom p hp
  have yd {p i : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) := (yD hp).2.1 i hi
  have cd {p i : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) := (F.dom p hp).2.2 i hi
  have cD {p : 𝔐.N} (hp : p < len y) : ent c p ∈ Pw D L := PI.pw P (F.rel hy.tup hp) (yD hp) fun i hi => cd hp ((F.dom p hp).2.1 ▸ hi)
  have cl {p : 𝔐.N} (hp : p < len y) : len (ent c p) = len (ent y p) := (F.dom p hp).2.1
  have zl {p : 𝔐.N} (hp : p < len y) : len (ent z p) = len (ent y p) := (z3 p hp).2.1
  have zd {p i : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) : ent (ent z p) i ∈ D := mn_D l (yd hp hi) (cd hp hi) ((z3 p hp).2.2 i hi)
  have ex (p : 𝔐.N) (hp : p < len y) (i : 𝔐.N) (hi : i < len (ent y p)) (q : 𝔐.N) (hq : q < len y) (j : 𝔐.N) (hj : j < len (ent y q)) :
      Less L (ent (ent y p) i) (ent (ent y q) j) ↔ Less L (ent (ent z p) i) (ent (ent z q) j) := by
    have M := (z3 p hp).2.2 i hi; have M' := (z3 q hq).2.2 j hj
    have e1 := F.exp p hp i hi q hq j hj; have e2 := F.exp q hq j hj p hp i hi
    refine ⟨fun a => mn_mono l (yd hp hi) (cd hp hi) (yd hq hj) (cd hq hj) M M' a (e1.mp a), fun a => ?_⟩
    rcases l.tot _ _ (yd hp hi) (yd hq hj) with q' | q' | q'
    · exact q'
    · have : ent (ent c p) i = ent (ent c q) j := (P _ _ _ _ ⟨p, hp, i, hi, rfl, rfl⟩ ⟨q, hq, j, hj, rfl, rfl⟩).2.mp q'
      rw [q', this] at M
      rw [mn_fn M M'] at a; exact absurd a (l.irr _ (zd hq hj))
    · exact absurd a (l.asymm (zd hq hj) (zd hp hi) (mn_mono l (yd hq hj) (cd hq hj) (yd hp hi) (cd hp hi) M' M q' (e2.mp q')))
  have Q : PI L L (ExpR y z) := by
    rintro _ _ _ _ ⟨p, hp, i, hi, rfl, rfl⟩ ⟨q, hq, j, hj, rfl, rfl⟩
    have e1 := ex p hp i hi q hq j hj; have e2 := ex q hq j hj p hp i hi
    refine ⟨e1, fun e => ?_, fun e => ?_⟩
    · rcases l.tot _ _ (zd hp hi) (zd hq hj) with x | x | x
      exacts [absurd (e1.mpr x) (e ▸ l.irr _ (yd hp hi)), x, absurd (e2.mpr x) (e ▸ l.irr _ (yd hp hi))]
    · rcases l.tot _ _ (yd hp hi) (yd hq hj) with x | x | x
      exacts [absurd (e1.mp x) (e ▸ l.irr _ (zd hp hi)), x, absurd (e2.mp x) (e ▸ l.irr _ (zd hp hi))]
  have rz {p : 𝔐.N} (hp : p < len y) : SeqR (ExpR y z) (ent y p) (ent z p) := ⟨(yD hp).1, (z3 p hp).1, (zl hp).symm, fun i hi => ⟨p, hp, i, hi, rfl, rfl⟩⟩
  have zD {p : 𝔐.N} (hp : p < len y) : ent z p ∈ Pw D L := PI.pw Q (rz hp) (yD hp) fun i hi => zd hp (zl hp ▸ hi)
  -- a point that is not below B: the agreement is the same for all three, and the part after it is a point of y
  have ag {q : 𝔐.N} (hq : q < len y) (n : ¬ LexS L (ent y q) B) : ∃ h r, r < len y ∧ (Agr L B (ent y q) 0 h ∧ Agr L B (ent z q) 0 h) ∧ (TailR (ent y q) h (ent y r) ∧ TailR (ent z q) h (ent z r)) := by
    obtain ⟨x, hx, ax⟩ := (val_iff l hB (yD hq)).mpr n
    obtain ⟨r, hr, rfl⟩ := hy.pre x hx q hq ax
    obtain ⟨h, k, t⟩ := (add_agr l hB (yD hq) hx.1).mp ax
    obtain ⟨h', k', t'⟩ := (add_agr l hB (cD hq) (cD hr).1).mp ((F.map r hr q hq).mp ax)
    obtain rfl : h' = h := add_right_cancel (b := len (ent y r)) (by rw [t.2.1, ← cl hr, t'.2.1, cl hq])
    refine ⟨h', r, hr, ⟨k, k.1, zl hq ▸ k.2.1, fun i hi => ?_, ?_⟩, t, (z3 r hr).1, by rw [zl hr, zl hq]; exact t.2.1, fun i hi => ?_⟩
    · have hl : 0 + i < len (ent y q) := (add_lt_add_right hi 0).trans_le k.2.1
      have M := (z3 q hq).2.2 _ hl
      rw [k.2.2.1 i hi, k'.2.2.1 i hi] at M
      rcases M with M | M
      exacts [M.2, M.2]
    · refine (em (h' = len B)).imp id fun ne => ?_
      obtain ⟨a1, a2, a3⟩ := k.2.2.2.resolve_left ne; obtain ⟨-, -, a3'⟩ := k'.2.2.2.resolve_left ne
      exact ⟨a1, zl hq ▸ a2, (mn_lt l (yd hq a2) (cd hq a2) (hB.2.1 _ a1) ((z3 q hq).2.2 _ a2)).mpr ⟨a3, a3'⟩⟩
    · have hi := zl hr ▸ hi
      have hl : h' + i < len (ent y q) := t.2.1 ▸ add_lt_add_right hi h'
      have M := (z3 r hr).2.2 i hi
      rw [t.2.2 i hi, t'.2.2 i (cl hr ▸ hi)] at M
      exact mn_fn M ((z3 q hq).2.2 _ hl)
  have vl (q : 𝔐.N) (hq : q < len y) : LexS L (ent y q) B ↔ LexS L (ent z q) B := by
    refine ⟨fun h => lexL.mp (le_lt o (zD hq) (yD hq) hB (fun k => lex_le (zl hq).symm (fun i hi => (mn_le l (yd hq (zl hq ▸ hi)) (cd hq (zl hq ▸ hi)) ((z3 q hq).2.2 i (zl hq ▸ hi))).1) (lexL.mp k)) (lexL.mpr h)), fun h => ?_⟩
    by_contra n
    obtain ⟨k, -, -, ⟨-, a⟩, -⟩ := ag hq n
    exact (not_lt_agr l hB (zD hq)).mpr ⟨k, a⟩ h
  refine ⟨z, ⟨⟨z1, z2⟩, fun p hp => ⟨(z3 p hp).1, zl hp, fun i hi => zd hp hi⟩, ex, fun p hp q hq => ⟨fun a => ?_, fun a => ?_⟩, vl⟩, fun p hp => (z3 p hp).2.2⟩
  · obtain ⟨h, r, hr, ⟨k, k'⟩, t, t'⟩ := ag hq ((val_iff l hB (yD hq)).mp ⟨_, yD hp, a⟩)
    obtain ⟨h1, k1, t1⟩ := (add_agr l hB (yD hq) (yD hp).1).mp a
    obtain rfl := agr_uniq l hB k1 k
    obtain rfl := (hy.tup.eq_iff o hp hr).mp (tail_uniq t1 t)
    exact (add_agr l hB (zD hq) (zD hp).1).mpr ⟨_, k', t'⟩
  · obtain ⟨h, r, hr, ⟨k, k'⟩, t, t'⟩ := ag hq fun x => (val_iff l hB (zD hq)).mp ⟨_, zD hp, a⟩ ((vl q hq).mp x)
    obtain ⟨h1, k1, t1⟩ := (add_agr l hB (zD hq) (zD hp).1).mp a
    obtain rfl := agr_uniq l hB k1 k'
    have e := Q.symm.eq (rz hp).symm (rz hr).symm (tail_uniq t1 t')
    rw [e]
    exact (add_agr l hB (yD hq) (yD hr).1).mpr ⟨_, k, t⟩
end

/-- **A tuple that is least of its type over an initial segment is least over the whole order.** No BΣ⁰₂, no least copies. -/
theorem lea_ini {D D' L : Set 𝔐.N} (l : Lin D L) (hD' : D' ∈ 𝔐.sets) (sub : ∀ x, x ∈ D' → x ∈ D) (ini : ∀ x y, x ∈ D → y ∈ D' → Less L x y → x ∈ D') {B : 𝔐.N} (hB : B ∈ Pw D' L)
    {m t ρ : 𝔐.N} (h : LeaT D' L B m t ρ) : LeaT D L B m t ρ := by
  have hB' := pw_sub sub hB
  have hρ := h.1.1
  have hρ' := pts_sub sub hρ
  have tρ := (typB_sub l hD' sub hB hρ).mp h.1.2
  refine ⟨⟨hρ', tρ⟩, fun s hs ts => ?_⟩
  obtain ⟨y, y1, y0, y2, y3, y4, y5⟩ := id tρ; obtain ⟨c, c1, -, c2, -, -, c5⟩ := ts
  have hy := y1.1.1
  have F := ((dat_iff y2 c1.1.1.tup).mp c2).form l hB' hy
  obtain ⟨z, G, M⟩ := cop_min l hB' hy F
  have K := G.cop l hy.tup hB'
  have hz := copB_closed l hB' hy K
  have ez : len z = len y := K.tup.len
  have pl (i : 𝔐.N) (hi : i < m) := y5 i (hρ.2.1.symm ▸ hi)
  have pl' (i : 𝔐.N) (hi : i < m) := c5 i (hs.2.1.symm ▸ hi)
  obtain ⟨r, r1, r2, r3⟩ := seq_fn (g := fun i => ent z (ent (snd t) i)) (by bdd [Fn0.ent]) m
  have hr (i : 𝔐.N) (hi : i < m) : ent r i ∈ Pw D' L ∧ (¬ LexS L (ent ρ i) (ent r i) ∧ ¬ LexS L (ent s i) (ent r i)) := by
    obtain ⟨p1, p2⟩ := pl i hi; obtain ⟨-, p2'⟩ := pl' i hi
    have hzp := hz.tup.dom _ (ez.symm ▸ p1)
    have e1 : len (ent z (ent (snd t) i)) = len (ent y (ent (snd t) i)) := (G.dom _ p1).2.1
    have e2 : len (ent c (ent (snd t) i)) = len (ent y (ent (snd t) i)) := (F.dom _ p1).2.1
    rw [r3 i hi]
    have hyp := hy.tup.dom _ p1
    refine ⟨pw_back hzp fun j hj => ?_, ?_, ?_⟩
    · have hj := e1 ▸ hj
      have yj : ent (ent y (ent (snd t) i)) j ∈ D' := by rw [p2] at hj ⊢; exact (hρ.2.2 i hi).2.1 j hj
      have cj := (F.dom _ p1).2.2 j hj
      rcases M _ p1 j hj with ⟨a, e⟩ | ⟨-, e⟩
      · rw [e]; exact ini _ _ cj yj a
      · rw [e]; exact yj
    · rw [← p2]
      exact lex_le e1.symm fun j hj => (mn_le l (hyp.2.1 j (e1 ▸ hj)) ((F.dom _ p1).2.2 j (e1 ▸ hj)) (M _ p1 j (e1 ▸ hj))).1
    · rw [← p2']
      exact lex_le (e2.trans e1.symm) fun j hj => (mn_le l (hyp.2.1 j (e1 ▸ hj)) ((F.dom _ p1).2.2 j (e1 ▸ hj)) (M _ p1 j (e1 ▸ hj))).2
  have pr : Pts D' L m r := ⟨r1, r2, fun i hi => (hr i hi).1⟩
  have tr : TypB D L B r t := by
    refine typB_inv l hB' hy hz y2 ((dat_iff y2 hz.tup).mpr K) ⟨y3, y4, y5⟩ ⟨y3, y4.trans (hρ.2.1.trans r2.symm), fun i hi => ?_⟩ tρ
    have hi := r2 ▸ hi
    exact ⟨ez.symm ▸ (pl i hi).1, (r3 i hi).symm⟩
  exact abv_tr l hρ' (pts_sub sub pr) hs (h.2 r pr ((typB_sub l hD' sub hB pr).mpr tr)) fun i hi => (hr i hi).2.2

/-- **`srv_ini` without the hypothesis on least copies.** -/
theorem srv_ini' {D D' L : Set 𝔐.N} (w : WO D L) (hD' : D' ∈ 𝔐.sets) (sub : ∀ x, x ∈ D' → x ∈ D) (ini : ∀ x y, x ∈ D → y ∈ D' → Less L x y → x ∈ D') {B : 𝔐.N} (hB : B ∈ Pw D' L)
    {m T : 𝔐.N} {Θ : Set 𝔐.N} (S : Srv D L B m Θ T) : Srv D' L B m Θ T := by
  have l := w.toLin
  have l' := l.sub hD' sub
  have hB' := pw_sub sub hB
  have ty {s t : 𝔐.N} (hs : Pts D' L m s) : TypB D' L B s t ↔ TypB D L B s t := typB_sub l hD' sub hB hs
  have tyin {s : 𝔐.N} (hs : Pts D' L m s) : TypInB D' L B Θ s ↔ TypInB D L B Θ s := exists_congr fun _ => and_congr_right fun _ => ty hs
  have dn {r s : 𝔐.N} (hr : Pts D L m r) (hs : Pts D' L m s) (a : Abv L m r s) : Pts D' L m r := by
    refine ⟨hr.1, hr.2.1, fun i hi => pw_back (hr.2.2 i hi) fun k hk => ?_⟩
    have pr := hr.2.2 i hi; have ps := hs.2.2 i hi
    have r0 := _root_.zero_le.trans_lt hk
    have s0 : 0 < len (ent s i) := pos_iff_ne_zero.mpr fun e => a i hi ⟨0, r0, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inl e.symm⟩
    have h0 : ¬ Less L (ent (ent s i) 0) (ent (ent r i) 0) := fun q => a i hi ⟨0, r0, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inr ⟨s0, q⟩⟩
    have hk0 := pw_le l pr hk _root_.zero_le
    have e0 := ps.2.1 0 s0
    have d0 := pr.2.1 0 r0; have dk := pr.2.1 k hk
    rcases l.tot _ _ dk (sub _ e0) with q | q | q
    · exact ini _ _ dk e0 q
    · exact q ▸ e0
    · exact absurd (lt_le l (sub _ e0) dk d0 q hk0) h0
  have lb {t ρ : 𝔐.N} (hρ : Pts D' L m ρ) (h : LeaT D L B m t ρ) : LeaT D' L B m t ρ := ⟨⟨hρ, (ty hρ).mpr h.1.2⟩, fun s hs k => h.2 s (pts_sub sub hs) ((ty hs).mp k)⟩
  obtain ⟨S1, S2, S3⟩ := S
  refine ⟨S1, fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, fun s hs k => ?_⟩
  · have hρ := h.1.1
    obtain ⟨a, ha, k⟩ := (S2 ρ).mp ⟨⟨pts_sub sub hρ, (tyin hρ).mp h.1.2⟩, fun s hs k q => by
      have hs' := dn hs hρ q
      exact h.2 s hs' ((tyin hs').mpr k) q⟩
    exact ⟨a, ha, lb hρ k⟩
  · have M := (S2 ρ).mpr ⟨a, ha, lea_ini l hD' sub ini hB h⟩
    exact ⟨⟨h.1.1, (tyin h.1.1).mpr M.1.2⟩, fun s hs k q => M.2 s (pts_sub sub hs) ((tyin hs).mp k) q⟩
  · obtain ⟨a, ha, ρ, k1, k2⟩ := S3 s (pts_sub sub hs) ((tyin hs).mp k)
    exact ⟨a, ha, ρ, lb (dn k1.1.1 hs k2) k1, k2⟩
#print axioms lea_ini
#print axioms srv_ini'
end LogicUnity.CrossRepo.WeakBase.Ref
