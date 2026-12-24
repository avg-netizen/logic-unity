import LogicUnity.CrossRepo.RoadWeakBaseRefPad

/-!
# WEAK BASE: ξ ↦ β + ξ, all β, a fixed number m of points: the lower bounds

`RebM 𝔐 m`: the restriction theorem for ξ ↦ β + ξ, for all well-orders and all β, and for the one number m of points.

* **`woq_of_two`**: for 1 < m, `RebM 𝔐 m` gives WO(ω^(ω²)). The world is ω·n, β is the sum of the ω^(ω·u), u < n, and the points are β and the filled name of a term of the descending sequence.
* **`bnd_of_two`**: for 1 < m, `RebM 𝔐 m` gives BΣ⁰₂. The world has 2a blocks, one point b_i or a list of stages; the points are β, the sum of the ω^(b_i), and the sum of one ω^e from each block between them. In the least pair all e are the first elements of their blocks.
* **`woo_of_reb`**: for m ≠ 0, the case β = 0 over the world ω gives WO(ω^ω).

In all three m is any number of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- **The restriction theorem for ξ ↦ β + ξ and m points**: every well-order, every β. -/
def RebM (m : 𝔐.N) : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → RebAt D L B m
theorem rebB_iff : RebB 𝔐 ↔ ∀ m, RebM 𝔐 m := ⟨fun h m D L w B hB => h D L w B hB m, fun h D L w B hB m => h m D L w B hB⟩

/-- A descending sequence of names: a later term is below an earlier one. -/
theorem desc {D L : Set 𝔐.N} (l : Lin D L) {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (gd : ∀ n, g n ∈ Pw D L) (gs : ∀ n, LexS L (g (n + 1)) (g n)) : ∀ j i, i < j → LexS L (g j) (g i) := by
  have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS L (w 0) (w 1) := Fn0.lexS l.graph (.var 0) (.var 1)
  refine indF (P := fun j => ∀ i, i < j → LexS L (g j) (g i)) (by rdd [hl.ap2, hg.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
  rcases (lt_succ _ _).mp hi with q | rfl
  · exact lexL.mp ((pw_lin l).tr _ _ _ (gd _) (gd _) (gd _) (lexL.mpr (gs j)) (lexL.mpr (ih i q)))
  · exact gs i

/-- The first places of a descending sequence below ω^(ω²) have a bound. -/
theorem fst_bd {g : 𝔐.N → 𝔐.N} (gd : ∀ n, g n ∈ Pw (E2 𝔐) (L2 𝔐)) (gm : ∀ j i, i < j → LexS (L2 𝔐) (g j) (g i)) : ∃ n, ∀ k i, i < len (g k) → fst (ent (g k) i) < n := by
  refine ⟨fst (ent (g 0) 0) + 1, fun n i hi => ?_⟩
  have p : 0 < len (g n) := _root_.zero_le.trans_lt hi
  refine (lt_succ_le _ _).mpr ((fst_anti (gd n) hi _root_.zero_le).trans ?_)
  rcases (_root_.zero_le (a := n)).eq_or_lt with rfl | n0
  · exact le_rfl
  · obtain ⟨k, k1, k2, k3, k4⟩ := gm n 0 n0
    rcases (_root_.zero_le (a := k)).eq_or_lt with rfl | k0
    · rcases k4 with e | ⟨-, e⟩
      · exact absurd p (e ▸ RCA0.irrefl _)
      · rcases l2.mp e with e | e
        exacts [e.le, e.1.le]
    · rw [k3 0 k0]

/-- The tuple (B, q, …, q) of m points. -/
theorem pair_ex {D L : Set 𝔐.N} {m B q : 𝔐.N} (hB : B ∈ Pw D L) (hq : q ∈ Pw D L) : ∃ s, Pts D L m s ∧ ∀ i, i < m → (i = 0 → ent s i = B) ∧ (¬ i = 0 → ent s i = q) := by
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i x => (i = 0 → x = B) ∧ (¬ i = 0 → x = q)) (by bdd) m fun i _ => by
    by_cases e : i = 0
    · exact ⟨B, fun _ => rfl, fun h => absurd e h⟩
    · exact ⟨q, fun h => absurd h e, fun _ => rfl⟩
  refine ⟨s, ⟨s1, s2, fun i hi => ?_⟩, s3⟩
  by_cases e : i = 0
  · rw [(s3 i hi).1 e]; exact hB
  · rw [(s3 i hi).2 e]; exact hq

/-! ### WO(ω^(ω²)) from two points -/

/-- **For m > 1 points the restriction theorem for ξ ↦ β + ξ gives WO(ω^(ω²)).** -/
theorem woq_of_two {m : 𝔐.N} (hm : 1 < m) (R : RebM 𝔐 m) : WOq 𝔐 := by
  have o := e2_lin (𝔐 := 𝔐)
  refine ⟨pw_lin o, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have fm := desc o hf fd fun n => lexL.mp (fs n)
  obtain ⟨n, hn⟩ := fst_bd fd fm
  -- the world ω·n
  let D : Set 𝔐.N := {x | x = pair (fst x) (snd x) ∧ fst x < n}
  have hD : D ∈ 𝔐.sets := set0 (by bdd [Fn0.fst, Fn0.snd])
  have sub (x : 𝔐.N) (h : x ∈ D) : x ∈ E2 𝔐 := by rw [h.1]; exact e2_pair _ _
  have w : WO D (L2 𝔐) := e2_wo.sub hD sub
  have l := w.toLin
  have toD {q : 𝔐.N} (hq : q ∈ Pw (E2 𝔐) (L2 𝔐)) (b : ∀ i, i < len q → fst (ent q i) < n) : q ∈ Pw D (L2 𝔐) := ⟨hq.1, fun i hi => ⟨e2 (hq.2.1 i hi), b i hi⟩, hq.2.2⟩
  have ofD {q : 𝔐.N} (hq : q ∈ Pw D (L2 𝔐)) : q ∈ Pw (E2 𝔐) (L2 𝔐) := ⟨hq.1, fun i hi => sub _ (hq.2.1 i hi), hq.2.2⟩
  -- the number β
  obtain ⟨B, B1, B2, B3⟩ := exists_seq (R := fun k x => ∃ u, u < n ∧ (k + u + 1 = n ∧ x = pair u 0)) (by bdd) n fun k hk => by
    obtain ⟨u, hu⟩ := (lt_iff _ _).mp hk
    exact ⟨_, u, by rw [hu]; exact (lt_succ_le _ _).mpr le_add_self, hu.symm, rfl⟩
  have hB : B ∈ Pw D (L2 𝔐) := by
    refine ⟨B1, fun i hi => ?_, fun i hi j hj z => ?_⟩
    · obtain ⟨u, hu, -, e⟩ := B3 i (B2 ▸ hi); rw [e]; exact ⟨by rw [fst_pair, snd_pair], by rwa [fst_pair]⟩
    · obtain ⟨u, hu, e1, e⟩ := B3 i (B2 ▸ hi)
      obtain ⟨u', hu', e1', e'⟩ := B3 j (hj.trans (B2 ▸ hi))
      rw [e, e', l2_pair] at z
      have z := z.resolve_right fun h => RCA0.irrefl _ h.2
      have := add_lt_add_left (add_lt_add hj z) 1
      rw [e1, e1'] at this; exact RCA0.irrefl _ this
  have Bat {u : 𝔐.N} (hu : u < n) : ∃ k, k < len B ∧ ent B k = pair u 0 := by
    obtain ⟨k, hk⟩ := (lt_iff _ _).mp hu
    have kn : k < n := by rw [hk]; exact (lt_succ_le _ _).mpr le_add_self
    obtain ⟨c, -, e1, e⟩ := B3 k kn
    obtain rfl : c = u := add_left_cancel (a := k) (succ_inj _ _ (e1.trans (hk.trans (by ring))))
    exact ⟨k, B2.symm ▸ kn, e⟩
  -- the filled names and the tuples
  have m0 : (0 : 𝔐.N) < m := zero_lt_one'.trans hm
  have one : ¬ (1 : 𝔐.N) = 0 := zero_lt_one'.ne'
  obtain ⟨z, hz, zs⟩ := fn_ch (R := fun n y => Fil (f.val n) y) (by rdd [(fil_sig (𝔐 := 𝔐)).ap2, hf.app1]) fun n => fil_ex _
  have qD (k : 𝔐.N) : snd (z k) ∈ Pw D (L2 𝔐) := toD ((zs k).pw (fd k)) ((zs k).fst_lt (fd k) (hn k))
  have qm {i j : 𝔐.N} (q : i < j) : LexS (L2 𝔐) (snd (z j)) (snd (z i)) := fil_lt (fd i) (fd j) (zs i) (zs j) (fm j i q)
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pts D (L2 𝔐) m (v 0) := by
    have hW := (pw_lin l).dom
    unfold Pts; bdd [Fn0.memF hW, Fn0.isSeq, Fn0.len, Fn0.ent]
  obtain ⟨κ, hκ, ks⟩ := fn_ch (R := fun k s => Pts D (L2 𝔐) m s ∧ ∀ i, i < m → (i = 0 → ent s i = B) ∧ (¬ i = 0 → ent s i = snd (z k))) (by rdd [hP.ap1, hz.app1]) fun k => pair_ex hB (qD k)
  have κ0 (k : 𝔐.N) : ent (κ k) 0 = B := ((ks k).2 0 m0).1 rfl
  have κ1 (k : 𝔐.N) : ent (κ k) 1 = snd (z k) := ((ks k).2 1 hm).2 one
  obtain ⟨τ, hτ, τs⟩ := tauB_ex l hB m
  have ts (k : 𝔐.N) := τs (κ k) (ks k).1
  -- a tuple with the type of the tuple k is not below it at the place 1
  have low {k s : 𝔐.N} (hs : Pts D (L2 𝔐) m s) (h : TypB D (L2 𝔐) B s (τ (κ k))) : ¬ LexS (L2 𝔐) (ent s 1) (snd (z k)) := by
    obtain ⟨S, -, P, a, b⟩ := typ_rel l hB (ks k).1 hs (ts k) h
    have eB := b 0 m0 (κ0 k)
    have rB := a 0 m0
    rw [κ0, eB] at rB
    refine fil_least (fd k) (zs k) (hn k) P (fun u hu => ?_) (κ1 k ▸ a 1 hm) (ofD (hs.2.2 1 hm))
    obtain ⟨i, hi, e⟩ := Bat hu
    have := rB.2.2.2 i hi; rwa [e] at this
  have inj {i j : 𝔐.N} (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => low (ks j).1 (e ▸ ts j) (by rw [κ1]; exact qm q)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ fun _ _ => inj
  obtain ⟨T, T1, -, T3⟩ := R D (L2 𝔐) w B hB _ hΘ
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (ks _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have lo := low r1.1.1 (e ▸ r1.1.2)
  have hi := r2 1 hm
  rw [κ1] at hi
  have L := pw_lin l
  have q := lexL.mpr (qm (hhm _ _ xT))
  rcases L.tot _ _ (r1.1.1.2.2 1 hm) (qD (h x)) with c | c | c
  · exact lo (lexL.mp c)
  · exact hi (lexL.mp (c ▸ q))
  · exact hi (lexL.mp (L.tr _ _ _ (qD _) (qD _) (r1.1.1.2.2 1 hm) q c))

/-! ### BΣ⁰₂ from two points -/

/-- **For m > 1 points the restriction theorem for ξ ↦ β + ξ gives BΣ⁰₂.** The world is that of `bnd_of_lea`. -/
theorem bnd_of_two {m : 𝔐.N} (hm : 1 < m) (H : RebM 𝔐 m) : BPi1 𝔐 := by
  intro R hR a t
  -- the approximations for the odd numbers
  let R' (j y z : 𝔐.N) : Prop := ∀ i, i < j + 1 → j = i + i + 1 → R i y z
  have hR' : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R' (v 0) (v 1) (v 2) := by simp only [R']; bdd [hR.app3]
  obtain ⟨g, G⟩ := appr_ex hR'
  have t' (j : 𝔐.N) (hj : j < a + a) : ∃ y, ∀ z, R' j y z := by
    obtain ⟨i, -, rfl | rfl⟩ := parity j
    · exact ⟨0, fun z i' _ e => absurd e dbl_ne⟩
    · have hi : i < a := by
        by_contra c
        have := add_le_add (not_lt.mp c) (not_lt.mp c)
        exact RCA0.irrefl _ ((hj.trans_le this).trans (lt_succ_self _))
      obtain ⟨y, hy⟩ := t i hi
      exact ⟨y, fun z i' _ e => by obtain rfl := dbl_inj (succ_inj _ _ e); exact hy z⟩
  -- the well-order
  let D : Set 𝔐.N := {p | ApX (a + a) p ∧ ∀ i, i < fst p + 1 → fst p = i + i → snd p = 0}
  let L := relSet (ApL g)
  have hD : D ∈ 𝔐.sets := set0 (by unfold ApX; bdd [Fn0.fst, Fn0.snd])
  have w : WO D L := (ap_wo G t').sub hD fun x h => h.1
  have l := w.toLin
  have o := pw_lin l
  have ltf {x y : 𝔐.N} (h : fst x < fst y) : Less L x y := mem_relSet.mpr (.inl h)
  have fle {x y : 𝔐.N} (h : Less L x y) : fst x ≤ fst y := (mem_relSet.mp h).elim (fun h => h.le) fun h => h.1.le
  have even {x i : 𝔐.N} (hx : x ∈ D) (e : fst x = i + i) : x = pair (i + i) 0 := by
    have := hx.2 i (e ▸ (lt_succ_le _ _).mpr le_self_add) e
    rw [hx.1.1, e, this]
  have mD {j : 𝔐.N} (hj : j < a + a) : pair j 0 ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hj⟩, fun _ _ _ => snd_pair _ _⟩
  have mE {i u : 𝔐.N} (hi : i < a) : pair (i + i + 1) u ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact dbl_lt hi⟩, fun k _ e => by rw [fst_pair] at e; exact absurd e.symm dbl_ne⟩
  have hbd {i : 𝔐.N} (hi : i < a) : i + i < a + a := (lt_succ_self _).trans (dbl_lt hi)
  -- a list with one exponent from each block 2c + e, e = 0 or 1, the last block first
  have cp {k c k' c' : 𝔐.N} (h : k + c + 1 = a) (h' : k' + c' + 1 = a) (q : k' < k) : c < c' := by
    by_contra p
    have := add_lt_add_left (add_lt_add_of_lt_of_le q (not_lt.mp p)) 1
    rw [h, h'] at this; exact RCA0.irrefl _ this
  have pw {q e : 𝔐.N} (he : e = 0 ∨ e = 1) (q1 : IsSeq q) (q2 : len q = a) (q3 : ∀ k, k < a → ∃ c, c < a ∧ (k + c + 1 = a ∧ (ent q k ∈ D ∧ fst (ent q k) = c + c + e))) : q ∈ Pw D L := by
    refine ⟨q1, fun i hi => ?_, fun i hi j hj z => ?_⟩
    · obtain ⟨c, -, -, h, -⟩ := q3 i (q2 ▸ hi); exact h
    · obtain ⟨c, hc, e1, -, f⟩ := q3 i (q2 ▸ hi)
      obtain ⟨c', hc', e1', -, f'⟩ := q3 j (hj.trans (q2 ▸ hi))
      have := fle z
      rw [f, f'] at this
      have d := dbl_lt (cp e1 e1' hj)
      have : c' + c' ≤ c + c := (add_le_add_iff_right e).mp this
      exact absurd ((lt_succ_self _).trans d) (not_lt.mpr this)
  have at0 (k : 𝔐.N) (hk : k < a) : ∃ c, c < a ∧ k + c + 1 = a := by
    obtain ⟨c, hc⟩ := (lt_iff _ _).mp hk
    exact ⟨c, by rw [hc]; exact (lt_succ_le _ _).mpr le_add_self, hc.symm⟩
  have mk (e : 𝔐.N) (he : e = 0 ∨ e = 1) : ∃ q, q ∈ Pw D L ∧ len q = a ∧ ∀ k, k < a → ∃ c, c < a ∧ (k + c + 1 = a ∧ ent q k = pair (c + c + e) 0) := by
    obtain ⟨q, q1, q2, q3⟩ := exists_seq (R := fun k x => ∃ c, c < a ∧ (k + c + 1 = a ∧ x = pair (c + c + e) 0)) (by bdd) a fun k hk => by
      obtain ⟨c, h1, h2⟩ := at0 k hk; exact ⟨_, c, h1, h2, rfl⟩
    refine ⟨q, pw he q1 q2 fun k hk => ?_, q2, q3⟩
    obtain ⟨c, h1, h2, h3⟩ := q3 k hk
    refine ⟨c, h1, h2, ?_, by rw [h3, fst_pair]⟩
    rw [h3]
    rcases he with rfl | rfl
    · rw [_root_.add_zero]; exact mD (hbd h1)
    · exact mE h1
  obtain ⟨B, hB, B2, B3⟩ := mk 0 (.inl rfl)
  obtain ⟨q, hq, q2, q3⟩ := mk 1 (.inr rfl)
  have plc {i : 𝔐.N} (hi : i < a) : ∃ k, k < a ∧ k + i + 1 = a := by
    obtain ⟨k, hk⟩ := (lt_iff _ _).mp hi
    exact ⟨k, by rw [hk]; exact (lt_succ_le _ _).mpr le_add_self, by rw [hk]; ring⟩
  have uni {k c c' : 𝔐.N} (h : k + c + 1 = a) (h' : k + c' + 1 = a) : c = c' := add_left_cancel (succ_inj _ _ (h.trans h'.symm))
  have Bat {i : 𝔐.N} (hi : i < a) : ∃ k, k < len B ∧ ent B k = pair (i + i) 0 := by
    obtain ⟨k, h1, h2⟩ := plc hi
    obtain ⟨c, -, e1, e⟩ := B3 k h1
    obtain rfl := uni e1 h2
    exact ⟨k, B2.symm ▸ h1, by rw [e, _root_.add_zero]⟩
  -- the least tuple of the type of (β, q, …, q)
  have m0 : (0 : 𝔐.N) < m := zero_lt_one'.trans hm
  have one : ¬ (1 : 𝔐.N) = 0 := zero_lt_one'.ne'
  obtain ⟨s, hs, hs'⟩ := pair_ex (m := m) hB hq
  obtain ⟨t₀, ht⟩ := typB_ex l hB hs
  obtain ⟨T, T1, -, T3⟩ := H D L w B hB {t | t = t₀} (set0 (by bdd))
  obtain ⟨x, hx, ρ, ⟨⟨r1, r2⟩, r3⟩, -⟩ := T3 s hs ⟨_, rfl, ht⟩
  rw [show ent T x = t₀ from T1 x hx] at r2 r3
  obtain ⟨S, -, P, a1, a2⟩ := typ_rel l hB hs r1 ht r2
  have s0 := (hs' 0 m0).1 rfl
  have s1 := (hs' 1 hm).2 one
  have ρ0 := a2 0 m0 s0
  have rB := a1 0 m0
  rw [s0, ρ0] at rB
  have rq := a1 1 hm
  rw [s1] at rq
  obtain ⟨p, hp⟩ : ∃ p, p = ent ρ 1 := ⟨_, rfl⟩
  rw [← hp] at rq
  have pp : p ∈ Pw D L := hp ▸ r1.2.2 1 hm
  have p2 : len p = a := rq.2.2.1.symm.trans q2
  have rl {i : 𝔐.N} (hi : i < a) : S (pair (i + i) 0) (pair (i + i) 0) := by
    obtain ⟨k, hk, e⟩ := Bat hi
    have := rB.2.2.2 k hk; rwa [e] at this
  -- each exponent of p stays in its block
  have p3 (k : 𝔐.N) (hk : k < a) : ∃ c, c < a ∧ (k + c + 1 = a ∧ (ent p k ∈ D ∧ fst (ent p k) = c + c + 1)) := by
    obtain ⟨i, hi, e1, e⟩ := q3 k hk
    have hv := pp.2.1 k (p2.symm ▸ hk)
    have h := rq.2.2.2 k (q2.symm ▸ hk)
    rw [e] at h
    refine ⟨i, hi, e1, hv, ?_⟩
    have h1 := (P _ _ _ _ (rl hi) h).1.mp (ltf (by rw [fst_pair, fst_pair]; exact lt_succ_self _))
    have h2 : i + i < fst (ent p k) := by
      refine lt_of_le_of_ne (by have := fle h1; rwa [fst_pair] at this) fun e => ?_
      rw [even hv e.symm] at h1; exact l.irr _ (mD (hbd hi)) h1
    refine le_antisymm ((lt_succ_le _ _).mp ?_) ((succ_le _ _).mpr h2)
    rcases ((succ_le _ _).mpr hi).eq_or_lt with e | e
    · have := hv.1.2; rwa [← e, show i + 1 + (i + 1) = i + i + 1 + 1 by ring] at this
    · have h3 := (P _ _ _ _ h (rl e)).1.mp (ltf (by rw [fst_pair, fst_pair]; exact dbl_lt (lt_succ_self i)))
      have := fle h3
      rw [fst_pair] at this
      refine lt_of_le_of_ne (this.trans_eq (by ring)) fun q => ?_
      rw [even hv (q.trans (show i + i + 1 + 1 = i + 1 + (i + 1) by ring))] at h3
      exact l.irr _ (mD (hbd e)) h3
  -- it is the first element of its block
  have first (k : 𝔐.N) (hk : k < a) (i : 𝔐.N) (hi : i < a) (e : k + i + 1 = a) : fst (ent p k) = i + i + 1 ∧ ∀ u, ¬ Less L (pair (i + i + 1) u) (ent p k) := by
    obtain ⟨i', -, e', -, f⟩ := p3 k hk
    obtain rfl := uni e e'
    refine ⟨f, fun u bad => ?_⟩
    obtain ⟨p', c1, c2, c3⟩ := exists_seq (R := fun j x => (j = k ∧ x = pair (i + i + 1) u) ∨ (¬ j = k ∧ x = ent p j)) (by bdd [Fn0.ent]) a fun j _ => by
      by_cases e : j = k
      exacts [⟨_, .inl ⟨e, rfl⟩⟩, ⟨_, .inr ⟨e, rfl⟩⟩]
    have ck : ent p' k = pair (i + i + 1) u := ((c3 k hk).resolve_right fun q => q.1 rfl).2
    have cn {j : 𝔐.N} (hj : j < a) (ne : ¬ j = k) : ent p' j = ent p j := ((c3 j hj).resolve_left fun e => ne e.1).2
    have p3' (j : 𝔐.N) (hj : j < a) : ∃ c, c < a ∧ (j + c + 1 = a ∧ (ent p' j ∈ D ∧ fst (ent p' j) = c + c + 1)) := by
      by_cases h : j = k
      · subst h; exact ⟨i, hi, e, by rw [ck]; exact mE hi, by rw [ck, fst_pair]⟩
      · rw [cn hj h]; exact p3 j hj
    have hp' := pw (.inr rfl) c1 c2 p3'
    obtain ⟨s', k1, k2⟩ := pair_ex (m := m) hB hp'
    -- the relation: the terms of β are fixed, those of p go to those of p′
    let Q (x v : 𝔐.N) : Prop := (∃ j, j < len B ∧ (ent B j = x ∧ ent B j = v)) ∨ ∃ j, j < a ∧ (ent p j = x ∧ ent p' j = v)
    have hQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by simp only [Q]; bdd [Fn0.len, Fn0.ent]
    have Bf {j : 𝔐.N} (hj : j < len B) : ∃ c, c < a ∧ (j + c + 1 = a ∧ ent B j = pair (c + c) 0) := by
      obtain ⟨c, h1, h2, h3⟩ := B3 j (B2 ▸ hj); exact ⟨c, h1, h2, by rw [h3, _root_.add_zero]⟩
    have inj {j j' c : 𝔐.N} (h : j + c + 1 = a) (h' : j' + c + 1 = a) : j = j' := add_right_cancel (succ_inj _ _ (h.trans h'.symm))
    have blk {x v x' v' : 𝔐.N} (h : Q x v) (h' : Q x' v') : fst x = fst v ∧ ((fst x = fst x' → x = x') ∧ (fst x = fst x' → v = v')) := by
      rcases h with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;> rcases h' with ⟨j', hj', rfl, rfl⟩ | ⟨j', hj', rfl, rfl⟩
      · obtain ⟨c, -, -, e⟩ := Bf hj; obtain ⟨c', -, -, e'⟩ := Bf hj'
        have : fst (ent B j) = fst (ent B j') → ent B j = ent B j' := fun h => by
          rw [e, e', fst_pair, fst_pair] at h; rw [e, e', h]
        exact ⟨rfl, this, this⟩
      · obtain ⟨c, -, -, e⟩ := Bf hj; obtain ⟨c', -, -, -, e'⟩ := p3 j' hj'
        have : ¬ fst (ent B j) = fst (ent p j') := fun h => by rw [e, e', fst_pair] at h; exact dbl_ne h
        exact ⟨rfl, fun h => absurd h this, fun h => absurd h this⟩
      · obtain ⟨c, -, h1, -, e⟩ := p3 j hj; obtain ⟨c', -, -, e'⟩ := Bf hj'; obtain ⟨c₁, -, h2, -, e₁⟩ := p3' j hj
        obtain rfl := uni h1 h2
        have : ¬ fst (ent p j) = fst (ent B j') := fun h => by rw [e, e', fst_pair] at h; exact dbl_ne h.symm
        exact ⟨e.trans e₁.symm, fun h => absurd h this, fun h => absurd h this⟩
      · obtain ⟨c, -, h1, -, e⟩ := p3 j hj; obtain ⟨c', -, h1', -, e'⟩ := p3 j' hj'; obtain ⟨c₁, -, h2, -, e₁⟩ := p3' j hj
        obtain rfl := uni h1 h2
        have : fst (ent p j) = fst (ent p j') → j = j' := fun h => by
          rw [e, e'] at h; obtain rfl := dbl_inj (succ_inj _ _ h); exact inj h1 h1'
        exact ⟨e.trans e₁.symm, fun h => by rw [this h], fun h => by rw [this h]⟩
    have inD {x v : 𝔐.N} (h : Q x v) : x ∈ D ∧ v ∈ D := by
      rcases h with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · exact ⟨hB.2.1 j hj, hB.2.1 j hj⟩
      · obtain ⟨-, -, -, h, -⟩ := p3 j hj; obtain ⟨-, -, -, h', -⟩ := p3' j hj; exact ⟨h, h'⟩
    have PQ : PI L L Q := by
      intro x v x' v' h h'
      obtain ⟨b1, b2, b3⟩ := blk h h'; obtain ⟨b1', -, -⟩ := blk h' h
      obtain ⟨d1, d2⟩ := inD h; obtain ⟨d1', d2'⟩ := inD h'
      rcases lt_trichotomy (fst x) (fst x') with c | c | c
      · have c' : fst v < fst v' := by rwa [← b1, ← b1']
        exact ⟨iff_of_true (ltf c) (ltf c'), iff_of_false (fun h => c.ne (by rw [h])) fun h => c'.ne (by rw [h])⟩
      · rw [b2 c, b3 c]; exact ⟨iff_of_false (l.irr _ d1') (l.irr _ d2'), iff_of_true rfl rfl⟩
      · have c' : fst v' < fst v := by rwa [← b1, ← b1']
        exact ⟨iff_of_false (l.asymm d1' d1 (ltf c)) (l.asymm d2' d2 (ltf c')), iff_of_false (fun h => c.ne (by rw [h])) fun h => c'.ne (by rw [h])⟩
    have rBB : SeqR Q B B := ⟨hB.1, hB.1, rfl, fun j hj => .inl ⟨j, hj, rfl, rfl⟩⟩
    have ρi (i : 𝔐.N) (hi : i < m) (e : ¬ i = 0) : ent ρ i = p := by
      have x1 := a1 i hi; have x2 := a1 1 hm
      rw [(hs' i hi).2 e] at x1; rw [s1] at x2
      rw [hp]; exact P.eq x1 x2 rfl
    have ty := typB_ren l hB hQ PQ rBB r1 k1 (fun j hj => by
      by_cases e : j = 0
      · rw [(k2 j hj).1 e, e, ρ0]; exact rBB
      · rw [(k2 j hj).2 e, ρi j hj e]; exact ⟨pp.1, c1, p2.trans c2.symm, fun i hi => .inr ⟨i, p2 ▸ hi, rfl, rfl⟩⟩) r2
    refine r3 s' k1 ty 1 hm ?_
    rw [(k2 1 hm).2 one, ← hp]
    exact ⟨k, p2.symm ▸ hk, c2.symm ▸ hk.le, fun j hj => cn (hj.trans hk) hj.ne, .inr ⟨c2.symm ▸ hk, by rw [ck]; exact bad⟩⟩
  -- it shows the final approximation
  refine ⟨p + 1, fun i hi => ?_⟩
  obtain ⟨k, hk, ek⟩ := plc hi
  obtain ⟨e1, e2⟩ := first k hk i hi ek
  have ec : ent p k < p + 1 := (lt_succ_le _ _).mpr (ent_le _ _)
  generalize ent p k = e at e1 e2 ec
  have top (u : 𝔐.N) : g (i + i + 1) u ≤ g (i + i + 1) (snd e) := not_lt.mp fun q => e2 u (mem_relSet.mpr (.inr ⟨by rw [fst_pair, e1], .inl (by rw [fst_pair, snd_pair, e1]; exact q)⟩))
  refine ⟨g (i + i + 1) (snd e), ((G.le _ _).trans (snd_le _)).trans_lt ec, fun w => ?_⟩
  set Y := g (i + i + 1) (snd e) with hY
  have E : g (i + i + 1) (snd e + (Y + 1 + w)) = Y := le_antisymm (top _) (G.mono le_self_add)
  have := G.ok (i + i + 1) (snd e + (Y + 1 + w))
  rw [E] at this
  rcases this with q | q
  · exact absurd q ((lt_succ_self Y).trans_le (le_self_add.trans le_add_self)).ne
  · exact q w ((lt_succ_le _ _).mpr (le_add_self.trans le_add_self)) i ((lt_succ_le _ _).mpr (le_self_add.trans le_self_add)) rfl

/-- **The restriction theorem for ξ ↦ β + ξ, all β, and one number m > 1 of points is BΣ⁰₂ together with WO(ω^(ω²))**, in every model of RCA₀. -/
theorem rebM_iff {m : 𝔐.N} (hm : 1 < m) : RebM 𝔐 m ↔ BSig2 𝔐 ∧ WOq 𝔐 := ⟨fun R => ⟨bsig2_iff.mpr (bnd_of_two hm R), woq_of_two hm R⟩, fun h => rebB_iff.mp (reb_up h.2 h.1) m⟩

/-! ### WO(ω^ω) from one point -/

/-- **With β = 0 over the world ω the restriction theorem for some number m ≠ 0 of points gives WO(ω^ω).** -/
theorem woo_of_reb {m : 𝔐.N} (hm : m ≠ 0) (R : RebAt Set.univ (NLt 𝔐) 0 m) : WOo 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  have L := pw_lin l
  refine ⟨L, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have fm := desc l hf fd fun n => lexL.mp (fs n)
  -- a bound for the exponents
  obtain ⟨N, hN⟩ : ∃ N, N = ent (f.val 0) 0 + 1 := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ succ_ne_zero _
  have fb (n i : 𝔐.N) (hi : i < len (f.val n)) : ent (f.val n) i < N := by
    have p : 0 < len (f.val n) := _root_.zero_le.trans_lt hi
    have i0 : ent (f.val n) i ≤ ent (f.val n) 0 := by
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · exact le_rfl
      · exact not_lt.mp fun q => (fd n).2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero _)) (nlt.mpr q)
    refine hN ▸ (lt_succ_le _ _).mpr (i0.trans ?_)
    rcases (_root_.zero_le (a := n)).eq_or_lt with rfl | n0
    · exact le_rfl
    · obtain ⟨k, k1, k2, k3, k4⟩ := fm n 0 n0
      rcases zero_or_succ k with rfl | ⟨k, rfl⟩
      · rcases k4 with e | ⟨-, e⟩
        · exact absurd p (e ▸ RCA0.irrefl _)
        · exact (nlt.mp e).le
      · exact (k3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))).le
  -- the raised names and the constant tuples
  have hp := pad_sig N
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun n y => Pad N (f.val n) y) (by rdd [hp.ap2, hf.app1]) fun n => pad_ex N0 _
  have gm := desc l hg (fun n => (gs n).pw) fun n => pad_lt (fd n) (fb n) (gs n) (gs (n + 1)) (lexL.mp (fs n))
  let κ (n : 𝔐.N) : 𝔐.N := mkS m fun _ => g n
  have hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => m) (g := fun w _ => g (w 0)) (.const _) (by rdd [hg.app1])
  have κs (n : 𝔐.N) := mkS_spec (g := fun _ => g n) (.const _) m
  have κe (n i : 𝔐.N) (hi : i < m) : ent (κ n) i = g n := (κs n).2.2 i hi
  have m0 : 0 < m := pos_iff_ne_zero.mpr hm
  have κc (n : 𝔐.N) : Res.Can m N (κ n) := by
    refine ⟨⟨(κs n).1, (κs n).2.1, fun i hi => by rw [κe n i hi]; exact (gs n).pw⟩, fun i hi j hj => ?_, fun v hv => ⟨0, m0, ?_⟩⟩
    · rw [κe n i hi] at hj ⊢; exact ((gs n).2.2 j ((gs n).2.1 ▸ hj)).1.1
    · rw [κe n 0 m0]; exact (gs n).use hv
  -- their types are different
  obtain ⟨τ, hτ, τs⟩ := tau_ex m
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj {i j : 𝔐.N} (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := Res.can_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    have : g j = g i := by rw [← κe j 0 m0, this, κe i 0 m0]
    exact L.irr _ (gs i).pw (lexL.mpr (this ▸ gm j i q))
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ fun _ _ => inj
  obtain ⟨T, T1, -, T3⟩ := R _ hΘ
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have low := self_least (κc (h x)) (ts _) r1.1.1 (e ▸ typB_zero.mp r1.1.2)
  refine abv_tr l (κc _).1 r1.1.1 (κc _).1 low r2 0 m0 ?_
  rw [κe _ 0 m0, κe _ 0 m0]
  exact gm _ _ (hhm _ _ xT)

end LogicUnity.CrossRepo.WeakBase.Ref
