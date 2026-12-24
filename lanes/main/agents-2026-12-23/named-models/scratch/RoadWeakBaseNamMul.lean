import RoadWeakBaseNamLea

/-!
# WEAK BASE: the map ω·ξ on all names over every infinite well-order gives ACA₀

* `MulF D L f`: f is the map ω·ξ on the names over X = (D, L): it respects sums and the order, and its values are the names without the exponent 0, that is, the limits.
* **`ca_iff_mul`**: in every model of RCA₀, ACA₀ ⇔ for every infinite well-order X of the model such a function exists.

The proof. The value at ω^u has one term ω^(h u). The map h is increasing, and its values are all elements of X but the first. So the first element, its value under h, the value of this one, and so on are the first ω elements of X, and these give the first m elements as a function of m (`ca_of_first`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **f is the map ω·ξ on the names over (D, L).** -/
structure MulF (D L : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop where
  into : ∀ x, x ∈ Pw D L → f x ∈ Pw D L
  add : ∀ a b c, a ∈ Pw D L → b ∈ Pw D L → c ∈ Pw D L → AddR L a b c → AddR L (f a) (f b) (f c)
  inc : ∀ a b, a ∈ Pw D L → b ∈ Pw D L → LexS L a b → LexS L (f a) (f b)
  rng : ∀ y, y ∈ Pw D L → ((∃ x, x ∈ Pw D L ∧ f x = y) ↔ ∀ i, i < len y → ∃ u, u ∈ D ∧ Less L u (ent y i))

/-- The name ω^u. -/
def PowR (u z : 𝔐.N) : Prop := IsSeq z ∧ (len z = 1 ∧ ent z 0 = u)

section
variable {D L : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} (l : Lin D L) (F : MulF D L f)

theorem PowR.uniq' {u z z' : 𝔐.N} (h : PowR u z) (h' : PowR u z') : z = z' :=
  seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); exact h.2.2.trans h'.2.2.symm
theorem PowR.pw {u z : 𝔐.N} (h : PowR u z) (hu : u ∈ D) : z ∈ Pw D L :=
  ⟨h.1, fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); rw [h.2.2]; exact hu, fun i hi j hj => by obtain rfl := lt_one (h.2.1 ▸ hi); exact absurd hj (not_lt_zero j)⟩

/-- If a sum has one term, it is its last summand. -/
theorem one_sum {a d c : 𝔐.N} (h : AddR L a d c) (hd : IsSeq d) (hc : IsSeq c) (c1 : len c = 1) (d0 : len d ≠ 0) : d = c := by
  obtain ⟨-, k, k1, k2, k3, k4, k5⟩ := h.resolve_left fun q => d0 q.1
  have hk : k = 0 := lt_one (by rw [← c1, k3]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr d0))
  subst hk
  rw [zero_add] at k3
  exact seq_ext hd hc k3.symm fun i hi => by have := k5 i hi; rw [zero_add] at this; exact this.symm

include l F
theorem MulF.inj {a b : 𝔐.N} (ha : a ∈ Pw D L) (hb : b ∈ Pw D L) (e : f a = f b) : a = b := by
  have o := pw_lin l
  rcases o.tot _ _ ha hb with z | z | z
  · exact absurd (lexL.mpr (F.inc _ _ ha hb (lexL.mp z))) (e ▸ o.irr _ (F.into _ ha))
  · exact z
  · exact absurd (lexL.mpr (F.inc _ _ hb ha (lexL.mp z))) (e ▸ o.irr _ (F.into _ ha))

theorem MulF.zero : f 0 = 0 := by
  have h := F.add 0 0 0 pw_nil pw_nil pw_nil (Or.inl ⟨len_zero, rfl⟩ : AddR L 0 0 0)
  exact add_canc l (F.into _ pw_nil) (F.into _ pw_nil).1 (pw_nil (D := D) (L := L)).1 h (Or.inl ⟨len_zero, rfl⟩)

theorem MulF.pos {a : 𝔐.N} (ha : a ∈ Pw D L) (h : len a ≠ 0) : len (f a) ≠ 0 := fun e => by
  have := F.inj l ha pw_nil ((eq_nil (F.into _ ha).1 e).trans (F.zero l).symm)
  rw [this, len_zero] at h; exact h rfl

/-- **The value at a power of ω is a power of ω.** -/
theorem MulF.one {u z : 𝔐.N} (h : PowR u z) (hu : u ∈ D) : len (f z) = 1 := by
  have o := pw_lin l
  have hz := h.pw (L := L) hu
  have hv := F.into _ hz
  obtain ⟨a, t, ha, s⟩ := snoc_ex hv (F.pos l hz (by rw [h.2.1]; exact zero_lt_one'.ne'))
  obtain ⟨w, hw⟩ := one_term t
  have tD : t ∈ D := s.2.2 ▸ hv.2.1 _ (s.1 ▸ lt_succ_self _)
  have hw' := PowR.pw (L := L) hw tD
  have A : AddR L a w (f z) := (one_diff l hv ha s.1 s.2.1 hw' hw.2.1).mpr (hw.2.2.trans s.2.2.symm)
  have lim := (F.rng _ hv).mp ⟨z, hz, rfl⟩
  obtain ⟨a', ha', rfl⟩ := (F.rng a ha).mpr fun i hi => s.2.1 i hi ▸ lim i (s.1 ▸ hi.trans (lt_succ_self _))
  -- a' is below z
  have lt : ¬ LexS L z a' := fun q => o.asymm (F.into _ hz) ha (lexL.mpr (F.inc _ _ hz ha' q)) (lexL.mpr (lexS_prefix s.1 rfl s.2.1))
  obtain ⟨d, hd, A'⟩ := (val_iff l ha' hz).mpr lt
  have e := add_canc l ha hw.1 (F.into _ hd).1 A (F.add _ _ _ ha' hd hz A')
  have d0 : len d ≠ 0 := fun q => by
    have := eq_nil hd.1 q
    rw [this, F.zero l] at e
    rw [e, len_zero] at hw; exact zero_lt_one'.ne hw.2.1
  rw [← one_sum A' hd.1 hz.1 h.2.1 d0, ← e]; exact hw.2.1

/-- Every exponent but the first is reached. -/
theorem MulF.onto {v z : 𝔐.N} (h : PowR v z) (hv : v ∈ D) (nl : ∃ u, u ∈ D ∧ Less L u v) : ∃ u z', u ∈ D ∧ PowR u z' ∧ f z' = z := by
  have hz := h.pw (L := L) hv
  obtain ⟨x, hx, rfl⟩ := (F.rng z hz).mpr fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); rw [h.2.2]; exact nl
  have x0 : len x ≠ 0 := fun e => by
    rw [eq_nil hx.1 e, F.zero l] at h; exact zero_lt_one'.ne (len_zero.symm.trans h.2.1)
  obtain ⟨a, t, ha, s⟩ := snoc_ex hx x0
  obtain ⟨w, hw⟩ := one_term t
  have tD : t ∈ D := s.2.2 ▸ hx.2.1 _ (s.1 ▸ lt_succ_self _)
  have hw' := PowR.pw (L := L) hw tD
  have A : AddR L a w x := (one_diff l hx ha s.1 s.2.1 hw' hw.2.1).mpr (hw.2.2.trans s.2.2.symm)
  exact ⟨t, w, tD, hw, one_sum (F.add _ _ _ ha hw' hx A) (F.into _ hw').1 hz.1 h.2.1 (F.pos l hw' (by rw [hw.2.1]; exact zero_lt_one'.ne'))⟩
end

/-- **From ω·ξ to the first elements of X.** -/
theorem first_of_mul {D L : Set 𝔐.N} (w : WO D L) (t : ∀ m, ∃ e, Tup D L m e) {G : Set 𝔐.N} (g : IsFun G) (F : MulF D L g.val) : ∃ K, ∃ k : IsFun K, ∀ m, LeastTup D L m (k.val m) := by
  have l := w.toLin
  have hD := l.dom; have hL := l.graph
  -- the first element
  obtain ⟨x0, hx0, m0⟩ : ∃ x, x ∈ D ∧ ∀ y, y ∈ D → ¬ Less L y x := by
    obtain ⟨e, he⟩ := t 1
    exact w.min (S := fun x => x ∈ D) (Fn0.memF hD (.var 0)) (fun _ h => h) (he.dom 0 zero_lt_one')
  -- the map on exponents
  obtain ⟨o, ho⟩ := fun1 (R := fun u z : 𝔐.N => PowR u z) (Sig0.sig1 (by unfold PowR; bdd [Fn0.isSeq, Fn0.len, Fn0.ent])) (fun u => one_term u) fun _ _ _ h h' => h.uniq' h'
  obtain ⟨g1, e1⟩ := o.comp g
  obtain ⟨p, hp⟩ := fun0 (F := fun z : 𝔐.N => ent z 0) (.ent (.var 0) (.const 0))
  obtain ⟨h, e2⟩ := g1.comp p
  have hv (u : 𝔐.N) : h.val u = ent (g.val (o.val u)) 0 := by rw [e2, hp, e1]
  have val {u : 𝔐.N} (hu : u ∈ D) : PowR (h.val u) (g.val (o.val u)) := ⟨(F.into _ ((ho u).pw hu)).1, F.one l (ho u) hu, (hv u).symm⟩
  have hin {u : 𝔐.N} (hu : u ∈ D) : h.val u ∈ D := by
    rw [hv]; exact (F.into _ ((ho u).pw hu)).2.1 0 ((F.one l (ho u) hu).symm ▸ zero_lt_one')
  have mono {u v : 𝔐.N} (hu : u ∈ D) (hw : v ∈ D) (q : Less L u v) : Less L (h.val u) (h.val v) := by
    have := F.inc _ _ ((ho u).pw hu) ((ho v).pw hw) ((lexS_one (ho u).2.1 (ho v).2.1).mpr (by rw [(ho u).2.2, (ho v).2.2]; exact q))
    have := (lexS_one (val hu).2.1 (val hw).2.1).mp this
    rwa [(val hu).2.2, (val hw).2.2] at this
  have refl {u v : 𝔐.N} (hu : u ∈ D) (hw : v ∈ D) (q : Less L (h.val u) (h.val v)) : Less L u v := by
    rcases l.tot _ _ hu hw with z | z | z
    · exact z
    · exact absurd q (z ▸ l.irr _ (hin hu))
    · exact absurd q (l.asymm (hin hw) (hin hu) (mono hw hu z))
  have onto {v : 𝔐.N} (hw : v ∈ D) (nl : ∃ u, u ∈ D ∧ Less L u v) : ∃ u, u ∈ D ∧ h.val u = v := by
    obtain ⟨z, hz⟩ := one_term v
    obtain ⟨u, z', hu, k1, k2⟩ := F.onto l hz hw nl
    refine ⟨u, hu, ?_⟩
    rw [hv, (ho u).uniq' k1, k2]; exact hz.2.2
  have low {u : 𝔐.N} (hu : u ∈ D) : ∃ v, v ∈ D ∧ Less L v (h.val u) := by
    have := (F.rng _ (F.into _ ((ho u).pw hu))).mp ⟨_, (ho u).pw hu, rfl⟩ 0 ((F.one l (ho u) hu).symm ▸ zero_lt_one')
    rwa [← hv] at this
  -- the first ω elements
  have hH := h.mem
  obtain ⟨E, e, e0, es⟩ := rec_ex (R := fun _ y y' => pair y y' ∈ compose (relSet fun x y : 𝔐.N => y = ent x 0) (compose G (relSet fun u z : 𝔐.N => PowR u z))) (P := fun x => x ∈ D) (Fn0.memF hH (.pair (.var 1) (.var 2))) (Fn0.memF hD (.var 0)) hx0 fun _ y hy => ⟨h.val y, hin hy, h.pair_val y⟩
  have eD (k : 𝔐.N) : e.val k ∈ D := (es k).1
  have eS (k : 𝔐.N) : e.val (k + 1) = h.val (e.val k) := (h.val_eq.mpr (es k).2).symm
  have hE := e.mem
  -- each element is below the next
  have up (k : 𝔐.N) : Less L (e.val k) (e.val (k + 1)) := by
    have : ∀ k, ∃ z, pair k (fst z) ∈ E ∧ pair (k + 1) (snd z) ∈ E ∧ Less L (fst z) (snd z) := by
      refine induction _ (Sig1.mk (R := fun v z => pair (v 0) (fst z) ∈ E ∧ pair (v 0 + 1) (snd z) ∈ E ∧ Less L (fst z) (snd z)) (by bdd [Fn0.memF hE, Fn0.less hL, Fn0.fst, Fn0.snd])) ?_ ?_
      · refine ⟨pair (e.val 0) (e.val (0 + 1)), ?_⟩
        rw [fst_pair, snd_pair]
        refine ⟨e.pair_val _, e.pair_val _, ?_⟩
        rw [eS, e0]
        obtain ⟨v, v1, v2⟩ := low hx0
        rcases l.tot _ _ hx0 (hin hx0) with z | z | z
        · exact z
        · exact absurd (z ▸ v2) (m0 v v1)
        · exact absurd z (m0 _ (hin hx0))
      · rintro k ⟨z, z1, z2, z3⟩
        refine ⟨pair (e.val (k + 1)) (e.val (k + 1 + 1)), ?_⟩
        rw [fst_pair, snd_pair]
        refine ⟨e.pair_val _, e.pair_val _, ?_⟩
        rw [← e.val_eq.mpr z1, ← e.val_eq.mpr z2] at z3
        rw [eS (k + 1), eS k]; exact mono (eD k) (hin (eD k)) (eS k ▸ z3)
    obtain ⟨z, z1, z2, z3⟩ := this k
    rwa [← e.val_eq.mpr z1, ← e.val_eq.mpr z2] at z3
  -- nothing lies between
  have gap (k v : 𝔐.N) (hw : v ∈ D) : ¬ (Less L (e.val k) v ∧ Less L v (e.val (k + 1))) := by
    let P (k : 𝔐.N) : Prop := ∃ z, pair k (fst z) ∈ E ∧ pair (k + 1) (fst (snd z)) ∈ E ∧ snd (snd z) ∈ D ∧ Less L (fst z) (snd (snd z)) ∧ Less L (snd (snd z)) (fst (snd z))
    have hP : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0) := Sig1.mk (R := fun v z => pair (v 0) (fst z) ∈ E ∧ pair (v 0 + 1) (fst (snd z)) ∈ E ∧ snd (snd z) ∈ D ∧ Less L (fst z) (snd (snd z)) ∧ Less L (snd (snd z)) (fst (snd z))) (by bdd [Fn0.memF hE, Fn0.memF hD, Fn0.less hL, Fn0.fst, Fn0.snd])
    have Pi (k : 𝔐.N) : P k ↔ ∃ v, v ∈ D ∧ Less L (e.val k) v ∧ Less L v (e.val (k + 1)) := by
      constructor
      · rintro ⟨z, z1, z2, z3, z4, z5⟩
        rw [← e.val_eq.mpr z1] at z4; rw [← e.val_eq.mpr z2] at z5
        exact ⟨_, z3, z4, z5⟩
      · rintro ⟨v, h1, h2, h3⟩
        refine ⟨pair (e.val k) (pair (e.val (k + 1)) v), ?_⟩
        rw [snd_pair, snd_pair, fst_pair, fst_pair]
        exact ⟨e.pair_val _, e.pair_val _, h1, h2, h3⟩
    intro bad
    obtain ⟨j, j1, j2⟩ := sig_least hP ((Pi k).mpr ⟨v, hw, bad⟩)
    obtain ⟨v, v1, v2, v3⟩ := (Pi j).mp j1
    obtain ⟨u, hu, rfl⟩ := onto v1 ⟨_, eD j, v2⟩
    rw [eS] at v3
    rcases zero_or_succ j with rfl | ⟨i, rfl⟩
    · rw [e0] at v3; exact m0 u hu (refl hu hx0 v3)
    · rw [eS] at v2
      exact j2 i (lt_succ_self i) ((Pi i).mpr ⟨u, hu, refl (eD i) hu v2, refl hu (eD _) v3⟩)
  -- the first m elements
  obtain ⟨k, hk⟩ := fun1 (R := fun m s => IsSeq s ∧ (len s = m ∧ ∀ i, i < m → pair i (ent s i) ∈ E)) (Sig0.sig1 (by bdd [Fn0.memF hE, Fn0.isSeq, Fn0.len, Fn0.ent]))
    (fun m => exists_seq (R := fun i y => pair i y ∈ E) (Fn0.memF hE (.pair (.var 0) (.var 1))) m fun i _ => e.total i)
    fun m s s' a b => seq_ext a.1 b.1 (a.2.1.trans b.2.1.symm) fun i hi => e.unique _ _ _ (a.2.2 i (a.2.1 ▸ hi)) (b.2.2 i (a.2.1 ▸ hi))
  refine ⟨_, k, fun m => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hk m
  have kv {i : 𝔐.N} (hi : i < m) : ent (k.val m) i = e.val i := (e.val_eq.mpr (k3 i hi)).symm
  have low (e' : 𝔐.N) (T : Tup D L m e') : ∀ i, i < m → ¬ Less L (ent e' i) (ent (k.val m) i) := by
    refine indF (P := fun i => i < m → ¬ Less L (ent e' i) (ent (k.val m) i)) (by bdd [Fn0.less hL, Fn0.ent]) (fun h0 => ?_) fun i ih hi => ?_
    · rw [kv h0, e0]; exact m0 _ (T.dom 0 h0)
    · have hi' := (lt_succ_self i).trans hi
      have ih := ih hi'
      have a := T.inc _ hi _ (lt_succ_self i)
      rw [kv hi'] at ih; rw [kv hi]
      refine fun b => gap i _ (T.dom _ hi) ⟨?_, b⟩
      rcases l.tot _ _ (eD i) (T.dom i hi') with z | z | z
      · exact l.tr _ _ _ (eD i) (T.dom i hi') (T.dom _ hi) z a
      · exact z ▸ a
      · exact absurd z ih
  refine ⟨⟨k1, k2, fun i hi => kv hi ▸ eD i, ?_⟩, low⟩
  refine indF (P := fun i => i < m → ∀ j, j < i → Less L (ent (k.val m) j) (ent (k.val m) i)) (by bdd [Fn0.less hL, Fn0.ent]) (fun _ j hj => absurd hj (not_lt_zero j)) fun i ih hi j hj => ?_
  have hi' := (lt_succ_self i).trans hi
  have a : Less L (ent (k.val m) i) (ent (k.val m) (i + 1)) := by rw [kv hi', kv hi]; exact up i
  rcases (lt_succ _ _).mp hj with q | rfl
  · refine l.tr _ _ _ ?_ ?_ ?_ (ih hi' j q) a
    · rw [kv (q.trans hi')]; exact eD j
    · rw [kv hi']; exact eD i
    · rw [kv hi]; exact eD _
  · exact a

/-! ### ACA₀ gives ω·ξ -/

theorem mul_of_ca (A : SigmaCA 𝔐) {D L : Set 𝔐.N} (w : WO D L) (t : ∀ m, ∃ e, Tup D L m e) : ∃ G, ∃ g : IsFun G, MulF D L g.val := by
  have l := w.toLin
  have hD := l.dom; have hL := l.graph
  obtain ⟨K, k, hk⟩ := first_of_ca A w t
  have hK := k.mem
  -- everything below an element of the list is in the list
  have ini {m i u : 𝔐.N} (hi : i < m) (hu : u ∈ D) (q : Less L u (ent (k.val m) i)) : ∃ j, j < i ∧ u = ent (k.val m) j := by
    obtain ⟨T, le⟩ := hk m
    obtain ⟨j, j1, j2⟩ := sig_least (P := fun j => j < m ∧ Less L u (ent (k.val m) j)) (Sig0.sig1 (by bdd [Fn0.less hL, Fn0.ent])) ⟨hi, q⟩
    have ji : j ≤ i := not_lt.mp fun c => j2 i c ⟨hi, q⟩
    by_contra no
    push Not at no
    obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p x => (p = j ∧ x = u) ∨ (¬ p = j ∧ x = ent (k.val m) p)) (by bdd [Fn0.ent]) m fun p _ => by
      by_cases e : p = j
      exacts [⟨_, .inl ⟨e, rfl⟩⟩, ⟨_, .inr ⟨e, rfl⟩⟩]
    have sj : ent s j = u := ((s3 j j1.1).resolve_right fun q => q.1 rfl).2
    have sn {p : 𝔐.N} (hp : p < m) (ne : ¬ p = j) : ent s p = ent (k.val m) p := ((s3 p hp).resolve_left fun q => ne q.1).2
    refine le s ⟨s1, s2, fun p hp => ?_, fun p hp p' hp' => ?_⟩ j j1.1 (by rw [sj]; exact j1.2)
    · by_cases e : p = j
      · rw [e, sj]; exact hu
      · rw [sn hp e]; exact T.dom p hp
    · have inc := T.inc p hp p' hp'
      by_cases e : p = j
      · subst e
        rw [sj, sn (hp'.trans hp) hp'.ne]
        rcases l.tot _ _ (T.dom _ (hp'.trans hp)) hu with z | z | z
        · exact z
        · exact absurd z.symm (no p' (hp'.trans_le ji))
        · exact absurd ⟨hp'.trans hp, z⟩ (j2 p' hp')
      · rw [sn hp e]
        by_cases e' : p' = j
        · subst e'; rw [sj]; exact l.tr _ _ _ hu (T.dom _ (hp'.trans hp)) (T.dom p hp) j1.2 inc
        · rw [sn (hp'.trans hp) e']; exact inc
  -- the lists agree
  have agr {m m' : 𝔐.N} : ∀ i, i < m → i < m' → ent (k.val m) i = ent (k.val m') i := by
    refine strongF (P := fun i => i < m → i < m' → ent (k.val m) i = ent (k.val m') i) (by bdd [Fn0.ent]) fun i ih h h' => ?_
    have a := (hk m).1.dom i h; have b := (hk m').1.dom i h'
    rcases l.tot _ _ a b with z | z | z
    · obtain ⟨j, j1, j2⟩ := ini h' a z
      rw [← ih j j1 (j1.trans h) (j1.trans h')] at j2
      exact absurd (j2 ▸ (hk m).1.inc i h j j1) (l.irr _ a)
    · exact z
    · obtain ⟨j, j1, j2⟩ := ini h b z
      rw [ih j j1 (j1.trans h) (j1.trans h')] at j2
      exact absurd (j2 ▸ (hk m').1.inc i h' j j1) (l.irr _ b)
  -- the first ω elements
  let e (i : 𝔐.N) : 𝔐.N := ent (k.val (i + 1)) i
  have eD (i : 𝔐.N) : e i ∈ D := (hk (i + 1)).1.dom i (lt_succ_self i)
  have eq {i m : 𝔐.N} (h : i < m) : ent (k.val m) i = e i := agr i h (lt_succ_self i)
  have lt {i j : 𝔐.N} (h : i < j) : Less L (e i) (e j) := by
    have := (hk (j + 1)).1.inc j (lt_succ_self j) i h
    rwa [eq (h.trans (lt_succ_self j))] at this
  have lt' {i j : 𝔐.N} : Less L (e i) (e j) ↔ i < j := ⟨fun h => by
    rcases lt_trichotomy i j with q | rfl | q
    exacts [q, absurd h (l.irr _ (eD i)), absurd h (l.asymm (eD j) (eD i) (lt q))], lt⟩
  have inj {i j : 𝔐.N} (h : e i = e j) : i = j := by
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd (lt q) (h ▸ l.irr _ (eD i)), q, absurd (lt q) (h ▸ l.irr _ (eD i))]
  have ini' {i u : 𝔐.N} (hu : u ∈ D) (h : Less L u (e i)) : ∃ j, j < i ∧ u = e j := by
    obtain ⟨j, h1, h2⟩ := ini (lt_succ_self i) hu h
    exact ⟨j, h1, h2.trans (eq (h1.trans (lt_succ_self i)))⟩
  have eK (i x : 𝔐.N) : e i = x ↔ ∃ s, pair (i + 1) s ∈ K ∧ ent s i = x := ⟨fun h => ⟨_, k.pair_val _, h⟩, fun ⟨s, h1, h2⟩ => by rw [← k.val_eq.mpr h1] at h2; exact h2⟩
  have hE := A (fun x => ∃ i, e i = x) ((Sig1.mk (R := fun v z => pair (fst z + 1) (snd z) ∈ K ∧ ent (snd z) (fst z) = v 0) (by bdd [Fn0.memF hK, Fn0.fst, Fn0.snd, Fn0.ent])).of_iff fun v => by
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨s, h1, h2⟩ := (eK _ _).mp h
      exact ⟨pair i s, by rw [fst_pair, snd_pair]; exact ⟨h1, h2⟩⟩
    · rintro ⟨z, h1, h2⟩; exact ⟨fst z, (eK _ _).mpr ⟨_, h1, h2⟩⟩)
  have hS := A (fun p => ∃ i, e i = fst p ∧ e (i + 1) = snd p) ((Sig1.mk (R := fun v z => (pair (fst z + 1) (fst (snd z)) ∈ K ∧ ent (fst (snd z)) (fst z) = fst (v 0)) ∧ pair (fst z + 1 + 1) (snd (snd z)) ∈ K ∧ ent (snd (snd z)) (fst z + 1) = snd (v 0)) (by bdd [Fn0.memF hK, Fn0.fst, Fn0.snd, Fn0.ent])).of_iff fun v => by
    constructor
    · rintro ⟨i, h, h'⟩
      obtain ⟨s, h1, h2⟩ := (eK _ _).mp h
      obtain ⟨s', h1', h2'⟩ := (eK _ _).mp h'
      exact ⟨pair i (pair s s'), by rw [snd_pair, fst_pair, fst_pair, snd_pair]; exact ⟨⟨h1, h2⟩, h1', h2'⟩⟩
    · rintro ⟨z, ⟨h1, h2⟩, h3, h4⟩; exact ⟨fst z, (eK _ _).mpr ⟨_, h1, h2⟩, (eK _ _).mpr ⟨_, h3, h4⟩⟩)
  -- the map on exponents
  let N (x y : 𝔐.N) : Prop := pair x y ∈ {p : 𝔐.N | ∃ i, e i = fst p ∧ e (i + 1) = snd p} ∨ (x ∈ D ∧ (¬ x ∈ {x : 𝔐.N | ∃ i, e i = x} ∧ y = x))
  have hN : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => N (v 0) (v 1) := .or (Fn0.memF hS (.pair (.var 0) (.var 1))) (.and (Fn0.memF hD (.var 0)) (.and (.not (Fn0.memF hE (.var 0))) (Fn0.eqF (.var 1) (.var 0))))
  have N_iff (x y : 𝔐.N) : N x y ↔ (∃ i, x = e i ∧ y = e (i + 1)) ∨ (x ∈ D ∧ (∀ i, e i ≠ x) ∧ y = x) := by
    refine or_congr ?_ (and_congr_right fun _ => and_congr_left fun _ => not_exists)
    show (∃ i, e i = fst (pair x y) ∧ e (i + 1) = snd (pair x y)) ↔ _
    rw [fst_pair, snd_pair]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1.symm, h2.symm⟩, fun ⟨i, h1, h2⟩ => ⟨i, h1.symm, h2.symm⟩⟩
  have out {x : 𝔐.N} (hx : x ∈ D) (h : ∀ i, e i ≠ x) (i : 𝔐.N) : Less L (e i) x := by
    rcases l.tot _ _ (eD i) hx with z | z | z
    · exact z
    · exact absurd z (h i)
    · obtain ⟨j, -, j2⟩ := ini' hx z; exact absurd j2.symm (h j)
  have P : PI L L N := by
    intro x x' y y' a b
    rcases (N_iff _ _).mp a with ⟨i, rfl, rfl⟩ | ⟨h1, h2, rfl⟩ <;> rcases (N_iff _ _).mp b with ⟨j, rfl, rfl⟩ | ⟨k1, k2, rfl⟩
    · exact ⟨lt'.trans ((add_lt_add_iff_right 1).symm.trans lt'.symm), ⟨fun q => by rw [inj q], fun q => by rw [add_right_cancel (inj q)]⟩⟩
    · exact ⟨iff_of_true (out k1 k2 i) (out k1 k2 _), iff_of_false (k2 i) (k2 _)⟩
    · exact ⟨iff_of_false (l.asymm (eD j) h1 (out h1 h2 j)) (l.asymm (eD _) h1 (out h1 h2 _)), iff_of_false (fun q => h2 j q.symm) fun q => h2 _ q.symm⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
  have tot (x : 𝔐.N) (hx : x ∈ D) : ∃ y, N x y := by
    by_cases h : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := h; exact ⟨_, (N_iff _ _).mpr (.inl ⟨i, rfl, rfl⟩)⟩
    · exact ⟨x, (N_iff _ _).mpr (.inr ⟨hx, fun i q => h ⟨i, q⟩, rfl⟩)⟩
  have dom {x y : 𝔐.N} (h : N x y) : x ∈ D ∧ y ∈ D ∧ ∃ u, u ∈ D ∧ Less L u y := by
    rcases (N_iff _ _).mp h with ⟨i, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact ⟨eD i, eD _, _, eD i, lt (lt_succ_self i)⟩
    · exact ⟨h1, h1, _, eD 0, out h1 h2 0⟩
  have back (y : 𝔐.N) (hy : y ∈ D) (h : ∃ u, u ∈ D ∧ Less L u y) : ∃ x, N x y := by
    by_cases q : ∃ i, e i = y
    · obtain ⟨i, rfl⟩ := q
      rcases zero_or_succ i with rfl | ⟨j, rfl⟩
      · obtain ⟨u, u1, u2⟩ := h
        obtain ⟨j, j1, -⟩ := ini' u1 u2; exact absurd j1 (not_lt_zero j)
      · exact ⟨_, (N_iff _ _).mpr (.inl ⟨j, rfl, rfl⟩)⟩
    · exact ⟨y, (N_iff _ _).mpr (.inr ⟨hy, fun i z => q ⟨i, z⟩, rfl⟩)⟩
  -- the map on names
  have pw {R : 𝔐.N → 𝔐.N → Prop} (P : PI L L R) (d : ∀ x y, R x y → y ∈ D) {s s' : 𝔐.N} (hs : s ∈ Pw D L) (h : SeqR R s s') : s' ∈ Pw D L := by
    have r {i : 𝔐.N} (hi : i < len s') := h.2.2.2 i (h.2.2.1 ▸ hi)
    exact ⟨h.2.1, fun i hi => d _ _ (r hi), fun i hi j hj q => hs.2.2 i (h.2.2.1 ▸ hi) j hj ((P _ _ _ _ (r (hj.trans hi)) (r hi)).1.mpr q)⟩
  have pwN := @pw N P fun _ _ h => (dom h).2.1
  have hW := (pw_lin l).dom
  obtain ⟨g, hg⟩ := fun1 (R := fun x y => (x ∈ Pw D L ∧ SeqR N x y) ∨ (¬ x ∈ Pw D L ∧ y = 0)) (Sig0.sig1 (.or (.and (Fn0.memF hW (.var 0)) (Fn0.seqR hN (.var 0) (.var 1))) (.and (.not (Fn0.memF hW (.var 0))) (Fn0.eqF (.var 1) (.const 0)))))
    (fun x => by
      by_cases hx : x ∈ Pw D L
      · obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i y => N (ent x i) y) (by bdd [hN.app2, Fn0.ent]) (len x) fun i hi => tot _ (hx.2.1 i hi)
        exact ⟨s, .inl ⟨hx, hx.1, s1, s2.symm, s3⟩⟩
      · exact ⟨0, .inr ⟨hx, rfl⟩⟩)
    fun x y z a b => by
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩
      exacts [P.eq a2 b2 rfl, absurd a1 b1, absurd b1 a1, a2.trans b2.symm]
  have rel {x : 𝔐.N} (hx : x ∈ Pw D L) : SeqR N x (g.val x) := ((hg x).resolve_right fun q => q.1 hx).2
  refine ⟨_, g, fun x hx => pwN hx (rel hx), fun a b c ha hb hc h => (add_PI P (rel ha) (rel hb) (rel hc)).mp h, fun a b ha hb h => P.lex (rel ha) (rel hb) h, fun y hy => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ i hi
    have r := rel hx
    exact (dom (r.2.2.2 i (r.2.2.1 ▸ hi))).2.2
  · obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i x => N x (ent y i)) (by bdd [hN.app2, Fn0.ent]) (len y) fun i hi => back _ (hy.2.1 i hi) (h i hi)
    have r : SeqR N s y := ⟨s1, hy.1, s2, fun i hi => s3 i (s2 ▸ hi)⟩
    have hs : s ∈ Pw D L := pw P.symm (fun _ _ h => (dom h).1) hy r.symm
    exact ⟨s, hs, P.eq (rel hs) r rfl⟩

/-- **ACA₀ ⇔ over every infinite well-order the map ω·ξ exists on all names**, in every model of RCA₀. -/
theorem ca_iff_mul : SigmaCA 𝔐 ↔ ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ G, ∃ g : IsFun G, MulF D L g.val :=
  ⟨fun A _ _ w t => mul_of_ca A w t, fun H => ca_of_first fun D L w t => by obtain ⟨G, g, F⟩ := H D L w t; exact first_of_mul w t g F⟩

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.ca_iff_mul
