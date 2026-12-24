import LogicUnity.CrossRepo.RoadWeakBaseRefLow

/-!
# WEAK BASE: ξ ↦ β + ξ, all β, one point

Points are linearly ordered, so for m = 1 the finite list has at most one type, and the theorem says that each nonempty set of points that is closed under types has a least element (`least_pt`; the theorem: `reb_one`).

* `Agr L B x a h`: the part of x from the place a on is not below β = B, and h is the first place where it differs from β. `add_agr`: B + z = q iff z is the part of q from this place on.
* **`typ_one`**: what the type of one point x shows. Let A be a set of places that contains 0 and with a and `Agr L B x a h` also a + h. If x′ has the same order of its exponents and the same facts `Agr` at the places in A, it has the type of x. The other relations of the exponents of x with those of β do not matter.
* `greedy`: in a set of points that agree on the first k₀ places, those with the least exponent at the place k₀ and with the least number of repetitions of it are below all others.
* `leaf`: a set of points that agree on the first k places and are free after them has a least element, by WO(ω^ω).
* **`least_pt`**, **`reb_one`**: finitely many steps `greedy`, a fixed number, and one step `leaf` give the least element. So WO(ω^ω) is enough for all β, without BΣ⁰₂.
* **`rebM_one`**: `RebM 𝔐 1 ↔ WO(ω^ω)`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Agreement with β -/

/-- The part of x from the place a on agrees with B at the first h places, and then B ends or x has the larger exponent. -/
def Agr (L : Set 𝔐.N) (B x a h : 𝔐.N) : Prop := h ≤ len B ∧ (a + h ≤ len x ∧ ((∀ i, i < h → ent x (a + i) = ent B i) ∧ (h = len B ∨ (h < len B ∧ (a + h < len x ∧ Less L (ent B h) (ent x (a + h)))))))

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N} (hB : B ∈ Pw D L)
include l
theorem agr_sig (B : 𝔐.N) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Agr L B (v 0) (v 1) (v 2) := by have := l.graph; unfold Agr; bdd [Fn0.len, Fn0.ent, Fn0.less this]
/-- In a name later exponents are not larger. -/
theorem pw_le {x i j : 𝔐.N} (hx : x ∈ Pw D L) (hi : i < len x) (h : j ≤ i) : ¬ Less L (ent x j) (ent x i) := by
  rcases h.eq_or_lt with rfl | h
  exacts [l.irr _ (hx.2.1 _ hi), hx.2.2 i hi j h]
theorem le_lt {x y z : 𝔐.N} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (h : ¬ Less L y x) (k : Less L y z) : Less L x z := by
  rcases l.tot _ _ hx hy with q | q | q
  exacts [l.tr _ _ _ hx hy hz q k, q ▸ k, absurd q h]
theorem lt_le {x y z : 𝔐.N} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (h : Less L x y) (k : ¬ Less L z y) : Less L x z := by
  rcases l.tot _ _ hy hz with q | q | q
  exacts [l.tr _ _ _ hx hy hz h q, q ▸ h, absurd q k]
include hB
theorem agr_uniq {x a h h' : 𝔐.N} (k : Agr L B x a h) (k' : Agr L B x a h') : h = h' := by
  have key {h h' : 𝔐.N} (k : Agr L B x a h) (k' : Agr L B x a h') : ¬ h < h' := fun q => by
    rcases k.2.2.2 with e | ⟨e, -, f⟩
    · exact absurd (q.trans_le k'.1) (e ▸ RCA0.irrefl _)
    · rw [k'.2.2.1 h q] at f; exact l.irr _ (hB.2.1 h e) f
  exact le_antisymm (not_lt.mp (key k' k)) (not_lt.mp (key k k'))
/-- **B + z = q iff z is the part of q after the agreement with B.** -/
theorem add_agr {q z : 𝔐.N} (hq : q ∈ Pw D L) (hz : IsSeq z) : AddR L B z q ↔ ∃ h, Agr L B q 0 h ∧ TailR q h z := by
  constructor
  · rintro (⟨e, rfl⟩ | ⟨n0, k, k1, k2, k3, k4, k5⟩)
    · exact ⟨len q, ⟨le_rfl, by rw [_root_.zero_add], fun i _ => by rw [_root_.zero_add], .inl rfl⟩, hz, by rw [e, _root_.add_zero], fun i hi => absurd (e ▸ hi) (not_lt_zero i)⟩
    · have z0 := pos_iff_ne_zero.mpr n0
      have kq : k < len q := k3 ▸ lt_add_of_pos_right _ z0
      refine ⟨k, ⟨k2.1, by rw [_root_.zero_add]; exact kq.le, fun i hi => by rw [_root_.zero_add]; exact k4 i hi, ?_⟩, hz, k3.symm, fun i hi => (k5 i hi).symm⟩
      rcases k2.1.eq_or_lt with e | e
      · exact .inl e
      · refine .inr ⟨e, by rwa [_root_.zero_add], ?_⟩
        have := k5 0 z0
        rw [_root_.add_zero] at this
        rw [_root_.zero_add, this]; exact k2.2.2 k e le_rfl
  · rintro ⟨h, ⟨h1, h2, h3, h4⟩, -, t1, t2⟩
    simp only [_root_.zero_add] at h2 h3 h4
    by_cases n0 : len z = 0
    · refine .inl ⟨n0, ?_⟩
      rw [n0, _root_.add_zero] at t1
      have e : h = len B := h4.resolve_right fun k => k.2.1.ne t1
      exact seq_ext hq.1 hB.1 (t1.symm.trans e) fun i hi => h3 i (t1.symm ▸ hi)
    · have z0 := pos_iff_ne_zero.mpr n0
      have hq0 : h < len q := t1 ▸ lt_add_of_pos_right _ z0
      have e0 : ent z 0 = ent q h := by rw [t2 0 z0, _root_.add_zero]
      refine .inr ⟨n0, h, (lt_succ_le _ _).mpr h1, ⟨h1, fun i hi => ?_, fun i hi hi' => ?_⟩, t1.symm, h3, fun i hi => (t2 i hi).symm⟩
      · rw [e0, ← h3 i hi]; exact hq.2.2 h hq0 i hi
      · rw [e0]
        rcases h4 with e | ⟨e, -, f⟩
        · exact absurd e (hi'.trans_lt hi).ne
        · exact le_lt l (hB.2.1 i hi) (hB.2.1 h e) (hq.2.1 h hq0) (pw_le l hB hi hi') f
/-- q is not below B iff there is such a place. -/
theorem not_lt_agr {q : 𝔐.N} (hq : q ∈ Pw D L) : ¬ LexS L q B ↔ ∃ h, Agr L B q 0 h := by
  rw [← val_iff l hB hq]
  constructor
  · rintro ⟨z, hz, a⟩; obtain ⟨h, h1, -⟩ := (add_agr l hB hq hz.1).mp a; exact ⟨h, h1⟩
  · rintro ⟨h, k⟩
    obtain ⟨z, hz⟩ := tail_ex (s := q) (k := h) (by have := k.2.1; rwa [_root_.zero_add] at this)
    exact ⟨z, hz.pw hq, (add_agr l hB hq hz.1).mpr ⟨h, k, hz⟩⟩
omit hB l
/-- The agreement of a part of x. -/
theorem agr_seg {x q a h : 𝔐.N} (le : a + len q ≤ len x) (e : ∀ i, i < len q → ent q i = ent x (a + i)) : Agr L B q 0 h ↔ Agr L B x a h ∧ (h ≤ len q ∧ (h < len B → h < len q)) := by
  unfold Agr; simp only [_root_.zero_add]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, (add_le_add_right h2 a).trans le, fun i hi => (e i (hi.trans_le h2)).symm.trans (h3 i hi), h4.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, (add_lt_add_right a2 a).trans_le le, by rwa [← e h a2]⟩⟩, h2, fun k => ?_⟩
    rcases h4 with e | e
    · exact absurd k (e ▸ RCA0.irrefl _)
    · exact e.2.1
  · rintro ⟨⟨h1, h2, h3, h4⟩, k1, k2⟩
    exact ⟨h1, k1, fun i hi => (e i (hi.trans_le k1)).trans (h3 i hi), h4.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, k2 a1, by rwa [e h (k2 a1)]⟩⟩
end

/-! ### What the type of one point shows -/

/-- The exponents of x go to those of x′. -/
def Rx (x x' u v : 𝔐.N) : Prop := ∃ i, i < len x ∧ (ent x i = u ∧ ent x' i = v)
theorem rx_sig (x x' : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rx x x' (v 0) (v 1) := by unfold Rx; bdd [Fn0.len, Fn0.ent]

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N} (hB : B ∈ Pw D L) {x x' : 𝔐.N} (hx : x ∈ Pw D L) (hx' : x' ∈ Pw D L) (el : len x' = len x)
  (ho : ∀ i, i < len x → ∀ j, j < len x → (Less L (ent x i) (ent x j) ↔ Less L (ent x' i) (ent x' j)))
include l hx hx' el ho
theorem rx_PI : PI L L (Rx x x') := by
  rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, rfl, rfl⟩
  have e1 := ho i hi j hj; have e2 := ho j hj i hi
  have d1 := hx.2.1 i hi; have d2 := hx.2.1 j hj; have d1' := hx'.2.1 i (el ▸ hi); have d2' := hx'.2.1 j (el ▸ hj)
  refine ⟨e1, fun e => ?_, fun e => ?_⟩
  · rcases l.tot _ _ d1' d2' with z | z | z
    exacts [absurd (e1.mpr z) (e ▸ l.irr _ d1), z, absurd (e2.mpr z) (e ▸ l.irr _ d1)]
  · rcases l.tot _ _ d1 d2 with z | z | z
    exacts [absurd (e1.mp z) (e ▸ l.irr _ d1'), z, absurd (e2.mp z) (e ▸ l.irr _ d1')]
include hB
/-- **The type of a point x is given by the order of its exponents and by its agreements with β at the places in A.** -/
theorem typ_one {A : 𝔐.N → Prop} (hA : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A (v 0)) (A0 : A 0) (cl : ∀ a, A a → ∀ h, Agr L B x a h → A (a + h)) (same : ∀ a, A a → ∀ h, Agr L B x a h ↔ Agr L B x' a h)
    {s s' t : 𝔐.N} (hs : Pts D L 1 s) (hs' : Pts D L 1 s') (e : ent s 0 = x) (e' : ent s' 0 = x') (h : TypB D L B s t) : TypB D L B s' t := by
  have P := rx_PI l hx hx' el ho
  have hR := rx_sig x x'
  -- a closed set: the parts of x that begin at a place in A
  let S (z : 𝔐.N) : Prop := z ∈ Pw D L ∧ ∃ a, a < len x + 1 ∧ (A a ∧ (a + len z ≤ len x ∧ ∀ i, i < len z → ent z i = ent x (a + i)))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [Fn0.memF (pw_lin l).dom, hA.app1, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (x + 1) x
  obtain ⟨y, y1, y2⟩ := closed_mk l hB hS (fun z h => h.1) (b := w)
    (fun z h => by
      obtain ⟨h1, a, -, -, h2, h3⟩ := h
      exact hw.bd h1.1 ((le_add_self.trans h2).trans (len_le _)) fun i hi => by rw [h3 i hi]; exact (lt_succ_le _ _).mpr (ent_le _ _))
    ⟨pw_nil, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), A0, by rw [len_zero, _root_.add_zero]; exact _root_.zero_le, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
    (fun q z ⟨h1, a, a1, a2, a3, a4⟩ hz le e => ⟨pw_pre hz h1 le e, a, a1, a2, (add_le_add_right le a).trans a3, fun i hi => (e i hi).trans (a4 i (hi.trans_le le))⟩)
    (fun q z ⟨h1, a, a1, a2, a3, a4⟩ hz k => by
      obtain ⟨h, k1, -, k2, k3⟩ := (add_agr l hB h1 hz.1).mp k
      have k4 := ((agr_seg (B := B) (L := L) a3 a4).mp k1).1
      have le : a + h + len z ≤ len x := by rw [_root_.add_assoc, k2]; exact a3
      refine ⟨hz, a + h, (lt_succ_le _ _).mpr (le_self_add.trans le), cl a a2 h k4, le, fun i hi => ?_⟩
      rw [k3 i hi, a4 _ (k2 ▸ add_lt_add_right hi h), _root_.add_assoc])
  have yS (p : 𝔐.N) (hp : p < len y) := (y2 _).mp ⟨p, hp, rfl⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR (Rx x x') (ent y p) z) (by bdd [Fn0.seqR hR, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨h1, a, a1, a2, a3, a4⟩ := yS p hp
    obtain ⟨z, z1, z2, z3⟩ := seq_fn (g := fun i => ent x' (a + i)) (by bdd [Fn0.ent]) (len (ent y p))
    exact ⟨z, h1.1, z1, z2.symm, fun i hi => ⟨a + i, (add_lt_add_right hi a).trans_le a3, (a4 i hi).symm, (z3 i hi).symm⟩⟩
  have cD {p : 𝔐.N} (hp : p < len y) (i : 𝔐.N) (hi : i < len (ent y p)) : ent (ent c p) i ∈ D := by
    obtain ⟨j, hj, -, e⟩ := (c3 p hp).2.2.2 i hi; rw [← e]; exact hx'.2.1 j (el ▸ hj)
  have cp {p : 𝔐.N} (hp : p < len y) : ent c p ∈ Pw D L := PI.pw P (c3 p hp) (yS p hp).1 fun i hi => cD hp i ((c3 p hp).2.2.1 ▸ hi)
  -- the agreements of the members and of their images
  have ag {q : 𝔐.N} (hq : q < len y) (h : 𝔐.N) : Agr L B (ent y q) 0 h ↔ Agr L B (ent c q) 0 h := by
    obtain ⟨h1, a, a1, a2, a3, a4⟩ := yS q hq
    obtain ⟨-, -, b1, b2⟩ := c3 q hq
    have b3 (i : 𝔐.N) (hi : i < len (ent c q)) : ent (ent c q) i = ent x' (a + i) := by
      have hi := b1.symm ▸ hi
      have hj := (add_lt_add_right hi a).trans_le a3
      exact ((P _ _ _ _ (b2 i hi) ⟨a + i, hj, rfl, rfl⟩).2).mp (a4 i hi)
    rw [agr_seg a3 a4, agr_seg (x := x') (a := a) (by rw [← b1, el]; exact a3) b3, same a a2 h, b1]
  have F : CopF D L B y c := by
    refine ⟨⟨c1, c2⟩, fun p hp => ⟨(c3 p hp).2.1, (c3 p hp).2.2.1.symm, cD hp⟩, fun p hp i hi q hq j hj => (P _ _ _ _ ((c3 p hp).2.2.2 i hi) ((c3 q hq).2.2.2 j hj)).1, fun p hp q hq => ?_, fun q hq => ?_⟩
    · rw [add_agr l hB (yS q hq).1 (yS p hp).1.1, add_agr l hB (cp hq) (cp hp).1]
      refine exists_congr fun h => ?_
      rw [ag hq]
      refine and_congr_right fun k => ?_
      have le : h ≤ len (ent c q) := by have := k.2.1; rwa [_root_.zero_add] at this
      constructor
      · intro t
        obtain ⟨z, hz⟩ := tail_ex le
        exact (P.eq (t.rel hz (c3 q hq)) (c3 p hp) rfl) ▸ hz
      · intro t
        obtain ⟨z, hz⟩ := tail_ex (s := ent y q) (k := h) ((c3 q hq).2.2.1 ▸ le)
        exact (P.symm.eq (hz.rel t (c3 q hq)).symm (c3 p hp).symm rfl) ▸ hz
    · refine not_iff_not.mp ?_
      rw [not_lt_agr l hB (yS q hq).1, not_lt_agr l hB (cp hq)]
      exact exists_congr fun h => ag hq h
  have K := F.cop l y1.tup hB
  have hc := copB_closed l hB y1 K
  obtain ⟨Q, hQ⟩ := datB_ex l hB y1.tup.dom
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  obtain ⟨p, hp, ep⟩ := (y2 x).mpr ⟨hx, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), A0, by rw [_root_.zero_add], fun i _ => by rw [_root_.zero_add]⟩
  obtain ⟨σ, s1, s2, s3⟩ := one_term p
  refine typB_inv l hB y1 hc hQ ((dat_iff hQ hc.tup).mpr K) ⟨s1, s2.trans hs.2.1.symm, fun i hi => ?_⟩ ⟨s1, s2.trans hs'.2.1.symm, fun i hi => ?_⟩ h
  · obtain rfl := lt_one (hs.2.1 ▸ hi)
    rw [s3, e]; exact ⟨hp, ep⟩
  · obtain rfl := lt_one (hs'.2.1 ▸ hi)
    rw [s3, e']
    refine ⟨c2.symm ▸ hp, P.eq (c3 p hp) ?_ ep⟩
    exact ⟨hx.1, hx'.1, el.symm, fun i hi => ⟨i, hi, rfl, rfl⟩⟩
end

/-! ### One step -/

section
variable {D L : Set 𝔐.N} (w : WO D L) {C : 𝔐.N → Prop} (hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0)) (sub : ∀ x, C x → x ∈ Pw D L)

/-- The points of C with the exponent v at the places k₀, …, k₁ − 1 and smaller ones after them. -/
def Stp (L : Set 𝔐.N) (C : 𝔐.N → Prop) (k₀ k₁ v x : 𝔐.N) : Prop := C x ∧ (k₁ ≤ len x ∧ ((∀ i, i < k₁ → k₀ ≤ i → ent x i = v) ∧ ∀ i, i < len x → k₁ ≤ i → Less L (ent x i) v))
include w hC sub
theorem stp_sig (k₀ k₁ v : 𝔐.N) : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => Stp L C k₀ k₁ v (w 0) := by have := w.graph; unfold Stp; bdd [hC.app1, Fn0.len, Fn0.ent, Fn0.less this]

/-- **The least exponent at the place k₀, and the least number of repetitions.** -/
theorem greedy {k₀ a : 𝔐.N} (ha : C a) (long : ∀ x, C x → k₀ < len x) (agr : ∀ x y, C x → C y → ∀ i, i < k₀ → ent x i = ent y i) :
    ∃ v k₁, k₀ < k₁ ∧ v ∈ D ∧ (∃ x, Stp L C k₀ k₁ v x) ∧ ∀ x, Stp L C k₀ k₁ v x → ∀ y, C y → ¬ Stp L C k₀ k₁ v y → LexS L x y := by
  have l := w.toLin
  obtain ⟨x₀, hx₀, mn⟩ := w.min_val hC (g := fun x => ent x k₀) (by bdd [Fn0.ent]) (fun x h => (sub x h).2.1 _ (long x h)) ha
  obtain ⟨v, hv⟩ : ∃ v, v = ent x₀ k₀ := ⟨_, rfl⟩
  have vD : v ∈ D := hv ▸ (sub _ hx₀).2.1 _ (long _ hx₀)
  -- the number of repetitions
  let Rp (c x : 𝔐.N) : Prop := C x ∧ ((k₀ < c ∧ c ≤ len x) ∧ ((∀ i, i < c → k₀ ≤ i → ent x i = v) ∧ (c = len x ∨ (c < len x ∧ ¬ ent x c = v))))
  have hRp : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => Rp (w 0) (w 1) := by simp only [Rp]; bdd [hC.app1, Fn0.len, Fn0.ent]
  have rp {x : 𝔐.N} (h : C x) (e : ent x k₀ = v) : ∃ c, Rp c x := by
    obtain ⟨c, c1, c2⟩ := sig_least (P := fun c => k₀ < c ∧ (c = len x ∨ (c < len x ∧ ¬ ent x c = v))) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) ⟨long x h, .inl rfl⟩
    have cl : c ≤ len x := c1.2.elim le_of_eq fun h => h.1.le
    refine ⟨c, h, ⟨c1.1, cl⟩, fun i hi hk => ?_, c1.2⟩
    rcases hk.eq_or_lt with rfl | hk
    · exact e
    · by_contra q; exact c2 i hi ⟨hk, .inr ⟨hi.trans_le cl, q⟩⟩
  have toS {c x : 𝔐.N} (h : Rp c x) : Stp L C k₀ c v x := by
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    refine ⟨h1, h3, h4, fun i hi ci => ?_⟩
    have hp := sub x h1
    obtain ⟨c0, q⟩ := h5.resolve_left fun e => absurd (ci.trans_lt hi) (e ▸ RCA0.irrefl _)
    have a : Less L (ent x c) v := by
      have := hp.2.2 c c0 k₀ h2
      rw [h4 k₀ h2 le_rfl] at this
      rcases l.tot _ _ (hp.2.1 c c0) vD with z | z | z
      exacts [z, absurd z q, absurd z this]
    exact le_lt l (hp.2.1 i hi) (hp.2.1 c c0) vD (pw_le l hp hi ci) a
  obtain ⟨c₀, h₀⟩ := rp hx₀ hv.symm
  obtain ⟨k₁, ⟨x₁, h₁⟩, m₁⟩ := sig_least (P := fun c => ∃ x, Rp c x) (Sig1.mk (R := fun w x => Rp (w 0) x) (by exact hRp.app2 (.var 1) (.var 0))) ⟨x₀, h₀⟩
  refine ⟨v, k₁, h₁.2.1.1, vD, ⟨x₁, toS h₁⟩, fun x ⟨x1, x2, x3, x4⟩ y hy ny => ?_⟩
  have k01 := h₁.2.1.1
  have hyD := (sub y hy).2.1 _ (long y hy)
  rcases l.tot _ _ vD hyD with z | z | z
  · exact ⟨k₀, long y hy, (long x x1).le, agr x y x1 hy, .inr ⟨long x x1, by rw [x3 k₀ k01 le_rfl]; exact z⟩⟩
  · obtain ⟨c, hc⟩ := rp hy z.symm
    have le : k₁ ≤ c := not_lt.mp fun q => m₁ c q ⟨y, hc⟩
    rcases le.eq_or_lt with rfl | q
    · exact absurd (toS hc) ny
    · have ky := q.trans_le hc.2.1.2
      refine ⟨k₁, ky, x2, fun i hi => ?_, ?_⟩
      · rcases lt_or_ge i k₀ with g | g
        · exact agr x y x1 hy i g
        · rw [x3 i hi g, hc.2.2.1 i (hi.trans q) g]
      · rcases x2.eq_or_lt with e | e
        · exact .inl e
        · exact .inr ⟨e, by rw [hc.2.2.1 k₁ q k01.le]; exact x4 k₁ e le_rfl⟩
  · exact absurd (hv ▸ z) (mn y hy)

/-- **Points that agree on the first k places and are free after them**: there is a least one. -/
theorem leaf (W : WOo 𝔐) {k a : 𝔐.N} (ha : C a) (long : ∀ x, C x → k ≤ len x) (agr : ∀ x y, C x → C y → ∀ i, i < k → ent x i = ent y i) (free : ∀ x, C x → ∀ i, i < len x → k ≤ i → ∀ j, j < k → Less L (ent x i) (ent x j))
    (inv : ∀ x x', C x → x' ∈ Pw D L → len x' = len x → (∀ i, i < k → ent x' i = ent x i) → (∀ i, i < len x → ∀ j, j < len x → (Less L (ent x i) (ent x j) ↔ Less L (ent x' i) (ent x' j))) →
      (∀ i, i < len x → ¬ Less L (ent x i) (ent x' i)) → C x') : ∃ ρ, C ρ ∧ ∀ x, C x → ¬ LexS L x ρ := by
  have l := w.toLin
  have ln := nlt_lin (𝔐 := 𝔐)
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  -- the canonical form of the part after k: z = (e, (κ, s))
  let K (x e κ s : 𝔐.N) : Prop := Pts D L 1 s ∧ (TailR x k (ent s 0) ∧ (Tup D L (len e) e ∧ (Res.Can 1 (len e) κ ∧ Img 1 e κ s)))
  have hK : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => K (v 0) (v 1) (v 2) (v 3) := by
    simp only [K]; unfold Pts Res.Can Pts Img SeqR At TailR
    bdd [Fn0.memF (pw_lin l).dom, Fn0.memF (pw_lin ln).dom, Fn0.tup l, Fn0.isSeq, Fn0.len, Fn0.ent]
  have Kex {x : 𝔐.N} (h : C x) : ∃ e κ s, K x e κ s := by
    obtain ⟨t, ht⟩ := tail_ex (long x h)
    obtain ⟨s, s1, s2, s3⟩ := one_term t
    have hs : Pts D L 1 s := ⟨s1, s2, fun i hi => by obtain rfl := lt_one hi; rw [s3]; exact ht.pw (sub x h)⟩
    obtain ⟨e, κ, h1, h2, h3⟩ := Res.can_ex l hs
    exact ⟨e, κ, s, hs, s3.symm ▸ ht, h1, h2, h3⟩
  obtain ⟨e₁, κ₁, s₁, h₁⟩ := Kex ha
  obtain ⟨z₀, ⟨c₀, h₀⟩, mn⟩ := W.min_val (S := fun z => C (fst z) ∧ K (fst z) (fst (snd z)) (fst (snd (snd z))) (snd (snd (snd z)))) (by bdd [hC.app1, hK.app4, Fn0.fst, Fn0.snd]) (g := fun z => ent (fst (snd (snd z))) 0) (by bdd [Fn0.ent, Fn0.fst, Fn0.snd])
    (fun z h => h.2.2.2.2.1.1.2.2 0 one) (a := pair a (pair e₁ (pair κ₁ s₁))) (by simp only [fst_pair, snd_pair]; exact ⟨ha, h₁⟩)
  generalize fst z₀ = x₀ at c₀ h₀; generalize fst (snd z₀) = e₀ at h₀; generalize fst (snd (snd z₀)) = κ₀ at h₀ mn; generalize snd (snd (snd z₀)) = s₀ at h₀
  have mn {x e κ s : 𝔐.N} (h : C x) (k : K x e κ s) : Abv (NLt 𝔐) 1 κ₀ κ := fun i hi => by
    obtain rfl := lt_one hi
    have := mn (pair x (pair e (pair κ s))) (by simp only [fst_pair, snd_pair]; exact ⟨h, k⟩)
    simp only [fst_pair, snd_pair] at this
    exact fun q => this (lexL.mpr q)
  obtain ⟨ps, tl, te, ca, im⟩ := h₀
  -- the first elements of the well-order as exponents
  obtain ⟨u, ρ, hu, hρ, hi, -⟩ := low_ex w ca te ca ps im (mn c₀ ⟨ps, tl, te, ca, im⟩)
  have below {x : 𝔐.N} (h : C x) : ∃ t, TailR x k t ∧ ¬ LexS L t (ent ρ 0) := by
    obtain ⟨e, κ, s, h1, h2, h3, h4, h5⟩ := Kex h
    obtain ⟨u', ρ', a1, a2, a3, a4⟩ := low_ex w ca h3 h4 h1 h5 (mn h ⟨h1, h2, h3, h4, h5⟩)
    have : u' = u := seq_ext a1.1.seq hu.1.seq (a1.1.len.trans hu.1.len.symm) fun i hi => least_agree l a1 hu le_rfl i (a1.1.len ▸ hi)
    subst this
    refine ⟨_, h2, ?_⟩
    have := PI.eq (at_PI l (LeastTup.self hu)) (hi 0 one) (a3 0 one) rfl
    rw [this]; exact a4 0 one
  obtain ⟨-, r1, r2, r3⟩ := hi 0 one
  obtain ⟨-, i1, i2, i3⟩ := im 0 one
  obtain ⟨t1, t2, t3⟩ := tl
  have er : len (ent ρ 0) = len (ent s₀ 0) := r2.symm.trans i2
  have hρ0 := hρ.2.2 0 one
  have hs0 := ps.2.2 0 one
  have hx₀ := sub x₀ c₀
  have low (j : 𝔐.N) (hj : j < len (ent s₀ 0)) : ¬ Less L (ent (ent s₀ 0) j) (ent (ent ρ 0) j) := by
    have hj := i2.symm ▸ hj
    obtain ⟨a1, a2⟩ := r3 j hj; obtain ⟨b1, b2⟩ := i3 j hj
    rw [← a2, ← b2]
    exact hu.2 e₀ te _ (hu.1.len ▸ a1)
  have ordr (i j : 𝔐.N) (hi : i < len (ent s₀ 0)) (hj : j < len (ent s₀ 0)) : Less L (ent (ent s₀ 0) i) (ent (ent s₀ 0) j) ↔ Less L (ent (ent ρ 0) i) (ent (ent ρ 0) j) := by
    have hi := i2.symm ▸ hi; have hj := i2.symm ▸ hj
    exact ((at_PI l te) _ _ _ _ (i3 i hi) (i3 j hj)).1.symm.trans ((at_PI l (LeastTup.self hu)) _ _ _ _ (r3 i hi) (r3 j hj)).1
  -- the point
  have split {i : 𝔐.N} (hi : i < len x₀) : i < k ∨ ∃ j, j < len (ent s₀ 0) ∧ i = k + j := by
    rcases lt_or_ge i k with h | h
    · exact .inl h
    · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
      exact .inr ⟨j, (add_lt_add_iff_left k).mp (t2 ▸ hi), rfl⟩
  obtain ⟨x, x1, x2, x3⟩ := exists_seq (R := fun i v => (i < k ∧ v = ent x₀ i) ∨ ∃ j, j < len (ent s₀ 0) ∧ (i = k + j ∧ v = ent (ent ρ 0) j)) (by bdd [Fn0.len, Fn0.ent]) (len x₀) fun i hi => by
    rcases split hi with h | ⟨j, hj, e⟩
    exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨j, hj, e, rfl⟩⟩]
  have xa {i : 𝔐.N} (hi : i < k) : ent x i = ent x₀ i := by
    rcases x3 i (hi.trans_le (long _ c₀)) with h | ⟨j, -, e, -⟩
    · exact h.2
    · exact absurd (le_self_add.trans_eq e.symm) (not_le.mpr hi)
  have xb {j : 𝔐.N} (hj : j < len (ent s₀ 0)) : ent x (k + j) = ent (ent ρ 0) j := by
    rcases x3 (k + j) (t2 ▸ add_lt_add_right hj k) with h | ⟨j', -, e, h⟩
    · exact absurd h.1 (not_lt.mpr le_self_add)
    · rw [h, add_left_cancel e]
  have xD (i : 𝔐.N) (hi : i < len x₀) : ent x i ∈ D := by
    rcases split hi with h | ⟨j, hj, rfl⟩
    · rw [xa h]; exact hx₀.2.1 i hi
    · rw [xb hj]; exact hρ0.2.1 j (er ▸ hj)
  have xle (i : 𝔐.N) (hi : i < len x₀) : ¬ Less L (ent x₀ i) (ent x i) := by
    rcases split hi with h | ⟨j, hj, rfl⟩
    · rw [xa h]; exact l.irr _ (hx₀.2.1 i hi)
    · rw [xb hj, ← t3 j hj]; exact low j hj
  have fr {i j : 𝔐.N} (hi : i < len x₀) (h : k ≤ i) (hj : j < k) : Less L (ent x₀ i) (ent x₀ j) ∧ Less L (ent x i) (ent x j) := by
    have a := free x₀ c₀ i hi h j hj
    have jl := hj.trans_le (long _ c₀)
    exact ⟨a, by rw [xa hj]; exact le_lt l (xD i hi) (hx₀.2.1 i hi) (hx₀.2.1 j jl) (xle i hi) a⟩
  have xo (i : 𝔐.N) (hi : i < len x₀) (j : 𝔐.N) (hj : j < len x₀) : Less L (ent x₀ i) (ent x₀ j) ↔ Less L (ent x i) (ent x j) := by
    rcases split hi with h | ⟨i, hi', rfl⟩ <;> rcases split hj with h' | ⟨j, hj', rfl⟩
    · rw [xa h, xa h']
    · obtain ⟨a, b⟩ := fr hj le_self_add h
      exact iff_of_false (l.asymm (hx₀.2.1 _ hj) (hx₀.2.1 _ hi) a) (l.asymm (xD _ hj) (xD _ hi) b)
    · exact iff_of_true (fr hi le_self_add h').1 (fr hi le_self_add h').2
    · rw [xb hi', xb hj', ← t3 i hi', ← t3 j hj']; exact ordr i j hi' hj'
  have hx : x ∈ Pw D L := ⟨x1, fun i hi => xD i (x2 ▸ hi), fun i hi j hj q => hx₀.2.2 i (x2 ▸ hi) j hj ((xo j (hj.trans (x2 ▸ hi)) i (x2 ▸ hi)).mpr q)⟩
  have cx := inv x₀ x c₀ hx x2 (fun i hi => xa hi) xo xle
  refine ⟨x, cx, fun y hy ⟨q, q1, q2, q3, q4⟩ => ?_⟩
  have ag := agr y x hy cx
  rcases split (x2 ▸ q1) with h | ⟨j, hj, rfl⟩
  · rcases q4 with e | ⟨-, e⟩
    · exact absurd (h.trans_le (long y hy)) (e ▸ RCA0.irrefl _)
    · rw [ag q h] at e; exact l.irr _ (hx.2.1 q q1) e
  · obtain ⟨t, ⟨a1, a2, a3⟩, a4⟩ := below hy
    have jt : j ≤ len t := (add_le_add_iff_left k).mp (a2 ▸ q2)
    refine a4 ⟨j, er ▸ hj, jt, fun i hi => ?_, ?_⟩
    · rw [a3 i (hi.trans_le jt), q3 (k + i) (add_lt_add_right hi k), xb (hi.trans hj)]
    · rcases q4 with e | ⟨h, e⟩
      · exact .inl (add_left_cancel (e.trans a2.symm))
      · have h : j < len t := (add_lt_add_iff_left k).mp (a2 ▸ h)
        exact .inr ⟨h, by rwa [a3 j h, ← xb hj]⟩
end

/-! ### The least point of a set that is closed under types -/

section
variable {D L : Set 𝔐.N}
/-- A subset that lies below the rest: its least element is the least one. -/
theorem glue (l : Lin D L) {C E : 𝔐.N → Prop} (sub : ∀ x, C x → x ∈ Pw D L) (EC : ∀ x, E x → C x) (lo : ∀ x, E x → ∀ y, C y → ¬ E y → LexS L x y) (h : ∃ ρ, E ρ ∧ ∀ x, E x → ¬ LexS L x ρ) : ∃ ρ, C ρ ∧ ∀ x, C x → ¬ LexS L x ρ := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨ρ, EC _ h1, fun x hx q => ?_⟩
  by_cases e : E x
  · exact h2 x e q
  · exact (pw_lin l).asymm (sub _ (EC _ h1)) (sub _ hx) (lexL.mpr (lo ρ h1 x hx e)) (lexL.mpr q)

/-- The shape: c times the exponent v, then smaller ones. -/
def Shp (L : Set 𝔐.N) (c v x : 𝔐.N) : Prop := c ≤ len x ∧ ((∀ i, i < c → ent x i = v) ∧ ∀ i, i < len x → c ≤ i → Less L (ent x i) v)
theorem stp_iff {C : 𝔐.N → Prop} {c v x : 𝔐.N} : Stp L C 0 c v x ↔ C x ∧ Shp L c v x :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ⟨fun h i hi => h i hi _root_.zero_le, fun h i hi _ => h i hi⟩

variable (l : Lin D L) {B : 𝔐.N} (hB : B ∈ Pw D L)
include l
/-- The shape goes to a point with smaller exponents and the same first ones. -/
theorem stp_inv {C : 𝔐.N → Prop} {k₀ k₁ v x x' : 𝔐.N} (hv : v ∈ D) (h : Stp L C k₀ k₁ v x) (hx : x ∈ Pw D L) (hx' : x' ∈ Pw D L) (c : C x') (e : len x' = len x) (ag : ∀ i, i < k₁ → ent x' i = ent x i) (le : ∀ i, i < len x → ¬ Less L (ent x i) (ent x' i)) : Stp L C k₀ k₁ v x' :=
  ⟨c, e ▸ h.2.1, fun i hi q => (ag i hi).trans (h.2.2.1 i hi q), fun i hi q => le_lt l (hx'.2.1 i hi) (hx.2.1 i (e ▸ hi)) hv (le i (e ▸ hi)) (h.2.2.2 i (e ▸ hi) q)⟩
include hB
/-- Two points that agree on the first a places: if only y is not below B from there on, x is below y. -/
theorem agr_low {x y a h : 𝔐.N} (hx : x ∈ Pw D L) (hy : y ∈ Pw D L) (ax : a ≤ len x) (ag : ∀ i, i < a → ent x i = ent y i) (n : ∀ h, ¬ Agr L B x a h) (k : Agr L B y a h) : LexS L x y := by
  have ay : a ≤ len y := le_self_add.trans k.2.1
  obtain ⟨t, ht⟩ := tail_ex ax; obtain ⟨u, hu⟩ := tail_ex ay
  have pt := ht.pw hx; have pu := hu.pw hy
  have L' := pw_lin l
  have t1 : LexS L t B := by
    by_contra c
    obtain ⟨h', k'⟩ := (not_lt_agr l hB pt).mp c
    exact n h' ((agr_seg ht.2.1.le ht.2.2).mp k').1
  have u1 : ¬ LexS L u B := (not_lt_agr l hB pu).mpr ⟨h, (agr_seg hu.2.1.le hu.2.2).mpr ⟨k, (add_le_add_iff_left a).mp (hu.2.1.symm ▸ k.2.1), fun q => (add_lt_add_iff_left a).mp (hu.2.1.symm ▸ (k.2.2.2.resolve_left q.ne).2.1)⟩⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := lexL.mp (lt_le L' pt hB pu (lexL.mpr t1) fun z => u1 (lexL.mp z))
  refine ⟨a + q, hu.2.1 ▸ add_lt_add_right q1 a, ht.2.1 ▸ add_le_add_right q2 a, fun i hi => ?_, ?_⟩
  · rcases lt_or_ge i a with g | g
    · exact ag i g
    · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp g
      have hj := (add_lt_add_iff_left a).mp hi
      rw [← ht.2.2 j (hj.trans_le q2), ← hu.2.2 j (hj.trans q1)]; exact q3 j hj
  · rcases q4 with e | ⟨e, f⟩
    · exact .inl (by rw [e]; exact ht.2.1)
    · exact .inr ⟨ht.2.1 ▸ add_lt_add_right e a, by rwa [← ht.2.2 q e, ← hu.2.2 q q1]⟩
/-- The longer agreement gives the smaller point. -/
theorem agr_long {x y a h h' : 𝔐.N} (ag : ∀ i, i < a → ent x i = ent y i) (k : Agr L B x a h) (k' : Agr L B y a h') (q : h' < h) : LexS L x y := by
  obtain ⟨-, a2, a3⟩ := k'.2.2.2.resolve_left (q.trans_le k.1).ne
  have x1 := (add_lt_add_right q a).trans_le k.2.1
  refine ⟨a + h', a2, x1.le, fun i hi => ?_, .inr ⟨x1, by rw [k.2.2.1 h' q]; exact a3⟩⟩
  rcases lt_or_ge i a with g | g
  · exact ag i g
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp g
    have hj := (add_lt_add_iff_left a).mp hi
    rw [k.2.2.1 j (hj.trans q), k'.2.2.1 j hj]

/-- **Points c·v + … with v the first exponent of B**, B = μ·v + …, c = d + μ: every agreement with B is given by the one at the place d. -/
theorem shp_agr {v c d μ x : 𝔐.N} (hx : x ∈ Pw D L) (S : Shp L c v x) (e : d + μ = c) (μ1 : μ ≤ len B) (μ2 : ∀ i, i < μ → ent B i = v) (μ3 : μ = len B ∨ (μ < len B ∧ Less L (ent B μ) v)) (μ0 : 0 < μ) :
    (∀ a h, Agr L B x a h → μ ≤ h) ∧ ((∀ a, a + μ < c → Agr L B x a μ) ∧ ∀ a h, c < a + μ → ¬ Agr L B x a h) := by
  obtain ⟨S1, S2, S3⟩ := S
  have vD : v ∈ D := μ2 0 μ0 ▸ hB.2.1 0 (μ0.trans_le μ1)
  have top {i : 𝔐.N} (hi : i < len x) : ¬ Less L v (ent x i) := fun q => by
    rcases lt_or_ge i c with g | g
    · rw [S2 i g] at q; exact l.irr _ vD q
    · exact l.asymm (hx.2.1 i hi) vD (S3 i hi g) q
  have big {a h : 𝔐.N} (k : Agr L B x a h) : μ ≤ h := not_lt.mp fun q => by
    obtain ⟨-, a2, a3⟩ := k.2.2.2.resolve_left (q.trans_le μ1).ne
    rw [μ2 h q] at a3; exact top a2 a3
  refine ⟨fun a h => big, fun a q => ⟨μ1, q.le.trans S1, fun i hi => ?_, μ3.imp id fun ⟨h1, h2⟩ => ⟨h1, q.trans_le S1, by rwa [S2 _ q]⟩⟩, fun a h q k => ?_⟩
  · rw [S2 _ ((add_lt_add_right hi a).trans q), μ2 i hi]
  · obtain ⟨ν, rfl⟩ := (zero_or_succ μ).resolve_left μ0.ne'
    have h1 := lt_succ_self ν
    have hl : ν < h := h1.trans_le (big k)
    have h2 : a + ν < len x := (add_lt_add_right hl a).trans_le k.2.1
    have := S3 _ h2 ((lt_succ_le _ _).mp (by rw [_root_.add_assoc]; exact q))
    rw [k.2.2.1 ν hl, μ2 ν h1] at this
    exact l.irr _ vD this
theorem shp_same {v c d μ x x' : 𝔐.N} (hx : x ∈ Pw D L) (hx' : x' ∈ Pw D L) (S : Shp L c v x) (S' : Shp L c v x') (e : d + μ = c) (μ1 : μ ≤ len B) (μ2 : ∀ i, i < μ → ent B i = v) (μ3 : μ = len B ∨ (μ < len B ∧ Less L (ent B μ) v)) (μ0 : 0 < μ)
    (h : ∀ h, Agr L B x d h ↔ Agr L B x' d h) (a k : 𝔐.N) : Agr L B x a k ↔ Agr L B x' a k := by
  obtain ⟨-, b2, b3⟩ := shp_agr l hB hx S e μ1 μ2 μ3 μ0
  obtain ⟨-, b2', b3'⟩ := shp_agr l hB hx' S' e μ1 μ2 μ3 μ0
  rcases lt_trichotomy (a + μ) c with q | q | q
  · exact ⟨fun k => agr_uniq l hB (b2 a q) k ▸ b2' a q, fun k => agr_uniq l hB (b2' a q) k ▸ b2 a q⟩
  · obtain rfl : a = d := add_right_cancel (q.trans e.symm)
    exact h k
  · exact iff_of_false (b3 a k q) (b3' a k q)
end

/-- C contains with x each x′ that has the type of x by `typ_one`. -/
def Clo (𝔐 : Model.{u}) [RCA0 𝔐] (D L : Set 𝔐.N) (B : 𝔐.N) (C : 𝔐.N → Prop) : Prop := ∀ x x', C x → x' ∈ Pw D L → len x' = len x → (∀ i, i < len x → ∀ j, j < len x → (Less L (ent x i) (ent x j) ↔ Less L (ent x' i) (ent x' j))) →
  ∀ A : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => A (v 0)) → A 0 → (∀ a, A a → ∀ h, Agr L B x a h → A (a + h)) → (∀ a, A a → ∀ h, Agr L B x a h ↔ Agr L B x' a h) → C x'

/-- **WO(ω^ω) gives a least point** in each nonempty set of points that is closed under types. -/
theorem least_pt (W : WOo 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) {C : 𝔐.N → Prop} (hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0)) (sub : ∀ x, C x → x ∈ Pw D L) (clo : Clo 𝔐 D L B C) {a₀ : 𝔐.N} (ha : C a₀) :
    ∃ ρ, C ρ ∧ ∀ x, C x → ¬ LexS L x ρ := by
  have l := w.toLin
  have o := pw_lin l
  have hL := l.graph
  have hz {i : 𝔐.N} : ¬ i < 0 := not_lt_zero i
  have hA0 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = 0 := by bdd
  -- β = 0
  by_cases lB : len B = 0
  · have ag {x h : 𝔐.N} : Agr L B x 0 h ↔ h = 0 := ⟨fun k => le_antisymm (lB ▸ k.1) _root_.zero_le, by rintro rfl; exact ⟨_root_.zero_le, by rw [_root_.add_zero]; exact _root_.zero_le, fun i hi => absurd hi hz, .inl lB.symm⟩⟩
    refine leaf w hC sub W (k := 0) ha (fun _ _ => _root_.zero_le) (fun _ _ _ _ i hi => absurd hi hz) (fun _ _ _ _ _ j hj => absurd hj hz) fun x x' h1 h2 h3 _ h5 _ => clo x x' h1 h2 h3 h5 (fun a => a = 0) hA0 rfl ?_ ?_
    · rintro a rfl h k; rw [ag.mp k, _root_.add_zero]
    · rintro a rfl h; rw [ag, ag]
  have B0 := pos_iff_ne_zero.mpr lB
  -- a point below β
  by_cases c0 : ∃ x, C x ∧ LexS L x B
  · obtain ⟨a, h1, h2⟩ := c0
    have hE : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) ∧ LexS L (v 0) B := by have := Fn0.lexS (𝔐 := 𝔐) hL (.var (n := 1) 0) (.const B); bdd [hC.app1]
    refine glue l sub (E := fun x => C x ∧ LexS L x B) (fun _ h => h.1) (fun x h y hy n => lexL.mp (lt_le o (sub x h.1) hB (sub y hy) (lexL.mpr h.2) fun q => n ⟨hy, lexL.mp q⟩)) ?_
    refine leaf w hE (fun x h => sub x h.1) W (k := 0) (a := a) ⟨h1, h2⟩ (fun _ _ => _root_.zero_le) (fun _ _ _ _ i hi => absurd hi hz) (fun _ _ _ _ _ j hj => absurd hj hz) fun x x' h1 h2 h3 _ h5 h6 => ?_
    have x1 := sub x h1.1
    have b' : LexS L x' B := lexL.mp (le_lt o h2 x1 hB (fun q => lex_le h3.symm (fun i hi => h6 i (h3 ▸ hi)) (lexL.mp q)) (lexL.mpr h1.2))
    have n (h : 𝔐.N) : ¬ Agr L B x 0 h := fun k => (not_lt_agr l hB x1).mpr ⟨h, k⟩ h1.2
    have n' (h : 𝔐.N) : ¬ Agr L B x' 0 h := fun k => (not_lt_agr l hB h2).mpr ⟨h, k⟩ b'
    refine ⟨clo x x' h1.1 h2 h3 h5 (fun a => a = 0) hA0 rfl ?_ ?_, b'⟩
    · rintro a rfl h k; exact absurd k (n h)
    · rintro a rfl h; exact iff_of_false (n h) (n' h)
  have ge (x : 𝔐.N) (h : C x) : ¬ LexS L x B := fun q => c0 ⟨x, h, q⟩
  have x0 (x : 𝔐.N) (h : C x) : 0 < len x := pos_iff_ne_zero.mpr fun e => ge x h ⟨0, B0, _root_.zero_le, fun i hi => absurd hi hz, .inl e.symm⟩
  -- the first exponent and the number of its repetitions
  obtain ⟨v, c, cp, vD, ⟨a₁, h₁⟩, lo₁⟩ := greedy w hC sub ha x0 fun _ _ _ _ i hi => absurd hi hz
  have s₁ := stp_sig w hC sub 0 c v
  refine glue l sub (E := Stp L C 0 c v) (fun _ h => h.1) lo₁ ?_
  have sub₁ (x : 𝔐.N) (h : Stp L C 0 c v x) := sub x h.1
  have v1 {x : 𝔐.N} (h : Stp L C 0 c v x) {i : 𝔐.N} (hi : i < c) : ent x i = v := h.2.2.1 i hi _root_.zero_le
  have ge0 : ¬ Less L v (ent B 0) := fun q => ge a₁ h₁.1 ⟨0, B0, _root_.zero_le, fun i hi => absurd hi hz, .inr ⟨x0 _ h₁.1, by rw [v1 h₁ cp]; exact q⟩⟩
  have lf₁ (H : ∀ x x', Stp L C 0 c v x → x' ∈ Pw D L → len x' = len x → (∀ i, i < c → ent x' i = ent x i) → (∀ i, i < len x → ∀ j, j < len x → (Less L (ent x i) (ent x j) ↔ Less L (ent x' i) (ent x' j))) → (∀ i, i < len x → ¬ Less L (ent x i) (ent x' i)) → C x') :
      ∃ ρ, Stp L C 0 c v ρ ∧ ∀ x, Stp L C 0 c v x → ¬ LexS L x ρ :=
    leaf w s₁ sub₁ W h₁ (fun _ h => h.2.1) (fun x y hx hy i hi => (v1 hx hi).trans (v1 hy hi).symm) (fun x hx i hi q j hj => by rw [v1 hx hj]; exact hx.2.2.2 i hi q)
      fun x x' a1 a2 a3 a4 a5 a6 => stp_inv l vD a1 (sub₁ x a1) a2 (H x x' a1 a2 a3 a4 a5 a6) a3 a4 a6
  by_cases c1 : Less L (ent B 0) v
  · -- larger than the first exponent of β
    refine lf₁ fun x x' a1 a2 a3 a4 a5 a6 => ?_
    have ag {y : 𝔐.N} (y0 : 0 < len y) (e : ent y 0 = v) (h : 𝔐.N) : Agr L B y 0 h ↔ h = 0 := by
      have k : Agr L B y 0 0 := ⟨_root_.zero_le, by rw [_root_.add_zero]; exact _root_.zero_le, fun i hi => absurd hi hz, .inr ⟨B0, by rwa [_root_.add_zero], by rwa [_root_.add_zero, e]⟩⟩
      exact ⟨fun k' => agr_uniq l hB k' k, fun e => e ▸ k⟩
    have g := ag (x0 x a1.1) (v1 a1 cp)
    have g' := ag (a3 ▸ x0 x a1.1) ((a4 0 cp).trans (v1 a1 cp))
    refine clo x x' a1.1 a2 a3 a5 (fun a => a = 0) hA0 rfl ?_ ?_
    · rintro a rfl h k; rw [(g h).mp k, _root_.add_zero]
    · rintro a rfl h; rw [g, g']
  -- equal to the first exponent of β; μ is the number of its repetitions in β
  have ev : ent B 0 = v := by
    rcases l.tot _ _ (hB.2.1 0 B0) vD with q | q | q
    exacts [absurd q c1, q, absurd q ge0]
  obtain ⟨μ, m1, m2⟩ := sig_least (P := fun μ => μ = len B ∨ (μ < len B ∧ ¬ ent B μ = v)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (.inl rfl : len B = len B ∨ _)
  have μ1 : μ ≤ len B := m1.elim le_of_eq fun h => h.1.le
  have μ2 (i : 𝔐.N) (hi : i < μ) : ent B i = v := by by_contra q; exact m2 i hi (.inr ⟨hi.trans_le μ1, q⟩)
  have μ0 : 0 < μ := pos_iff_ne_zero.mpr fun e => by
    rcases m1 with h | h
    · exact lB (h.symm.trans e)
    · rw [e] at h; exact h.2 ev
  have μ3 : μ = len B ∨ (μ < len B ∧ Less L (ent B μ) v) := m1.imp id fun ⟨h1, h2⟩ => ⟨h1, by
    have := hB.2.2 μ h1 0 μ0
    rw [ev] at this
    rcases l.tot _ _ (hB.2.1 μ h1) vD with q | q | q
    exacts [q, absurd q h2, absurd q this]⟩
  have μc : μ ≤ c := not_lt.mp fun q => by
    have cB := q.trans_le μ1
    refine ge a₁ h₁.1 ⟨c, cB, h₁.2.1, fun i hi => (v1 h₁ hi).trans (μ2 i (hi.trans q)).symm, ?_⟩
    rcases h₁.2.1.eq_or_lt with e | e
    · exact .inl e
    · exact .inr ⟨e, by rw [μ2 c q]; exact h₁.2.2.2 c e le_rfl⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp μc
  have hd : d + μ = c := by rw [hd, _root_.add_comm]
  have dc : d ≤ c := hd ▸ le_self_add
  have shp {x : 𝔐.N} (h : Stp L C 0 c v x) : Shp L c v x := (stp_iff.mp h).2
  have hAt : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => (0 : 𝔐.N) = 0 := by bdd
  -- a point with the same agreements at the place d
  have go {x x' : 𝔐.N} (a1 : Stp L C 0 c v x) (a2 : x' ∈ Pw D L) (a3 : len x' = len x) (a4 : ∀ i, i < c → ent x' i = ent x i) (a5 : ∀ i, i < len x → ∀ j, j < len x → (Less L (ent x i) (ent x j) ↔ Less L (ent x' i) (ent x' j)))
      (a6 : ∀ i, i < len x → ¬ Less L (ent x i) (ent x' i)) (h : ∀ h, Agr L B x d h ↔ Agr L B x' d h) : C x' := by
    have S' : Shp L c v x' := by
      refine ⟨a3 ▸ a1.2.1, fun i hi => (a4 i hi).trans (v1 a1 hi), fun i hi q => le_lt l (a2.2.1 i hi) ((sub₁ x a1).2.1 i (a3 ▸ hi)) vD (a6 i (a3 ▸ hi)) (a1.2.2.2 i (a3 ▸ hi) q)⟩
    exact clo x x' a1.1 a2 a3 a5 (fun _ => (0 : 𝔐.N) = 0) hAt rfl (fun _ _ _ _ => rfl) fun a _ k => shp_same l hB (sub₁ x a1) a2 (shp a1) S' hd μ1 μ2 μ3 μ0 h a k
  -- β = μ·v
  by_cases c2 : μ = len B
  · refine lf₁ fun x x' a1 a2 a3 a4 a5 a6 => go a1 a2 a3 a4 a5 a6 fun h => ?_
    have ag {y : 𝔐.N} (y1 : c ≤ len y) (y2 : ∀ i, i < c → ent y i = v) : Agr L B y d μ := ⟨μ1, hd ▸ y1, fun i hi => by rw [y2 _ (hd ▸ add_lt_add_right hi d), μ2 i hi], .inl c2⟩
    have g := ag a1.2.1 fun i hi => v1 a1 hi
    have g' := ag (y := x') (a3 ▸ a1.2.1) fun i hi => (a4 i hi).trans (v1 a1 hi)
    exact ⟨fun k => agr_uniq l hB g k ▸ g', fun k => agr_uniq l hB g' k ▸ g⟩
  have hAg := agr_sig l B
  have same₁ {x y : 𝔐.N} (hx : Stp L C 0 c v x) (hy : Stp L C 0 c v y) (i : 𝔐.N) (hi : i < d) : ent x i = ent y i := (v1 hx (hi.trans_le dc)).trans (v1 hy (hi.trans_le dc)).symm
  -- a point that is below β from the place d on
  by_cases c3 : ∃ x, Stp L C 0 c v x ∧ ∀ h, ¬ Agr L B x d h
  · obtain ⟨a₂, h₂, n₂⟩ := c3
    let E (x : 𝔐.N) : Prop := Stp L C 0 c v x ∧ ∀ h, h < len B + 1 → ¬ Agr L B x d h
    have hE : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => E (v 0) := by simp only [E]; bdd [s₁.app1, hAg.app3, Fn0.len]
    have En {x : 𝔐.N} (h : E x) (k : 𝔐.N) : ¬ Agr L B x d k := fun q => h.2 k ((lt_succ_le _ _).mpr q.1) q
    refine glue l sub₁ (E := E) (fun _ h => h.1) (fun x hx y hy n => ?_) ?_
    · obtain ⟨h, k⟩ : ∃ h, Agr L B y d h := by by_contra q; exact n ⟨hy, fun h _ k => q ⟨h, k⟩⟩
      exact agr_low l hB (sub₁ x hx.1) (sub₁ y hy) (dc.trans hx.1.2.1) (same₁ hx.1 hy) (En hx) k
    · refine leaf w hE (fun x h => sub₁ x h.1) W (k := c) (a := a₂) ⟨h₂, fun h _ => n₂ h⟩ (fun _ h => h.1.2.1) (fun x y hx hy i hi => (v1 hx.1 hi).trans (v1 hy.1 hi).symm) (fun x hx i hi q j hj => by rw [v1 hx.1 hj]; exact hx.1.2.2.2 i hi q)
        fun x x' a1 a2 a3 a4 a5 a6 => ?_
      have n' (h : 𝔐.N) : ¬ Agr L B x' d h := fun k =>
        lex_le a3.symm (fun i hi => a6 i (a3 ▸ hi)) (agr_low l hB (sub₁ x a1.1) a2 (dc.trans a1.1.2.1) (fun i hi => (a4 i (hi.trans_le dc)).symm) (En a1) k)
      have := go a1.1 a2 a3 a4 a5 a6 fun h => iff_of_false (En a1 h) (n' h)
      exact ⟨stp_inv l vD a1.1 (sub₁ x a1.1) a2 this a3 a4 a6, fun h _ => n' h⟩
  have c3 (x : 𝔐.N) (h : Stp L C 0 c v x) : ∃ k, Agr L B x d k := by by_contra q; exact c3 ⟨x, h, fun k p => q ⟨k, p⟩⟩
  -- the longest agreement
  obtain ⟨k₁, hk₁⟩ := c3 a₁ h₁
  obtain ⟨j₁, e₁⟩ := le_iff_exists_add.mp hk₁.1
  have hQ : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => Stp L C 0 c v (w 0) ∧ ∃ h, h < len B + 1 ∧ (h + w 1 = len B ∧ Agr L B (w 0) d h) := by bdd [s₁.app1, hAg.app3, Fn0.len]
  obtain ⟨j, ⟨x₂, h₂, H, -, hj, k₂⟩, mj⟩ := sig_least (P := fun j => ∃ x, Stp L C 0 c v x ∧ ∃ h, h < len B + 1 ∧ (h + j = len B ∧ Agr L B x d h))
    (Sig1.mk (R := fun w x => Stp L C 0 c v x ∧ ∃ h, h < len B + 1 ∧ (h + w 0 = len B ∧ Agr L B x d h)) (by exact hQ)) ⟨a₁, h₁, k₁, (lt_succ_le _ _).mpr hk₁.1, e₁.symm, hk₁⟩
  let E (x : 𝔐.N) : Prop := Stp L C 0 c v x ∧ Agr L B x d H
  have hE : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => E (v 0) := by simp only [E]; bdd [s₁.app1, hAg.app3]
  have subE (x : 𝔐.N) (h : E x) := sub₁ x h.1
  refine glue l sub₁ (E := E) (fun _ h => h.1) (fun x hx y hy n => ?_) ?_
  · obtain ⟨h, k⟩ := c3 y hy
    obtain ⟨j', e⟩ := le_iff_exists_add.mp k.1
    refine agr_long l hB (same₁ hx.1 hy) hx.2 k (lt_of_le_of_ne (not_lt.mp fun q => ?_) fun q => n ⟨hy, q ▸ k⟩)
    refine mj j' (not_le.mp fun le => ?_) ⟨y, hy, h, (lt_succ_le _ _).mpr k.1, e.symm, k⟩
    exact (add_lt_add_of_lt_of_le q le).ne (hj.trans e)
  have Hμ : μ ≤ H := (shp_agr l hB (sub₁ _ h₂) (shp h₂) hd μ1 μ2 μ3 μ0).1 d H k₂
  have cH : c ≤ d + H := hd ▸ add_le_add_right Hμ d
  have agE (x y : 𝔐.N) (hx : E x) (hy : E y) (i : 𝔐.N) (hi : i < d + H) : ent x i = ent y i := by
    rcases lt_or_ge i d with g | g
    · exact same₁ hx.1 hy.1 i g
    · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp g
      have := (add_lt_add_iff_left d).mp hi
      rw [hx.2.2.2.1 j this, hy.2.2.2.1 j this]
  -- a point that ends there
  by_cases c4 : ∃ x, E x ∧ len x = d + H
  · obtain ⟨x, hx, e⟩ := c4
    refine ⟨x, hx, fun y hy ⟨q, q1, q2, q3, q4⟩ => ?_⟩
    have qH : q < d + H := e ▸ q1
    rcases q4 with z | ⟨-, z⟩
    · exact absurd (qH.trans_le hy.2.2.1) (z ▸ RCA0.irrefl _)
    · rw [agE y x hy hx q qH] at z; exact l.irr _ ((subE x hx).2.1 q q1) z
  have lg (x : 𝔐.N) (h : E x) : d + H < len x := lt_of_le_of_ne h.2.2.1 fun e => c4 ⟨x, h, e.symm⟩
  -- the next exponent and the number of its repetitions
  obtain ⟨u, k, kp, uD, ⟨a₃, h₃⟩, lo₃⟩ := greedy w hE subE ⟨h₂, k₂⟩ lg agE
  have s₃ := stp_sig w hE subE (d + H) k u
  refine glue l subE (E := Stp L E (d + H) k u) (fun _ h => h.1) lo₃ ?_
  refine leaf w s₃ (fun x h => subE x h.1) W h₃ (fun _ h => h.2.1) (fun x y hx hy i hi => ?_) (fun x hx i hi q j hj => ?_) fun x x' a1 a2 a3 a4 a5 a6 => ?_
  · rcases lt_or_ge i (d + H) with g | g
    · exact agE x y hx.1 hy.1 i g
    · exact (hx.2.2.1 i hi g).trans (hy.2.2.1 i hi g).symm
  · have px := subE x hx.1
    have jl := hj.trans_le hx.2.1
    have a := hx.2.2.2 i hi q
    rcases lt_or_ge j (d + H) with g | g
    · have := pw_le l px (lg x hx.1) g.le
      rw [hx.2.2.1 _ kp le_rfl] at this
      exact lt_le l (px.2.1 i hi) uD (px.2.1 j jl) a this
    · rw [hx.2.2.1 j hj g]; exact a
  · have px := subE x a1.1
    have ck := cH.trans_lt kp
    have k' : Agr L B x' d H := by
      obtain ⟨b1, b2, b3, b4⟩ := a1.1.2
      exact ⟨b1, a3 ▸ b2, fun i hi => (a4 _ ((add_lt_add_right hi d).trans kp)).trans (b3 i hi), b4.imp id fun ⟨e1, e2, e3⟩ => ⟨e1, a3 ▸ e2, by rwa [a4 _ kp]⟩⟩
    have cx := go a1.1.1 a2 a3 (fun i hi => a4 i (hi.trans ck)) a5 a6 fun h => ⟨fun q => agr_uniq l hB a1.1.2 q ▸ k', fun q => agr_uniq l hB k' q ▸ a1.1.2⟩
    exact stp_inv l uD a1 px a2 ⟨stp_inv l vD a1.1.1 px a2 cx a3 (fun i hi => a4 i (hi.trans ck)) a6, k'⟩ a3 a4 a6

/-! ### The theorem -/

/-- **WO(ω^ω) gives the restriction theorem for ξ ↦ β + ξ, every β and one point.** The list T depends on the well-order and on β. -/
theorem reb_one (W : WOo 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) : RebAt D L B 1 := by
  intro Θ hΘ
  have l := w.toLin
  have o := pw_lin l
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  obtain ⟨τ, hτ, τs⟩ := tauB_ex l hB 1
  let σ (x : 𝔐.N) : 𝔐.N := mkS 1 fun _ => x
  have hσ : Fn fun v : Fin 1 → 𝔐.N => σ (v 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => 1) (g := fun w _ => w 0) (.const _) (by rdd)
  have σe (x : 𝔐.N) := mkS_spec (g := fun _ => x) (.const _) 1
  have σ0 (x : 𝔐.N) : ent (σ x) 0 = x := (σe x).2.2 0 one
  have σP {x : 𝔐.N} (h : x ∈ Pw D L) : Pts D L 1 (σ x) := ⟨(σe x).1, (σe x).2.1, fun i hi => by obtain rfl := lt_one hi; rw [σ0]; exact h⟩
  have σs {s : 𝔐.N} (hs : Pts D L 1 s) : σ (ent s 0) = s := seq_ext (σe _).1 hs.1 ((σe _).2.1.trans hs.2.1.symm) fun i hi => by
    obtain rfl := lt_one ((σe _).2.1 ▸ hi); exact σ0 _
  let C (x : 𝔐.N) : Prop := x ∈ Pw D L ∧ τ (σ x) ∈ Θ
  have hΘ' : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Θ := Fn0.memF hΘ (.var 0)
  have hW : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Pw D L := Fn0.memF o.dom (.var 0)
  have hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) := by simp only [C]; rdd [hW.ap1, hΘ'.ap1, hτ.app1, hσ.app1]
  have clo : Clo 𝔐 D L B C := fun x x' h1 h2 h3 h4 A hA A0 cl same => by
    have := typ_one l hB h1.1 h2 h3 h4 hA A0 cl same (σP h1.1) (σP h2) (σ0 x) (σ0 x') (τs _ (σP h1.1))
    exact ⟨h2, typB_uniq l this (τs _ (σP h2)) ▸ h1.2⟩
  have toC {s : 𝔐.N} (hs : Pts D L 1 s) (h : TypInB D L B Θ s) : C (ent s 0) := by
    obtain ⟨t, h1, h2⟩ := h
    exact ⟨hs.2.2 0 one, by rw [σs hs, typB_uniq l (τs s hs) h2]; exact h1⟩
  have av {ρ s : 𝔐.N} : Abv L 1 ρ s ↔ ¬ LexS L (ent s 0) (ent ρ 0) := ⟨fun h => h 0 one, fun h i hi => by obtain rfl := lt_one hi; exact h⟩
  have eq {ρ s : 𝔐.N} (hρ : Pts D L 1 ρ) (hs : Pts D L 1 s) (h : ¬ LexS L (ent s 0) (ent ρ 0)) (h' : ¬ LexS L (ent ρ 0) (ent s 0)) : s = ρ := by
    rcases o.tot _ _ (hs.2.2 0 one) (hρ.2.2 0 one) with q | q | q
    · exact absurd (lexL.mp q) h
    · rw [← σs hs, ← σs hρ, q]
    · exact absurd (lexL.mp q) h'
  by_cases ne : ∃ a, C a
  · obtain ⟨a, ha⟩ := ne
    obtain ⟨r, r1, r2⟩ := least_pt W w hB hC (fun _ h => h.1) clo ha
    have rP := σP r1.1
    obtain ⟨T, T1, T2, T3⟩ := one_term (τ (σ r))
    have lr : LeaT D L B 1 (τ (σ r)) (σ r) := ⟨⟨rP, τs _ rP⟩, fun s hs h => av.mpr (by rw [σ0]; exact r2 _ (toC hs ⟨_, r1.2, h⟩))⟩
    refine ⟨T, fun a ha => ?_, fun ρ => ⟨fun h => ⟨0, T2 ▸ one, ?_⟩, fun ⟨a, ha, h⟩ => ?_⟩, fun s hs h => ⟨0, T2 ▸ one, σ r, T3 ▸ lr, av.mpr (by rw [σ0]; exact r2 _ (toC hs h))⟩⟩
    · obtain rfl := lt_one (T2 ▸ ha); rw [T3]; exact r1.2
    · rw [T3, ← h.2 (σ r) rP ⟨_, r1.2, τs _ rP⟩ (av.mpr (by rw [σ0]; exact r2 _ (toC h.1.1 h.1.2)))]; exact lr
    · obtain rfl := lt_one (T2 ▸ ha)
      rw [T3] at h
      obtain rfl := eq rP h.1.1 (h.2 _ rP lr.1.2 |> av.mp |> fun q => by rw [σ0] at q ⊢; exact fun z => (av.mp (lr.2 _ h.1.1 h.1.2)) (by rw [σ0]; exact z)) (av.mp (h.2 _ rP lr.1.2))
      exact ⟨⟨rP, _, r1.2, τs _ rP⟩, fun s hs k le => eq rP hs (by rw [σ0]; exact r2 _ (toC hs k)) (av.mp le)⟩
  · obtain ⟨T, T1, T2, -⟩ := seq_fn (𝔐 := 𝔐) (g := fun i => i) (by bdd) 0
    have no (a : 𝔐.N) : ¬ a < len T := T2 ▸ not_lt_zero a
    exact ⟨T, fun a h => absurd h (no a), fun ρ => ⟨fun h => absurd ⟨_, toC h.1.1 h.1.2⟩ ne, fun ⟨a, h, _⟩ => absurd h (no a)⟩, fun s hs h => absurd ⟨_, toC hs h⟩ ne⟩

/-- **The restriction theorem for ξ ↦ β + ξ, all β, and one point is WO(ω^ω)**, in every model of RCA₀. -/
theorem rebM_one : RebM 𝔐 1 ↔ WOo 𝔐 := ⟨fun R => woo_of_reb zero_lt_one'.ne' (R _ _ (nat_wo (𝔐 := 𝔐)) 0 pw_nil), fun W _ _ w _ hB => reb_one W w hB⟩

end LogicUnity.CrossRepo.WeakBase.Ref
