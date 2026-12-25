import LogicUnity.CrossRepo.RoadWeakBaseResUp
import LogicUnity.CrossRepo.RoadWeakBaseNamLea

/-!
# WEAK BASE: the restriction theorem for ξ ↦ β + ξ as a statement in a model of RCA₀, and types of points

The world is ω^X, X = (D, L) a linear order of the model, and β is a name B over X, possibly with a nonstandard number of terms. Everything here is `RoadWeakBaseRes{Typ,Up}` with B in place of 0.

* `HullB`: the least closed superset of the points of s. **`TypB D L B s t`: t is the type of s**: the datum of the hull and the places of the points in it. `typB_ex`, `typB_uniq`: exactly one.
* **`RebB 𝔐`, the restriction theorem for all β, all well-orders and all numbers m of points**: for each set Θ of types of the model there is a finite list T of types in Θ such that the minimal m-tuples with type in Θ are the least tuples of the types in T, and each m-tuple with type in Θ is above one of these.
  **The list T may depend on the world X and on β.** (In `ResB`, without named maps, one list serves all worlds.)
* **`typB_inv`**: if s and s′ are at the same places of two closed tuples with the same datum, they have the same type. `propB_iff`, `typInB_inv`: so the properties of m points that depend only on a closed set around them and their places in it are the classes of types.
* **`typB_ren`**: the type depends only on the order of the exponents among each other and with those of β.
* `tauB_ex`: the type is a function of the model on the m-tuples of points.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statement -/

/-- **y is the least closed superset of the points of s**, for ξ ↦ B + ξ. -/
def HullB (D L : Set 𝔐.N) (B s y : 𝔐.N) : Prop := (ClosedB D L B y ∧ Has y s) ∧ ∀ y', ClosedB D L B y' → Has y' s → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p
/-- **t is the type of s.** -/
def TypB (D L : Set 𝔐.N) (B s t : 𝔐.N) : Prop := ∃ y, HullB D L B s y ∧ (t = pair (fst t) (snd t) ∧ DatB D L B (fst t) y ∧ Plc y s (snd t))
/-- The tuple s has the property given by the set Θ of types. -/
def TypInB (D L : Set 𝔐.N) (B : 𝔐.N) (Θ : Set 𝔐.N) (s : 𝔐.N) : Prop := ∃ t, t ∈ Θ ∧ TypB D L B s t
/-- ρ is a minimal tuple of the property. -/
def MinB (D L : Set 𝔐.N) (B m : 𝔐.N) (Θ : Set 𝔐.N) (ρ : 𝔐.N) : Prop := (Pts D L m ρ ∧ TypInB D L B Θ ρ) ∧ ∀ s, Pts D L m s → TypInB D L B Θ s → Abv L m s ρ → s = ρ
/-- ρ is the least tuple of the type t. -/
def LeaT (D L : Set 𝔐.N) (B m t ρ : 𝔐.N) : Prop := (Pts D L m ρ ∧ TypB D L B ρ t) ∧ ∀ s, Pts D L m s → TypB D L B s t → Abv L m ρ s
/-- The restriction theorem for one well-order (D, L), one β and one number m of points. -/
def RebAt (D L : Set 𝔐.N) (B m : 𝔐.N) : Prop := ∀ Θ : Set 𝔐.N, Θ ∈ 𝔐.sets → ∃ T : 𝔐.N, (∀ a, a < len T → ent T a ∈ Θ) ∧
  (∀ ρ, MinB D L B m Θ ρ ↔ ∃ a, a < len T ∧ LeaT D L B m (ent T a) ρ) ∧ ∀ s, Pts D L m s → TypInB D L B Θ s → ∃ a, a < len T ∧ ∃ ρ, LeaT D L B m (ent T a) ρ ∧ Abv L m ρ s
variable (𝔐) in
/-- **The restriction theorem for ξ ↦ β + ξ**: every well-order, every β, every number of points. The list T may depend on the well-order and on β. -/
def RebB : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∀ m, RebAt D L B m

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N}

/-! ### Types -/

include l
theorem hullB_uniq {s y y' : 𝔐.N} (h : HullB D L B s y) (h' : HullB D L B s y') : y = y' :=
  (tup_ext (pw_lin l) h.1.1.tup h'.1.1.tup fun _ => ⟨fun ⟨p, hp, e⟩ => e ▸ h.2 y' h'.1.1 h'.1.2 p hp, fun ⟨p, hp, e⟩ => e ▸ h'.2 y h.1.1 h.1.2 p hp⟩).2
/-- **Every tuple of points has a type.** -/
theorem typB_ex (hB : B ∈ Pw D L) {m s : 𝔐.N} (hs : Pts D L m s) : ∃ t, TypB D L B s t := by
  obtain ⟨y, h⟩ := least_sup l hB (s := s) fun i hi => hs.2.2 i (hs.2.1 ▸ hi)
  obtain ⟨P, hP⟩ := datB_ex l hB h.1.1.tup.dom
  obtain ⟨σ, hσ⟩ := plc_ex l h.1.2
  exact ⟨pair P σ, y, h, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hP, by rw [snd_pair]; exact hσ⟩
/-- **It has only one.** -/
theorem typB_uniq {s t t' : 𝔐.N} (h : TypB D L B s t) (h' : TypB D L B s t') : t = t' := by
  obtain ⟨y, a, a1, a2, a3, a4, a5⟩ := h; obtain ⟨y', b, b1, b2, b3, b4, b5⟩ := h'
  obtain rfl := hullB_uniq l a b
  rw [a1, b1, datB_uniq a2 b2, seq_ext a3 b3 (a4.trans b4.symm) fun i hi => ?_]
  have hi := a4 ▸ hi
  exact (a.1.1.tup.eq_iff (pw_lin l) (a5 i hi).1 (b5 i hi).1).mp ((a5 i hi).2.trans (b5 i hi).2.symm)

/-- A closed part of y goes to a closed part of a copy of y. -/
theorem part_img (hB : B ∈ Pw D L) {y y' h : 𝔐.N} (C : CopF D L B y y') (hh : ClosedB D L B h) (sub : ∀ p, p < len h → ∃ q, q < len y ∧ ent y q = ent h p) :
    ∃ h', ClosedB D L B h' ∧ CopB D L B h h' ∧ ∀ p, p < len h → ∃ q, q < len y ∧ (ent y q = ent h p ∧ ent h' p = ent y' q) := by
  obtain ⟨h', a1, a2, a3⟩ := exists_seq (R := fun p z => ∃ q, q < len y ∧ (ent y q = ent h p ∧ z = ent y' q)) (by bdd [Fn0.len, Fn0.ent]) (len h) fun p hp => by
    obtain ⟨q, hq, e⟩ := sub p hp; exact ⟨_, q, hq, e, rfl⟩
  have F : CopF D L B h h' := by
    refine ⟨⟨a1, a2⟩, fun p hp => ?_, fun p hp i hi q hq j hj => ?_, fun p hp q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨q, hq, e, e'⟩ := a3 p hp; rw [e', ← e]; exact C.dom q hq
    · obtain ⟨p1, hp1, e, e'⟩ := a3 p hp; obtain ⟨q1, hq1, d, d'⟩ := a3 q hq
      rw [e', d', ← e, ← d]; exact C.exp p1 hp1 i (e.symm ▸ hi) q1 hq1 j (d.symm ▸ hj)
    · obtain ⟨p1, hp1, e, e'⟩ := a3 p hp; obtain ⟨q1, hq1, d, d'⟩ := a3 q hq
      rw [e', d', ← e, ← d]; exact C.map p1 hp1 q1 hq1
    · obtain ⟨q1, hq1, d, d'⟩ := a3 q hq
      rw [d', ← d]; exact C.val q1 hq1
  have K := F.cop l hh.tup hB
  exact ⟨h', copB_closed l hB hh K, K, a3⟩

/-- **A closed set around the points decides their type.** -/
theorem typB_inv (hB : B ∈ Pw D L) {P y y' s s' σ t : 𝔐.N} (hy : ClosedB D L B y) (hy' : ClosedB D L B y') (d : DatB D L B P y) (d' : DatB D L B P y') (p : Plc y s σ) (p' : Plc y' s' σ) (h : TypB D L B s t) : TypB D L B s' t := by
  have o := pw_lin l
  have C := ((dat_iff d hy'.tup).mp d').form l hB hy
  have C' := ((dat_iff d' hy.tup).mp d).form l hB hy'
  have es : len s' = len s := p'.2.1.symm.trans p.2.1
  have hs : Has y s := fun i hi => ⟨_, p.2.2 i hi⟩
  have hs' : Has y' s' := fun i hi => ⟨_, p'.2.2 i hi⟩
  obtain ⟨x, ⟨⟨x1, x2⟩, x3⟩, t1, t2, t3, t4, t5⟩ := h
  obtain ⟨x', c1, c2, c3⟩ := part_img l hB C x1 (x3 y hy hs)
  have el : len x' = len x := c2.tup.len
  have pl (i : 𝔐.N) (hi : i < len s) (r : 𝔐.N) (hr : r < len x) (e : ent x r = ent s i) : ent x' r = ent s' i := by
    obtain ⟨q, hq, q1, q2⟩ := c3 r hr
    obtain ⟨a1, a2⟩ := p.2.2 i hi
    rw [q2, (hy.tup.eq_iff o hq a1).mp (q1.trans (e.trans a2.symm))]; exact (p'.2.2 i (es.symm ▸ hi)).2
  refine ⟨x', ⟨⟨c1, fun i hi => ?_⟩, fun z hz1 hz2 r hr => ?_⟩, t1, (dat_iff t2 c1.tup).mpr c2, t3, t4.trans es.symm, fun i hi => ?_⟩
  · have hi := es ▸ hi
    exact ⟨_, el.symm ▸ (t5 i hi).1, pl i hi _ (t5 i hi).1 (t5 i hi).2⟩
  · have hr := el ▸ hr
    -- the least closed superset of s′, pulled back
    obtain ⟨k', ⟨k1, k2⟩, k3⟩ := least_sup l hB (s := s') fun i hi => by rw [← (p'.2.2 i hi).2]; exact hy'.tup.dom _ (p'.2.2 i hi).1
    obtain ⟨k, j1, j2, j3⟩ := part_img l hB C' k1 (k3 y' hy' hs')
    have ek : len k = len k' := j2.tup.len
    have ey : len y' = len y := C.seq.2
    have ks : Has k s := fun i hi => by
      obtain ⟨u, hu, e⟩ := k2 i (es.symm ▸ hi)
      obtain ⟨q, hq, q1, q2⟩ := j3 u hu
      have b := p'.2.2 i (es.symm ▸ hi)
      exact ⟨u, ek.symm ▸ hu, by rw [q2, (hy'.tup.eq_iff o hq b.1).mp (q1.trans (e.trans b.2.symm))]; exact (p.2.2 i hi).2⟩
    obtain ⟨u, hu, e⟩ := x3 k j1 ks r hr
    have hu := ek ▸ hu
    obtain ⟨q, hq, q1, q2⟩ := j3 u hu
    obtain ⟨v, hv, v1, v2⟩ := c3 r hr
    have : q = v := (hy.tup.eq_iff o (ey ▸ hq) hv).mp (q2.symm.trans (e.trans v1.symm))
    subst this
    obtain ⟨w, hw, ew⟩ := k3 z hz1 hz2 u hu
    exact ⟨w, hw, by rw [ew, ← q1, v2]⟩
  · have hi := es ▸ hi
    exact ⟨el.symm ▸ (t5 i hi).1, pl i hi _ (t5 i hi).1 (t5 i hi).2⟩
omit l

/-- The hypothesis of the theorem on paper, for one world and one β: Φ depends only on the datum of a closed tuple around the points and on their places in it. -/
def InvB (D L : Set 𝔐.N) (B m : 𝔐.N) (Φ : 𝔐.N → Prop) : Prop := ∀ P y y' s s' σ : 𝔐.N, ClosedB D L B y → ClosedB D L B y' → DatB D L B P y → DatB D L B P y' → Pts D L m s → Pts D L m s' → Plc y s σ → Plc y' s' σ → Φ s → Φ s'
/-- The types of the tuples with the property Φ. -/
def TypOfB (D L : Set 𝔐.N) (B m : 𝔐.N) (Φ : 𝔐.N → Prop) : Set 𝔐.N := {t | ∃ s, Pts D L m s ∧ TypB D L B s t ∧ Φ s}
/-- **Such a property is given by the class of its types.** -/
theorem propB_iff (l : Lin D L) (hB : B ∈ Pw D L) {m : 𝔐.N} {Φ : 𝔐.N → Prop} (inv : InvB D L B m Φ) {s : 𝔐.N} (hs : Pts D L m s) : Φ s ↔ TypInB D L B (TypOfB D L B m Φ) s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := typB_ex l hB hs
    exact ⟨t, ⟨s, hs, ht, h⟩, ht⟩
  · rintro ⟨t, ⟨s', hs', ⟨y', k1, -, k2, k3⟩, h⟩, y, h1, -, h2, h3⟩
    exact inv _ _ _ _ _ _ k1.1.1 h1.1.1 k2 h2 hs' hs k3 h3 h
/-- Conversely each class of types is such a property. -/
theorem typInB_inv (l : Lin D L) (hB : B ∈ Pw D L) (m : 𝔐.N) (Θ : Set 𝔐.N) : InvB D L B m (TypInB D L B Θ) := fun _ _ _ _ _ _ h1 h2 h3 h4 _ _ h7 h8 ⟨t, ht, k⟩ => ⟨t, ht, typB_inv l hB h1 h2 h3 h4 h7 h8 k⟩

/-! ### The type depends only on the order of the exponents -/

include l
/-- A closed superset that uses only exponents of the points. -/
theorem own_sup (hB : B ∈ Pw D L) {m s : 𝔐.N} (hs : Pts D L m s) : ∃ y, ClosedB D L B y ∧ Has y s ∧ ∀ p, p < len y → ∀ j, j < len (ent y p) → ∃ i, i < m ∧ ∃ k, k < len (ent s i) ∧ ent (ent s i) k = ent (ent y p) j := by
  let S (z : 𝔐.N) : Prop := z ∈ Pw D L ∧ (len z ≤ s ∧ ∀ j, j < len z → ∃ i, i < m ∧ ∃ k, k < len (ent s i) ∧ ent (ent s i) k = ent z j)
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [Fn0.memF (pw_lin l).dom, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (s + 1) s
  obtain ⟨y, y1, y2⟩ := closed_mk l hB hS (fun z h => h.1) (b := w) (fun z h => hw.bd h.1.1 h.2.1 fun j hj => by
      obtain ⟨i, -, k, -, e⟩ := h.2.2 j hj; rw [← e]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)))
    ⟨pw_nil, by rw [len_zero]; exact _root_.zero_le, fun j hj => absurd (len_zero (𝔐 := 𝔐) ▸ hj) (not_lt_zero j)⟩
    (fun x z h hz le e => ⟨pw_pre hz h.1 le e, le.trans h.2.1, fun j hj => by rw [e j hj]; exact h.2.2 j (hj.trans_le le)⟩)
    fun x z h hz a => by
      obtain ⟨c, c1, -, c2, c3⟩ := add_tail a hz.1
      exact ⟨hz, (c2 ▸ le_add_self : len z ≤ len x).trans h.2.1, fun j hj => by rw [c3 j hj]; exact h.2.2 _ (c2 ▸ add_lt_add_right hj c)⟩
  refine ⟨y, y1, fun i hi => (y2 _).mpr ?_, fun p hp => ((y2 _).mp ⟨p, hp, rfl⟩).2.2⟩
  have hi := hs.2.1 ▸ hi
  exact ⟨hs.2.2 i hi, (len_le _).trans (ent_le _ _), fun j hj => ⟨i, hi, j, hj, rfl⟩⟩

/-- **The type is fixed by the order of the exponents**: R respects the order, relates each term of β to itself and the points of s to those of s′. -/
theorem typB_ren (hB : B ∈ Pw D L) {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (P : PI L L R) (rB : SeqR R B B) {m s s' t : 𝔐.N} (hs : Pts D L m s) (hs' : Pts D L m s')
    (r : ∀ i, i < m → SeqR R (ent s i) (ent s' i)) (h : TypB D L B s t) : TypB D L B s' t := by
  obtain ⟨y, y1, y2, y3⟩ := own_sup l hB hs
  have im (p : 𝔐.N) (hp : p < len y) (j : 𝔐.N) (hj : j < len (ent y p)) : ∃ v, v ∈ D ∧ R (ent (ent y p) j) v := by
    obtain ⟨i, hi, k, hk, e⟩ := y3 p hp j hj
    have := r i hi
    exact ⟨_, (hs'.2.2 i hi).2.1 k (this.2.2.1 ▸ hk), e ▸ this.2.2.2 k hk⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR R (ent y p) z ∧ ∀ j, j < len z → ent z j ∈ D) (by bdd [Fn0.seqR hR, Fn0.memF l.dom, Fn0.ent, Fn0.len]) (len y) fun p hp => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => v ∈ D ∧ R (ent (ent y p) j) v) (by bdd [hR.app2, Fn0.memF l.dom, Fn0.ent]) (len (ent y p)) (im p hp)
    exact ⟨z, ⟨(y1.tup.dom p hp).1, z1, z2.symm, fun j hj => (z3 j hj).2⟩, fun j hj => (z3 j (z2 ▸ hj)).1⟩
  have F : CopF D L B y c := by
    refine ⟨⟨c1, c2⟩, fun p hp => ?_, fun p hp i hi q hq j hj => (P _ _ _ _ ((c3 p hp).1.2.2.2 i hi) ((c3 q hq).1.2.2.2 j hj)).1, fun p hp q hq => add_PI P rB (c3 p hp).1 (c3 q hq).1, fun q hq => ⟨P.lex (c3 q hq).1 rB, P.symm.lex (c3 q hq).1.symm rB.symm⟩⟩
    obtain ⟨a, b⟩ := c3 p hp
    exact ⟨a.2.1, a.2.2.1.symm, fun i hi => b i (a.2.2.1 ▸ hi)⟩
  have K := F.cop l y1.tup hB
  have hc := copB_closed l hB y1 K
  obtain ⟨Q, hQ⟩ := datB_ex l hB y1.tup.dom
  obtain ⟨σ, s1, s2, s3⟩ := plc_ex l y2
  have es : len s' = len s := hs'.2.1.trans hs.2.1.symm
  refine typB_inv l hB y1 hc hQ ((dat_iff hQ hc.tup).mpr K) ⟨s1, s2, s3⟩ ⟨s1, s2.trans es.symm, fun i hi => ?_⟩ h
  have hi := es ▸ hi
  obtain ⟨a, b⟩ := s3 i hi
  exact ⟨c2.symm ▸ a, P.eq (c3 _ a).1 (r i (hs.2.1 ▸ hi)) b⟩

/-! ### The type as a function of the model -/

/-- "y is the hull of s" with a bound w for the codes of parts of y. -/
theorem hullB_iff (hB : B ∈ Pw D L) {s y w : 𝔐.N} (hw : Cert y (y + 1) w) :
    HullB D L B s y ↔ (ClsF D L B y ∧ Has y s) ∧ ∀ y', y' < w → ClsF D L B y' → Has y' s → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p := by
  have cl {y : 𝔐.N} : ClosedB D L B y ↔ ClsF D L B y := closed_iff l hB
  refine ⟨fun h => ⟨⟨cl.mp h.1.1, h.1.2⟩, fun y' _ a b => h.2 y' (cl.mpr a) b⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨cl.mpr h1, h2⟩, fun z z1 z2 p hp => ?_⟩⟩
  have o := pw_lin l
  have x1 := cl.mpr h1
  have c0 {y : 𝔐.N} (hy : ClosedB D L B y) : ∃ p, p < len y ∧ ent y p = 0 := by obtain ⟨p, hp, e⟩ := hy.zero; exact ⟨p, hp, eq_nil (hy.tup.dom p hp).1 e⟩
  have c1 {y u z : 𝔐.N} (hy : ClosedB D L B y) (h : ∃ p, p < len y ∧ ent y p = u) (hz : IsSeq z) (le : len z ≤ len u) (e : ∀ i, i < len z → ent z i = ent u i) : ∃ p, p < len y ∧ ent y p = z := by
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨q, hq, q1, q2⟩ := hy.prefixes hp _ le
    exact ⟨q, hq, seq_ext (hy.tup.dom q hq).1 hz q1 fun i hi => (q2 i (q1 ▸ hi)).trans (e i (q1 ▸ hi)).symm⟩
  have c2 {y u z : 𝔐.N} (hy : ClosedB D L B y) (h : ∃ p, p < len y ∧ ent y p = u) (hz : z ∈ Pw D L) (a : AddR L B z u) : ∃ p, p < len y ∧ ent y p = z := by
    obtain ⟨p, hp, rfl⟩ := h; exact hy.pre z hz p hp a
  obtain ⟨t, t1, t2⟩ := closed_mk l hB (S := fun u => (∃ p, p < len y ∧ ent y p = u) ∧ ∃ p, p < len z ∧ ent z p = u) (by bdd [Fn0.len, Fn0.ent]) (fun u h => by obtain ⟨⟨p, hp, rfl⟩, -⟩ := h; exact x1.tup.dom p hp) (b := y + 1)
    (fun z ⟨⟨p, _, h⟩, _⟩ => h ▸ (lt_succ_le _ _).mpr (ent_le _ _)) ⟨c0 x1, c0 z1⟩ (fun u z h hz le e => ⟨c1 x1 h.1 hz le e, c1 z1 h.2 hz le e⟩) (fun u z h hz a => ⟨c2 x1 h.1 hz a, c2 z1 h.2 hz a⟩)
  have tl : len t ≤ len y := by
    rcases zero_or_succ (len t) with e | ⟨k, e⟩
    · rw [e]; exact _root_.zero_le
    · obtain ⟨i, hi, q⟩ := ((t2 _).mp ⟨k, e ▸ lt_succ_self k, rfl⟩).1
      rw [e]; exact (succ_le _ _).mpr ((idx o t1.tup x1.tup le_rfl (fun j hj => ((t2 _).mp ⟨j, hj, rfl⟩).1) k (e ▸ lt_succ_self k) i hi q).trans_lt hi)
  have tw : t < w := hw.bd t1.tup.seq (tl.trans (len_le y)) fun i hi => by obtain ⟨j, -, q⟩ := ((t2 _).mp ⟨i, hi, rfl⟩).1; rw [← q]; exact (lt_succ_le _ _).mpr (ent_le _ _)
  exact ((t2 _).mp (h3 t tw (cl.mp t1) (fun i hi => (t2 _).mpr ⟨h2 i hi, z2 i hi⟩) p hp)).2

/-- **The type of the m-tuples of points, as a function of the model.** -/
theorem tauB_ex (hB : B ∈ Pw D L) (m : 𝔐.N) : ∃ τ : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => τ (v 0)) ∧ ∀ s, Pts D L m s → TypB D L B s (τ s) := by
  have hW := (pw_lin l).dom
  obtain ⟨T, hT, e⟩ := dat_sig l hB
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pts D L m (v 0) := by unfold Pts; bdd [Fn0.memF hW, Fn0.isSeq, Fn0.len, Fn0.ent]
  -- x = (t, (y, w))
  have key : ∀ s, ∃ x, Pts D L m s → Cert (fst (snd x)) (fst (snd x) + 1) (snd (snd x)) ∧ (((ClsF D L B (fst (snd x)) ∧ Has (fst (snd x)) s) ∧
      ∀ y', y' < snd (snd x) → ClsF D L B y' → Has y' s → ∀ p, p < len (fst (snd x)) → ∃ q, q < len y' ∧ ent y' q = ent (fst (snd x)) p) ∧
        (fst x = pair (fst (fst x)) (snd (fst x)) ∧ (T (fst (fst x)) (fst (snd x)) ∧ Plc (fst (snd x)) s (snd (fst x))))) := by
    intro s
    by_cases h : Pts D L m s
    · obtain ⟨t, y, h1, h2, h3, h4⟩ := typB_ex l hB h
      obtain ⟨w, hw⟩ := cert_ex (y + 1) y
      exact ⟨pair t (pair y w), fun _ => by simp only [fst_pair, snd_pair]; exact ⟨hw, (hullB_iff l hB hw).mp h1, h2, (e y h1.1.1.tup.dom _).mp h3, h4⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨g, hg, hs⟩ := fn_ch (by unfold Has Plc; bdd [hP.app1, clsF_sig l B, hT.app2, Cert.sig, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) key
  refine ⟨fun s => fst (g s), by rdd [hg.app1], fun s h => ?_⟩
  obtain ⟨hw, h1, h2, h3, h4⟩ := hs s h
  have h1 := (hullB_iff l hB hw).mpr h1
  exact ⟨_, h1, h2, (e _ h1.1.1.tup.dom _).mpr h3, h4⟩

/-- **Least copies of closed tuples give least tuples of types.** -/
theorem leaT_ex (hB : B ∈ Pw D L) (H : ∀ y, ClosedB D L B y → ∃ c, LeastB D L B y c) {m s t : 𝔐.N} (hs : Pts D L m s) (h : TypB D L B s t) : ∃ ρ, LeaT D L B m t ρ := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := id h
  have hy := h1.1.1
  obtain ⟨c, c1, c2⟩ := H y hy
  have hc := copB_closed l hB hy c1
  have ec : len c = len y := c1.tup.len
  have es := hs.2.1
  obtain ⟨ρ, r1, r2, r3⟩ := seq_fn (g := fun i => ent c (ent (snd t) i)) (by bdd [Fn0.ent]) m
  have pl (i : 𝔐.N) (hi : i < m) := h6 i (es.symm ▸ hi)
  refine ⟨ρ, ⟨⟨r1, r2, fun i hi => by rw [r3 i hi]; exact hc.tup.dom _ (ec.symm ▸ (pl i hi).1)⟩, ?_⟩, fun s' hs' h' i hi => ?_⟩
  · refine typB_inv l hB hy hc h3 ((dat_iff h3 hc.tup).mpr c1) ⟨h4, h5, h6⟩ ⟨h4, h5.trans (es.trans r2.symm), fun i hi => ?_⟩ h
    have hi := r2 ▸ hi
    exact ⟨ec.symm ▸ (pl i hi).1, (r3 i hi).symm⟩
  · obtain ⟨y', k1, -, k3, -, -, k6⟩ := h'
    rw [r3 i hi, ← (k6 i (hs'.2.1.symm ▸ hi)).2]
    exact c2 y' ((dat_iff h3 k1.1.1.tup).mp k3) _ (pl i hi).1
end

end LogicUnity.CrossRepo.WeakBase.Reb
