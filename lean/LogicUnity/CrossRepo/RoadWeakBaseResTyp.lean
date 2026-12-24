import LogicUnity.CrossRepo.RoadWeakBaseResDic
import LogicUnity.CrossRepo.RoadWeakBaseOccDat

/-!
# WEAK BASE: types of finite sets of points, for the level without named maps, in every model of RCA₀

The level without S is the case β = 0 of `RoadWeakBaseNam*` and `RoadWeakBaseOcc*`: B = 0. The world is ω^X for a linear order X = (D, L) of the model.

* `Pts D L m s`: s lists m points, that is names over (D, L).
* `Hull D L s y`: y is the least finite closed set that contains the points of s. `hull_iff`: its members are 0 and the beginnings of the points.
* **`Typ D L s t`: t is the type of s**: t = (P, σ), P the datum of the hull (`DatB`: number of places and all true facts about them), and σ the places of the points. `typ_ex`, `typ_uniq`: every s has exactly one type.
* `typ_ren`: a relation that respects the orders of two worlds keeps the type.
* `can_ex`: each s is the image of a canonical m-tuple of names over the numbers, whose exponents are 0, …, r − 1 without gaps. **`can_uniq`: canonical tuples with the same type are equal.**
* **`typ_inv`**: if s and s′, in two worlds, are at the same places of two closed tuples with the same datum, they have the same type. So a property of m points that depends only on a closed set around them and their places in it is a property of types.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- s lists m names over (D, L). -/
def Pts (D L : Set 𝔐.N) (m s : 𝔐.N) : Prop := IsSeq s ∧ len s = m ∧ ∀ i, i < m → ent s i ∈ Pw D L
/-- All points of s are members of y. -/
def Has (y s : 𝔐.N) : Prop := ∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i
/-- **y is the least closed superset of the points of s.** -/
def Hull (D L : Set 𝔐.N) (s y : 𝔐.N) : Prop := (ClosedB D L 0 y ∧ Has y s) ∧ ∀ y', ClosedB D L 0 y' → Has y' s → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p
/-- The points of s are at the places σ of y. -/
def Plc (y s σ : 𝔐.N) : Prop := IsSeq σ ∧ len σ = len s ∧ ∀ i, i < len s → ent σ i < len y ∧ ent y (ent σ i) = ent s i
/-- **t is the type of s.** -/
def Typ (D L : Set 𝔐.N) (s t : 𝔐.N) : Prop := ∃ y, Hull D L s y ∧ (t = pair (fst t) (snd t) ∧ DatB D L 0 (fst t) y ∧ Plc y s (snd t))

/-! ### β = 0 -/

theorem add0 {L : Set 𝔐.N} {x : 𝔐.N} (h : IsSeq x) : AddR L 0 x x := by
  by_cases z : len x = 0
  · exact .inl ⟨z, eq_nil h z⟩
  · have z0 : len (0 : 𝔐.N) = 0 := len_zero
    exact .inr ⟨z, 0, z0.symm ▸ lt_succ_self 0, ⟨zero_le, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd (z0 ▸ hi) (not_lt_zero i)⟩, (zero_add _).symm, fun i hi => absurd hi (not_lt_zero i), fun i _ => by rw [zero_add]⟩
theorem add0_eq {D L : Set 𝔐.N} (l : Lin D L) {z x : 𝔐.N} (hz : IsSeq z) (hx : IsSeq x) (a : AddR L 0 z x) : z = x := add_canc l pw_nil hz hx a (add0 hx)

section
variable {D L : Set 𝔐.N} (l : Lin D L)

/-- z is a beginning of x. -/
def Beg (z x : 𝔐.N) : Prop := len z ≤ len x ∧ ∀ j, j < len z → ent z j = ent x j
/-- The members of y are 0 and beginnings of points. -/
def Own (s y : 𝔐.N) : Prop := ∀ p, p < len y → len (ent y p) = 0 ∨ ∃ i, i < len s ∧ Beg (ent y p) (ent s i)

theorem closed_beg {y x z : 𝔐.N} (hy : ClosedB D L 0 y) (h : ∃ p, p < len y ∧ ent y p = x) (hz : IsSeq z) (b : Beg z x) : ∃ p, p < len y ∧ ent y p = z := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, q1, q2⟩ := hy.prefixes hp _ b.1
  exact ⟨q, hq, seq_ext (hy.tup.dom q hq).1 hz q1 fun i hi => (q2 i (q1 ▸ hi)).trans (b.2 i (q1 ▸ hi)).symm⟩

theorem own_hull {s y : 𝔐.N} (hy : ClosedB D L 0 y) (h : Has y s) (o : Own s y) : Hull D L s y := by
  refine ⟨⟨hy, h⟩, fun y' hy' h' p hp => ?_⟩
  rcases o p hp with e | ⟨i, hi, b⟩
  · obtain ⟨q, hq, e'⟩ := hy'.zero
    exact ⟨q, hq, (eq_nil (hy'.tup.dom q hq).1 e').trans (eq_nil (hy.tup.dom p hp).1 e).symm⟩
  · exact closed_beg hy' (h' i hi) (hy.tup.dom p hp).1 b

include l
theorem own_ex {m s : 𝔐.N} (hs : Pts D L m s) : ∃ y, ClosedB D L 0 y ∧ Has y s ∧ Own s y := by
  obtain ⟨h1, rfl, h3⟩ := hs
  let S (z : 𝔐.N) : Prop := z ∈ Pw D L ∧ (len z = 0 ∨ ∃ i, i < len s ∧ Beg z (ent s i))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S, Beg]; bdd [Fn0.memF (pw_lin l).dom, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (s + 1) s
  have bd (z : 𝔐.N) (h : S z) : z < w + 1 := by
    obtain ⟨h1, h | ⟨i, -, h2, h3⟩⟩ := h
    · rw [eq_nil h1.1 h]; exact pos_iff_ne_zero.mpr (succ_ne_zero _)
    · exact (hw.bd h1.1 (h2.trans ((len_le _).trans (ent_le _ _))) fun j hj => by
        rw [h3 j hj]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _))).trans (lt_succ_self w)
  have pre (x z : 𝔐.N) (h : S x) (hz : IsSeq z) (le : len z ≤ len x) (e : ∀ i, i < len z → ent z i = ent x i) : S z := by
    refine ⟨pw_pre hz h.1 le e, ?_⟩
    rcases h.2 with h | ⟨i, hi, h2, h3⟩
    · exact .inl (le_antisymm (h ▸ le) zero_le)
    · exact .inr ⟨i, hi, le.trans h2, fun j hj => (e j hj).trans (h3 j (hj.trans_le le))⟩
  obtain ⟨y, y1, y2⟩ := closed_mk l pw_nil hS (fun z h => h.1) bd ⟨pw_nil, .inl len_zero⟩ pre (fun x z h hz a => add0_eq l hz.1 h.1.1 a ▸ h)
  exact ⟨y, y1, fun i hi => (y2 _).mpr ⟨h3 i hi, .inr ⟨i, hi, le_rfl, fun _ _ => rfl⟩⟩, fun p hp => ((y2 _).mp ⟨p, hp, rfl⟩).2⟩

/-- **The hull: 0 and the beginnings of the points.** -/
theorem hull_iff {m s y : 𝔐.N} (hs : Pts D L m s) : Hull D L s y ↔ ClosedB D L 0 y ∧ Has y s ∧ Own s y := by
  refine ⟨fun h => ⟨h.1.1, h.1.2, fun p hp => ?_⟩, fun h => own_hull h.1 h.2.1 h.2.2⟩
  obtain ⟨y', h1, h2, h3⟩ := own_ex l hs
  obtain ⟨q, hq, e⟩ := h.2 y' h1 h2 p hp
  exact e ▸ h3 q hq

theorem hull_uniq {s y y' : 𝔐.N} (h : Hull D L s y) (h' : Hull D L s y') : y = y' :=
  (tup_ext (pw_lin l) h.1.1.tup h'.1.1.tup fun z => ⟨fun ⟨p, hp, e⟩ => e ▸ h.2 y' h'.1.1 h'.1.2 p hp, fun ⟨p, hp, e⟩ => e ▸ h'.2 y h.1.1 h.1.2 p hp⟩).2

theorem plc_ex {s y : 𝔐.N} (h : Has y s) : ∃ σ, Plc y s σ := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_seq (R := fun i p => p < len y ∧ ent y p = ent s i) (by bdd [Fn0.len, Fn0.ent]) (len s) h
  exact ⟨σ, h1, h2, h3⟩
theorem typ_mk {s y : 𝔐.N} (h : Hull D L s y) : ∃ t, Typ D L s t := by
  obtain ⟨P, hP⟩ := datB_ex l pw_nil h.1.1.tup.dom
  obtain ⟨σ, hσ⟩ := plc_ex l h.1.2
  exact ⟨pair P σ, y, h, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hP, by rw [snd_pair]; exact hσ⟩
/-- **Every tuple of points has a type.** -/
theorem typ_ex {m s : 𝔐.N} (hs : Pts D L m s) : ∃ t, Typ D L s t := by obtain ⟨y, h⟩ := own_ex l hs; exact typ_mk l ((hull_iff l hs).mpr h)
/-- **It has only one.** -/
theorem typ_uniq {s t t' : 𝔐.N} (h : Typ D L s t) (h' : Typ D L s t') : t = t' := by
  obtain ⟨y, a, a1, a2, a3, a4, a5⟩ := h; obtain ⟨y', b, b1, b2, b3, b4, b5⟩ := h'
  obtain rfl := hull_uniq l a b
  rw [a1, b1, datB_uniq a2 b2, seq_ext a3 b3 (a4.trans b4.symm) fun i hi => ?_]
  have hi := a4 ▸ hi
  exact (a.1.1.tup.eq_iff (pw_lin l) (a5 i hi).1 (b5 i hi).1).mp ((a5 i hi).2.trans (b5 i hi).2.symm)
omit l in
theorem Typ.len {s t : 𝔐.N} (h : Typ D L s t) : WeakBase.len (snd t) = WeakBase.len s := by obtain ⟨y, -, -, -, -, h, -⟩ := h; exact h
end

/-! ### Two worlds -/

section
variable {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {R : 𝔐.N → 𝔐.N → Prop} (P : PI L L' R)
include P

/-- Differences go to differences. -/
theorem add_two {x x' d y y' : 𝔐.N} (hd : IsSeq d) (hx : SeqR R x x') (hy : SeqR R y y') (a : AddR L x d y) (w : y' ∈ Pw D' L') : ∃ d', SeqR R d d' ∧ AddR L' x' d' y' ∧ d' ∈ Pw D' L' := by
  obtain ⟨k, hk, t⟩ := add_tail a hd
  obtain ⟨d', t'⟩ := tail_ex (s := y') (k := k) (hy.2.2.1 ▸ hk)
  exact ⟨d', t.rel t' hy, (add_PI P hx (t.rel t' hy) hy).mp a, t'.pw w⟩
theorem eas_two {x x' y y' a a' b b' : 𝔐.N} (hx : SeqR R x a) (hx' : SeqR R x' a') (hy : SeqR R y b) (hy' : SeqR R y' b') (w : a' ∈ Pw D' L') (w' : b' ∈ Pw D' L') (h : EasR D L x x' y y') : EasR D' L' a a' b b' := by
  obtain ⟨d, e, d1, e1, d2, e2, le⟩ := h
  obtain ⟨d', a1, a2, a3⟩ := add_two P d1.1 hx hx' d2 w
  obtain ⟨e', b1, b2, b3⟩ := add_two P e1.1 hy hy' e2 w'
  exact ⟨d', e', a3, b3, a2, b2, fun z => le (P.symm.lex b1.symm a1.symm z)⟩
theorem tig_two {x y a b : 𝔐.N} (hx : SeqR R x a) (hy : SeqR R y b) (w : b ∈ Pw D' L') (h : TigR D L x y) : TigR D' L' a b := by
  obtain ⟨e, e1, e2, e3⟩ := h
  obtain ⟨d, a1, a2, a3⟩ := add_two P e1.1 hx hy e3 w
  exact ⟨d, a3, a1.2.2.1 ▸ e2, a2⟩
omit P in
theorem seq0 : SeqR R 0 0 := ⟨isSeq_zero, isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
theorem fct_two {y c f : 𝔐.N} (e : len c = len y) (h : ∀ p, p < len y → SeqR R (ent y p) (ent c p)) (w : ∀ p, p < len y → ent c p ∈ Pw D' L') (k : FctB D L 0 y f) : FctB D' L' 0 c f := by
  unfold FctB; rw [e]
  rcases k with ⟨p, hp, k, z⟩ | ⟨p, hp, p', hp', q, hq, q', hq', o, k, z⟩ | ⟨p, hp, q, hq, o, k, z⟩ | ⟨p, hp, q, hq, k, z⟩ | ⟨q, hq, k, z⟩
  · exact .inl ⟨p, hp, k, (h p hp).2.2.1 ▸ z⟩
  · exact .inr (.inl ⟨p, hp, p', hp', q, hq, q', hq', o, k, eas_two P (h p hp) (h p' hp') (h q hq) (h q' hq') (w p' hp') (w q' hq') z⟩)
  · exact .inr (.inr (.inl ⟨p, hp, q, hq, o, k, tig_two P (h p hp) (h q hq) (w q hq) z⟩))
  · exact .inr (.inr (.inr (.inl ⟨p, hp, q, hq, k, (add_PI P seq0 (h p hp) (h q hq)).mp z⟩)))
  · exact .inr (.inr (.inr (.inr ⟨q, hq, k, _, w q hq, add0 (w q hq).1⟩)))
/-- **The datum is the same in both worlds.** -/
theorem dat_two {y c Q : 𝔐.N} (e : len c = len y) (h : ∀ p, p < len y → SeqR R (ent y p) (ent c p)) (v : ∀ p, p < len y → ent y p ∈ Pw D L) (w : ∀ p, p < len y → ent c p ∈ Pw D' L') : DatB D L 0 Q y ↔ DatB D' L' 0 Q c := by
  unfold DatB; rw [e]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun f => ?_
  rw [show FctB D L 0 y f ↔ FctB D' L' 0 c f from ⟨fct_two P e h w, fct_two P.symm e.symm (fun p hp => (h p (e ▸ hp)).symm) fun p hp => v p (e ▸ hp)⟩]

include l l'
/-- **The image of a closed tuple is closed.** -/
theorem cls_two {y c : 𝔐.N} (hc : IsSeq c) (e : len c = len y) (h : ∀ p, p < len y → SeqR R (ent y p) (ent c p)) (w : ∀ p, p < len y → ent c p ∈ Pw D' L') (hy : ClosedB D L 0 y) : ClosedB D' L' 0 c := by
  obtain ⟨h1, h2, h3, -⟩ := (closed_iff l pw_nil).mp hy
  refine (closed_iff l' pw_nil).mpr ⟨⟨hc, rfl, fun p hp => w p (e ▸ hp), fun i hi j hj => ?_⟩, ?_, fun p hp k hk => ?_, fun q hq _ => ⟨q, hq, add0 (w q (e ▸ hq)).1⟩⟩
  · have hi := e ▸ hi
    exact (P.seq _ _ _ _ (h j (hj.trans hi)) (h i hi)).1.mp (h1.inc i hi j hj)
  · obtain ⟨p, hp, z⟩ := h2; exact ⟨p, e.symm ▸ hp, (h p hp).2.2.1 ▸ z⟩
  · have hp := e ▸ hp
    have a := h p hp
    obtain ⟨q, hq, q1, q2⟩ := h3 p hp k (a.2.2.1.symm ▸ hk)
    have b := h q hq
    refine ⟨q, e.symm ▸ hq, b.2.2.1.symm.trans q1, fun i hi => ?_⟩
    have r1 := b.2.2.2 i (q1.symm ▸ hi)
    have r2 := a.2.2.2 i (hi.trans_le (a.2.2.1.symm ▸ (lt_succ_le _ _).mp hk))
    rw [q2 i hi] at r1
    exact (P _ _ _ _ r1 r2).2.mp rfl

/-- **The type is the same in both worlds.** -/
theorem typ_ren (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {m s s' t : 𝔐.N} (hs : Pts D L m s) (hs' : Pts D' L' m s') (h : ∀ i, i < m → SeqR R (ent s i) (ent s' i)) (k : Typ D L s t) : Typ D' L' s' t := by
  obtain ⟨y, k0, k1, k2, k3, k4, k5⟩ := k
  obtain ⟨hy, hh, ho⟩ := (hull_iff l hs).mp k0
  have es : len s = m := hs.2.1
  have es' : len s' = m := hs'.2.1
  -- the image of a member, as a beginning of a point
  have im (p : 𝔐.N) (hp : p < len y) : ∃ z, SeqR R (ent y p) z ∧ z ∈ Pw D' L' ∧ (len z = 0 ∨ ∃ i, i < m ∧ Beg z (ent s' i)) := by
    have yp := (hy.tup.dom p hp).1
    rcases ho p hp with e | ⟨i, hi, b1, b2⟩
    · rw [eq_nil yp e]; exact ⟨0, seq0, pw_nil, .inl len_zero⟩
    · have hi := es ▸ hi
      have a := h i hi
      obtain ⟨z, z1, z2, z3⟩ := seq_fn (g := fun j => ent (ent s' i) j) (.ent (.const _) (.var 0)) (len (ent y p))
      have le : len z ≤ len (ent s' i) := by rw [z2, ← a.2.2.1]; exact b1
      have en (j : 𝔐.N) (hj : j < len z) : ent z j = ent (ent s' i) j := z3 j (z2 ▸ hj)
      exact ⟨z, ⟨yp, z1, z2.symm, fun j hj => by rw [z3 j hj, b2 j hj]; exact a.2.2.2 j (hj.trans_le b1)⟩, pw_pre z1 (hs'.2.2 i hi) le en, .inr ⟨i, hi, le, en⟩⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR R (ent y p) z) (by bdd [Fn0.seqR hR, Fn0.ent]) (len y) fun p hp => by obtain ⟨z, a, -⟩ := im p hp; exact ⟨z, a⟩
  have c4 (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw D' L' ∧ (len (ent c p) = 0 ∨ ∃ i, i < m ∧ Beg (ent c p) (ent s' i)) := by
    obtain ⟨z, a, b⟩ := im p hp; rw [P.eq (c3 p hp) a rfl]; exact b
  have w (p : 𝔐.N) (hp : p < len y) := (c4 p hp).1
  have pl (i : 𝔐.N) (hi : i < m) (p : 𝔐.N) (hp : p < len y) (e : ent y p = ent s i) : ent c p = ent s' i := P.eq (c3 p hp) (h i hi) e
  refine ⟨c, (hull_iff l' hs').mpr ⟨cls_two l l' P c1 c2 c3 w hy, fun i hi => ?_, fun p hp => ?_⟩, k1, (dat_two P c2 c3 hy.tup.dom w).mp k2, k3, k4.trans (es.trans es'.symm), fun i hi => ?_⟩
  · have hi := es' ▸ hi
    obtain ⟨p, hp, e⟩ := hh i (es.symm ▸ hi)
    exact ⟨p, c2.symm ▸ hp, pl i hi p hp e⟩
  · rw [es']; exact (c4 p (c2 ▸ hp)).2
  · have hi := es' ▸ hi
    obtain ⟨a, b⟩ := k5 i (es.symm ▸ hi)
    exact ⟨c2.symm ▸ a, pl i hi _ a b⟩
end

/-! ### Canonical tuples -/

/-- i is the place of u in e. -/
def At (e i u : 𝔐.N) : Prop := i < len e ∧ ent e i = u
theorem at_sig (e : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => At e (v 0) (v 1) := by unfold At; bdd [Fn0.len, Fn0.ent]
theorem at_PI {D L : Set 𝔐.N} (l : Lin D L) {e : 𝔐.N} (h : Tup D L (len e) e) : PI (NLt 𝔐) L (At e) := by
  rintro i u j v ⟨hi, rfl⟩ ⟨hj, rfl⟩
  exact ⟨nlt.trans (h.lt_iff l hi hj).symm, (h.eq_iff l hi hj).symm⟩

/-- **κ is canonical with r exponents**: a tuple of names over the numbers with the exponents 0, …, r − 1. -/
def Can (m r κ : 𝔐.N) : Prop := Pts Set.univ (NLt 𝔐) m κ ∧ (∀ i, i < m → ∀ j, j < len (ent κ i) → ent (ent κ i) j < r) ∧ ∀ v, v < r → ∃ i, i < m ∧ ∃ j, j < len (ent κ i) ∧ ent (ent κ i) j = v
/-- s is κ with the exponents replaced by those of the list e. -/
def Img (m e κ s : 𝔐.N) : Prop := ∀ i, i < m → SeqR (At e) (ent κ i) (ent s i)

theorem pts_img {D L : Set 𝔐.N} (l : Lin D L) {m e κ : 𝔐.N} (he : Tup D L (len e) e) (hκ : Pts Set.univ (NLt 𝔐) m κ) (h : ∀ i, i < m → ∀ j, j < len (ent κ i) → ent (ent κ i) j < len e) : ∃ s, Pts D L m s ∧ Img m e κ s := by
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i z => SeqR (At e) (ent κ i) z) (by bdd [Fn0.seqR (at_sig e), Fn0.ent]) m fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := seq_fn (g := fun j => ent e (ent (ent κ i) j)) (by bdd [Fn0.ent]) (len (ent κ i))
    exact ⟨z, (hκ.2.2 i hi).1, z1, z2.symm, fun j hj => ⟨h i hi j hj, (z3 j hj).symm⟩⟩
  refine ⟨s, ⟨s1, s2, fun i hi => ?_⟩, s3⟩
  obtain ⟨-, a1, a2, a3⟩ := s3 i hi
  refine ⟨a1, fun j hj => ?_, fun j hj k hk z => ?_⟩
  · obtain ⟨b1, b2⟩ := a3 j (a2 ▸ hj); rw [← b2]; exact he.dom _ b1
  · have hj := a2 ▸ hj
    exact (hκ.2.2 i hi).2.2 j hj k hk ((at_PI l he _ _ _ _ (a3 k (hk.trans hj)) (a3 j hj)).1.mpr z)

/-- **Each tuple of points is the image of a canonical tuple.** -/
theorem can_ex {D L : Set 𝔐.N} (l : Lin D L) {m s : 𝔐.N} (hs : Pts D L m s) : ∃ e κ, Tup D L (len e) e ∧ Can m (len e) κ ∧ Img m e κ s := by
  obtain ⟨e, e1, e2⟩ := sort_ex l (P := fun u => ∃ i, i < m ∧ ∃ j, j < len (ent s i) ∧ ent (ent s i) j = u) (by bdd [Fn0.len, Fn0.ent]) (by rintro _ ⟨i, hi, j, hj, rfl⟩; exact (hs.2.2 i hi).2.1 j hj) (s + 1)
  have ix (i : 𝔐.N) (hi : i < m) (j : 𝔐.N) (hj : j < len (ent s i)) : ∃ v, At e v (ent (ent s i) j) := (e2 _).mpr ⟨(lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), i, hi, j, hj, rfl⟩
  obtain ⟨κ, k1, k2, k3⟩ := exists_seq (R := fun i z => SeqR (At e) z (ent s i)) (by bdd [Fn0.seqR (at_sig e), Fn0.ent]) m fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => At e v (ent (ent s i) j)) (by unfold At; bdd [Fn0.len, Fn0.ent]) (len (ent s i)) (ix i hi)
    exact ⟨z, z1, (hs.2.2 i hi).1, z2, fun j hj => z3 j (z2 ▸ hj)⟩
  refine ⟨e, κ, e1, ⟨⟨k1, k2, fun i hi => ?_⟩, fun i hi j hj => ((k3 i hi).2.2.2 j hj).1, fun v hv => ?_⟩, k3⟩
  · obtain ⟨a0, -, a2, a3⟩ := k3 i hi
    exact ⟨a0, fun _ _ => Set.mem_univ _, fun j hj k hk z => (hs.2.2 i hi).2.2 j (a2 ▸ hj) k hk ((at_PI l e1 _ _ _ _ (a3 k (hk.trans hj)) (a3 j hj)).1.mp z)⟩
  · obtain ⟨-, i, hi, j, hj, q⟩ := (e2 _).mp ⟨v, hv, rfl⟩
    obtain ⟨-, -, a2, a3⟩ := k3 i hi
    have hj := a2.symm ▸ hj
    refine ⟨i, hi, j, hj, (e1.eq_iff l (a3 j hj).1 hv).mp ((a3 j hj).2.trans q)⟩

/-- The canonical tuple has the same type. -/
theorem can_typ {D L : Set 𝔐.N} (l : Lin D L) {m s e κ t : 𝔐.N} (hs : Pts D L m s) (he : Tup D L (len e) e) (hκ : Pts Set.univ (NLt 𝔐) m κ) (h : Img m e κ s) : Typ D L s t ↔ Typ Set.univ (NLt 𝔐) κ t :=
  ⟨typ_ren l nlt_lin (at_PI l he).symm ((at_sig e).app2 (.var 1) (.var 0)) hs hκ fun i hi => (h i hi).symm, typ_ren nlt_lin l (at_PI l he) (at_sig e) hκ hs h⟩

/-- **Canonical tuples of the same type are equal.** -/
theorem can_uniq {m r r' κ κ' t : 𝔐.N} (h : Can m r κ) (h' : Can m r' κ') (k : Typ Set.univ (NLt 𝔐) κ t) (k' : Typ Set.univ (NLt 𝔐) κ' t) : κ = κ' := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨y, k0, -, k2, -, k4, k5⟩ := k; obtain ⟨y', k0', -, k2', -, k4', k5'⟩ := k'
  obtain ⟨hy, hh, ho⟩ := (hull_iff l h.1).mp k0; obtain ⟨hy', hh', ho'⟩ := (hull_iff l h'.1).mp k0'
  have C := ((dat_iff k2 hy'.tup).mp k2').form l pw_nil hy
  have Q := C.PI l hy.tup
  have em : len κ = m := h.1.2.1
  have em' : len κ' = m := h'.1.2.1
  have rel (i : 𝔐.N) (hi : i < m) : SeqR (ExpR y y') (ent κ i) (ent κ' i) := by
    obtain ⟨a, b⟩ := k5 i (em.symm ▸ hi); obtain ⟨-, b'⟩ := k5' i (em'.symm ▸ hi)
    have := C.rel hy.tup a; rwa [b, b'] at this
  -- the exponents of the hulls are those of the points
  have use {m r κ y p i : 𝔐.N} (h : Can m r κ) (em : len κ = m) (ho : Own κ y) (hp : p < len y) (hi : i < len (ent y p)) : ent (ent y p) i < r := by
    rcases ho p hp with e | ⟨c, hc, b1, b2⟩
    · exact absurd (e ▸ hi) (not_lt_zero i)
    · rw [b2 i hi]; exact h.2.1 c (em ▸ hc) i (hi.trans_le b1)
  have low {u v : 𝔐.N} (a : ExpR y y' u v) : u < r ∧ v < r' := by
    obtain ⟨p, hp, i, hi, rfl, rfl⟩ := a
    have e := C.dom p hp
    exact ⟨use h em ho hp hi, use h' em' ho' (C.seq.2.symm ▸ hp) (e.2.1.symm ▸ hi)⟩
  have ex1 {u : 𝔐.N} (hu : u < r) : ∃ v, ExpR y y' u v := by
    obtain ⟨i, hi, j, hj, rfl⟩ := h.2.2 u hu; exact ⟨_, (rel i hi).2.2.2 j hj⟩
  have ex2 {v : 𝔐.N} (hv : v < r') : ∃ u, ExpR y y' u v := by
    obtain ⟨i, hi, j, hj, rfl⟩ := h'.2.2 v hv; exact ⟨_, (rel i hi).2.2.2 j ((rel i hi).2.2.1.symm ▸ hj)⟩
  have key : ∀ u v, ExpR y y' u v → u = v := by
    refine strong1 (R := fun u => ∀ v, ExpR y y' u v → u = v) ?_ fun u ih v a => ?_
    · have : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => ∀ v, v < r' → ExpR y y' (w 0) v → w 0 = v := by unfold ExpR; bdd [Fn0.len, Fn0.ent]
      exact this.of_iff fun w => ⟨fun h v _ => h v, fun h v a => h v (low a).2 a⟩
    rcases lt_trichotomy u v with q | q | q
    · obtain ⟨w, b⟩ := ex2 (q.trans (low a).2)
      have c := nlt.mp ((Q _ _ _ _ b a).1.mpr (nlt.mpr q))
      exact absurd c (ih w c u b ▸ RCA0.irrefl _)
    · exact q
    · obtain ⟨w, b⟩ := ex1 (q.trans (low a).1)
      obtain rfl := ih v q w b
      exact ((Q _ _ _ _ b a).2.mpr rfl).symm
  refine seq_ext h.1.1 h'.1.1 (em.trans em'.symm) fun i hi => ?_
  obtain ⟨a1, a2, a3, a4⟩ := rel i (em ▸ hi)
  exact seq_ext a1 a2 a3 fun j hj => key _ _ (a4 j hj)

/-- **A closed set around the points decides their type**: s and s′ are at the same places σ of closed tuples with the same datum. -/
theorem typ_inv {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {P y y' s s' σ m t : 𝔐.N} (hy : ClosedB D L 0 y) (hy' : ClosedB D' L' 0 y') (d : DatB D L 0 P y) (d' : DatB D' L' 0 P y')
    (hs : Pts D L m s) (hs' : Pts D' L' m s') (p : Plc y s σ) (p' : Plc y' s' σ) (h : Typ D L s t) : Typ D' L' s' t := by
  have ln := nlt_lin (𝔐 := 𝔐)
  -- both closed tuples as canonical tuples over the numbers
  have mk {D L : Set 𝔐.N} (l : Lin D L) {y s : 𝔐.N} (hy : ClosedB D L 0 y) (d : DatB D L 0 P y) (hs : Pts D L m s) (p : Plc y s σ) : ∃ c x, ClosedB Set.univ (NLt 𝔐) 0 c ∧ DatB Set.univ (NLt 𝔐) 0 P c ∧
      Pts Set.univ (NLt 𝔐) m x ∧ (∀ i, i < m → ent σ i < len c ∧ ent c (ent σ i) = ent x i) ∧ ∀ t, Typ D L s t ↔ Typ Set.univ (NLt 𝔐) x t := by
    obtain ⟨e, c, e1, c1, c2⟩ := can_ex l (m := len y) (s := y) ⟨hy.tup.seq, rfl, hy.tup.dom⟩
    have Q := (at_PI l e1).symm
    have ec : len c = len y := c1.1.2.1
    have rl (p : 𝔐.N) (hp : p < len y) := (c2 p hp).symm
    have es : len s = m := hs.2.1
    obtain ⟨x, x1, x2, x3⟩ := seq_fn (g := fun i => ent c (ent σ i)) (by bdd [Fn0.ent]) m
    have pl (i : 𝔐.N) (hi : i < m) := p.2.2 i (es.symm ▸ hi)
    have hx : Pts Set.univ (NLt 𝔐) m x := ⟨x1, x2, fun i hi => by rw [x3 i hi]; exact c1.1.2.2 _ (pl i hi).1⟩
    refine ⟨c, x, cls_two l ln Q c1.1.1 ec rl c1.1.2.2 hy, (dat_two Q ec rl hy.tup.dom c1.1.2.2).mp d, hx, fun i hi => ⟨ec.symm ▸ (pl i hi).1, (x3 i hi).symm⟩, fun t => can_typ l hs e1 hx fun i hi => ?_⟩
    rw [x3 i hi, ← (pl i hi).2]; exact c2 _ (pl i hi).1
  obtain ⟨c, x, c1, c2, c3, c4, c5⟩ := mk l hy d hs p
  obtain ⟨c', x', c1', c2', c3', c4', c5'⟩ := mk l' hy' d' hs' p'
  have C := ((dat_iff c2 c1'.tup).mp c2').form ln pw_nil c1
  refine (c5' t).mpr (typ_ren ln ln (C.PI ln c1.tup) (by unfold ExpR; bdd [Fn0.len, Fn0.ent]) c3 c3' (fun i hi => ?_) ((c5 t).mp h))
  have := C.rel c1.tup (c4 i hi).1
  rwa [(c4 i hi).2, (c4' i hi).2] at this

end LogicUnity.CrossRepo.WeakBase.Res
