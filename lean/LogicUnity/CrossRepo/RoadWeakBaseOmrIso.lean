import LogicUnity.CrossRepo.RoadWeakBaseOmcSen

/-!
# WEAK BASE: representation and isomorphism in every model of RCA₀, for both maps

On paper (`rep_closed`, `rep_iso`): the copies of patterns are exactly the finite closed sets, and two of them, in any two worlds, are copies of one pattern iff there is an order isomorphism that keeps `Easier`, `Tight` and the map. Here a pattern is a datum, and the isomorphism is a code h of a map of places.

* `IsoB`, `IsoM`: h is an order isomorphism from the places of y to the places of c that keeps x′ − x ≤ y′ − y, y = x + ω^e, and the map: ξ ↦ β + ξ, and ω·ξ. The two tuples may be in two worlds, with β and β′.
* `iso_idn`: such an h is the identity; so y and c have the same length.
* **`isoB_iff`, `isoM_iff`**: two closed tuples have a common datum iff there is an isomorphism.
* `two_closedB` (from the second reading `audit-combined-15`): for ξ ↦ β + ξ an increasing tuple with the datum of a closed tuple is closed, also in another world.
* **`rep_mul`**: one set O of the model, the same for all linear orders Y: an increasing tuple of names over ω + Y is closed iff its datum is in O. Every P in O is the datum of a closed tuple over the numbers.
* **`rep_add`**: for ξ ↦ β + ξ: an increasing tuple is closed iff its datum is the datum of a closed tuple over the numbers, for some β₀ (`PatB`). Here no set is claimed.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **h is an order isomorphism of the places of y and c.** -/
structure IsoP (y c h : 𝔐.N) : Prop where
  seq : IsSeq h ∧ len h = len y
  into : ∀ p, p < len y → ent h p < len c
  onto : ∀ q, q < len c → ∃ p, p < len y ∧ ent h p = q
  inc : ∀ p, p < len y → ∀ q, q < p → ent h q < ent h p
/-- h keeps the two relations without the map. -/
structure IsoR (D L D' L' : Set 𝔐.N) (y c h : 𝔐.N) : Prop where
  eas : ∀ p, p < len y → ∀ p', p' < len y → ∀ q, q < len y → ∀ q', q' < len y → p ≤ p' → q ≤ q' →
    (EasR D L (ent y p) (ent y p') (ent y q) (ent y q') ↔ EasR D' L' (ent c (ent h p)) (ent c (ent h p')) (ent c (ent h q)) (ent c (ent h q')))
  tig : ∀ p, p < len y → ∀ q, q < len y → p < q → (TigR D L (ent y p) (ent y q) ↔ TigR D' L' (ent c (ent h p)) (ent c (ent h q)))
/-- **h is an isomorphism for the map ξ ↦ β + ξ**, with β in the first world and β′ in the second. -/
def IsoB (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' y c h : 𝔐.N) : Prop := IsoP y c h ∧ IsoR D L D' L' y c h ∧
  ∀ p, p < len y → ∀ q, q < len y → (AddR L B (ent y p) (ent y q) ↔ AddR L' B' (ent c (ent h p)) (ent c (ent h q)))
/-- **h is an isomorphism for the map ω·ξ.** -/
def IsoM (D L D' L' : Set 𝔐.N) (y c h : 𝔐.N) : Prop := IsoP y c h ∧ IsoR (FD D) (FL L) (FD D') (FL L') y c h ∧
  ∀ p, p < len y → ∀ q, q < len y → (ShR (ent y p) (ent y q) ↔ ShR (ent c (ent h p)) (ent c (ent h q)))

/-- **An order isomorphism of the places is the identity.** -/
theorem iso_idn {y c h : 𝔐.N} (H : IsoP y c h) : len c = len y ∧ ∀ p, p < len y → ent h p = p := by
  obtain ⟨σ, s1, s2, s3⟩ := idn_ex (𝔐 := 𝔐) (len c)
  have T : Tup Set.univ (NLt 𝔐) (len y) h := ⟨H.seq.1, H.seq.2, fun _ _ => Set.mem_univ _, fun p hp q hq => nlt.mpr (H.inc p hp q hq)⟩
  have T' : Tup Set.univ (NLt 𝔐) (len c) σ := ⟨s1, s2, fun _ _ => Set.mem_univ _, fun p hp q hq => by rw [s3 p hp, s3 q (hq.trans hp)]; exact nlt.mpr hq⟩
  obtain ⟨e, rfl⟩ := tup_ext nlt_lin T T' fun z => ⟨fun ⟨p, hp, k⟩ => ⟨z, k ▸ H.into p hp, s3 z (k ▸ H.into p hp)⟩, fun ⟨p, hp, k⟩ => by
    rw [s3 p hp] at k; subst k; exact H.onto p hp⟩
  exact ⟨e.symm, fun p hp => s3 p (e ▸ hp)⟩
theorem idn_iso {y c h : 𝔐.N} (e : len c = len y) (h1 : IsSeq h ∧ len h = len y ∧ ∀ p, p < len y → ent h p = p) : IsoP y c h :=
  ⟨⟨h1.1, h1.2.1⟩, fun p hp => by rw [h1.2.2 p hp, e]; exact hp, fun q hq => ⟨q, e ▸ hq, h1.2.2 q (e ▸ hq)⟩, fun p hp q hq => by rw [h1.2.2 p hp, h1.2.2 q (hq.trans hp)]; exact hq⟩

/-- The name 0 is at the place 0 of a closed tuple, and only there. -/
theorem zero_at {D L : Set 𝔐.N} {B y : 𝔐.N} (hy : ClosedB D L B y) {p : 𝔐.N} (hp : p < len y) : len (ent y p) = 0 ↔ p = 0 := by
  have key {p : 𝔐.N} (hp : p < len y) (h : len (ent y p) = 0) : p = 0 := by
    by_contra c
    obtain ⟨k, k1, -⟩ := lexL.mp (hy.tup.inc p hp 0 (pos_iff_ne_zero.mpr c))
    exact not_lt_zero k (h ▸ k1)
  refine ⟨key hp, fun h => ?_⟩
  obtain ⟨q, hq, e⟩ := hy.zero
  obtain rfl := key hq e
  rw [h]; exact e

/-- The five kinds of facts are the same for y and c, tuples in two worlds. -/
structure Sam (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' y c : 𝔐.N) : Prop where
  len : len c = len y
  zero : ∀ p, p < WeakBase.len y → (WeakBase.len (ent y p) = 0 ↔ WeakBase.len (ent c p) = 0)
  eas : ∀ p, p < WeakBase.len y → ∀ p', p' < WeakBase.len y → ∀ q, q < WeakBase.len y → ∀ q', q' < WeakBase.len y → p ≤ p' → q ≤ q' → (EasR D L (ent y p) (ent y p') (ent y q) (ent y q') ↔ EasR D' L' (ent c p) (ent c p') (ent c q) (ent c q'))
  tig : ∀ p, p < WeakBase.len y → ∀ q, q < WeakBase.len y → p < q → (TigR D L (ent y p) (ent y q) ↔ TigR D' L' (ent c p) (ent c q))
  map : ∀ p, p < WeakBase.len y → ∀ q, q < WeakBase.len y → (AddR L B (ent y p) (ent y q) ↔ AddR L' B' (ent c p) (ent c q))
  val : ∀ q, q < WeakBase.len y → (ValR D L B (ent y q) ↔ ValR D' L' B' (ent c q))

section
variable {D L D' L' : Set 𝔐.N} {B B' y c P : 𝔐.N}

/-- **Two tuples have the same datum iff the same facts hold**, also in two worlds. -/
theorem dat_sam (h : DatB D L B P y) : DatB D' L' B' P c ↔ Sam D L B D' L' B' y c := by
  constructor
  · intro k
    have e : len c = len y := (pair_inj (k.1.symm.trans h.1)).1
    have F (f : 𝔐.N) : FctB D L B y f ↔ FctB D' L' B' c f := (h.2.2 f).symm.trans (k.2.2 f)
    refine ⟨e, fun p hp => ?_, fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, fun p hp q hq => ?_, fun q hq => ?_⟩
    · exact (fct_zero hp).symm.trans ((F _).trans (fct_zero (e.symm ▸ hp)))
    · exact (fct_eas hp hp' hq hq' a b).symm.trans ((F _).trans (fct_eas (e.symm ▸ hp) (e.symm ▸ hp') (e.symm ▸ hq) (e.symm ▸ hq') a b))
    · exact (fct_tig hp hq a).symm.trans ((F _).trans (fct_tig (e.symm ▸ hp) (e.symm ▸ hq) a))
    · exact (fct_map hp hq).symm.trans ((F _).trans (fct_map (e.symm ▸ hp) (e.symm ▸ hq)))
    · exact (fct_val hq).symm.trans ((F _).trans (fct_val (e.symm ▸ hq)))
  · intro k
    have e := k.len
    refine ⟨by rw [e]; exact h.1, h.2.1, fun f => (h.2.2 f).trans ?_⟩
    unfold FctB; rw [e]
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
    · exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => k.zero p hp
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' =>
        and_congr_right fun a => and_congr_right fun _ => k.eas p hp p' hp' q hq q' hq' a.1 a.2
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun a => and_congr_right fun _ => k.tig p hp q hq a
    · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.map p hp q hq
    · exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.val q hq

theorem datM_sam (h : DatM D L P y) : DatM D' L' P c ↔ Sam (FD D) (FL L) 0 (FD D') (FL L') 0 y c ∧
    (∀ p, p < len y → ∀ q, q < len y → (ShR (ent y p) (ent y q) ↔ ShR (ent c p) (ent c q))) ∧ ∀ q, q < len y → (ValM D L (ent y q) ↔ ValM D' L' (ent c q)) := by
  constructor
  · intro k
    have C := (dat_sam h.2.1).mp k.2.1
    have e := C.len
    have F (f : 𝔐.N) : FctS D L y f ↔ FctS D' L' c f := (h.2.2.2 f).symm.trans (k.2.2.2 f)
    exact ⟨C, fun p hp q hq => (fctS_sh hp hq).symm.trans ((F _).trans (fctS_sh (e.symm ▸ hp) (e.symm ▸ hq))), fun q hq => (fctS_val hq).symm.trans ((F _).trans (fctS_val (e.symm ▸ hq)))⟩
  · rintro ⟨C, s, v⟩
    refine ⟨h.1, (dat_sam h.2.1).mpr C, h.2.2.1, fun f => (h.2.2.2 f).trans ?_⟩
    unfold FctS; rw [C.len]
    exact or_congr (exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => s p hp q hq)
      (exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => v q hq)

variable (l : Lin D L) (l' : Lin D' L')

include l in
/-- **Isomorphism for ξ ↦ β + ξ**: two closed tuples, in any two worlds, with β and β′, have a common datum iff there is an isomorphism between them. -/
theorem isoB_iff (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (hc : ClosedB D' L' B' c) : (∃ P, DatB D L B P y ∧ DatB D' L' B' P c) ↔ ∃ h, IsoB D L B D' L' B' y c h := by
  constructor
  · rintro ⟨P, d, d'⟩
    have S := (dat_sam d).mp d'
    obtain ⟨h, h1⟩ := idn_ex (𝔐 := 𝔐) (len y)
    refine ⟨h, idn_iso S.len h1, ⟨fun p hp p' hp' q hq q' hq' => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
    · rw [h1.2.2 p hp, h1.2.2 p' hp', h1.2.2 q hq, h1.2.2 q' hq']; exact S.eas p hp p' hp' q hq q' hq'
    · rw [h1.2.2 p hp, h1.2.2 q hq]; exact S.tig p hp q hq
    · rw [h1.2.2 p hp, h1.2.2 q hq]; exact S.map p hp q hq
  · rintro ⟨h, H, R, M⟩
    obtain ⟨e, i⟩ := iso_idn H
    obtain ⟨P, d⟩ := datB_ex l hB hy.tup.dom
    have M (p : 𝔐.N) (hp : p < len y) (q : 𝔐.N) (hq : q < len y) : AddR L B (ent y p) (ent y q) ↔ AddR L' B' (ent c p) (ent c q) := by have := M p hp q hq; rwa [i p hp, i q hq] at this
    refine ⟨P, d, (dat_sam d).mpr ⟨e, fun p hp => (zero_at hy hp).trans (zero_at hc (e.symm ▸ hp)).symm, fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, M, fun q hq => ⟨?_, ?_⟩⟩⟩
    · have := R.eas p hp p' hp' q hq q' hq' a b; rwa [i p hp, i p' hp', i q hq, i q' hq'] at this
    · have := R.tig p hp q hq a; rwa [i p hp, i q hq] at this
    · rintro ⟨z, hz, a⟩
      obtain ⟨r, hr, rfl⟩ := hy.pre z hz q hq a
      exact ⟨_, hc.tup.dom r (e.symm ▸ hr), (M r hr q hq).mp a⟩
    · rintro ⟨z, hz, a⟩
      obtain ⟨r, hr, rfl⟩ := hc.pre z hz q (e.symm ▸ hq) a
      have hr := e ▸ hr
      exact ⟨_, hy.tup.dom r hr, (M r hr q hq).mpr a⟩

include l l' in
/-- **Isomorphism for ω·ξ**: two closed tuples, over ω + Y and over ω + Y′, have a common datum iff there is an isomorphism between them. -/
theorem isoM_iff (hy : ClosedM D L y) (hc : ClosedM D' L' c) : (∃ P, DatM D L P y ∧ DatM D' L' P c) ↔ ∃ h, IsoM D L D' L' y c h := by
  constructor
  · rintro ⟨P, d, d'⟩
    obtain ⟨S, s, -⟩ := (datM_sam d).mp d'
    obtain ⟨h, h1⟩ := idn_ex (𝔐 := 𝔐) (len y)
    refine ⟨h, idn_iso S.len h1, ⟨fun p hp p' hp' q hq q' hq' => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
    · rw [h1.2.2 p hp, h1.2.2 p' hp', h1.2.2 q hq, h1.2.2 q' hq']; exact S.eas p hp p' hp' q hq q' hq'
    · rw [h1.2.2 p hp, h1.2.2 q hq]; exact S.tig p hp q hq
    · rw [h1.2.2 p hp, h1.2.2 q hq]; exact s p hp q hq
  · rintro ⟨h, H, R, M⟩
    obtain ⟨e, i⟩ := iso_idn H
    obtain ⟨P, d⟩ := datM_ex l hy.1.tup.dom
    have M (p : 𝔐.N) (hp : p < len y) (q : 𝔐.N) (hq : q < len y) : ShR (ent y p) (ent y q) ↔ ShR (ent c p) (ent c q) := by have := M p hp q hq; rwa [i p hp, i q hq] at this
    have a0 {D L : Set 𝔐.N} (l : Lin D L) {y p q : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hp : p < len y) (hq : q < len y) : AddR L 0 (ent y p) (ent y q) ↔ p = q := by
      rw [← hy.eq_iff (pw_lin l) hp hq]
      exact ⟨fun a => add0_eq l (hy.dom p hp).1 (hy.dom q hq).1 a, fun a => a ▸ add0 (hy.dom p hp).1⟩
    refine ⟨P, d, (datM_sam d).mpr ⟨⟨e, fun p hp => (zero_at hy.1 hp).trans (zero_at hc.1 (e.symm ▸ hp)).symm, fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, fun p hp q hq => ?_, fun q hq => ?_⟩, M, fun q hq => ⟨?_, ?_⟩⟩⟩
    · have := R.eas p hp p' hp' q hq q' hq' a b; rwa [i p hp, i p' hp', i q hq, i q' hq'] at this
    · have := R.tig p hp q hq a; rwa [i p hp, i q hq] at this
    · exact (a0 (sum_lin l) hy.1.tup hp hq).trans (a0 (sum_lin l') hc.1.tup (e.symm ▸ hp) (e.symm ▸ hq)).symm
    · have h1 := hy.1.tup.dom q hq; have h2 := hc.1.tup.dom q (e.symm ▸ hq)
      exact iff_of_true ⟨_, h1, add0 h1.1⟩ ⟨_, h2, add0 h2.1⟩
    · rintro ⟨z, hz, a⟩
      obtain ⟨r, hr, rfl⟩ := hy.2 z hz q hq a
      exact ⟨_, hc.1.tup.dom r (e.symm ▸ hr), (M r hr q hq).mp a⟩
    · rintro ⟨z, hz, a⟩
      obtain ⟨r, hr, rfl⟩ := hc.2 z hz q (e.symm ▸ hq) a
      have hr := e ▸ hr
      exact ⟨_, hy.1.tup.dom r hr, (M r hr q hq).mpr a⟩

/-! ### Representation -/

include l l' in
/-- **For ξ ↦ β + ξ an increasing tuple with the datum of a closed tuple is closed**, also in another world. -/
theorem two_closedB (hB' : B' ∈ Pw D' L') (hy : ClosedB D L B y) (d : DatB D L B P y) (hc : Tup (Pw D' L') (LexL L') (len c) c) (d' : DatB D' L' B' P c) : ClosedB D' L' B' c := by
  have S := (dat_sam d).mp d'
  have e := S.len
  have F (f : 𝔐.N) : FctB D L B y f ↔ FctB D' L' B' c f := (d.2.2 f).symm.trans (d'.2.2 f)
  have y0 : ClosedB D L 0 y := ⟨hy.tup, hy.zero, hy.stop, fun z hz q hq e => ⟨q, hq, (add0_eq l hz.1 (hy.tup.dom q hq).1 e).symm⟩⟩
  obtain ⟨Q, k⟩ := datB_ex l pw_nil hy.tup.dom
  obtain ⟨R, r1, -, r3⟩ := two_zero l l' y0 k hc (dat_zero l l' hy.tup hc e F k)
  have c0 := cls_two l l' r1 hc.seq e r3 (fun p hp => hc.dom p (e.symm ▸ hp)) y0
  refine ⟨hc, c0.zero, c0.stop, fun z hz q hq a => ?_⟩
  have hq' : q < len y := e ▸ hq
  obtain ⟨z0, h0, a0⟩ := (S.val q hq').mpr ⟨z, hz, a⟩
  obtain ⟨r, hr, rfl⟩ := hy.pre z0 h0 q hq' a0
  exact ⟨r, e.symm ▸ hr, add_canc l' hB' (hc.dom r (e.symm ▸ hr)).1 hz.1 ((S.map r hr q hq').mp a0) a⟩
end

/-- **Representation for ω·ξ, with one set of patterns for all worlds**: an increasing tuple of names over ω + Y is closed iff its datum is in O. Every datum in O is the datum of a closed tuple over ω + ω. -/
theorem rep_mul : ∃ O : Set 𝔐.N, O ∈ 𝔐.sets ∧ (∀ P, P ∈ O ↔ OccM Set.univ (NLt 𝔐) P) ∧
    ∀ D L : Set 𝔐.N, Lin D L → ∀ y, Tup (Pw (FD D) (FL L)) (LexL (FL L)) (len y) y → (ClosedM D L y ↔ ∃ P, P ∈ O ∧ DatM D L P y) := by
  obtain ⟨O, hO, -, -, -, o, -⟩ := can_fn (𝔐 := 𝔐)
  have key {D L : Set 𝔐.N} (l : Lin D L) {y P : 𝔐.N} (hy : ClosedM D L y) (d : DatM D L P y) : P ∈ O := by
    obtain ⟨_, κ, _, C, _⟩ := form_ex l hy d; exact (o P).mpr ⟨_, κ, C⟩
  refine ⟨O, hO, fun P => ⟨fun h => ?_, fun ⟨y, hy, d⟩ => key nlt_lin hy d⟩, fun D L l y hy => ⟨fun h => ?_, fun ⟨P, hP, d⟩ => ?_⟩⟩
  · obtain ⟨_, κ, C⟩ := (o P).mp h; exact ⟨κ, C.2.1, C.2.2⟩
  · obtain ⟨P, d⟩ := datM_ex l hy.dom; exact ⟨P, key l h d, d⟩
  · obtain ⟨_, κ, C⟩ := (o P).mp hP; exact two_closed nlt_lin l C.2.1 C.2.2 hy d

/-- P is a pattern for the maps ξ ↦ β + ξ: the datum of a closed tuple over the numbers, for some β₀. -/
def PatB (P : 𝔐.N) : Prop := ∃ B, B ∈ Pw Set.univ (NLt 𝔐) ∧ OccB Set.univ (NLt 𝔐) B P

/-- **Representation for ξ ↦ β + ξ**: an increasing tuple is closed iff its datum is a pattern. -/
theorem rep_add {D L : Set 𝔐.N} (l : Lin D L) {B y : 𝔐.N} (hB : B ∈ Pw D L) (hy : Tup (Pw D L) (LexL L) (len y) y) : ClosedB D L B y ↔ ∃ P, PatB P ∧ DatB D L B P y := by
  have ln := nlt_lin (𝔐 := 𝔐)
  constructor
  · intro h
    obtain ⟨P, d⟩ := datB_ex l hB hy.dom
    refine ⟨P, ?_, d⟩
    -- the members of y, and B at the end
    obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p x => (p < len y ∧ x = ent y p) ∨ (¬ p < len y ∧ x = B)) (by bdd [Fn0.ent, Fn0.len]) (len y + 1) fun p _ => by
      by_cases k : p < len y
      exacts [⟨_, .inl ⟨k, rfl⟩⟩, ⟨_, .inr ⟨k, rfl⟩⟩]
    have t1 {p : 𝔐.N} (hp : p < len y) : ent s p = ent y p := ((s3 p (hp.trans (lt_succ_self _))).resolve_right fun k => k.1 hp).2
    have t2 : ent s (len y) = B := ((s3 _ (lt_succ_self _)).resolve_left fun k => lt_irrefl _ k.1).2
    have hs : Pts D L (len y + 1) s := ⟨s1, s2, fun p hp => by
      rcases s3 p hp with ⟨k, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [hy.dom p k, hB]⟩
    obtain ⟨e, κ, e1, k1, k2⟩ := Res.can_ex l hs
    obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun p => ent κ p) (by bdd [Fn0.ent]) (len y)
    have Q := (at_PI l e1).symm
    have b : SeqR (fun u v => At e v u) B (ent κ (len y)) := by have := (k2 _ (lt_succ_self (len y))).symm; rwa [t2] at this
    have m (p : 𝔐.N) (hp : p < len y) : SeqR (fun u v => At e v u) (ent y p) (ent c p) := by
      have := (k2 p (hp.trans (lt_succ_self _))).symm
      rwa [t1 hp, ← c3 p hp] at this
    have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw Set.univ (NLt 𝔐) := by rw [c3 p hp]; exact k1.1.2.2 p (hp.trans (lt_succ_self _))
    have hB₀ := k1.1.2.2 _ (lt_succ_self (len y))
    have T := tup_two Q hy c1 c2 m w
    have d' : DatB Set.univ (NLt 𝔐) (ent κ (len y)) P c := by
      refine ⟨by rw [c2]; exact d.1, d.2.1, fun f => (d.2.2 f).trans ⟨fctB_two Q b c2 m w, ?_⟩⟩
      exact fctB_two Q.symm b.symm c2.symm (fun p hp => (m p (c2 ▸ hp)).symm) fun p hp => hy.dom p (c2 ▸ hp)
    exact ⟨_, hB₀, c, two_closedB l ln hB₀ h d T d', d'⟩
  · rintro ⟨P, ⟨B₀, hB₀, c, hc, d⟩, d'⟩
    exact two_closedB ln l hB hc d hy d'

end LogicUnity.CrossRepo.WeakBase.Omr
