import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter

/-!
# The iterate along any order is a level: names and formulas

The modules `CoitLitLos`, `CoitLitLong`, `CoitLitBin`, `CoitLitKap` compare the iterate along a large regular θ with the hierarchy over the club
filter on θ. Here I is any linear order along which the iterate of δ is well-ordered, and the club filter is replaced by the family of sets that the
iterate itself takes for large:

`stN hδ m I`: the sets Y of ordinals such that some element q of the iterate is large and its set has the same part below κ' as Y, where κ' is the place of the
constant κ. `large_iff'`: q is large iff its set is in `stN`. With `level` it follows that the iterate is the hierarchy T over `stN` (`iter_mem`,
`iter_big`). All later proofs in this module are those of the four modules, with `stN` in place of the club filter; no condition on θ is needed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Move
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)

/-- **The family of the large sets of the iterate along I**, for the parts below κ'. -/
def stN (I : Type u) [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)] : Set (Set Ordinal.{u}) :=
  {Y | ∃ q : (innerShort hδ m).Iter I, (innerShort hδ m).P' q ∧
    ∀ p : (innerShort hδ m).Iter I, p < jc hδ m I c → ((innerShort hδ m).C' p q ↔ place p ∈ Y)}

variable {I : Type u} [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)] {n : ℕ}

/-- Largeness depends on the part below κ only. -/
theorem big_part (q q' : (innerShort hδ m).Iter I) (e : ∀ p, p < jc hδ m I c → ((innerShort hδ m).C' p q ↔ (innerShort hδ m).C' p q'))
    (h : (innerShort hδ m).P' q') : (innerShort hδ m).P' q := by
  let L := innerShort hδ m
  let φ : Lset.BoundedFormula Empty 3 := allB 0 fun x => .imp (.imp (.imp (memF x 1) (memF x 2)) (.imp (.imp (memF x 2) (memF x 1)) .falsum)) .falsum
  have hφ : Bdd φ := .all 0 (.imp (.imp (.imp (.mem _ _) (.mem _ _)) (.imp (.imp (.mem _ _) (.mem _ _)) .bot)) .bot)
  have hs {B : Type u} [LinearOrder B] (C : B → B → Prop) (P : B → Prop) (v : Fin 3 → B) :
      Sat C P φ v ↔ ∀ x, x < v 0 → (C x (v 1) ↔ C x (v 2)) := by
    simp only [φ, sat_allB, sat_imp, sat_mem, sat_bot, Fin.snoc_last]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    tauto
  have k := (L.los hφ ![jc hδ m I c, q, q']).mp ((hs _ _ _).mpr e)
  refine AE.mono (AE.inter (AE.inter k h) (jc_nm hδ m I c)) fun s hs' => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs'
  have h1 := (hs L.C L.P _).mp h1
  have h3 : L.nm (jc hδ m I c) s = c := h3
  have h1 : ∀ x, x < c → (L.C x (L.nm q s) ↔ L.C x (L.nm q' s)) := fun x hx => h1 x (show x < L.nm (jc hδ m I c) s by rw [h3]; exact hx)
  have h2 : L.P (L.nm q' s) := h2
  change L.P (L.nm q s)
  have big (b : A) : L.P b ↔ T (lift c U) (place b) ∩ Iio (place c) ∈ U := m.large hδ b
  rw [big] at h2 ⊢
  convert h2 using 1
  ext o
  constructor
  · rintro ⟨a, b⟩; obtain ⟨x, rfl⟩ := below b; exact ⟨(h1 x.1 x.2).mp a, b⟩
  · rintro ⟨a, b⟩; obtain ⟨x, rfl⟩ := below b; exact ⟨(h1 x.1 x.2).mpr a, b⟩

/-- **Largeness in the iterate is `stN`.** -/
theorem large_iff' (q : (innerShort hδ m).Iter I) : (innerShort hδ m).P' q ↔ place '' {p | (innerShort hδ m).C' p q} ∈ stN hδ m I := by
  have im (p q : (innerShort hδ m).Iter I) : place p ∈ place '' {p | (innerShort hδ m).C' p q} ↔ (innerShort hδ m).C' p q :=
    ⟨fun ⟨x, k, e⟩ => place_inj e ▸ k, fun k => ⟨p, k, rfl⟩⟩
  constructor
  · exact fun h => ⟨q, h, fun p _ => (im p q).symm⟩
  · rintro ⟨q', h, e⟩
    exact big_part hδ m q q' (fun p hp => (im p q).symm.trans (e p hp).symm) h

theorem iter_level (q : (innerShort hδ m).Iter I) : place '' {p | (innerShort hδ m).C' p q} = T (stN hδ m I) (place q) :=
  level ((innerShort hδ m).iter_obeys (innerShort_obeys hδ m)) (large_iff' hδ m) q

/-- **The iterate is the hierarchy over `stN`.** -/
theorem iter_mem (p q : (innerShort hδ m).Iter I) : (innerShort hδ m).C' p q ↔ place p ∈ T (stN hδ m I) (place q) := by
  rw [← iter_level]
  exact ⟨fun k => ⟨p, k, rfl⟩, fun ⟨x, k, e⟩ => place_inj e ▸ k⟩

theorem iter_big (q : (innerShort hδ m).Iter I) : (innerShort hδ m).P' q ↔ T (stN hδ m I) (place q) ∈ stN hδ m I := by
  rw [large_iff' hδ m q, iter_level]

/-- **The theorem of Łoś between levels.** χ is any formula, q an element of the iterate and v a tuple below q. -/
theorem move_formula (χ : Lset.BoundedFormula Empty n) (q : (innerShort hδ m).Iter I)
    (v : Fin n → (innerShort hδ m).Iter I) (hv : ∀ i, v i < q) :
    SatBelow (In (stN hδ m I)) (fun x => T (stN hδ m I) x ∈ stN hδ m I) (place q) χ (fun i => ⟨place (v i), place_lt.mpr (hv i)⟩) ↔
      (inner hδ m).ae {s : I → Iio c | ∃ k : ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s,
        SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) (place ((innerShort hδ m).nm q s)) χ
          fun i => ⟨place ((innerShort hδ m).nm (v i) s), place_lt.mpr (k i)⟩} := by
  have h1 := sat_iso (belowIso q) (C := fun x y => (innerShort hδ m).C' x.1 y.1) (P := fun x => (innerShort hδ m).P' x.1)
    (C' := fun x y => In (stN hδ m I) x.1 y.1) (P' := fun x => T (stN hδ m I) x.1 ∈ stN hδ m I)
    (fun a b => iter_mem hδ m a.1 b.1) (fun a => iter_big hδ m a.1) n χ fun i => ⟨v i, hv i⟩
  refine Iff.trans (Iff.symm h1) (((sat_within (innerShort hδ m).C' (innerShort hδ m).P' q n χ fun i => ⟨v i, hv i⟩).symm.trans
    ((innerShort hδ m).los (within_bdd n χ) (Fin.cons q v))).trans ?_)
  have low : (inner hδ m).ae {s : I → Iio c | ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s} := by
    rw [← Measured.mem_prod]
    exact Filter.eventually_all.mpr fun i => ((innerShort hδ m).lt_iff _ _).mp (hv i)
  have key (s : I → Iio c) (k : ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s) :
      (innerShort hδ m).Holds (within χ) (fun i => (innerShort hδ m).nm ((Fin.cons q v : Fin (n+1) → (innerShort hδ m).Iter I) i) s) ↔
        SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) (place ((innerShort hδ m).nm q s)) χ
          fun i => ⟨place ((innerShort hδ m).nm (v i) s), place_lt.mpr (k i)⟩ := by
    have h2 := sat_iso (belowIso ((innerShort hδ m).nm q s)) (C := fun x y => (innerShort hδ m).C x.1 y.1) (P := fun x => (innerShort hδ m).P x.1)
      (C' := fun x y => In (lift c U) x.1 y.1) (P' := fun x => T (lift c U) x.1 ∈ lift c U)
      (fun a b => Iff.rfl) (fun a => m.large hδ a.1) n χ fun i => ⟨(innerShort hδ m).nm (v i) s, k i⟩
    refine Iff.trans ?_ ((sat_within (innerShort hδ m).C (innerShort hδ m).P ((innerShort hδ m).nm q s) n χ
      fun i => ⟨(innerShort hδ m).nm (v i) s, k i⟩).trans h2)
    refine iff_of_eq (congrArg (Sat (innerShort hδ m).C (innerShort hδ m).P (within χ)) (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  constructor
  · exact fun a => AE.mono (AE.inter a low) fun s x => ⟨x.2, (key s x.2).mp x.1⟩
  · exact fun a => AE.mono a fun s ⟨k, x⟩ => (key s k).mpr x

/-- **Relations given by one formula pass to the iterate.** -/
theorem move {P : Ordinal.{u} → Prop} {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni P n R)
    (q : (innerShort hδ m).Iter I) (v : Fin n → (innerShort hδ m).Iter I) (hv : ∀ i, v i < q)
    (h1 : P (place q)) (h2 : (inner hδ m).ae {s : I → Iio c | P (place ((innerShort hδ m).nm q s))}) :
    R (stN hδ m I) (place q) (fun i => place (v i)) ↔ (inner hδ m).ae {s : I → Iio c |
      R (lift c U) (place ((innerShort hδ m).nm q s)) fun i => place ((innerShort hδ m).nm (v i) s)} := by
  obtain ⟨χ, e⟩ := hR
  refine (e ⟨(stN hδ m I, place q), h1⟩ fun i => ⟨place (v i), place_lt.mpr (hv i)⟩).trans
    ((move_formula hδ m χ q v hv).trans ?_)
  have low : (inner hδ m).ae {s : I → Iio c | ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s} := by
    rw [← Measured.mem_prod]
    exact Filter.eventually_all.mpr fun i => ((innerShort hδ m).lt_iff _ _).mp (hv i)
  constructor
  · exact fun a => AE.mono (AE.inter a h2) fun s ⟨⟨k, x⟩, y⟩ => (e ⟨(lift c U, _), y⟩ fun i => ⟨_, place_lt.mpr (k i)⟩).mpr x
  · exact fun a => AE.mono (AE.inter (AE.inter a h2) low) fun s ⟨⟨x, y⟩, k⟩ =>
      ⟨k, (e ⟨(lift c U, _), y⟩ fun i => ⟨_, place_lt.mpr (k i)⟩).mp x⟩

/-- **Closed places stay closed.** -/
theorem closed_jc {a : A} (ha : Closed (place a)) : Closed (place (jc hδ m I a)) := by
  obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
  obtain ⟨b', hb', cb'⟩ := exists_closed_above hδ b
  have pos (q : (innerShort hδ m).Iter I) {x : A} (l : jc hδ m I x < q) : 0 < place q :=
    lt_of_le_of_lt zero_le (place_lt.mpr l)
  have at' (x : A) {P : Ordinal.{u} → Prop} (hx : P (place x)) :
      (inner hδ m).ae {s : I → Iio c | P (place ((innerShort hδ m).nm (jc hδ m I x) s))} :=
    AE.mono (jc_nm hδ m I x) fun s hs => by
      have hs : (innerShort hδ m).nm (jc hδ m I x) s = x := hs
      change P (place _); rwa [hs]
  -- limits
  have L : Lim (place (jc hδ m I b)) := by
    refine (move hδ m (P := fun d => 0 < d) (n := 1) (R := fun _ _ v => Lim (v 0))
      (ulim (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m I b') (fun _ => jc hδ m I b) (fun _ => jc_lt hδ m I hb')
      (pos _ (jc_lt hδ m I hb')) (at' b' (P := fun d => 0 < d) cb'.zero)).mpr (at' b (P := Lim) cb.1)
  exact (move hδ m (P := Lim) (n := 1) (R := fun _ _ v => Closed (v 0))
      (uclosed (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m I b) (fun _ => jc hδ m I a) (fun _ => jc_lt hδ m I hb)
      L (at' b cb.1)).mpr (at' a ha)

/-- **The length of the iterate is a closed limit of closed ordinals.** -/
theorem iter_limC : LimC (typeLT ((innerShort hδ m).Iter I)) := by
  refine limC_of_cofinal ?_ fun x hx => ?_
  · exact lt_of_le_of_lt zero_le (typein_lt_type (α := (innerShort hδ m).Iter I) (· < ·) (jc hδ m I c))
  · obtain ⟨q, rfl⟩ := place_onto hx
    obtain ⟨a, ha, -⟩ := exists_jc hδ m I q
    obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
    exact ⟨place (jc hδ m I b), place_lt.mpr (ha.trans (jc_lt hδ m I hb)), typein_lt_type _ _, closed_jc hδ m cb⟩

/-- Statement about constants and one level. -/
theorem move_jc {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni Closed n R)
    {e : A} (he : Closed (place e)) (a : Fin n → A) (ha : ∀ i, a i < e) (k : R (lift c U) (place e) fun i => place (a i)) :
    R (stN hδ m I) (place (jc hδ m I e)) fun i => place (jc hδ m I (a i)) := by
  refine (move hδ m hR (jc hδ m I e) (fun i => jc hδ m I (a i)) (fun i => jc_lt hδ m I (ha i))
    (closed_jc hδ m he) ?_).mpr ?_
  · refine AE.mono (jc_nm hδ m I e) fun s hs => ?_
    have hs : (innerShort hδ m).nm (jc hδ m I e) s = e := hs
    change Closed (place _); rwa [hs]
  · have all : (inner hδ m).ae {s : I → Iio c | ∀ i, (innerShort hδ m).nm (jc hδ m I (a i)) s = a i} := by
      rw [← Measured.mem_prod]
      exact Filter.eventually_all.mpr fun i => jc_nm hδ m I (a i)
    refine AE.mono (AE.inter (jc_nm hδ m I e) all) fun s hs => ?_
    have h1 : (innerShort hδ m).nm (jc hδ m I e) s = e := hs.1
    have h2 : (fun i => place ((innerShort hδ m).nm (jc hδ m I (a i)) s)) = fun i => place (a i) :=
      funext fun i => congrArg place (hs.2 i)
    change R _ (place _) _
    rw [h1, h2]; exact k

/-- Limits of closed ordinals stay so. -/
theorem limC_jc {a : A} (ha : LimC (place a)) : LimC (place (jc hδ m I a)) := by
  obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
  exact (move hδ m (P := Lim) (n := 1) (R := fun _ _ v => LimC (v 0))
      (ulimC (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m I b) (fun _ => jc hδ m I a) (fun _ => jc_lt hδ m I hb)
      (closed_jc hδ m cb).1 (at_jc hδ m I b cb.1)).mpr (at_jc hδ m I a ha)

/-- Relations over a constant level. -/
theorem move_at {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni LimC n R)
    {e : A} (he : LimC (place e)) (v : Fin n → (innerShort hδ m).Iter I) (hv : ∀ i, v i < jc hδ m I e) :
    R (stN hδ m I) (place (jc hδ m I e)) (fun i => place (v i)) ↔ (inner hδ m).ae {s : I → Iio c |
      R (lift c U) (place e) fun i => place ((innerShort hδ m).nm (v i) s)} := by
  refine (move hδ m hR (jc hδ m I e) v hv (limC_jc hδ m he) (at_jc hδ m I e he)).trans ?_
  have key (s : I → Iio c) (hs : (innerShort hδ m).nm (jc hδ m I e) s = e) :
      R (lift c U) (place ((innerShort hδ m).nm (jc hδ m I e) s)) (fun i => place ((innerShort hδ m).nm (v i) s)) ↔
        R (lift c U) (place e) fun i => place ((innerShort hδ m).nm (v i) s) := by rw [hs]
  exact ⟨fun a => AE.mono (AE.inter a (jc_nm hδ m I e)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (jc_nm hδ m I e)) fun s hs => (key s hs.2).mpr hs.1⟩

/-- The element d of A in the iterate, as an ordinal. -/
noncomputable abbrev js (I : Type u) [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)] (a : A) : Ordinal.{u} :=
  place (jc hδ m I a)

variable {t d o : A} (g : Rdy c U t d o)
include g

theorem star : Ready (stN hδ m I) (js hδ m I t) (js hδ m I d) (js hδ m I o) := by
  have := (move_at hδ m uni_ready g.1 ![jc hδ m I d, jc hδ m I o] (Fin.forall_fin_two.mpr
    ⟨jc_lt hδ m I g.2.1, jc_lt hδ m I (g.lt.trans g.2.1)⟩)).mpr (AE.mono (AE.inter (jc_nm hδ m I d) (jc_nm hδ m I o)) fun s hs => by
      have h1 : (innerShort hδ m).nm (jc hδ m I d) s = d := hs.1
      have h2 : (innerShort hδ m).nm (jc hδ m I o) s = o := hs.2
      change Ready (lift c U) (place t) (place ((innerShort hδ m).nm (jc hδ m I d) s))
        (place ((innerShort hδ m).nm (jc hδ m I o) s))
      rw [h1, h2]; exact g.2.2)
  exact this

/-- **Membership and equality of sets with names** hold in the iterate iff they hold almost everywhere. -/
theorem bin_iter (k : Fin 3) (p q : (innerShort hδ m).Iter I) (hp : p < jc hδ m I d) (hq : q < jc hδ m I d) :
    Bin (stN hδ m I) (js hδ m I d) (js hδ m I o) k (place p) (place q) ↔ (inner hδ m).ae {s : I → Iio c |
      Bin (lift c U) (place d) (place o) k (place ((innerShort hδ m).nm p s)) (place ((innerShort hδ m).nm q s))} := by
  have dt := jc_lt hδ m I g.2.1
  rw [← (star hδ m (I := I) g).bin k (place_lt.mpr hp) (place_lt.mpr hq)]
  refine (move_at hδ m (uni_bin k) g.1 ![jc hδ m I d, jc hδ m I o, p, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_succ.mpr ⟨jc_lt hδ m I (g.lt.trans g.2.1), Fin.forall_fin_two.mpr ⟨hp.trans dt, hq.trans dt⟩⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m I d) (jc_nm hδ m I o)) (AE.inter (((innerShort hδ m).lt_iff _ _).mp hp)
    (((innerShort hδ m).lt_iff _ _).mp hq))
  constructor
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := hs
    change (innerShort hδ m).nm (jc hδ m I d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m I o) s = o at h2
    change (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m I d) s at h3
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m I d) s at h4
    rw [h1] at h3 h4
    refine (g.2.2.bin k (place_lt.mpr h3) (place_lt.mpr h4)).mp ?_
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m I d) s)) (place ((innerShort hδ m).nm (jc hδ m I o) s)) _ _ _ at x
    rw [h1, h2] at x; exact x
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := hs
    change (innerShort hδ m).nm (jc hδ m I d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m I o) s = o at h2
    change (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m I d) s at h3
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m I d) s at h4
    rw [h1] at h3 h4
    have x := (g.2.2.bin k (place_lt.mpr h3) (place_lt.mpr h4)).mpr x
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m I d) s)) (place ((innerShort hδ m).nm (jc hδ m I o) s)) _ _ _
    rw [h1, h2]; exact x

/-- **The predicate.** -/
theorem big_iter (q : (innerShort hδ m).Iter I) (hq : q < jc hδ m I d) :
    nam (stN hδ m I) (js hδ m I d) (js hδ m I o) (place q) ∈ cls (stN hδ m I) ↔ (inner hδ m).ae {s : I → Iio c |
      nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s)) ∈ cls (lift c U)} := by
  have dt := jc_lt hδ m I g.2.1
  rw [← (star hδ m (I := I) g).big (place_lt.mpr hq)]
  refine (move_at hδ m uni_big g.1 ![jc hδ m I d, jc hδ m I o, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_two.mpr ⟨jc_lt hδ m I (g.lt.trans g.2.1), hq.trans dt⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m I d) (jc_nm hδ m I o)) (((innerShort hδ m).lt_iff _ _).mp hq)
  constructor
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hs
    change (innerShort hδ m).nm (jc hδ m I d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m I o) s = o at h2
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m I d) s at h3
    rw [h1] at h3
    refine (g.2.2.big (place_lt.mpr h3)).mp ?_
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m I d) s)) (place ((innerShort hδ m).nm (jc hδ m I o) s)) _ _ _ at x
    rw [h1, h2] at x; exact x
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hs
    change (innerShort hδ m).nm (jc hδ m I d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m I o) s = o at h2
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m I d) s at h3
    rw [h1] at h3
    have x := (g.2.2.big (place_lt.mpr h3)).mpr x
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m I d) s)) (place ((innerShort hδ m).nm (jc hδ m I o) s)) _ _ _
    rw [h1, h2]; exact x

/-- **Inclusion.** -/
theorem sub_iter (p q : (innerShort hδ m).Iter I) (hp : p < jc hδ m I d) (hq : q < jc hδ m I d) :
    nam (stN hδ m I) (js hδ m I d) (js hδ m I o) (place p) ⊆ nam (stN hδ m I) (js hδ m I d) (js hδ m I o) (place q) ↔
      (inner hδ m).ae {s : I → Iio c | nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm p s)) ⊆
        nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s))} := by
  have dt := jc_lt hδ m I g.2.1
  rw [← (star hδ m (I := I) g).sb (place_lt.mpr hp) (place_lt.mpr hq)]
  refine (move_at hδ m uni_sb g.1 ![jc hδ m I d, jc hδ m I o, p, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_succ.mpr ⟨jc_lt hδ m I (g.lt.trans g.2.1), Fin.forall_fin_two.mpr ⟨hp.trans dt, hq.trans dt⟩⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m I d) (jc_nm hδ m I o)) (AE.inter (((innerShort hδ m).lt_iff _ _).mp hp)
    (((innerShort hδ m).lt_iff _ _).mp hq))
  have key (s : I → Iio c) (h1 : (innerShort hδ m).nm (jc hδ m I d) s = d)
      (h2 : (innerShort hδ m).nm (jc hδ m I o) s = o)
      (h3 : (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m I d) s)
      (h4 : (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m I d) s) :
      Sb (lift c U) (place t) (place ((innerShort hδ m).nm (jc hδ m I d) s)) (place ((innerShort hδ m).nm (jc hδ m I o) s))
        (place ((innerShort hδ m).nm p s)) (place ((innerShort hδ m).nm q s)) ↔
      nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm p s)) ⊆
        nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s)) := by
    rw [h1] at h3 h4
    rw [h1, h2]; exact g.2.2.sb (place_lt.mpr h3) (place_lt.mpr h4)
  exact ⟨fun a => AE.mono (AE.inter a low) fun s hs => (key s hs.2.1.1 hs.2.1.2 hs.2.2.1 hs.2.2.2).mp hs.1,
    fun a => AE.mono (AE.inter a low) fun s hs => (key s hs.2.1.1 hs.2.1.2 hs.2.2.1 hs.2.2.2).mpr hs.1⟩

end Move

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hA : Ample (typeLT A)) (m : IsMeasure c U)
variable {I : Type u} [LinearOrder I] [WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter I)]

/-- **The length of the iterate of an ample δ is ample.** -/
theorem iter_ample : Ample (typeLT ((innerShort (hA.limC (pos_type c)) m).Iter I)) := by
  intro D hD
  have hδ := hA.limC (pos_type c)
  obtain ⟨q, rfl⟩ := place_onto hD
  obtain ⟨a, ha, -⟩ := exists_jc hδ m I q
  obtain ⟨d, x, t, hd, cd, hDd, hx, ht, st⟩ := exists_steps (N := lift c U) hA (typein_lt_type (α := A) (· < ·) a)
  obtain ⟨d, rfl⟩ := place_onto hd
  obtain ⟨x, rfl⟩ := place_onto (hx.trans hd)
  obtain ⟨t, rfl⟩ := place_onto (ht.trans hd)
  have k := move_jc hδ m (I := I) uni_steps cd ![a, x, t] (Fin.forall_fin_succ.mpr ⟨place_lt.mp hDd, Fin.forall_fin_two.mpr
    ⟨place_lt.mp hx, place_lt.mp ht⟩⟩) st
  obtain ⟨s, R⟩ := Steps.room (E := typeLT ((innerShort hδ m).Iter I)) k (place_lt.mpr (jc_lt hδ m I (place_lt.mp ht)))
    (typein_lt_type _ _)
  exact ⟨s, R.mono_left (place_lt.mpr ha).le⟩

end Iterate
end Stg
end LogicUnity.CrossRepo.MainCoitPart
