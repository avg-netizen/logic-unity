import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitUni
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnLong

/-!
# Relations given by one formula pass to the iterate

L is the structure on δ of `CoitInnShort`, with the hierarchy T over N = `lift c U`. Its iterate along θ is a level of T over the club
filter. `move`: a relation that is given by one formula at all levels holds for the places of elements of the iterate iff it
holds almost everywhere for the values.

`iter_limC`: the length of the iterate is a closed limit of closed ordinals.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- All levels (d, <, T, N) with P d. -/
abbrev Fam (P : Ordinal.{u} → Prop) : Type (u+1) := {ξ : Set (Set Ordinal.{u}) × Ordinal.{u} // P ξ.2}

/-- R is given by one formula at all levels with P d. -/
def Uni (P : Ordinal.{u} → Prop) (n : ℕ) (R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop) : Prop :=
  Ut (fun ξ : Fam P => ξ.1.1) (fun ξ => ξ.1.2) n fun ξ v => R ξ.1.1 ξ.1.2 fun i => (v i).1

section Move
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner hδ m).size < θ)
  [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] {n : ℕ}

include r h small in
theorem iter_mem (p q : (innerShort hδ m).Iter (Stage θ)) :
    (innerShort hδ m).C' p q ↔ place p ∈ T (clubs θ) (place q) := by
  have := (innerShort hδ m).iter_level r h small (innerShort_obeys hδ m) q
  change _ ↔ place p ∈ hier pairRule _ _
  rw [← this]
  exact ⟨fun k => ⟨p, k, rfl⟩, fun ⟨x, k, e⟩ => place_inj e ▸ k⟩

include r h small in
theorem iter_big (q : (innerShort hδ m).Iter (Stage θ)) :
    (innerShort hδ m).P' q ↔ T (clubs θ) (place q) ∈ clubs θ := by
  rw [(innerShort hδ m).large_iff r h small q]
  exact iff_of_eq (congrArg (· ∈ clubs θ) ((innerShort hδ m).iter_level r h small (innerShort_obeys hδ m) q))

include r h small in
/-- **The theorem of Łoś between levels.** χ is any formula, q an element of the iterate and v a tuple below q. -/
theorem move_formula (χ : Lset.BoundedFormula Empty n) (q : (innerShort hδ m).Iter (Stage θ))
    (v : Fin n → (innerShort hδ m).Iter (Stage θ)) (hv : ∀ i, v i < q) :
    SatBelow (In (clubs θ)) (fun x => T (clubs θ) x ∈ clubs θ) (place q) χ (fun i => ⟨place (v i), place_lt.mpr (hv i)⟩) ↔
      (inner hδ m).ae {s : Stage θ → Iio c | ∃ k : ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s,
        SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) (place ((innerShort hδ m).nm q s)) χ
          fun i => ⟨place ((innerShort hδ m).nm (v i) s), place_lt.mpr (k i)⟩} := by
  have h1 := sat_iso (belowIso q) (C := fun x y => (innerShort hδ m).C' x.1 y.1) (P := fun x => (innerShort hδ m).P' x.1)
    (C' := fun x y => In (clubs θ) x.1 y.1) (P' := fun x => T (clubs θ) x.1 ∈ clubs θ)
    (fun a b => iter_mem hδ m r h small a.1 b.1) (fun a => iter_big hδ m r h small a.1) n χ fun i => ⟨v i, hv i⟩
  refine Iff.trans (Iff.symm h1) (((sat_within (innerShort hδ m).C' (innerShort hδ m).P' q n χ fun i => ⟨v i, hv i⟩).symm.trans
    ((innerShort hδ m).los (within_bdd n χ) (Fin.cons q v))).trans ?_)
  have low : (inner hδ m).ae {s : Stage θ → Iio c | ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s} := by
    rw [← Measured.mem_prod]
    exact Filter.eventually_all.mpr fun i => ((innerShort hδ m).lt_iff _ _).mp (hv i)
  have key (s : Stage θ → Iio c) (k : ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s) :
      (innerShort hδ m).Holds (within χ) (fun i => (innerShort hδ m).nm ((Fin.cons q v : Fin (n+1) → (innerShort hδ m).Iter (Stage θ)) i) s) ↔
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

include r h small in
/-- **Relations given by one formula pass to the iterate.** -/
theorem move {P : Ordinal.{u} → Prop} {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni P n R)
    (q : (innerShort hδ m).Iter (Stage θ)) (v : Fin n → (innerShort hδ m).Iter (Stage θ)) (hv : ∀ i, v i < q)
    (h1 : P (place q)) (h2 : (inner hδ m).ae {s : Stage θ → Iio c | P (place ((innerShort hδ m).nm q s))}) :
    R (clubs θ) (place q) (fun i => place (v i)) ↔ (inner hδ m).ae {s : Stage θ → Iio c |
      R (lift c U) (place ((innerShort hδ m).nm q s)) fun i => place ((innerShort hδ m).nm (v i) s)} := by
  obtain ⟨χ, e⟩ := hR
  refine (e ⟨(clubs θ, place q), h1⟩ fun i => ⟨place (v i), place_lt.mpr (hv i)⟩).trans
    ((move_formula hδ m r h small χ q v hv).trans ?_)
  have low : (inner hδ m).ae {s : Stage θ → Iio c | ∀ i, (innerShort hδ m).nm (v i) s < (innerShort hδ m).nm q s} := by
    rw [← Measured.mem_prod]
    exact Filter.eventually_all.mpr fun i => ((innerShort hδ m).lt_iff _ _).mp (hv i)
  constructor
  · exact fun a => AE.mono (AE.inter a h2) fun s ⟨⟨k, x⟩, y⟩ => (e ⟨(lift c U, _), y⟩ fun i => ⟨_, place_lt.mpr (k i)⟩).mpr x
  · exact fun a => AE.mono (AE.inter (AE.inter a h2) low) fun s ⟨⟨x, y⟩, k⟩ =>
      ⟨k, (e ⟨(lift c U, _), y⟩ fun i => ⟨_, place_lt.mpr (k i)⟩).mp x⟩

/-! ### Constants -/

/-- The element of the iterate given by a constant. -/
noncomputable def jc (I : Type u) [LinearOrder I] (a : A) : (innerShort hδ m).Iter I :=
  (innerShort hδ m).el (fun _ : I → Iio c => a) ⟨0, fun _ => a, Fin.elim0, numF_const hδ a, rfl⟩

theorem jc_nm (I : Type u) [LinearOrder I] (a : A) : (inner hδ m).ae {s : I → Iio c | (innerShort hδ m).nm (jc hδ m I a) s = a} :=
  (innerShort hδ m).nm_el _

theorem jc_lt (I : Type u) [LinearOrder I] {a b : A} (l : a < b) : jc hδ m I a < jc hδ m I b :=
  (innerShort hδ m).el_lt.mpr (ae_of_forall _ fun _ => l)

/-- **The constants are cofinal.** -/
theorem exists_jc (I : Type u) [LinearOrder I] (q : (innerShort hδ m).Iter I) :
    ∃ a : A, q < jc hδ m I a ∧ ∀ s, (innerShort hδ m).nm q s < a := by
  obtain ⟨n, f, i, ⟨b, hb, e⟩, k⟩ := (innerShort hδ m).nm_mem q
  obtain ⟨a, rfl⟩ := place_onto hb
  have lt (s) : (innerShort hδ m).nm q s < a := by
    rw [k]
    have := T_sub _ (show pr (cod (pl c (s ∘ i))) (place (f (s ∘ i))) ∈ T _ (place a) by rw [e]; exact ⟨_, rfl⟩)
    have l := pi2_le (pr (cod (pl c (s ∘ i))) (place (f (s ∘ i))))
    rw [pi2_pr] at l
    exact place_lt.mp (l.trans_lt this)
  refine ⟨a, ((innerShort hδ m).lt_iff _ _).mpr ?_, lt⟩
  refine AE.mono (jc_nm hδ m I a) fun s hs => ?_
  have hs : (innerShort hδ m).nm (jc hδ m I a) s = a := hs
  change (innerShort hδ m).nm q s < _
  rw [hs]; exact lt s

include hδ in
/-- Constants above a given one with a closed place. -/
theorem exists_closed_above (a : A) : ∃ b : A, a < b ∧ Closed (place b) := by
  obtain ⟨d, h1, h2, h3⟩ := hδ.2 _ (typein_lt_type (α := A) (· < ·) a)
  obtain ⟨b, rfl⟩ := place_onto h2
  exact ⟨b, place_lt.mp h1, h3⟩

include r h small in
/-- **Closed places stay closed.** -/
theorem closed_jc {a : A} (ha : Closed (place a)) : Closed (place (jc hδ m (Stage θ) a)) := by
  obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
  obtain ⟨b', hb', cb'⟩ := exists_closed_above hδ b
  have pos (q : (innerShort hδ m).Iter (Stage θ)) {x : A} (l : jc hδ m (Stage θ) x < q) : 0 < place q :=
    lt_of_le_of_lt zero_le (place_lt.mpr l)
  have at' (x : A) {P : Ordinal.{u} → Prop} (hx : P (place x)) :
      (inner hδ m).ae {s : Stage θ → Iio c | P (place ((innerShort hδ m).nm (jc hδ m (Stage θ) x) s))} :=
    AE.mono (jc_nm hδ m _ x) fun s hs => by
      have hs : (innerShort hδ m).nm (jc hδ m (Stage θ) x) s = x := hs
      change P (place _); rwa [hs]
  -- limits
  have L : Lim (place (jc hδ m (Stage θ) b)) := by
    refine (move hδ m r h small (P := fun d => 0 < d) (n := 1) (R := fun _ _ v => Lim (v 0))
      (ulim (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m _ b') (fun _ => jc hδ m _ b) (fun _ => jc_lt hδ m _ hb')
      (pos _ (jc_lt hδ m _ hb')) (at' b' (P := fun d => 0 < d) cb'.zero)).mpr (at' b (P := Lim) cb.1)
  exact (move hδ m r h small (P := Lim) (n := 1) (R := fun _ _ v => Closed (v 0))
      (uclosed (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m _ b) (fun _ => jc hδ m _ a) (fun _ => jc_lt hδ m _ hb)
      L (at' b cb.1)).mpr (at' a ha)

/-- A limit of closed ordinals is closed. -/
theorem limC_of_cofinal {E : Ordinal.{u}} (h0 : 0 < E) (k : ∀ x < E, ∃ c, x < c ∧ c < E ∧ Closed c) : LimC E := by
  refine ⟨⟨(lim_iff' E).mpr ⟨h0, fun y hy => ?_⟩, fun a ha b hb => ?_⟩, k⟩
  · obtain ⟨z, h1, h2, -⟩ := k y hy; exact ⟨z, h2, h1⟩
  · obtain ⟨z, h1, h2, h3⟩ := k _ (max_lt ha hb)
    obtain ⟨p, p1, p2⟩ := h3.2 a ((le_max_left _ _).trans_lt h1) b ((le_max_right _ _).trans_lt h1)
    exact ⟨p, p1.trans h2, p2⟩

include r h small in
/-- **The length of the iterate is a closed limit of closed ordinals.** -/
theorem iter_limC : LimC (typeLT ((innerShort hδ m).Iter (Stage θ))) := by
  refine limC_of_cofinal ?_ fun x hx => ?_
  · exact lt_of_le_of_lt zero_le (typein_lt_type (α := (innerShort hδ m).Iter (Stage θ)) (· < ·) (jc hδ m _ c))
  · obtain ⟨q, rfl⟩ := place_onto hx
    obtain ⟨a, ha, -⟩ := exists_jc hδ m _ q
    obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
    exact ⟨place (jc hδ m _ b), place_lt.mpr (ha.trans (jc_lt hδ m _ hb)), typein_lt_type _ _, closed_jc hδ m r h small cb⟩

/-- Statement about constants and one level. -/
theorem move_jc {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni Closed n R)
    {e : A} (he : Closed (place e)) (a : Fin n → A) (ha : ∀ i, a i < e) (r : θ.IsRegular) (h : ℵ₀ < θ)
    (small : (inner hδ m).size < θ) (k : R (lift c U) (place e) fun i => place (a i)) :
    R (clubs θ) (place (jc hδ m (Stage θ) e)) fun i => place (jc hδ m (Stage θ) (a i)) := by
  refine (move hδ m r h small hR (jc hδ m _ e) (fun i => jc hδ m _ (a i)) (fun i => jc_lt hδ m _ (ha i))
    (closed_jc hδ m r h small he) ?_).mpr ?_
  · refine AE.mono (jc_nm hδ m _ e) fun s hs => ?_
    have hs : (innerShort hδ m).nm (jc hδ m (Stage θ) e) s = e := hs
    change Closed (place _); rwa [hs]
  · have all : (inner hδ m).ae {s : Stage θ → Iio c | ∀ i, (innerShort hδ m).nm (jc hδ m (Stage θ) (a i)) s = a i} := by
      rw [← Measured.mem_prod]
      exact Filter.eventually_all.mpr fun i => jc_nm hδ m _ (a i)
    refine AE.mono (AE.inter (jc_nm hδ m _ e) all) fun s hs => ?_
    have h1 : (innerShort hδ m).nm (jc hδ m (Stage θ) e) s = e := hs.1
    have h2 : (fun i => place ((innerShort hδ m).nm (jc hδ m (Stage θ) (a i)) s)) = fun i => place (a i) :=
      funext fun i => congrArg place (hs.2 i)
    change R _ (place _) _
    rw [h1, h2]; exact k

end Move
end LogicUnity.CrossRepo.MainCoitPart
