import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitGood
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal

/-!
# Relations between sets with names, in the structure and in the iterate

`Rdy t d o`: elements of A whose places satisfy `Ready` over `lift c U`. `exists_rdy`: there are such above each element.
`bin_iter`, `big_iter`: for elements p, q of the iterate below the constant d, the sets with the names p and q in the hierarchy over
the club filter satisfy membership, equality or the predicate iff the sets with the names p(s) and q(s) do so for almost all s.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel (Lev Def cls)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The relations by one formula -/

theorem uni_bin (k : Fin 3) : Uni LimC.{u} 4 fun N d v => TR N d (v 0) (v 1) (max (pi1 (v 2)) (pi1 (v 3)) + 1)
    (pr (pr 0 0) ((k.1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 (v 2)) (v 3)) := by
  refine (Ut.sub (R := fun (ξ : Fam LimC) v => TR ξ.1.1 ξ.1.2 (v 0) (v 1) (v 2) (v 3) (v 4)) uni_tr
    (F := ![fun _ v => (v 0).1, fun _ v => (v 1).1, fun _ v => max (pi1 (v 2).1) (pi1 (v 3).1) + 1,
      fun _ _ => pr (pr 0 0) ((k.1+1 : ℕ) : Ordinal.{u}), fun _ v => pr (pr 0 (v 2).1) (v 3).1]) fun i => ?_).congr fun ξ v => Iff.rfl
  match i with
  | 0 => exact .proj 0 fun _ _ => rfl
  | 1 => exact .proj 1 fun _ _ => rfl
  | 2 => exact usucc (.max (.pi1 (lims hd') (.proj 2 fun _ _ => rfl)) (.pi1 (lims hd') (.proj 3 fun _ _ => rfl)))
  | 3 => exact .pr hd' (.pr hd' (.k0 hd') (.k0 hd')) (.nat (lims hd') _)
  | 4 => exact .pr hd' (.pr hd' (.k0 hd') (.proj 2 fun _ _ => rfl)) (.proj 3 fun _ _ => rfl)

theorem uni_big : Uni LimC.{u} 3 fun N d v => TR N d (v 0) (v 1) (pi1 (v 2) + 1)
    (pr (pr 0 0) ((4 : ℕ) : Ordinal.{u})) (pr 0 (v 2)) := by
  refine (Ut.sub (R := fun (ξ : Fam LimC) v => TR ξ.1.1 ξ.1.2 (v 0) (v 1) (v 2) (v 3) (v 4)) uni_tr
    (F := ![fun _ v => (v 0).1, fun _ v => (v 1).1, fun _ v => pi1 (v 2).1 + 1,
      fun _ _ => pr (pr 0 0) ((4 : ℕ) : Ordinal.{u}), fun _ v => pr 0 (v 2).1]) fun i => ?_).congr fun ξ v => Iff.rfl
  match i with
  | 0 => exact .proj 0 fun _ _ => rfl
  | 1 => exact .proj 1 fun _ _ => rfl
  | 2 => exact usucc (.pi1 (lims hd') (.proj 2 fun _ _ => rfl))
  | 3 => exact .pr hd' (.pr hd' (.k0 hd') (.k0 hd')) (.nat (lims hd') _)
  | 4 => exact .pr hd' (.k0 hd') (.proj 2 fun _ _ => rfl)

section Ready
variable {N : Set (Set Ordinal.{u})} {d D eo : Ordinal.{u}} (G : Ready N d D eo)
include G

theorem Ready.bin (k : Fin 3) {x y : Ordinal.{u}} (hx : x < D) (hy : y < D) :
    TR N d D eo (max (pi1 x) (pi1 y) + 1) (pr (pr 0 0) ((k.1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 x) y) ↔ Bin N D eo k x y := by
  have hb : max (pi1 x) (pi1 y) + 1 < D := by simpa using G.closed.nat (max_lt (pi1_bd hx) (pi1_bd hy)) 1
  have l : max (pi1 x) (pi1 y) < max (pi1 x) (pi1 y) + 1 := lt_add_of_pos_right _ one_pos
  refine (G.tr hb (cd_lt G.closed (k.1+1) G.closed.zero G.closed.zero)).trans ?_
  exact tru_bin G.closed (G.levels _ hb) k G.closed.zero ⟨x, hx, (le_max_left _ _).trans_lt l⟩ ⟨y, hy, (le_max_right _ _).trans_lt l⟩

theorem Ready.big {x : Ordinal.{u}} (hx : x < D) :
    TR N d D eo (pi1 x + 1) (pr (pr 0 0) ((4 : ℕ) : Ordinal.{u})) (pr 0 x) ↔ nam N D eo x ∈ cls N := by
  have hb : pi1 x + 1 < D := by simpa using G.closed.nat (pi1_bd hx) 1
  refine (G.tr hb (cd_lt G.closed 4 G.closed.zero G.closed.zero)).trans ?_
  exact tru_big G.closed (G.levels _ hb) G.closed.zero ⟨x, hx, lt_add_of_pos_right _ one_pos⟩

theorem Ready.into {x : Ordinal.{u}} (hx : x < D) : nam N D eo x ∈ Lev (cls N) D := by
  have hb : pi1 x + 1 < D := by simpa using G.closed.nat (pi1_bd hx) 1
  exact Rel.lev_mono hb.le ((G.levels _ hb).into ⟨x, hx, lt_add_of_pos_right _ one_pos⟩)

theorem Ready.onto {y : ZFSet.{u}} (hy : y ∈ Lev (cls N) D) : ∃ x < D, nam N D eo x = y := by
  have lim := Closed.limit G.closed
  rw [Rel.lev_limit lim] at hy
  simp only [mem_iUnion, mem_Iio, exists_prop] at hy
  obtain ⟨b, hb, hy⟩ := hy
  obtain ⟨x, e⟩ := (G.levels b hb).onto y hy
  exact ⟨x, x.2.1, e⟩

end Ready

/-! ### The iterate -/

section Move
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}

variable (c U) in
/-- d and o are good up to t. -/
def Rdy (t d o : A) : Prop := LimC (place t) ∧ d < t ∧ Ready (lift c U) (place t) (place d) (place o)

theorem exists_rdy (hA : Ample (typeLT A)) (a : A) : ∃ t d o, a < d ∧ Rdy c U t d o := by
  obtain ⟨D, eo, t, h1, h2, h3, h4, h5⟩ := exists_ready (N := lift c U) hA (typein_lt_type (α := A) (· < ·) a)
  obtain ⟨t, rfl⟩ := place_onto h3
  obtain ⟨D, rfl⟩ := place_onto (h2.trans h3)
  obtain ⟨eo, rfl⟩ := place_onto ((h5.1.2.trans h2).trans h3)
  exact ⟨t, D, eo, place_lt.mp h1, h4, place_lt.mp h2, h5⟩

theorem Rdy.lt {t d o : A} (h : Rdy c U t d o) : o < d := place_lt.mp h.2.2.1.2

variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner hδ m).size < θ)
  [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] {n : ℕ}

theorem at_jc (I : Type u) [LinearOrder I] (x : A) {P : Ordinal.{u} → Prop} (hx : P (place x)) :
    (inner hδ m).ae {s : I → Iio c | P (place ((innerShort hδ m).nm (jc hδ m I x) s))} :=
  AE.mono (jc_nm hδ m _ x) fun s hs => by
    have hs : (innerShort hδ m).nm (jc hδ m I x) s = x := hs
    change P (place _); rwa [hs]

include r h small in
/-- Limits of closed ordinals stay so. -/
theorem limC_jc {a : A} (ha : LimC (place a)) : LimC (place (jc hδ m (Stage θ) a)) := by
  obtain ⟨b, hb, cb⟩ := exists_closed_above hδ a
  exact (move hδ m r h small (P := Lim) (n := 1) (R := fun _ _ v => LimC (v 0))
      (ulimC (fun ξ => ξ.2) (.proj 0 fun _ _ => rfl)) (jc hδ m _ b) (fun _ => jc hδ m _ a) (fun _ => jc_lt hδ m _ hb)
      (closed_jc hδ m r h small cb).1 (at_jc hδ m _ b cb.1)).mpr (at_jc hδ m _ a ha)

include r h small in
/-- Relations over a constant level. -/
theorem move_at {R : Set (Set Ordinal.{u}) → Ordinal.{u} → (Fin n → Ordinal.{u}) → Prop} (hR : Uni LimC n R)
    {e : A} (he : LimC (place e)) (v : Fin n → (innerShort hδ m).Iter (Stage θ)) (hv : ∀ i, v i < jc hδ m (Stage θ) e) :
    R (clubs θ) (place (jc hδ m (Stage θ) e)) (fun i => place (v i)) ↔ (inner hδ m).ae {s : Stage θ → Iio c |
      R (lift c U) (place e) fun i => place ((innerShort hδ m).nm (v i) s)} := by
  refine (move hδ m r h small hR (jc hδ m _ e) v hv (limC_jc hδ m r h small he) (at_jc hδ m _ e he)).trans ?_
  have key (s : Stage θ → Iio c) (hs : (innerShort hδ m).nm (jc hδ m (Stage θ) e) s = e) :
      R (lift c U) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) e) s)) (fun i => place ((innerShort hδ m).nm (v i) s)) ↔
        R (lift c U) (place e) fun i => place ((innerShort hδ m).nm (v i) s) := by rw [hs]
  exact ⟨fun a => AE.mono (AE.inter a (jc_nm hδ m _ e)) fun s hs => (key s hs.2).mp hs.1,
    fun a => AE.mono (AE.inter a (jc_nm hδ m _ e)) fun s hs => (key s hs.2).mpr hs.1⟩

/-- The element d of A in the iterate, as an ordinal. -/
noncomputable abbrev js (θ : Cardinal.{u}) [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] (a : A) : Ordinal.{u} :=
  place (jc hδ m (Stage θ) a)

variable {t d o : A} (g : Rdy c U t d o)
include r h small g

theorem Rdy.star : Ready (clubs θ) (js hδ m θ t) (js hδ m θ d) (js hδ m θ o) := by
  have := (move_at hδ m r h small uni_ready g.1 ![jc hδ m _ d, jc hδ m _ o] (Fin.forall_fin_two.mpr
    ⟨jc_lt hδ m _ g.2.1, jc_lt hδ m _ (g.lt.trans g.2.1)⟩)).mpr (AE.mono (AE.inter (jc_nm hδ m _ d) (jc_nm hδ m _ o)) fun s hs => by
      have h1 : (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d := hs.1
      have h2 : (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o := hs.2
      change Ready (lift c U) (place t) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s))
        (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s))
      rw [h1, h2]; exact g.2.2)
  exact this

/-- **Membership and equality of sets with names** hold in the iterate iff they hold almost everywhere. -/
theorem bin_iter (k : Fin 3) (p q : (innerShort hδ m).Iter (Stage θ)) (hp : p < jc hδ m (Stage θ) d) (hq : q < jc hδ m (Stage θ) d) :
    Bin (clubs θ) (js hδ m θ d) (js hδ m θ o) k (place p) (place q) ↔ (inner hδ m).ae {s : Stage θ → Iio c |
      Bin (lift c U) (place d) (place o) k (place ((innerShort hδ m).nm p s)) (place ((innerShort hδ m).nm q s))} := by
  have dt := jc_lt hδ m (Stage θ) g.2.1
  rw [← (g.star hδ m r h small).bin k (place_lt.mpr hp) (place_lt.mpr hq)]
  refine (move_at hδ m r h small (uni_bin k) g.1 ![jc hδ m _ d, jc hδ m _ o, p, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_succ.mpr ⟨jc_lt hδ m _ (g.lt.trans g.2.1), Fin.forall_fin_two.mpr ⟨hp.trans dt, hq.trans dt⟩⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m (Stage θ) d) (jc_nm hδ m _ o)) (AE.inter (((innerShort hδ m).lt_iff _ _).mp hp)
    (((innerShort hδ m).lt_iff _ _).mp hq))
  constructor
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := hs
    change (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o at h2
    change (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h3
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h4
    rw [h1] at h3 h4
    refine (g.2.2.bin k (place_lt.mpr h3) (place_lt.mpr h4)).mp ?_
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s)) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s)) _ _ _ at x
    rw [h1, h2] at x; exact x
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := hs
    change (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o at h2
    change (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h3
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h4
    rw [h1] at h3 h4
    have x := (g.2.2.bin k (place_lt.mpr h3) (place_lt.mpr h4)).mpr x
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s)) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s)) _ _ _
    rw [h1, h2]; exact x

/-- **The predicate.** -/
theorem big_iter (q : (innerShort hδ m).Iter (Stage θ)) (hq : q < jc hδ m (Stage θ) d) :
    nam (clubs θ) (js hδ m θ d) (js hδ m θ o) (place q) ∈ cls (clubs θ) ↔ (inner hδ m).ae {s : Stage θ → Iio c |
      nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s)) ∈ cls (lift c U)} := by
  have dt := jc_lt hδ m (Stage θ) g.2.1
  rw [← (g.star hδ m r h small).big (place_lt.mpr hq)]
  refine (move_at hδ m r h small uni_big g.1 ![jc hδ m _ d, jc hδ m _ o, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_two.mpr ⟨jc_lt hδ m _ (g.lt.trans g.2.1), hq.trans dt⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m (Stage θ) d) (jc_nm hδ m _ o)) (((innerShort hδ m).lt_iff _ _).mp hq)
  constructor
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hs
    change (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o at h2
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h3
    rw [h1] at h3
    refine (g.2.2.big (place_lt.mpr h3)).mp ?_
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s)) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s)) _ _ _ at x
    rw [h1, h2] at x; exact x
  · refine fun a => AE.mono (AE.inter a low) fun s hs => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hs
    change (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d at h1
    change (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o at h2
    change (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s at h3
    rw [h1] at h3
    have x := (g.2.2.big (place_lt.mpr h3)).mpr x
    change TR _ _ (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s)) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s)) _ _ _
    rw [h1, h2]; exact x

end Move
end LogicUnity.CrossRepo.MainCoitPart
