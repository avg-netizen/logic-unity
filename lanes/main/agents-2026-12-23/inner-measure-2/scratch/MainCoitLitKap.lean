import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitBin

/-!
# The image of κ, and inclusion, in the iterate

`jc_kappa`: the constant κ has the place θ in the iterate along θ. `sub_iter`: inclusion between sets with names holds in the iterate iff it
holds almost everywhere.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel (Lev Def cls)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- Inclusion of sets with names. -/
def Sb (N : Set (Set Ordinal.{u})) (d D eo x y : Ordinal.{u}) : Prop := ∀ a, a < D →
  TR N d D eo (max (pi1 a) (pi1 x) + 1) (pr (pr 0 0) (((0 : Fin 3).1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 a) x) →
    TR N d D eo (max (pi1 a) (pi1 y) + 1) (pr (pr 0 0) (((0 : Fin 3).1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 a) y)

theorem uni_sb : Uni LimC.{u} 4 fun N d v => Sb N d (v 0) (v 1) (v 2) (v 3) := by
  have b (j : Fin 5) : Ut (fun ξ : Fam LimC.{u} => ξ.1.1) (fun ξ => ξ.1.2) 5 fun ξ v =>
      TR ξ.1.1 ξ.1.2 (v 0).1 (v 1).1 (max (pi1 (v 4).1) (pi1 (v j).1) + 1) (pr (pr 0 0) (((0 : Fin 3).1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 (v 4).1) (v j).1) :=
    (Ut.sub (R := fun (ξ : Fam LimC) v => TR ξ.1.1 ξ.1.2 (v 0) (v 1) (max (pi1 (v 2)) (pi1 (v 3)) + 1)
      (pr (pr 0 0) (((0 : Fin 3).1+1 : ℕ) : Ordinal.{u})) (pr (pr 0 (v 2)) (v 3))) (uni_bin 0)
      (F := ![fun _ v => (v 0).1, fun _ v => (v 1).1, fun _ v => (v 4).1, fun _ v => (v j).1]) fun i => match i with
        | 0 => .proj 0 fun _ _ => rfl
        | 1 => .proj 1 fun _ _ => rfl
        | 2 => .proj 4 fun _ _ => rfl
        | 3 => .proj j fun _ _ => rfl).congr fun ξ v => Iff.rfl
  exact Ut.allB (.proj 0 fun _ _ => rfl) ((b 2).imp (b 3))

theorem Ready.sb {N : Set (Set Ordinal.{u})} {d D eo : Ordinal.{u}} (G : Ready N d D eo) {x y : Ordinal.{u}} (hx : x < D) (hy : y < D) :
    Sb N d D eo x y ↔ nam N D eo x ⊆ nam N D eo y := by
  constructor
  · intro k z hz
    obtain ⟨a, ha, -, -, rfl⟩ := mem_nam.mp hz
    exact (G.bin 0 ha hy).mp (k a ha ((G.bin 0 ha hx).mpr hz))
  · exact fun k a ha h => (G.bin 0 ha hy).mpr (k ((G.bin 0 ha hx).mp h))

section Move
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner hδ m).size < θ)
  [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))]

include h small in
/-- **The constant κ has the place θ.** -/
theorem jc_kappa : place (jc hδ m (Stage θ) c) = θ.ord := by
  have := (innerShort hδ m).base_wellFounded (I := Stage θ)
  have low (p : (inner hδ m).Iter (Stage θ)) : (innerShort hδ m).inc' p < jc hδ m (Stage θ) c :=
    (innerShort hδ m).el_lt.mpr (ae_of_forall _ fun s => ((inner hδ m).nm p s).2)
  refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
  · obtain ⟨q, hq⟩ := place_onto (l.trans (typein_lt_type _ _))
    have hq' : q < jc hδ m (Stage θ) c := place_lt.mp (hq.trans_lt l)
    obtain ⟨p, rfl⟩ := (innerShort hδ m).inc'_range (q := q) (AE.mono (AE.inter (((innerShort hδ m).lt_iff _ _).mp hq') (jc_nm hδ m _ c)) fun s hs => by
      have h1 : (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) c) s := hs.1
      have h2 : (innerShort hδ m).nm (jc hδ m (Stage θ) c) s = c := hs.2
      rw [h2] at h1
      exact ⟨⟨_, h1⟩, rfl⟩)
    have := (inner hδ m).pos_lt_theta h small p
    rw [← (innerShort hδ m).place_inc p, hq] at this
    exact lt_irrefl _ this
  · obtain ⟨p, hp⟩ := place_onto (A := (inner hδ m).Iter (Stage θ)) (l.trans_eq ((inner hδ m).height_eq h small).symm)
    have := place_lt.mpr (low p)
    rw [(innerShort hδ m).place_inc p] at this
    exact absurd (show (inner hδ m).pos p = _ from hp) this.ne

variable {t d o : A} (g : Rdy c U t d o)
include r h small g

/-- **Inclusion.** -/
theorem sub_iter (p q : (innerShort hδ m).Iter (Stage θ)) (hp : p < jc hδ m (Stage θ) d) (hq : q < jc hδ m (Stage θ) d) :
    nam (clubs θ) (js hδ m θ d) (js hδ m θ o) (place p) ⊆ nam (clubs θ) (js hδ m θ d) (js hδ m θ o) (place q) ↔
      (inner hδ m).ae {s : Stage θ → Iio c | nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm p s)) ⊆
        nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s))} := by
  have dt := jc_lt hδ m (Stage θ) g.2.1
  rw [← (g.star hδ m r h small).sb (place_lt.mpr hp) (place_lt.mpr hq)]
  refine (move_at hδ m r h small uni_sb g.1 ![jc hδ m _ d, jc hδ m _ o, p, q] (Fin.forall_fin_succ.mpr
    ⟨dt, Fin.forall_fin_succ.mpr ⟨jc_lt hδ m _ (g.lt.trans g.2.1), Fin.forall_fin_two.mpr ⟨hp.trans dt, hq.trans dt⟩⟩⟩)).trans ?_
  have low := AE.inter (AE.inter (jc_nm hδ m (Stage θ) d) (jc_nm hδ m _ o)) (AE.inter (((innerShort hδ m).lt_iff _ _).mp hp)
    (((innerShort hδ m).lt_iff _ _).mp hq))
  have key (s : Stage θ → Iio c) (h1 : (innerShort hδ m).nm (jc hδ m (Stage θ) d) s = d)
      (h2 : (innerShort hδ m).nm (jc hδ m (Stage θ) o) s = o)
      (h3 : (innerShort hδ m).nm p s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s)
      (h4 : (innerShort hδ m).nm q s < (innerShort hδ m).nm (jc hδ m (Stage θ) d) s) :
      Sb (lift c U) (place t) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) d) s)) (place ((innerShort hδ m).nm (jc hδ m (Stage θ) o) s))
        (place ((innerShort hδ m).nm p s)) (place ((innerShort hδ m).nm q s)) ↔
      nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm p s)) ⊆
        nam (lift c U) (place d) (place o) (place ((innerShort hδ m).nm q s)) := by
    rw [h1] at h3 h4
    rw [h1, h2]; exact g.2.2.sb (place_lt.mpr h3) (place_lt.mpr h4)
  exact ⟨fun a => AE.mono (AE.inter a low) fun s hs => (key s hs.2.1.1 hs.2.1.2 hs.2.2.1 hs.2.2.2).mp hs.1,
    fun a => AE.mono (AE.inter a low) fun s hs => (key s hs.2.1.1 hs.2.1.2 hs.2.2.1 hs.2.2.2).mpr hs.1⟩

end Move
end LogicUnity.CrossRepo.MainCoitPart
