import LogicUnity.CrossRepo.DotWilkenBridgeNativeEndpointCell

namespace LogicUnity.CrossRepo.DotWilkenBridgeGridCoordinates
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open RelativeBelowEpsilonCaps
noncomputable section

def SameGrid (a x y : O) : Prop :=
  x/a=y/a ∧ (x%a=0 ↔ y%a=0)

def SuccGrid (a x : O) : Prop := ∃ j, x=a*(j+1)

theorem grid_coordinates {a q r : O} (a0 : a≠0) (R : r<a) :
    (a*q+r)/a=q ∧ (a*q+r)%a=r := by
  constructor
  · rw [Ordinal.mul_add_div _ a0,Ordinal.div_eq_zero_of_lt R,add_zero]
  · rw [Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt R]

theorem grid_add_small {a x z : O} (E : (ω:O)^a=a) (Z : z<a) :
    (x+z)/a=x/a ∧ (x+z)%a=x%a+z := by
  have A := addIndec_of_eps E
  have R := Ordinal.mod_lt x A.pos.ne'
  have Eq : x+z=a*(x/a)+(x%a+z) := by
    rw [←add_assoc,div_add_mod]
  rw [Eq]
  exact grid_coordinates A.pos.ne' (A.2 _ _ R Z)

theorem grid_absorb_small {a q r : O} (E : (ω:O)^a=a) (Q : q≠0) (R : r<a) :
    r+a*q=a*q := by
  have Eq := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 Q)
  have F : a*q=a+a*(q-1) := by
    calc a*q = a*(1+(q-1)) := congrArg (a*·) Eq.symm
      _ = _ := by rw [mul_add,mul_one]
  rw [F,←add_assoc,(Wilken2021.principal_of_eps E).add_eq_right R]

theorem grid_add_large {a x z : O} (E : (ω:O)^a=a) (Z : a≤z) :
    (x+z)/a=x/a+z/a ∧ (x+z)%a=z%a := by
  have A := addIndec_of_eps E
  have R := Ordinal.mod_lt x A.pos.ne'
  have U := Ordinal.mod_lt z A.pos.ne'
  have Q : z/a≠0 := by
    intro Q
    have H := Ordinal.div_add_mod z a
    rw [Q,mul_zero,zero_add] at H
    exact U.not_ge (Z.trans_eq H.symm)
  have Eq : x+z=a*(x/a+z/a)+z%a := by
    conv_lhs => rw [←Ordinal.div_add_mod x a,←Ordinal.div_add_mod z a]
    rw [add_assoc,←add_assoc (x%a),grid_absorb_small E Q R,←add_assoc,mul_add]
  rw [Eq]
  exact grid_coordinates A.pos.ne' U

theorem sameGrid_add {a x y z w : O} (E : (ω:O)^a=a) (H : SameGrid a x y)
    (K : SameGrid a z w) : SameGrid a (x+z) (y+w) := by
  have A := addIndec_of_eps E
  by_cases Z : z<a
  · have W : w<a := by
      have Z0 := Ordinal.div_eq_zero_of_lt Z
      have W0 := K.1.symm.trans Z0
      have I := Ordinal.div_add_mod w a
      rw [W0,mul_zero,zero_add] at I
      exact I.symm ▸ Ordinal.mod_lt w A.pos.ne'
    have L := grid_add_small (x:=x) E Z
    have R := grid_add_small (x:=y) E W
    refine ⟨L.1.trans (H.1.trans R.1.symm),?_⟩
    have Eq : (z=0 ↔ w=0) := by
      simpa only [Ordinal.mod_eq_of_lt Z,Ordinal.mod_eq_of_lt W] using K.2
    have zeroSum (u v : O) : u+v=0 ↔ u=0 ∧ v=0 := by
      constructor
      · intro e
        exact ⟨le_antisymm (le_self_add.trans_eq e) bot_le,le_antisymm (le_add_self.trans_eq e) bot_le⟩
      · rintro ⟨rfl,rfl⟩; simp
    rw [L.2,R.2,zeroSum,zeroSum]
    exact and_congr H.2 Eq
  · have zA := not_lt.1 Z
    have wA : a≤w := by
      by_contra! W
      have q0 := K.1.trans (Ordinal.div_eq_zero_of_lt W)
      have J := Ordinal.div_add_mod z a
      rw [q0,mul_zero,zero_add] at J
      exact Z (J.symm ▸ Ordinal.mod_lt z A.pos.ne')
    have L := grid_add_large (x:=x) E zA
    have R := grid_add_large (x:=y) E wA
    refine ⟨by rw [L.1,R.1,H.1,K.1],?_⟩
    rw [L.2,R.2]
    exact K.2

theorem succGrid_iff_coords {a x : O} (a0 : 0<a) :
    SuccGrid a x ↔ x%a=0 ∧ ∃ j, x/a=j+1 := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _),j,
      Ordinal.mul_div_cancel _ a0.ne'⟩
  · rintro ⟨R,j,J⟩
    have G := Ordinal.div_add_mod x a
    rw [R,J,add_zero] at G
    exact ⟨j,G.symm⟩

theorem succGrid_add_large {a x z : O} (E : (ω:O)^a=a) (Z : a≤z) :
    SuccGrid a (x+z) ↔ SuccGrid a z := by
  have A := addIndec_of_eps E
  have H := grid_add_large (x:=x) E Z
  rw [succGrid_iff_coords A.pos,succGrid_iff_coords A.pos,H.1,H.2]
  apply and_congr_right
  intro R
  rcases Ordinal.zero_or_succ_or_isSuccLimit (z/a) with Q|⟨i,I⟩|L
  · have D := Ordinal.div_add_mod z a
    rw [Q,mul_zero,zero_add,R] at D
    exact (A.pos.not_ge (Z.trans_eq D.symm)).elim
  · rw [←I,Order.succ_eq_add_one,←add_assoc]
    exact ⟨fun _=>⟨i,rfl⟩,fun _=>⟨x/a+i,rfl⟩⟩
  · have C : Order.IsSuccLimit (x/a+z/a) := isSuccLimit_add _ L
    have no (t : O) (B : Order.IsSuccLimit t) : ¬ ∃ j, t=j+1 := by
      rintro ⟨j,J⟩
      exact (B.add_one_lt (J ▸ lt_add_one j)).ne J.symm
    exact ⟨fun h => (no _ C h).elim,fun h => (no _ L h).elim⟩

theorem not_succGrid_add_small {a x z : O} (E : (ω:O)^a=a) (Z0 : 0<z) (Z : z<a) :
    ¬ SuccGrid a (x+z) := by
  have A := addIndec_of_eps E
  rw [succGrid_iff_coords A.pos,(grid_add_small (x:=x) E Z).2]
  exact fun Q => Z0.not_ge (le_add_self.trans_eq Q.1)

#print axioms sameGrid_add
#print axioms succGrid_add_large
#print axioms not_succGrid_add_small
end
end LogicUnity.CrossRepo.DotWilkenBridgeGridCoordinates
