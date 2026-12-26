-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers; 54 of 73 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPairUp
import LogicUnity.CrossRepo.DotRelativeNoCrossShift
import LogicUnity.CrossRepo.DotWilkenHeightRelativeRestart

/-! # DotRelativeFirstPairSuppliers

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers:
`DivisibleWallsCofinal`, `internal_copies_of_walls`, `firstRow_rail_of_two`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel2_le rel1_spec Cover Cof)

open DotRelativeNoCrossShift

open DotRelativeFirstPairUp (EmptyLocalCopies)

open DotWilkenHeight

open RnCarlson2016Part1Sec2

open RnKappaIndex (Wall)

def DivisibleWallsCofinal (ρ d : O) : Prop :=
  ∀ u<d, ∃ c, u<c ∧ c<d ∧ ρ∣c ∧ Wall (rel1 ρ) c

theorem internal_copies_of_walls {ρ d : O} (p : 0<ρ) (d0 : 0<d)
    (cut : IsPrincipal (·+·) d) (W : DivisibleWallsCofinal ρ d) :
    EmptyLocalCopies ρ d := by
  classical
  intro Y lt cl u ud
  obtain ⟨c,uc,cd,D,wall⟩ := W u ud
  have range (y : O) (hy : y∈Y) : c+y<d :=
    cut cd (lt y hy)
  have C (a b : O) := relative_grid_restart p D wall a b
  refine ⟨(c+·),⟨⟨by simpa using cl,⟨?_,?_⟩,?_⟩,by simp⟩,
    fun y hy=>⟨uc.trans_le le_self_add,range y hy⟩⟩
  · intro a ha b hb h; exact (add_lt_add_iff_left c).2 h
  · intro a ha b hb i ih; rw [relative_fOp_shift_grid p D,add_right_inj]
  · intro a ha b hb
    exact ⟨(C a b).1.2,(C a b).2.2⟩

theorem firstRow_rail_of_two {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (diag : DiagonalBelow ρ (d*ω)) (two : rel1 ρ d (d+d)) :
    ∀ n : ℕ,0<n → rel1 ρ (d*(n:O)) (d*ω) := by
  have below (n : ℕ) : d*(n:O)<d*ω :=
    ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 (Ordinal.lt_omega0.2 ⟨n,rfl⟩)
  have dstep (n : ℕ) : rel1 ρ (d*((n:O)+1)) (d*((n:O)+1+1)) := by
    let c := d*(n:O)
    have cd : ρ∣c := D.trans (dvd_mul_right _ _)
    have endc : c+(d+d)<d*ω := by
      change d*(n:O)+(d+d)<d*ω
      rw [←add_assoc,←mul_add_one,←mul_add_one]
      simpa only [Nat.cast_succ] using below (n.succ.succ)
    have R := (first_shift_under_diag p cd _ _ d0
      (fun x y xy yy=>diag x y xy (yy.trans endc))).2 two
    simpa [c,mul_add,add_assoc] using R
  have monoReach : ∀ (j k : ℕ),0<j → j≤k → rel1 ρ (d*(j:O)) (d*(k:O)) := by
    intro j k jp jk
    induction jk with
    | refl => exact rel1_refl _ _
    | @step k jk ih =>
      have kp : 0<k := jp.trans_le jk
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
      have B : rel1 ρ (d*(Nat.succ n:O)) (d*(Nat.succ (Nat.succ n):O)) := by
        simpa [Nat.cast_succ] using dstep n
      exact relative_first_trans p ih B
  intro n np
  have limit : Order.IsSuccLimit (d*ω) := Ordinal.isSuccLimit_mul_right d0 Ordinal.isSuccLimit_omega0
  apply relative_first_limit limit (below n)
  intro c nc cs
  have q : c/d<ω := (Ordinal.lt_mul_iff_div_lt d0.ne').1 cs
  obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 q
  have cb : c<d*(Nat.succ k:O) := (Ordinal.lt_mul_iff_div_lt d0.ne').2
    (by rw [ke,Nat.cast_succ]; exact lt_add_one _)
  have B : n≤Nat.succ k := by
    by_contra! bad
    exact cb.not_ge (nc.trans' (mul_le_mul_right (by exact_mod_cast bad.le) d))
  exact relative_first_between nc cb.le (monoReach n _ np B)

end LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers
