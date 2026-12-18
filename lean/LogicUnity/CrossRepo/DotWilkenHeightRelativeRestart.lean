import LogicUnity.CrossRepo.DotWilkenHeightRelativeUpRestart
import LogicUnity.CrossRepo.DotWilkenHeightChainGrid

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl)
open RnKappaIndex (Wall Min1 IsLh)

theorem relative_grid_restart {ρ d : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) :
    ∀ a b,
      (rel1 ρ (d+a) (d+b) ↔ rel1 ρ a b) ∧
      (rel2 ρ (d+a) (d+b) ↔ rel2 ρ a b) := by
  intro a b
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    have E : RelativeTailAgreement ρ d b := fun x y _ hy=>ih y hy x
    have first (a : O) : rel1 ρ (d+a) (d+b) ↔ rel1 ρ a b := by
      rcases lt_trichotomy a b with ab|e|ba
      · rcases eq_zero_or_pos a with rfl|ap
        · rw [add_zero]
          exact iff_of_false (W _ le_rfl _ (lt_add_of_pos_right d ab))
            (fun H=>(strict_rel1_pos p ab H).false)
        · exact ⟨fun h=>rel1_spec.2 ⟨ab.le,
              (relative_tail_pull_iff p D W E ap ab.le
                (q:=fun _ _=>True) (Q:=fun _ _=>True) (fun _ _ _ _ _=>Iff.rfl)).1 (rel1_spec.1 h).2⟩,
            fun h=>rel1_spec.2 ⟨(add_le_add_iff_left d).2 ab.le,
              (relative_tail_pull_iff p D W E ap ab.le
                (q:=fun _ _=>True) (Q:=fun _ _=>True) (fun _ _ _ _ _=>Iff.rfl)).2 (rel1_spec.1 h).2⟩⟩
      · subst a
        exact iff_of_true (rel1_refl _ _) (rel1_refl _ _)
      · exact iff_of_false (fun h=>((add_lt_add_iff_left d).2 ba).not_ge (rel1_le h))
          (fun h=>ba.not_ge (rel1_le h))
    refine ⟨first a,?_⟩
    rcases lt_trichotomy a b with ab|e|ba
    · rcases eq_zero_or_pos a with rfl|ap
      · rw [add_zero]
        exact iff_of_false (fun h=>W _ le_rfl _ (lt_add_of_pos_right d ab) (rel2_le_rel1 h))
          (fun h=>(strict_rel1_pos p ab (rel2_le_rel1 h)).false)
      · have P := relative_tail_pull_iff p D W E ap ab.le
          (q:=fun y z=>rel1 ρ y b → rel1 ρ z a)
          (Q:=fun y z=>rel1 ρ y (d+b) → rel1 ρ z (d+a))
          (fun y z _ yb za=>(first y).imp (E z a (za.trans ab) ab).1)
        have U := relative_tail_up_iff p D W E ap ab.le
        exact ⟨fun h=>let T := rel2_spec.1 h; rel2_spec.2 ⟨ab.le,U.1 T.2.1,P.1 T.2.2⟩,
          fun h=>let T := rel2_spec.1 h; rel2_spec.2 ⟨(add_le_add_iff_left d).2 ab.le,U.2 T.2.1,P.2 T.2.2⟩⟩
    · subst a
      exact iff_of_true (rel2_refl _ _) (rel2_refl _ _)
    · exact iff_of_false (fun h=>((add_lt_add_iff_left d).2 ba).not_ge (rel2_le h))
        (fun h=>ba.not_ge (rel2_le h))

theorem relative_grid_restart_min1 {ρ d x : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) (xp : 0<x) :
    Min1 (rel1 ρ) (d+x) ↔ Min1 (rel1 ρ) x := by
  have E := relative_grid_restart p D W
  constructor
  · intro M z zx R
    exact M _ ((add_lt_add_iff_left d).2 zx) ((E z x).1.2 R)
  · intro M z zx R
    by_cases zd : z≤d
    · exact W _ zd _ (lt_add_of_pos_right _ xp) R
    · have dZ := (lt_of_not_ge zd).le
      have Z := Ordinal.add_sub_cancel_of_le dZ
      have lt : z-d<x := (add_lt_add_iff_left d).1 (Z.trans_lt zx)
      exact M _ lt ((E _ _).1.1 (Z.symm ▸ R))

#print axioms relative_grid_restart
#print axioms relative_grid_restart_min1
end LogicUnity.CrossRepo.DotWilkenHeight
