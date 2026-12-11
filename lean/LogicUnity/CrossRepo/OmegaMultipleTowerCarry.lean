import LogicUnity.CrossRepo.OmegaMultipleTowerSeed

/-! Every finite double-omega successor column can run behind one
whole higher omega-multiple marker, with no bound on how many
older columns are being held. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem omega_multiple_stack_carry (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) (i : ℕ) :
    ∀ cs : List O, 0<SuccessorTowerStack.floor cs →
      ∀ {f : O→O}, EpsilonBase f → (∀ j,(ω:O)^(f j)=f j) →
      (∀ {x : O}, (ω:O)^x=x → max q (SuccessorTowerStack.floor cs)<x →
        (R 1 x (omegaMultiplePower x k*q+SuccessorTowerStack.eval i cs x) ↔ x∈Set.range f)) →
      ∀ {a : O}, (ω:O)^a=a → max q (SuccessorTowerStack.floor cs)<a →
        (R 1 a (omegaMultiplePower a k*q+SuccessorTowerStack.eval i cs a+multipleSuccessorPower a 2 (i+2)) ↔
          a∈Set.range (successorTowerCarry i f)) := by
  induction i with
  | zero=>
    intro cs ro f hf fe B a ea fa
    exact omega_multiple_tower_seed hR kp qp cs (Or.inl rfl) (fun _=>Or.inl ro) hf fe
      (fun {x} ex fx=>by simpa only [doubleOmegaScalar,mul_zero,add_zero] using B ex fx) ea fa
  | succ i ih =>
    intro cs ro f hf fe B a ea fa
    let G (x : O) := omegaMultiplePower x k*q+SuccessorTowerStack.eval (i+1) cs x
    let Y (u x : O) := G x+nextExponentScalar (i+2) u x
    let M := max q (SuccessorTowerStack.floor cs)
    let S := successorTowerCarry i
    have DS : DiagonalStep S := successorTowerCarry_diagonal i
    have sw (c x : O) :
        omegaMultiplePower x k*q+SuccessorTowerStack.eval i (cs++[c]) x=Y c x := by
      rw [SuccessorTowerStack.eval_snoc,←add_assoc]
    have cut (c : O) : max q (SuccessorTowerStack.floor (cs++[c]))=max M c := by
      rw [SuccessorTowerStack.floor_snoc,max_assoc]
    have phase (u x : O) (ex : (ω:O)^x=x) (fx : M<x) (U : u≤x) :
        R 1 x (Y u x) ↔ x∈Set.range (rangeHierarchy S f u) := by
      induction u using Ordinal.limitRecOn generalizing x with
      | zero=>
        rw [rangeHierarchy_zero]
        simpa only [Y,G,nextExponentScalar,mul_zero,add_zero] using B ex fx
      | add_one u prev=>
        have ux : u<x := (lt_add_one u).trans_le U
        obtain ⟨hu,eu⟩ := epsilon_range_stages_base DS hf fe u
        have H := ih (cs++[u]) (by rw [SuccessorTowerStack.floor_snoc]; exact ro.trans_le (le_max_left _ _)) hu eu
          (fun {y} e ycut=>by
            rw [sw]
            rw [cut,max_lt_iff] at ycut
            exact prev y e ycut.1 ycut.2.le)
          ex (by rw [cut]; exact max_lt fx ux)
        rw [sw] at H
        rw [rangeHierarchy_succ]
        simpa only [Y,nextExponentScalar,mul_add,mul_one,add_assoc] using H
      | limit u lu prev=>
        rw [epsilon_range_stages_limit DS hf lu]
        have alo : x<G x := (omegaMultiplePower_gt_source ex (by omega : 0<k)).trans_le ((scale_multiple_base_le k qp).trans le_self_add)
        let A := (isNormal_add_right (G x)).comp
          (isNormal_mul_right ((epsilon_pos ex).trans
            (epsilon_lt_multipleSuccessorPower ex (by decide : 0<(2:ℕ)) (i+2))))
        constructor
        · intro H v vu
          exact (prev v vu x ex fx (vu.le.trans U)).mp
            (rowOne_between hR le_rfl (alo.le.trans le_self_add) (A.monotone vu.le) H)
        · intro H
          have L := A.map_isSuccLimit lu
          apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
            (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
          intro z xz zu
          obtain ⟨v,vu,zv⟩ := (A.lt_iff_exists_lt lu).mp zu
          exact rowOne_between hR le_rfl xz zv.le
            ((prev v vu x ex fx (vu.le.trans U)).mpr (H v vu))
    have H := phase a a ea fa le_rfl
    change R 1 a (G a+nextExponentScalar (i+2) a a) ↔ _ at H
    rw [nextExponentScalar_diagonal,show i+2+1=i+1+2 by omega] at H
    have NN := rangeHierarchy_diag_normal DS hf.normal hf.positive
    change (R 1 a (G a+multipleSuccessorPower a 2 (i+1+2))) ↔ a∈Set.range (stageDiagonalLift S f)
    rw [H,stageDiagonalLift,mem_range_deriv NN]
    refine ⟨?_,fun e=>⟨0,e⟩⟩
    rintro ⟨k,e⟩
    have norm := (rangeHierarchy_stages DS hf.normal hf.positive a).1
    exact le_antisymm ((norm.monotone (show (0:O) ≤ k from zero_le)).trans_eq e) NN.strictMono.le_apply


end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_multiple_stack_carry
