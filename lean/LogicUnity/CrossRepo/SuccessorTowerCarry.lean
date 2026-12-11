import LogicUnity.CrossRepo.SuccessorTowerSeedCarry

/-! Consume a finite number of successor columns with one induction.
The stack transports fixed higher coefficients, while each moving
coefficient runs through a normal range hierarchy and then takes
its diagonal at the epsilon source. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def stageDiagonalLift (S : (O→O)→O→O) (f : O→O) : O→O :=
  deriv (fun u=>rangeHierarchy S f u 0)

theorem stageDiagonalLift_diagonal {S : (O→O)→O→O} (hS : DiagonalStep S) :
    DiagonalStep (stageDiagonalLift S) := by
  constructor
  · intro f _ _
    exact isNormal_deriv _
  · intro f N P i
    let a := stageDiagonalLift S f i
    let D (u : O) := rangeHierarchy S f u 0
    have V : IsNormal D := rangeHierarchy_diag_normal hS N P
    have F : D a=a := deriv_fp V i
    have pos : 0<D 0 := by
      change 0<rangeHierarchy S f 0 0
      rwa [rangeHierarchy_zero]
    have A : 0<a := pos.trans_le (F ▸ V.monotone zero_le)
    have H := (rangeHierarchy_stages hS N P a).2.2 0 A 0
    rw [rangeHierarchy_zero] at H
    change f (D a)=D a at H
    rwa [F] at H

theorem stageDiagonalLift_eps {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) (i : O) :
    (ω:O)^(stageDiagonalLift S f i)=stageDiagonalLift S f i := by
  let a := stageDiagonalLift S f i
  have N := rangeHierarchy_diag_normal hS hf.normal hf.positive
  have F : rangeHierarchy S f a 0=a := deriv_fp N i
  simpa only [F] using (epsilon_range_stages_base hS hf fe a).2 0

theorem stageDiagonalLift_base {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) :
    EpsilonBase (stageDiagonalLift S f) :=
  ⟨isNormal_deriv _,epsilon_pos (stageDiagonalLift_eps hS hf fe 0),
    fun a H=>H ▸ stageDiagonalLift_eps hS hf fe a⟩

noncomputable def successorTowerCarry : ℕ→(O→O)→O→O
  | 0=>heldScalarDiagonal
  | i+1=>stageDiagonalLift (successorTowerCarry i)

theorem successorTowerCarry_diagonal (i : ℕ) : DiagonalStep (successorTowerCarry i) := by
  induction i with
  | zero=>exact heldScalarDiagonal_diagonal
  | succ i ih=>exact stageDiagonalLift_diagonal ih

theorem successorTowerCarry_eps (i : ℕ) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k) (r : O) :
    (ω:O)^(successorTowerCarry i f r)=successorTowerCarry i f r := by
  cases i with
  | zero=>exact heldScalarDiagonal_eps hf fe r
  | succ i=>exact stageDiagonalLift_eps (successorTowerCarry_diagonal i) hf fe r

theorem successor_tower_stack_carry (hR : presents (·≤1) true R) (i : ℕ) :
    ∀ {j : ℕ} {q : O}, 0<q → ∀ cs : List O, i+cs.length+2≤j → TowerFrontAdmits q cs →
      ∀ {f : O→O}, EpsilonBase f → (∀ k,(ω:O)^(f k)=f k) →
      (∀ {x : O}, (ω:O)^x=x → max q (SuccessorTowerStack.floor cs)<x →
        (R 1 x (nextExponentScalar j q x+SuccessorTowerStack.eval i cs x) ↔ x∈Set.range f)) →
      ∀ {a : O}, (ω:O)^a=a → max q (SuccessorTowerStack.floor cs)<a →
        (R 1 a (nextExponentScalar j q a+SuccessorTowerStack.eval i cs a+multipleSuccessorPower a 2 (i+2)) ↔
          a∈Set.range (successorTowerCarry i f)) := by
  induction i with
  | zero=>
    intro j q qp cs size ad f hf fe B a ea fa
    exact tower_outer_seed_carry hR (by omega : 2≤j) qp cs (by simpa only [Nat.zero_add] using size) ad
      hf fe B ea fa
  | succ i ih =>
    intro j q qp cs sz ad f hf fe B a ea fa
    let G (x : O) := nextExponentScalar j q x+SuccessorTowerStack.eval (i+1) cs x
    let Y (u x : O) := G x+nextExponentScalar (i+2) u x
    let M := max q (SuccessorTowerStack.floor cs)
    let S := successorTowerCarry i
    have DS : DiagonalStep S := successorTowerCarry_diagonal i
    have sw (c x : O) :
        nextExponentScalar j q x+SuccessorTowerStack.eval i (cs++[c]) x=Y c x := by
      rw [SuccessorTowerStack.eval_snoc,←add_assoc]
    have cut (c : O) : max q (SuccessorTowerStack.floor (cs++[c]))=max M c := by
      rw [SuccessorTowerStack.floor_snoc,max_assoc]
    have size (c : O) : i+(cs++[c]).length+2≤j := by
      simp only [List.length_append,List.length_singleton]
      omega
    have phase (u x : O) (ex : (ω:O)^x=x) (fx : M<x) (U : u≤x) :
        R 1 x (Y u x) ↔ x∈Set.range (rangeHierarchy S f u) := by
      induction u using Ordinal.limitRecOn generalizing x with
      | zero=>
        rw [rangeHierarchy_zero]
        simpa only [Y,G,nextExponentScalar,mul_zero,add_zero] using B ex fx
      | add_one u prev=>
        have ux : u<x := (lt_add_one u).trans_le U
        obtain ⟨hu,eu⟩ := epsilon_range_stages_base DS hf fe u
        have H := ih qp (cs++[u]) (size u) (ad.snoc u) hu eu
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
        have alo : x<G x := (nextExponentScalar_low ex qp).trans_le le_self_add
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

theorem successor_tower_scalar_carry (hR : presents (·≤1) true R) (i : ℕ)
    {q : O} (qp : 1<q) {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x →
      (R 1 x (nextExponentScalar (i+2) q x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (nextExponentScalar (i+2) (q+1) a) ↔ a∈Set.range (successorTowerCarry i f) := by
  have H := successor_tower_stack_carry hR i (j:=i+2) (zero_lt_one.trans qp) [] (by simp) (Or.inl qp) hf fe
    (fun {x} ex Q=>by
      simpa only [SuccessorTowerStack.eval_nil,add_zero] using base ex ((le_max_left _ _).trans_lt Q))
    ea (by simpa only [SuccessorTowerStack.floor_nil,max_eq_left zero_le] using qa)
  simpa only [nextExponentScalar,SuccessorTowerStack.eval_nil,mul_add,mul_one,add_zero] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.successor_tower_stack_carry
#print axioms LogicUnity.CrossRepo.successor_tower_scalar_carry
