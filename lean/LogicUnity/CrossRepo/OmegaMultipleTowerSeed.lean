import LogicUnity.CrossRepo.OmegaMultipleTowerChart
import LogicUnity.CrossRepo.SuccessorTowerAllFinite
import LogicUnity.CrossRepo.OriginalMultipleLowerLimit

/-! Restart the double-omega successor tower under a fixed higher
omega band. If no earlier coefficient is held, the known lower
limit supplies the first positive coefficient, and the same
induction proceeds from one rather than zero. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem small_shift {s u l : O} (st : s=0 ∨ s=1) (L : IsSuccLimit l) (U : u<l) : s+u<l := by
  rcases st with rfl|rfl
  · rwa [zero_add]
  · by_cases W : ω≤u
    · rwa [one_add_of_omega0_le W]
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
      have E : (1:O)+(n:O)=((n+1:ℕ):O) := by exact_mod_cast Nat.add_comm 1 n
      rw [E]
      exact (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_isSuccLimit L)

private theorem small_shift_absorbs {s u : O} (st : s=0 ∨ s=1) (U : ω≤u) : s+u=u := by
  rcases st with rfl|rfl
  · exact zero_add _
  · exact one_add_of_omega0_le U

private theorem diagonal_from_count {f : O→O} (hf : EpsilonBase f) {a : O} :
    a∈Set.range (anchorBandStages f a) ↔ a∈Set.range (anchorCountCarry f) := by
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

theorem omega_multiple_tower_second_stages (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) (c : O) {s : O} (st : s=0 ∨ s=1) (room : OmegaMultipleTowerHasRoom cs c s)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max (max q (SuccessorTowerStack.floor cs)) c<a →
      (R 1 a (omegaMultipleTowerBand k q cs c s a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : max (max q (SuccessorTowerStack.floor cs)) c<a) (ua : u≤a) :
    R 1 a (omegaMultipleTowerBand k q cs c (s+u) a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [add_zero,anchorBandStages,rangeHierarchy_zero]
    exact base ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have rs : OmegaMultipleTowerHasRoom cs c (s+u) :=
      room.imp id (Or.imp id (fun h=>h.trans_le le_self_add))
    have F : omegaMultipleTowerBand k q cs c (s+(u+1)) a=
        omegaMultipleTowerBand k q cs c (s+u) a+omegaMultiplePower a 2 := by
      rw [←add_assoc]
      simp only [omegaMultipleTowerBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact omega_multiple_tower_band_whole hR kp qp cs c (s+u) rs hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        (le_add_self.trans ((le_max_right _ _).trans fl.le))) ea
      (max_lt ca (small_shift st (epsilon_is_limit ea) U))
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu,
      small_shift_absorbs st (omega0_le_of_isSuccLimit lu)]
    have lo : a<omegaMultiplePower a k*q := (omegaMultiplePower_gt_source ea (by omega : 0<k)).trans_le (scale_multiple_base_le k qp)
    let M := (isNormal_add_right ((omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar c a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H j ju
      exact (ih j ju a ea ca (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans (le_self_add.trans (le_self_add.trans le_self_add)))
          (M.monotone (small_shift st lu ju).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le (le_self_add.trans (le_self_add.trans le_self_add)))
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone le_add_self))
        ((ih j ju a ea ca (ju.le.trans ua)).mpr (H j ju))

theorem omega_multiple_tower_anchor_count (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) (c : O) {s : O} (st : s=0 ∨ s=1) (room : OmegaMultipleTowerHasRoom cs c s)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max (max q (SuccessorTowerStack.floor cs)) c<a →
      (R 1 a (omegaMultipleTowerBand k q cs c s a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max (max q (SuccessorTowerStack.floor cs)) c<a) :
    R 1 a ((omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar (c+1) a) ↔
      a∈Set.range (anchorCountCarry f) := by
  have H := omega_multiple_tower_second_stages hR kp qp cs c st room hf fe base a a ea ca le_rfl
  rw [small_shift_absorbs st (omega_lt_of_epsilon ea).le] at H
  have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
    rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
  exact (show R 1 a ((omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar (c+1) a) ↔
      a∈Set.range (anchorBandStages f a) from
    by simpa only [omegaMultipleTowerBand,W,doubleOmegaScalar,mul_add,mul_one,add_assoc] using H).trans
      (diagonal_from_count hf)

theorem omega_multiple_tower_seed (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) {s : O} (st : s=0 ∨ s=1)
    (room : ∀ u : O, OmegaMultipleTowerHasRoom cs (s+u) 0)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max q (SuccessorTowerStack.floor cs)<a →
      (R 1 a ((omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar s a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (fa : max q (SuccessorTowerStack.floor cs)<a) :
    R 1 a ((omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a)+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal f) := by
  have stages (u x : O) (ex : (ω:O)^x=x) (fx : max q (SuccessorTowerStack.floor cs)<x) (ux : u≤x) :
      R 1 x ((omegaMultiplePower x k*q+SuccessorTowerStack.eval 0 cs x)+doubleOmegaScalar (s+u) x) ↔
        x∈Set.range (rangeHierarchy anchorCountCarry f u) := by
    induction u using Ordinal.limitRecOn generalizing x with
    | zero=>simpa only [add_zero,rangeHierarchy_zero] using base ex fx
    | add_one u ih=>
      have U : u<x := (lt_add_one u).trans_le ux
      obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchorCountCarry_diagonal hf fe u
      rw [←add_assoc,rangeHierarchy_succ]
      exact omega_multiple_tower_anchor_count hR kp qp cs (s+u) (Or.inl rfl) (room u) hu eu
        (fun {y} ey yf=>by
          simp only [omegaMultipleTowerBand,zero_add,mul_zero,add_zero]
          exact ih y ey ((le_max_left _ _).trans_lt yf) (le_add_self.trans ((le_max_right _ _).trans yf.le)))
        ex (max_lt fx (small_shift st (epsilon_is_limit ex) U))
    | limit u lu ih=>
      rw [epsilon_range_stages_limit anchorCountCarry_diagonal hf lu,
        small_shift_absorbs st (omega0_le_of_isSuccLimit lu)]
      have alo := (omegaMultiplePower_gt_source ex (by omega : 0<k)).trans_le (scale_multiple_base_le k qp)
      let M := (isNormal_add_right (omegaMultiplePower x k*q+SuccessorTowerStack.eval 0 cs x)).comp
        (isNormal_mul_right ((epsilon_pos ex).trans
          (epsilon_lt_multipleSuccessorPower ex (by decide : 0<(2:ℕ)) 1)))
      constructor
      · intro H v vu
        exact (ih v vu x ex fx (vu.le.trans ux)).mp
          (rowOne_between hR le_rfl (alo.le.trans (le_self_add.trans le_self_add)) (M.monotone (small_shift st lu vu).le) H)
      · intro H
        have L := M.map_isSuccLimit lu
        apply rowOne_right_at_limit hR le_rfl (alo.trans_le (le_self_add.trans le_self_add))
          (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
        intro y xy yu
        obtain ⟨v,vu,yv⟩ := (M.lt_iff_exists_lt lu).mp yu
        exact rowOne_between hR le_rfl xy (yv.le.trans (M.monotone le_add_self))
          ((ih v vu x ex fx (vu.le.trans ux)).mpr (H v vu))
  have H := stages a a ea fa le_rfl
  rw [small_shift_absorbs st (omega_lt_of_epsilon ea).le,doubleOmegaScalar,doubleOmegaAnchor_mul_source] at H
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  rw [H,heldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_multiple_tower_seed
