import LogicUnity.CrossRepo.RealizeDirectVisible
import LogicUnity.CrossRepo.RealizeLimitPowers

/-!
# The first infinite critical level on a self-application chain

The common class of the critical levels of the successive transition
maps is exactly the cut to the finite residual quotient. In particular
the transition maps determine one nonunit invisible at every modulus.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series
variable (C : Series)


structure Diagonal where
  indices : ℕ → ℕ
  crit : ∀ i, At (C.f i) (indices i)
  step : ∀ i, C.f (i+1) = app (C.f i) (C.f i)

namespace Diagonal
variable {C} (D : C.Diagonal)

theorem moves (i : ℕ) : image (C.reg i) (D.indices i) = D.indices (i+1) := by
  apply At.unique (x:=C.f (i+1)) _ (D.crit (i+1))
  rw [D.step]
  exact fun n => ((D.crit i).app_top _ n).trans (image_spec _ _ _).symm

theorem growing : StrictMono D.indices := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [←D.moves,←Nat.succ_le_iff,image_spec]
  exact Nat.le_of_lt_succ (width_lt _ (fun e => Nat.not_succ_le_self _ ((D.crit i _).mp e)))

noncomputable def firstInfinite := C.atLevel 0 (D.indices 0)

theorem one_level (i : ℕ) : C.atLevel i (D.indices i) = D.firstInfinite := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←D.moves,←ih]
    exact compatible C.steps i _

def root (C : Series) := C.put 0 (C.f 0)

include D

theorem one_point (i : ℕ) : C.put i (C.f i) = root C := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [D.step,←ih]
    exact C.consistent i _

theorem carries (s i : ℕ) : app (forward C.f s i) (C.f s) = C.f (s+i) := by
  induction i with
  | zero => rw [forward,top_app,add_zero]
  | succ i ih => rw [forward,comp_app,ih,←Nat.add_assoc,←D.step]

theorem powers (s i : ℕ) : forward C.f s i = power (C.f s) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [forward,←D.carries s i,square,ih,power_succ]

theorem limit (i : ℕ) : infinity C.f i = edge (D.indices i) := by
  have t := all_forward C.f i
  rw [show forward C.f i = power (C.f i) from funext (D.powers i)] at t
  exact tendsto_nhds_unique t (D.crit i).converges

theorem at_stage (i : ℕ) (x : Point) :
    C.completion (C.put i x) = app (edge (D.indices i)) x := by
  rw [completion_put,D.limit]

theorem kernel (p q : C.Space) :
    C.completion p = C.completion q ↔ C.cut D.firstInfinite p = C.cut D.firstInfinite q := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  rw [D.at_stage,D.at_stage,←D.one_level i,cut_test,edge_test]

theorem before (k : C.Levels) : (Set.Iio k).Finite ↔ k < D.firstInfinite := by
  rw [←C.visible,ne_eq,D.kernel,cut_unit,cut,C.compare_labels,not_le]

theorem first (k : C.Levels) : (Set.Iio k).Infinite ↔ D.firstInfinite ≤ k := by
  rw [Set.Infinite,D.before,not_lt]

theorem lost : root C ≠ C.unit ∧
    ∀ g : C.Space → ℕ, Lawful g → (Set.range g).Finite → g (root C) = g C.unit := by
  refine ⟨fun e => (D.crit 0).ne ((C.put_unit _ _).mp e), (C.finite_kernel _ _).mp ?_⟩
  rw [D.kernel,←D.one_level 0,root,←C.put_top 0,cut_test]
  exact (D.crit 0 _).mpr le_rfl

theorem failed : ¬ C.ResiduallyFinite := by
  rw [←finite_levels_iff]
  exact fun h => (D.first _).mpr le_rfl (h _)

theorem inherited (x : Point) :
    x ∈ Set.range C.completion ↔ ∃ k, app (edge k) x = x := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨i,y,rfl⟩ := C.covered p
    rw [D.at_stage]
    exact ⟨D.indices i,by rw [←comp_app,edge_comp,min_self]⟩
  · rintro ⟨k,e⟩
    refine ⟨C.put k x,?_⟩
    rw [D.at_stage,←e,←comp_app,edge_comp,min_eq_right (show k ≤ D.indices k from D.growing.id_le k)]

end Diagonal

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.powers
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.limit
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.kernel
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.before
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.lost
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.failed
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.inherited
