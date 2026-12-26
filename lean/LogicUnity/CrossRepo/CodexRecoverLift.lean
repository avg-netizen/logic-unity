import LogicUnity.CrossRepo.CodexRecoverPower
import LogicUnity.CrossRepo.JointPinsWellorderWindowArithmetic

/-!
# Transferring a family after a common application and arbitrary powers

Equality profiles can be transferred along with the critical bounds
needed to test loops. At points outside the range of a, sample all the
unlifted words at once and use a paired input on the target side.
-/

namespace LogicUnity.CrossRepo.CodexRecoverLift

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open CodexRecoverSample CodexRecoverPower GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows (Value)

variable {T : Set Index} {a b d : Code}

def Keeps (z : Self ho) (z' : Self ho') (a d : Code) (T : Set Index) (x : O) (y : O') :=
  Preserves z z' a T x y ∧
    ∀ i ∈ T, ∀ u v, val z u v ≤ cp z d →
      run z a i x < val z u v → run z' a i y < val z' u v

/-- Upper bounds descend through a weak inverse even when the threshold
is outside the image. No assertion about lower bounds is needed here. -/
def Reads (z : Self ho) (a : Code) (x t : O) :=
  ∀ b : Option Code, ∀ u v, output z (push a b) x < val z u v →
    output z b t < val z (.comp u a) v

theorem pre_eq (z : Self ho) (a u v : Code) (x : O) :
    val z (.comp u a) v ≤ x ↔ val z u v ≤ atPoint z a x := by
  rw [val_le,point_comp,val_le]

theorem pre_lt (z : Self ho) (a u v : Code) (x : O) :
    x < val z (.comp u a) v ↔ atPoint z a x < val z u v :=
  not_le.symm.trans ((not_congr (pre_eq _ _ _ _ _)).trans not_le)

theorem read_seed (z : Self ho) (a : Code) (x : O) :
    Seed (word z a) x (Reads z a x) := by
  letI : _root_.Countable Code := words_countable
  apply (Seed.all_iff _ (fun b t => ∀ u v, output z (push a b) x < val z u v →
    output z b t < val z (.comp u a) v)).mpr
  intro b
  apply (Seed.all_iff _ (fun u t => ∀ v, output z (push a b) x < val z u v →
    output z b t < val z (.comp u a) v)).mpr
  intro u
  apply (Seed.all_iff _ (fun v t => output z (push a b) x < val z u v →
    output z b t < val z (.comp u a) v)).mpr
  intro v
  apply (Seed.imp_fixed _ _).mpr
  intro l
  apply ((push_value z a x b).lt (word z a)
    (Value.constant (word z a) x (val z (.comp u a) v))).mp
  exact l.trans_le ((pre_eq z a u v _).mp le_rfl)

theorem read_sample (z : Self ho) (a : Code) {x d : O} (l : x < atPoint z a d) :
    ∃ t < d, Sample z a x t ∧ Reads z a x t :=
  ((seed_below (word z a) l).both _ ((sampled z a x).both _ (read_seed z a x))).witness _

theorem le_out (z : Self ho) {x : O} (h : x ∉ Set.range (atPoint z a)) :
    cp z a ≤ x :=
  le_of_not_gt fun l => h ⟨x,(Alg).crit_fix (word z a) x l⟩

theorem output_le (z : Self ho) (w : Option Code) (x : O) : x ≤ output z w x := by
  cases w with
  | none => exact le_rfl
  | some w => exact (point_mono z w).le_apply

theorem run_le (z : Self ho) (a : Code) (i : Index) (x : O) : x ≤ run z a i x :=
  (output_le _ _ _).trans ((point_mono z a).iterate i.1).le_apply

theorem join_bound (z : Self ho) (u v : Code) (x y : O) :
    join z x y < val z u v ↔ x < val z u v ∧ y < val z u v := by
  simp only [← not_le,val_le,join_act]
  simp only [not_le,join_fixed]

def after (a : Code) : ℕ → Code → Code
  | 0,u => u
  | m+1,u => after a m (.comp u a)

theorem after_le (z : Self ho) (a : Code) (m : ℕ) (u v : Code) (x : O) :
    val z (after a m u) v ≤ x ↔ val z u v ≤ (atPoint z a)^[m] x := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [after,ih,pre_eq,iterate_succ_apply']

theorem after_lt (z : Self ho) (a : Code) (m : ℕ) (u v : Code) (x : O) :
    (atPoint z a)^[m] x < val z u v ↔ x < val z (after a m u) v :=
  not_le.symm.trans ((not_congr (after_le _ _ _ _ _ _).symm).trans not_le)

theorem inside_keep (z : Self ho) (z' : Self ho') {t : O} {s : O'}
    (copy : Keeps z z' a d T t s) :
    Keeps z z' a (.app a d) (lift a '' T) (atPoint z a t) (atPoint z' a s) := by
  refine ⟨lift_inside z z' copy.1,?_⟩
  rintro _ ⟨i,hi,rfl⟩ u v l
  rw [cp_app] at l
  rw [run_inside,run_inside,← pre_lt,← pre_lt]
  exact copy.2 i hi _ _ ((pre_eq _ _ _ _ _).mpr l)

theorem outside_keep (z : Self ho) (z' : Self ho') {x t : O}
    (h : x ∉ Set.range (atPoint z a)) (sample : Sample z a x t) (read : Reads z a x t)
    (allowed : ∀ i ∈ T, Allowed z a i) {s : O'} (copy : Keeps z z' a d (base '' T) t s) :
    Keeps z z' a (.app a d) (lift a '' T) x (outside z' a s) := by
  refine ⟨lift_outside z z' h sample allowed copy.1,?_⟩
  rintro _ ⟨i,hi,rfl⟩ u v l
  rw [cp_app] at l
  have pass : Allowed z' a i := fun b e => le_of_not_gt fun k =>
    (allowed _ hi b e).not_gt ((cp_less z z' b a).mpr k)
  change (atPoint z a)^[i.1] (output z (push a i.2) x) < val z u v →
    (atPoint z' a)^[i.1] (output z' (push a i.2) (outside z' a s)) < val z' u v
  rw [after_lt,after_lt,outside_eval z' a s i pass]
  intro r
  unfold outside
  rw [join_bound,← pre_lt]
  refine ⟨?_,copy.2 (base i) (Set.mem_image_of_mem _ hi) _ _ ?_ (read _ _ _ r)⟩
  · exact lt_of_not_ge fun k =>
      ((le_out z h).trans_lt ((output_le z _ _).trans_lt r)).not_ge
        ((val_le_named z z' _ _ _).mpr k)
  · rw [pre_eq,after_le]
    exact l.trans ((point_mono z a).iterate i.1).le_apply

#print axioms read_sample
#print axioms inside_keep
#print axioms outside_keep
end LogicUnity.CrossRepo.CodexRecoverLift
