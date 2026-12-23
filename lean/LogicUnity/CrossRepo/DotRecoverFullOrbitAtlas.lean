import LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff
import LogicUnity.CrossRepo.DotRecoverFullMixedResidue
import Mathlib.Data.Fintype.Pi
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullActualOrbitIff DotRecoverFullFiniteRoundupCore DotRecoverFullOrbitInvariant DotRecoverFullOrbitAgeIff
open DotRecoverFullMixedTable DotRecoverFullMixedResidue
open scoped Classical
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "O" => Set.Iio o

abbrev Letters (n : ℕ) := Fin (2^n)
abbrev Signature (n : ℕ) := (Letters n → Bool) × (Letters n → Letters n → Bool)

def rep (n : ℕ) : Option Code → ℕ
  | none => 2^n
  | some w => codeRep n w
theorem rep_range (n : ℕ) (w : Option Code) : 0<rep n w∧rep n w≤2^n := by
  cases w with
  | none => exact ⟨Nat.two_pow_pos n,le_rfl⟩
  | some a => exact codeRep_range n a
def letterOf (n : ℕ) (w : Option Code) : Letters n :=
  ⟨rep n w-1,by have H:=rep_range n w;omega⟩
theorem letterOf_eq (n : ℕ) (w : Option Code) : (letterOf n w).val+1=rep n w := by
  have H := (rep_range n w).1
  change rep n w-1+1=_
  omega

noncomputable def output (n : ℕ) (a : Letters n) (x : O) : O := (Alg).act (num Alg z (a.val+1)) x

/-- One finite Boolean type: which numeral outputs are live
below the critical cap, and how all live outputs compare.
There are only finitely many possible signatures at each n. -/
noncomputable def sig (n : ℕ) (x : O) : Signature n :=
  (fun a=>decide (output z n a x<γ n),
    fun a b=>decide (output z n a x<output z n b x ∧ output z n a x<γ n ∧ output z n b x<γ n))
noncomputable def Atlas (n : ℕ) : Set (Signature n) := Set.range (sig z n)

theorem match_core (n : ℕ) (w : Option Code) (x : O) :
    (actualCore z).act w x<γ n∨output z n (letterOf n w) x<γ n →
      (actualCore z).act w x=output z n (letterOf n w) x := by
  unfold output
  rw [letterOf_eq]
  cases w with
  | none =>
    change x<γ n∨(Alg).act (num Alg z (2^n)) x<γ n → _
    intro H
    have L : x<γ n := H.elim id (fun H=>((Alg).act_strictMono _).le_apply.trans_lt H)
    exact ((Alg).crit_fix _ _ L).symm
  | some w =>
    change (Alg).act (RealizeQiSource.eval Cmp z w) x<γ n∨(Alg).act (num Alg z (codeRep n w)) x<γ n → _
    intro H
    rcases H with H|H
    · exact mixed_action (universeLaws ho) z n H w x (Or.inl le_rfl)
    · exact mixed_action (universeLaws ho) z n H w x (Or.inr le_rfl)

/-- The high numeral fixes exactly the points strictly below
its own critical. Beyond the critical, cofinality rules out
any fixed point. -/
theorem fixed_iff (g : Self ho) (x : O) :
    (Alg).act g x=x↔x<(Alg).crit g := by
  constructor
  · intro F
    by_contra! N
    have H (k : ℕ) : kappa Alg g k≤x := by
      induction k with
      | zero => exact N
      | succ k IH => rw [kappa]; exact ((Alg).act_strictMono g).monotone IH |>.trans_eq F
    obtain ⟨k,L⟩:=orbit_cofinal g x
    exact L.not_ge (H k)
  · exact (Alg).crit_fix g x

def pureLetter (n : ℕ) (a : Letters n) : Option Code :=
  some (RealizeQiComparison.pure (shiftWord a.val))
def topCode (n : ℕ) : Option Code :=
  some (RealizeQiComparison.pure (shiftWord (2^n-1)))

theorem letter_action (n : ℕ) (a : Letters n) (x : O) :
    (actualCore z).act (pureLetter n a) x=output z n a x := by
  change (Alg).act (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (shiftWord a.val))) x=(Alg).act (num Alg z (a.val+1)) x
  rw [RealizeQiUniversality.eval_pure (C:=Cmp) (j:=z)]
  rfl
theorem top_fixed (n : ℕ) (x : O) :
    (actualCore z).act (topCode n) x=x↔x<γ n := by
  change (Alg).act (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (shiftWord (2^n-1)))) x=x↔_
  rw [RealizeQiUniversality.eval_pure (C:=Cmp) (j:=z)]
  exact fixed_iff (num Alg z (2^n)) x

theorem sigBelow {n : ℕ} {x : O} {x' : Set.Iio o'} {z' : Self ho'}
    (H : sig z n x=sig z' n x') (a : Letters n) :
    output z n a x<γ n↔output z' n a x'<gamma (universeAlgebra ho') z' n := by
  have E := congrFun (congrArg Prod.fst H) a
  change decide (_<_) = decide (_<_) at E
  exact decide_eq_decide.mp E
theorem sigCompare {n : ℕ} {x : O} {x' : Set.Iio o'} {z' : Self ho'}
    (H : sig z n x=sig z' n x') (a b : Letters n)
    (A : output z n a x<γ n) (B : output z n b x<γ n) :
    output z n a x<output z n b x↔output z' n a x'<output z' n b x' := by
  have E := congrFun (congrFun (congrArg Prod.snd H) a) b
  change decide (_<_ ∧ _<_ ∧ _<_) = decide (_<_ ∧ _<_ ∧ _<_) at E
  have A' := (sigBelow z H a).mp A
  have B' := (sigBelow z H b).mp B
  simpa only [A,B,A',B',and_true] using decide_eq_decide.mp E

/-- Any finite signed graph age inclusion preserves the full
finite clipped table atlas. The named ceiling is detected
by the top numeral's self-loop, not a literal label. -/
theorem atlas_of_age (z' : Self ho')
    (H : GraphAgeTransfer (actualCore z).act (actualCore z').act) (n : ℕ) :
    Atlas z n⊆Atlas z' n := by
  classical
  rintro _ ⟨x,rfl⟩
  let W : List (Option Code) := topCode n :: (Finset.univ.toList.map (pureLetter n))
  let t : Option (Letters n) → O := fun i=>match i with
    | none => x
    | some a => output z n a x
  obtain ⟨u,P,G⟩:=H (Option (Letters n)) W t
  let y := u none
  have Y (a : Letters n) : output z' n a y=u (some a) := by
    rw [←letter_action z']
    exact (G (pureLetter n a) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,by simp,rfl⟩)) none (some a)).mp
      (letter_action z n a x)
  have B (a : Letters n) : output z n a x<γ n↔output z' n a y<gamma (universeAlgebra ho') z' n := by
    rw [←top_fixed z,←top_fixed z',Y]
    exact G (topCode n) (by simp [W]) (some a) (some a)
  have A (a b : Letters n) : output z n a x<output z n b x↔output z' n a y<output z' n b y := by
    rw [Y,Y]
    exact P (some a) (some b)
  refine ⟨y,?_⟩
  apply Prod.ext
  · funext a
    exact decide_eq_decide.mpr (B a).symm
  · funext a b
    exact decide_eq_decide.mpr (and_congr (A a b).symm (and_congr (B a).symm (B b).symm))

/-- Conversely, choose just one cap beyond the finite list of
relevant source outputs. Its clipped type carries the whole
finite free-point order profile across ranks. -/
theorem orbit_of_atlas (z' : Self ho') (H : ∀ n,Atlas z n⊆Atlas z' n) :
    OrbitAgreement (actualCore z) (actualCore z') := by
  classical
  intro x V
  let W : Finset (Option Code) := (V.map Prod.fst++V.map Prod.snd).toFinset
  choose k L using fun a : Option Code=>chart_cofinal z ((actualCore z).act a x)
  let n := W.sup k
  have B (a : Option Code) (A : a∈W) : (actualCore z).act a x<γ n :=
    (L a).trans_le ((RealizeAbstractTables.strict Alg z).monotone (Finset.le_sup (f:=k) A))
  obtain ⟨y,Y⟩:=H n (Set.mem_range_self x)
  have E (a : Option Code) (A : a∈W) : (actualCore z).act a x=output z n (letterOf n a) x :=
    match_core z n a x (Or.inl (B a A))
  have F (a : Option Code) (A : a∈W) : output z n (letterOf n a) x<γ n := (E a A).symm.trans_lt (B a A)
  have R (a : Option Code) (A : a∈W) : (actualCore z').act a y=output z' n (letterOf n a) y :=
    match_core z' n a y (Or.inr ((sigBelow z Y.symm _).mp (F a A)))
  have Compare (a b : Option Code) (A : a∈W) (B : b∈W) :
      (actualCore z).act a x<(actualCore z).act b x↔(actualCore z').act a y<(actualCore z').act b y := by
    rw [E a A,E b B,R a A,R b B]
    exact sigCompare z Y.symm _ _ (F a A) (F b B)
  refine ⟨y,?_⟩
  intro p P
  have A : p.1∈W := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem P))
  have B : p.2∈W := List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem P))
  exact ⟨not_lt.symm.trans ((not_congr (Compare p.2 p.1 B A)).trans not_lt),Compare p.1 p.2 A B⟩

/-- Full RECOVER is equivalent to inclusion of a sequence of
FINITE table type sets. The finite type set may still depend
on the mover; this is the exact remaining realization question. -/
theorem atlas_iff (z' : Self ho') :
    GraphAgeTransfer (actualCore z).act (actualCore z').act↔∀ n,Atlas z n⊆Atlas z' n :=
  ⟨fun H n=>atlas_of_age z z' H n,fun H=>(actual_orbit_iff z z').mpr (orbit_of_atlas z z' H)⟩

#print axioms match_core
#print axioms atlas_of_age
#print axioms orbit_of_atlas
#print axioms atlas_iff
end LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
