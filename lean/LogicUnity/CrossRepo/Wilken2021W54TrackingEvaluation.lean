import LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
import LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth
import LogicUnity.CrossRepo.Wilken2021W37FullLocalNu

namespace LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth (Stack State kappaDepth global)
open LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth (local_lambda_value epsilonOmega_kappaDepth)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_principal)

noncomputable section

structure Operators where
  kappa : List O → O → O
  nu : List O → O → O

def evalArgument (ops : Operators) (r : Grid) (i j : ℕ) (a : O) : O :=
  if j=1 then ops.kappa (ers r i j) a else ops.nu (ers r i j) a

def indexValue (ops : Operators) (r : Grid) (i j : ℕ) : O :=
  evalArgument ops r i j (nth r i j)

def tailValue (ops : Operators) (r : Grid) (i j : ℕ) : O :=
  evalArgument ops r i j (endpoint r i j)

def virtualTailValue (r : Grid) (i : ℕ) : O := (unit r i).value

def unitTailValue (ops : Operators) (r : Grid) (i : ℕ) : O :=
  let u := unit r i
  if u.address.2=0 then virtualTailValue r i
  else tailValue ops r u.address.1 u.address.2

/-- Def. 3.76: crossing a row adds its evaluated κ index;
within a row only the left ordinal difference is added. -/
def valueAt (ops : Operators) (r : Grid) (i j : ℕ) : O :=
  match i,j with
  | 0,_ | _,0 => 0
  | i+1,1 => valueAt ops r i (rowAt r i).length + indexValue ops r (i+1) 1
  | i+1,j+2 => valueAt ops r (i+1) (j+1) +
      (indexValue ops r (i+1) (j+2) - tailValue ops r (i+1) (j+1))
termination_by (i,j)
decreasing_by all_goals simp_wf; omega

def value (ops : Operators) (r : Grid) : O := valueAt ops r r.length (rowAt r r.length).length

def stackOf (s : List O) : Stack := s.foldl Stack.push Stack.unit

def CoreKappaScope (s : List O) (a : O) : Prop :=
  (stackOf s).Legal ∧ a≤(stackOf s).cap ∧ a < infOp (stackOf s).base

def corePair (s : List O) (a : O) : O × O :=
  if h : CoreKappaScope s a then kappaDepth ⟨stackOf s,a,h.1,h.2.1,h.2.2⟩
  else (0,0)

def CoreNuScope (s : List O) (a : O) : Prop :=
  s≠[] ∧ (stackOf s).Legal ∧ a≤(stackOf s).μ

def coreOps : Operators where
  kappa s a := (corePair s a).1
  nu s a := if CoreNuScope s a then
      fullNu s (stackOf s).base (fun x => (corePair s x).1) (fun x => (corePair s x).2) a
    else 0

private abbrev E : O := ε_ ω
private theorem E1 : (1:O) < E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Ei : E < infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl
private theorem Eend : tEnd E = E :=
  tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'

private theorem stackE_legal : (stackOf [E]).Legal := by
  exact ⟨trivial,omega0_opow_epsilon _,E1,Ei,Ei.le,Ei.le⟩

private theorem capE : (stackOf [E]).cap=E+1 := by
  change lambdaOp (baseΩ 1) (baseΩ E) E=_
  rw [baseΩ_one]
  exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega

private theorem lambdaScope : CoreKappaScope [E] (E+1) := by
  have inf := Stack.shared_inf stackE_legal
  have p : IsEps (infOp (1:O)) := opow_infOp (.inl rfl)
  have plus : (E+1) < infOp 1 := principal_of_eps p Ei (lt_infOp (.inl rfl))
  exact ⟨stackE_legal,by rw [capE],plus.trans_eq inf.symm⟩

private theorem omegaScope : CoreNuScope [E] ω := by
  refine ⟨by simp,stackE_legal,?_⟩
  change ω ≤ muBase 1 E
  rw [LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl]

theorem corrected_evaluated_arguments :
    indexValue coreOps correctedSample 1 1 = E ∧
    tailValue coreOps correctedSample 1 1 = E ∧
    indexValue coreOps correctedSample 1 2=E*ω ∧
    indexValue coreOps correctedSample 2 1=E+1 := by
  have kScope : CoreKappaScope [] E := ⟨trivial,Ei.le,Ei⟩
  have first : coreOps.kappa [] E=E := by
    change (corePair [] E).1=_
    rw [corePair,dif_pos kScope]
    change (global E Ei).1=_
    rw [epsilonOmega_kappaDepth]
  have mid : coreOps.nu [E] ω=E*ω := by
    change (if CoreNuScope [E] ω then _ else 0)=_
    rw [if_pos omegaScope,fullNu_principal _ _ _ _ ⟨isPrincipal_add_omega0,omega0_ne_zero⟩ one_lt_omega0]
    exact LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.nu_band_top ω le_rfl
  have fin : coreOps.kappa [E] (E+1)=E+1 := by
    change (corePair [E] (E+1)).1=_
    rw [corePair,dif_pos lambdaScope]
    rw [local_lambda_value _ rfl rfl]
  have ⟨r1,r2,r3⟩ := corrected_ref_triplet
  constructor
  · rw [indexValue,evalArgument,if_pos (rfl : (1:ℕ)=1),r1]
    exact first
  constructor
  · unfold tailValue evalArgument
    rw [if_pos rfl,r1]
    change coreOps.kappa [] (tEnd E)=_
    rwa [Eend]
  constructor
  · rw [indexValue,evalArgument,if_neg (by decide : (2:ℕ)≠1),r2]
    exact mid
  · rw [indexValue,evalArgument,if_pos (rfl : (1:ℕ)=1),r3]
    exact fin

theorem corrected_chain_value : value coreOps correctedSample=E*(ω+1)+1 := by
  have ⟨head,tail,mid,last⟩ := corrected_evaluated_arguments
  change valueAt coreOps correctedSample 2 1=_
  rw [valueAt]
  change valueAt coreOps correctedSample 1 2 + indexValue coreOps correctedSample 2 1=_
  rw [valueAt]
  change (valueAt coreOps correctedSample 1 1 +
      (indexValue coreOps correctedSample 1 2-tailValue coreOps correctedSample 1 1))+
      indexValue coreOps correctedSample 2 1=_
  rw [valueAt]
  rw [valueAt]
  change (0+indexValue coreOps correctedSample 1 1+_)+_=_
  rw [zero_add,head,tail,mid,last]
  have h : E ≤ E*ω := le_mul_of_one_le_right bot_le one_lt_omega0.le
  rw [Ordinal.add_sub_cancel_of_le h,mul_add,mul_one,add_assoc]

theorem corrected_value_is_tracking :
    Tracking correctedFinal ∧ value coreOps correctedFinal.rows=E*(ω+1)+1 :=
  ⟨corrected_is_tracking,corrected_chain_value⟩

end
end LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation

open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
#print axioms corrected_evaluated_arguments
#print axioms corrected_chain_value
#print axioms corrected_value_is_tracking
