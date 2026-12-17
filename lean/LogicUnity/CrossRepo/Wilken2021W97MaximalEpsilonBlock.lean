import LogicUnity.CrossRepo.Wilken2021W96SmallMuGridTermination
import LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization

namespace LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (ceiling)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
noncomputable section

private theorem no_upsilon_between {C : Block} {x : O}
    (lo : C.floor < x) (hi : x < infOp C.floor) : x ∉ range upsilon := by
  rintro ⟨i,rfl⟩
  have A := upsilon_strictMono.lt_iff_lt.1 ((le_max_left _ _).trans_lt lo)
  have B := upsilon_strictMono.lt_iff_lt.1 (hi.trans_eq (upsilon_add_one _).symm)
  exact A.not_ge (Order.lt_add_one_iff.1 B)

def continuedNu (a μ lam : O) : Prop := a < μ ∧ IsEps μ ∧ μ=lam

theorem mu_data {C : Block} (s : State C) (e : IsEps s.x) (up : s.stack.base < s.x) :
    let μ := s.enter.μ
    let lam := s.enter.cap
    segmentMu s.x=μ ∧ segmentLambda s.x=lam ∧
      μ < infOp C.floor ∧ s.x ≤ lam ∧ (s.x < μ → IsEps μ → μ ≤ lam) := by
  let a := s.x
  let P := s.enter
  have ok := s.enter_legal e up
  have pu : P≠.unit := by simp [P,State.enter]
  have a1 := one_lt_of_eps e
  have af := (Stack.floor_le s.legal).trans_lt up
  have ai := s.inside.trans_eq (s.stack.shared_inf s.legal)
  have nr := no_upsilon_between af ai
  have L : segmentLambda a=P.cap := by
    rw [stack_cap ok,ceiling]
    change segmentLambda a = if a=1 then infOp 1 else globalLambda a
    rw [if_neg a1.ne',globalLambda_nonroot (fun ⟨i,h⟩ => nr ⟨i,h.symm⟩)]
  let S := baseLadder (s.stack.baseE s.legal)
  let A := baseLadder (.inr e)
  have T := evalTheta (s.stack.baseE s.legal) (epsP₁₉ e) up.le s.inside
  have d := epsilon_delta_ne_zero (s.stack.baseE s.legal) e up T
  have lt := (lemma_3_7_bounds S A (baseΩ_zero a) T d).2
  have Q := lemma_3_14c S A (baseΩ_zero a) T d
  have U : P.μ < infOp C.floor := lt.trans_eq (P.shared_inf ok)
  have Ha : a ≤ P.cap := by
    by_cases small : P.μ < a
    · exact (Q.1 small).1
    · let m : a ≤ P.μ := le_of_not_gt small
      exact (Q.2 m a e).1 m
  exact ⟨(stack_interior_mu ok pu).symm,L,U,Ha,fun up e => (Q.2 up.le P.μ e).1 le_rfl⟩

theorem after_mu_choice {C : Block} (s : State C) (e : IsEps s.x) (up : s.stack.base < s.x) :
    let a := s.x
    let μ := s.enter.μ
    let lam := s.enter.cap
    choose 2 a μ =
      if μ=1 then none
      else if continuedNu a μ lam then some (.nu (segmentMu μ)) else some (.kappa lam) := by
  let a := s.x
  let P := s.enter
  let μ := P.μ
  let la := P.cap
  obtain ⟨mu,lam,hi,_,b⟩ := mu_data s e up
  have nr : ¬(a < μ ∧ μ ∈ range upsilon) := by
    rintro ⟨h,ex⟩
    exact (no_upsilon_between ((Stack.floor_le s.legal).trans_lt (up.trans h)) hi) ex
  change choose 2 a μ = if μ=1 then none else if continuedNu a μ la then _ else _
  unfold choose
  rw [if_neg nr,if_neg (by decide : (2:ℕ)≠1)]
  by_cases one : μ=1
  · rw [if_pos one,if_pos one]
  rw [if_neg one,if_neg one]
  by_cases cont : a < μ ∧ IsEps μ
  · have B := b cont.1 cont.2
    rw [if_pos cont,mu,lam]
    by_cases eq : μ=la
    · rw [if_neg (show ¬(μ=μ ∧ μ<la) from fun h => eq.not_lt h.2),
        if_pos (show continuedNu a μ la from ⟨cont.1,cont.2,eq⟩)]
    · have lt := B.lt_of_ne eq
      rw [if_pos ⟨rfl,lt⟩,if_neg (fun h => eq h.2.2)]
  · rw [if_neg cont,mu,lam,if_neg (lt_irrefl _),if_neg (fun h => cont ⟨h.1,h.2.1⟩)]

theorem compressed_target {C : Block} (s : State C) (e : IsEps s.x) (up : s.stack.base < s.x) :
    let t := (epsilonCall s e up).dst
    t.x=s.enter.cap ∧ t.stack=s.enter ∧ Smaller t s ∧
      (continuedNu s.x s.enter.μ s.enter.cap → t.x=s.enter.μ) := by
  have eS := epsilonCall_shape s e up
  exact ⟨eS.2,eS.1,(epsilonCall s e up).smaller,fun h => eS.2.trans h.2.2.symm⟩

/-- A consecutive literal ν continuation chooses the entered state with
input μ. The relation does not assume a bound on the number of references. -/
def Continuing {C : Block} (t s : State C) : Prop :=
  ∃ e : IsEps s.x, ∃ up : s.stack.base < s.x,
    continuedNu s.x s.enter.μ s.enter.cap ∧ t=(epsilonCall s e up).dst

theorem continuing_wf {C : Block} : WellFounded (@Continuing C) := by
  apply Subrelation.wf _ wfCalls
  rintro t s ⟨e,up,_,rfl⟩
  exact (epsilonCall s e up).smaller

end
end LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
#print axioms mu_data
#print axioms after_mu_choice
#print axioms compressed_target
#print axioms continuing_wf
