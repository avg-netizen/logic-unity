import LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer

namespace LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
noncomputable section

theorem lambda_strict {C : Block} (s : State C) (e : IsEps s.x) (up : s.stack.base < s.x) :
    termRank (epsilonCall s e up).dst (epsilonCall s e up).dst.x < termRank s s.x := by
  have E := epsilonCall_shape s e up
  have L := canonical_lambda_drop s.stack.base_mem (s.stack.bases_le s.legal)
    (s.stack.bases_E s.legal) e up s.inside
    (s.enter.countable_base (s.enter_legal e up))
  unfold termRank
  rw [E.1,E.2]
  change scopedLength (refScope (s.x::s.stack.bases)) s.x _ < _
  omega

theorem choose_wide (p : Grid) (pre : List O) (u v : O) :
    nextRows (p++[pre++[u,v]]) =
      (choose (pre.length+2) (tEnd u) (tEnd v)).map (append (p++[pre++[u,v]])) := by
  let g := p++[pre++[u,v]]
  have R : rowAt g (p.length+1)=pre++[u,v] := by simp [g,rowAt]
  have M : (maxBase g (p.length+1)).value=tEnd u := by
    unfold maxBase
    change (baseAt g (p.length+1) (rowAt g (p.length+1)).length).value=tEnd u
    rw [R,List.length_append]
    change (baseAt g (p.length+1) (pre.length+2)).value=tEnd u
    rw [base_previous_column _ _ _ (by omega)]
    change endpoint g (p.length+1) (pre.length+1)=tEnd u
    unfold endpoint nth entryAt
    simp [g]
  unfold nextRows
  dsimp only
  change (choose (rowAt g g.length).length (maxBase g g.length).value
    (lastEnd g g.length)).map _ = _
  rw [show g.length=p.length+1 by simp [g],M,lastEnd,R]
  simp

theorem mu_principal_pos {C : Block} (s : State C) (e : IsEps s.x) (up : s.stack.base < s.x) :
    IsAddPrincipal s.enter.μ ∧ 1 < s.enter.μ := by
  have B := evalTheta (s.stack.baseE s.legal) (epsP₁₉ e) up.le s.inside
  have D := epsilon_delta_ne_zero (s.stack.baseE s.legal) e up B
  have L : ω ≤ s.enter.μ := omega_le_muOp (baseLadder (s.stack.baseE s.legal))
    (baseLadder (.inr e)) (baseΩ_zero s.x) B D
  exact ⟨⟨muOp_isPrincipal,(omega0_pos.trans_le L).ne'⟩,one_lt_omega0.trans_le L⟩

theorem nu_kappa (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (stop : ¬ continuedNu s.x s.enter.μ s.enter.cap) :
    nextRows (p++[pre++[u,s.enter.μ]]) =
      some ((p++[pre++[u,s.enter.μ]])++[[s.enter.cap]]) := by
  obtain ⟨muP,one⟩ := mu_principal_pos s e up
  rw [choose_wide,endU,tEnd_of_principal muP.1 muP.2]
  have wide : choose (pre.length+2) s.x s.enter.μ=choose 2 s.x s.enter.μ := by
    simp only [choose,show pre.length+2≠1 by omega,show (2:ℕ)≠1 by decide,if_false]
  rw [wide,after_mu_choice s e up]
  simp [one.ne',stop,append]

theorem epsilon_kappa_macro (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (stop : ¬ continuedNu s.x s.enter.μ s.enter.cap)
    (align : s.enter.refs=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1))
    (nu : NuRegularRows (p++[pre++[u,s.enter.μ]]))
    (core : (initialSegment (p++[pre++[u,s.enter.μ]])).1=0) :
    let g := (p++[pre++[u,s.enter.μ]])++[[s.enter.cap]]
    nextRows (p++[pre++[u,s.enter.μ]]) = some g ∧
    ∃ t : Stack C, t.Legal ∧ t.refs=rs g (p.length+2) 0 ∧
      scopedLength (refScope t.bases) t.base (tEnd s.enter.cap) < termRank s s.x := by
  dsimp only
  refine ⟨nu_kappa p pre u s endU e up stop,?_⟩
  have reg : NuRegularRows ((p++[pre++[u,s.enter.μ]])++[[s.enter.cap]]) := by
    intro r h
    rcases List.mem_append.1 h with h | h
    · exact nu r h
    · simp only [List.mem_singleton] at h
      subst r
      simp
  have core' : (initialSegment ((p++[pre++[u,s.enter.μ]])++[[s.enter.cap]])).1=0 := by
    cases p <;> exact core
  let y := (epsilonCall s e up).dst
  obtain ⟨yst,yval⟩ := epsilonCall_shape s e up
  have X : y.x=s.enter.cap := yval
  have D : s.enter.cap≠0 := ((epsP₁₉ e).2.bot_lt.trans_le (mu_data s e up).2.2.2.1).ne'
  have I : tEnd s.enter.cap < infOp s.enter.base := by
    have B : tEnd y.x ≤ y.x := tEnd_le (X.symm ▸ D)
    exact X ▸ (yst ▸ B.trans_lt y.inside)
  obtain ⟨t,T,R,E⟩ := actual_transfer_length (s.enter_legal e up) p (pre++[u,s.enter.μ])
    s.enter.cap (pre.length+1) (by simp [Nat.add_assoc]) (by omega) nu reg core core' align I
  refine ⟨t,T,R,?_⟩
  rw [← E,← X,← yst]
  exact ((endpoint_length_le y le_rfl (X.symm ▸ D)).1).trans_lt (lambda_strict s e up)
end
end LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
#print axioms lambda_strict
#print axioms choose_wide
#print axioms nu_kappa
#print axioms epsilon_kappa_macro
#print axioms mu_principal_pos
