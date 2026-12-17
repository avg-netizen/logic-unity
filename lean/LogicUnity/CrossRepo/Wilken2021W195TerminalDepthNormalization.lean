import LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
namespace LogicUnity.CrossRepo.Wilken2021W195TerminalDepthNormalization
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor (public_kappa_terminal)
noncomputable section
theorem local_depth_terminal {C : Block} (s : State C) (N : s.x≠0) :
    (localCountableFix s).2=(localCountableFix (s.cut (tEnd s.x) (tEnd_le N))).2 := by
  induction s using wfCalls.induction with
  | h s ih =>
    by_cases P : IsAddPrincipal s.x
    · have e := tEnd_of_principal P.1 P.2
      have Q : s.cut (tEnd s.x) (tEnd_le N)=s := by cases s; simp [State.cut] at *; congr
      rw [Q]
    · let K := chosenCut s N P
      let D := s.cut K.d K.dle
      let G := s.cut K.g K.gle
      have ed : tEnd D.x=tEnd s.x := (tEnd_add K.g K.dpos.ne').symm.trans (congrArg tEnd K.sum_eq)
      have Q : D.cut (tEnd D.x) (tEnd_le K.dpos.ne')=s.cut (tEnd s.x) (tEnd_le N) := by
        simp only [D,State.cut] at *
        congr
      have sm : Smaller D s := Prod.Lex.left _ _ K.d_smaller
      have hd := ih D sm K.dpos.ne'
      have U := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s N P
      change localCountableFix s=((localCountableFix G).total+(localCountableFix D).1,(localCountableFix D).2) at U
      exact (congrArg Prod.snd U).trans (hd.trans (congrArg (fun s => (localCountableFix s).2) Q))

private theorem same_virtual_state {C D : Block} (cd : C=D) (s : State C) (t : State D)
    (su : s.stack=.unit) (tu : t.stack=.unit) (X : s.x=t.x) :
    localCountableFix s=localCountableFix t := by
  subst D
  rcases s with ⟨r,x,L,B,I⟩
  rcases t with ⟨r',x',L',B',I'⟩
  change r=.unit at su
  change r'=.unit at tu
  change x=x' at X
  subst r
  subst r'
  subst x'
  rfl

theorem virtual_principal_depth_global {C : Block} (s : State C) (U : s.stack=.unit)
    (P : IsAddPrincipal s.x) (ct : s.x < ω₁) :
    (localCountableFix s).2=(globalFix s.x ct).2 := by
  by_cases W : C.floor ≤ s.x
  · have lo : upsilon (C.limit+(C.width:O)) ≤ s.x := le_max_left _ _ |>.trans W
    have hi := s.inside.trans_eq ((s.stack.shared_inf s.legal).trans (upsilon_add_one _).symm)
    have seg : upsilonSeg s.x=(C.limit,C.width) := upsilonSeg_unique C.valid lo hi
    have H : C=blockOf s.x ct := by
      rcases C with ⟨l,n,v,bc⟩
      simp [blockOf,seg]
    rw [globalFix_unfold ct P.2]
    exact congrArg Prod.snd (same_virtual_state H s (rootState s.x ct) U rfl rfl)
  · have W' : s.x < C.floor := lt_of_not_ge W
    have L : s.x < s.stack.base := by rw [U]; exact W'
    by_cases one : s.x=1
    · have h1 : ((1:ℕ):O)<ω₁ := (natCast_lt_omega0 1).trans omega0_lt_omega_one
      have k : globalFix s.x ct=globalFix ((1:ℕ):O) h1 := by congr; simpa using one
      rw [k,global_nat,localCountableFix,localFix_unfold,repairedBody,body]
      have p1 : IsAddPrincipal (1:O) := one ▸ P
      simp [selectPlan,one,p1,show (1:O)≠0 from one_ne_zero]
    · have ns : ¬ (s.x=1 ∨ s.x=s.stack.base) := not_or_intro one L.ne
      unfold localCountableFix
      rw [localFix_unfold,repairedBody,body]
      simp [selectPlan,P.2,P,ns,L,W]

theorem public_depth_terminal {r : List O} {x : O} (H : ValidKappa r x) (N : x≠0) :
    (trackingPair r x).2=(trackingPair r (tEnd x)).2 := by
  rcases H with ⟨rfl,ct⟩ | ⟨S,n,⟨cap,inside⟩ | ⟨closed,U⟩⟩
  · let s := rootState x ct
    have E : tEnd x < ω₁ := (tEnd_le N).trans_lt ct
    rw [trackingPair,if_pos rfl,dif_pos ct,globalFix_unfold ct N]
    change (localCountableFix s).2=(trackingPair [] (tEnd x)).2
    have R := local_depth_terminal s N
    rw [R]
    rw [trackingPair,if_pos rfl,dif_pos E]
    exact virtual_principal_depth_global (s.cut (tEnd x) (tEnd_le N)) rfl (tEnd_spec N) E
  · let s : State S.block := ⟨S.stack,x,S.legal,cap,inside⟩
    have A : s.stack.fullRefs=r := S.refs
    have E := tracking_pair_from_state s (A.symm ▸ n)
    have E' := tracking_pair_from_state (s.cut (tEnd x) (tEnd_le N)) (A.symm ▸ n)
    change trackingPair s.stack.fullRefs x=localCountableFix s at E
    change trackingPair s.stack.fullRefs (tEnd x)=localCountableFix (s.cut (tEnd x) (tEnd_le N)) at E'
    rw [A] at E E'
    rw [E,local_depth_terminal s N,← E']
  · have P := epsP₁₉ (closed.symm ▸ opow_infOp (S.stack.baseE S.legal))
    rw [tEnd_of_principal P.1 P.2]

theorem public_pair_terminal {r : List O} {x : O} (H : ValidKappa r x) (N : x≠0) :
    (tEnd (trackingPair r x).1,(trackingPair r x).2)=trackingPair r (tEnd x) :=
  Prod.ext (public_kappa_terminal H N) (public_depth_terminal H N)

#print axioms local_depth_terminal
#print axioms virtual_principal_depth_global
#print axioms public_depth_terminal
#print axioms public_pair_terminal
end
end LogicUnity.CrossRepo.Wilken2021W195TerminalDepthNormalization
