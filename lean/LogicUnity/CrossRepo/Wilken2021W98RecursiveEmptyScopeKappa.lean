import LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
import LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment

namespace LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O floorBase_le)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (Operators)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (kappaPrincipal localKappaPrincipal nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu)
noncomputable section

def first {C : Block} (s : State C) (k : O) : O :=
  if s.stack.fullRefs=[] ∧ IsAddPrincipal s.x then paperGlobalPrincipal s.x else k

/-- Patch at the recursive body, not just at the final principal output:
sums, quotient-log calls and λ calls can therefore see corrected values
at nested empty-reference operands. -/
def repairedBody {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (f : (t : State C) → Smaller t s → Pair) : Pair :=
  let p := body below s f
  (first s p.1,p.2)

def localFix {C : Block} (below : (y : O) → y < C.floor → O) (s : State C) : Pair :=
  wfCalls.fix (repairedBody below) s

theorem localFix_unfold {C : Block} (below : (y : O) → y < C.floor → O) (s : State C) :
    localFix below s=repairedBody below s (fun t _ => localFix below t) :=
  WellFounded.fix_eq wfCalls _ s

theorem corrected_empty_principal {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (r : s.stack.fullRefs=[]) (p : IsAddPrincipal s.x) :
    (localFix below s).1=paperGlobalPrincipal s.x := by
  rw [localFix_unfold,repairedBody,first,if_pos ⟨r,p⟩]

theorem fixed_sum {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    let K := chosenCut s z p
    localFix below s=((localFix below (s.cut K.g K.gle)).total+(localFix below (s.cut K.d K.dle)).1,
      (localFix below (s.cut K.d K.dle)).2) := by
  rw [localFix_unfold,repairedBody,first,if_neg (fun h => p h.2),body]
  simp [selectPlan,z,p,cutCall]

theorem fixed_epsilon {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (e : IsEps s.x) (up : s.stack.base < s.x) :
    localFix below s=(first s (principalκ s),
      nuPrincipal s.enter.fullRefs s.enter.μ+(localFix below (epsilonCall s e up).dst).total) := by
  have p := epsP₁₉ e
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro (one_lt_of_eps e).ne' up.ne'
  rw [localFix_unfold,repairedBody,body]
  simp [selectPlan,p.2,p,ns,up.not_gt,e]

theorem fixed_log {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (p : IsAddPrincipal s.x) (up : s.stack.base < s.x) (n : ¬ IsEps s.x) :
    let Q := current_quotient_guard
      (LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside p n
    localFix below s=(first s (principalκ s),(localFix below (s.cut _ Q.1)).total) := by
  have one := (s.stack.base_one_le s.legal).trans_lt up
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' up.ne'
  rw [localFix_unfold,repairedBody,body]
  simp [selectPlan,p.2,p,ns,up.not_gt,n,cutCall]

def globalFix (x : O) (b : x < ω₁) : Pair :=
  if z : x=0 then (0,0)
  else
    localFix (C := blockOf x b) (fun y hy =>
      have hlt : y < x := hy.trans_le (floorBase_le (pos_iff_ne_zero.2 z))
      (globalFix y (hlt.trans b)).2) (rootState x b)
termination_by x
decreasing_by exact hlt

def localCountableFix {C : Block} (s : State C) : Pair :=
  localFix (fun y hy => (globalFix y (hy.trans C.small)).2) s

theorem globalFix_unfold {x : O} (h : x < ω₁) (z : x≠0) :
    globalFix x h=localCountableFix (rootState x h) := by
  rw [globalFix.eq_def,dif_neg z]
  rfl

private theorem body_principal {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (f : (t : State C) → Smaller t s → Pair) (p : IsAddPrincipal s.x) :
    (body below s f).1=principalκ s := by
  rw [body]
  by_cases simple : s.x=1 ∨ s.x=s.stack.base
  · simp [selectPlan,p.2,p,simple]
  by_cases l : s.x < s.stack.base
  · by_cases q : C.floor ≤ s.x <;> simp [selectPlan,p.2,p,simple,l,q]
  · by_cases e : IsEps s.x <;> simp [selectPlan,p.2,p,simple,l,e]

theorem first_of_principal {C : Block} (below : (y : O) → y < C.floor → O) (s : State C)
    (p : IsAddPrincipal s.x) : (localFix below s).1=first s (principalκ s) := by
  rw [localFix_unfold,repairedBody,body_principal _ _ _ p]

theorem globalFix_principal {x : O} (h : x < ω₁) (p : IsAddPrincipal x) :
    (globalFix x h).1=paperGlobalPrincipal x := by
  rw [globalFix_unfold h p.2,localCountableFix,first_of_principal _ _ p]
  by_cases r : (rootState x h).stack.fullRefs=[]
  · exact if_pos ⟨r,p⟩
  · rw [first,if_neg (fun k => r k.1)]
    have G := global_principal h p
    rw [global_unfold p.2,kappaDepth_unfold,body_principal _ _ _ p] at G
    exact G

theorem globalFix_root {x : O} (h : x < ω₁) (m : x ∈ range upsilon) :
    globalFix x h=(x,0) := by
  by_cases z : x=0
  · rw [globalFix.eq_def,dif_pos z,z]
  obtain ⟨i,rfl⟩ := m
  let x := upsilon i
  let a := upsilonSeg x
  have E := upsilon_eps i (fun e => z (by simp [e,upsilon_zero]))
  have p := epsP₁₉ E
  have lo := upsilon_strictMono.le_iff_le.1 (upsilonSeg_spec x).2.1
  have hi := upsilon_strictMono.lt_iff_lt.1 (upsilonSeg_spec x).2.2
  have e : a.1+(a.2:O)=i := le_antisymm lo (Order.lt_add_one_iff.1 hi)
  let t := rootState x h
  have b : t.x=t.stack.base := by
    change x=max (upsilon (a.1+(a.2:O))) 1
    rw [e,max_eq_left (one_lt_of_eps E).le]
  have q : IsAddPrincipal t.x := p
  apply Prod.ext
  · exact (globalFix_principal h p).trans (if_pos ⟨i,rfl⟩)
  · rw [globalFix_unfold h z,localCountableFix,localFix_unfold,repairedBody,body]
    change (rootState (upsilon i) h).x=(rootState (upsilon i) h).stack.base at b
    change IsAddPrincipal (rootState (upsilon i) h).x at q
    have qb : IsAddPrincipal (rootState (upsilon i) h).stack.base := b ▸ q
    simp [selectPlan,qb.2,qb,b]

theorem old_nested_scope_failure {C : Block} {l : O} (L : l=0 ∨ IsSuccLimit l) (n : ℕ)
    (s : State C) (r : s.stack.fullRefs=[]) (x : s.x=upsilon (l+(n:O)+1)*ω)
    (below : (y : O) → y < C.floor → O) :
    (localFix below s).1=s.x ∧ s.x < (kappaDepth below s).1 := by
  have p : IsAddPrincipal s.x := x.symm ▸
    eval_mul_principal (epsP₁₉ (upsilon_succ_eps (l+(n:O)))) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
  have h : (kappaDepth below s).1=principalκ s := by
    by_cases Si : s.x=1 ∨ s.x=s.stack.base
    · rw [kappaDepth_simple below s p Si]
    · by_cases lo : s.x < s.stack.base
      · have one : (1:O) < s.x := (one_le_iff_pos.2 p.2.bot_lt).lt_of_ne (fun e => Si (.inl e.symm))
        by_cases e : C.floor ≤ s.x
        · rw [kappaDepth_lower below s p one lo e]
        · rw [kappaDepth_external below s p one lo (lt_of_not_ge e)]
      · have lt : s.stack.base < s.x := (le_of_not_gt lo).lt_of_ne (fun e => Si (.inr e.symm))
        by_cases e : IsEps s.x
        · rw [kappaDepth_epsilon below s e lt]
        · rw [kappaDepth_log below s p lt e]
  rw [corrected_empty_principal below s r p,h,principalκ,if_pos r,x]
  exact repaired_successor_band L n

def scopeFix {r : List O} (S : Scope r) (x : O) : Pair :=
  if h : x ≤ S.stack.cap ∧ x < infOp S.stack.base then
    localCountableFix ⟨S.stack,x,S.legal,h.1,h.2⟩
  else if x=infOp S.stack.base ∧ S.stack=.unit then (x,0)
  else (0,0)

def trackingPair (r : List O) (x : O) : Pair :=
  if r=[] then if h : x < ω₁ then globalFix x h else (0,0)
  else if h : Nonempty (Scope r) then scopeFix (Classical.choice h) x else (0,0)

def trackingNu (r : List O) (x : O) : O :=
  if h : r≠[] ∧ Nonempty (Scope r) then
    let S := Classical.choice h.2
    if x ≤ S.stack.μ then
      fullNu r S.stack.base (fun y => (trackingPair r y).1) (fun y => (trackingPair r y).2) x
    else 0
  else 0

def fixedOps : Operators :=
  ⟨fun r x => (trackingPair r x).1,trackingNu⟩

theorem fixed_kappa_global (x : O) (h : x < ω₁) (p : IsAddPrincipal x) :
    fixedOps.kappa [] x=paperGlobalPrincipal x := by
  change (trackingPair [] x).1=_
  simp [trackingPair,h,globalFix_principal h p]

theorem fixed_nu_principal {r : List O} (nr : r≠[]) (S : Scope r) {x : O}
    (h : x ≤ S.stack.μ) (p : IsAddPrincipal x) (x1 : 1 < x) :
    fixedOps.nu r x=nuPrincipal r x := by
  change trackingNu r x=_
  rw [trackingNu,dif_pos (show r≠[] ∧ Nonempty (Scope r) from ⟨nr,⟨S⟩⟩)]
  have eq : Classical.choice (show Nonempty (Scope r) from ⟨S⟩)=S := scope_unique nr _ S
  change (if x ≤ (Classical.choice (show Nonempty (Scope r) from ⟨S⟩)).stack.μ then _ else _)=_
  rw [eq,if_pos h,LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_principal _ _ _ _ p x1]

end
end LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
#print axioms fixed_sum
#print axioms fixed_epsilon
#print axioms fixed_log
#print axioms globalFix_unfold
#print axioms globalFix_principal
#print axioms old_nested_scope_failure
#print axioms fixed_kappa_global
#print axioms fixed_nu_principal
#print axioms globalFix_root
