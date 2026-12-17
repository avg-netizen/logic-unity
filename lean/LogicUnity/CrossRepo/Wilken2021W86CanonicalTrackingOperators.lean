import LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
import LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation

namespace LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (Operators value)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu queried fullNu_oracle_scope)
noncomputable section

structure Scope (r : List O) where
  block : Block
  stack : Stack block
  legal : stack.Legal
  refs : stack.fullRefs=r

theorem Scope.ofAnchor {l a : O} {r : List O} (L : l=0 ∨ IsSuccLimit l) (H : Anchored l r a)
    (ac : a < ω₁) : ∃ S : Scope r, S.stack.base=a ∧ S.stack.cap=ceiling a := by
  obtain ⟨C,R,ok,rr,ra,c⟩ := realize_anchor L H ac
  exact ⟨⟨C,R,ok,rr⟩,ra,c⟩

private theorem stack_segment {C : Block} {r : Stack C} (ok : r.Legal) :
    upsilonSeg r.base=(C.limit,C.width) := by
  have b := (lt_infOp (r.baseE ok)).trans_eq (r.shared_inf ok)
  exact upsilonSeg_unique C.valid ((le_max_left _ _).trans (r.floor_le ok))
    (b.trans_eq (upsilon_add_one _).symm)

private theorem stack_last {C : Block} (r : Stack C) (ne : r.fullRefs≠[]) :
    r.fullRefs.getLast?=some r.base := by
  cases r with
  | unit =>
    cases h : C.width with
    | zero => simp [Stack.fullRefs,Stack.refs,h,segPrefix] at ne
    | succ n =>
      simp [Stack.fullRefs,Stack.refs,h,segPrefix,Stack.base,Block.floor,Nat.cast_succ,← add_assoc,
        max_eq_left (one_lt_of_eps (upsilon_succ_eps (C.limit+(n:O)))).le]
  | push r a => simp [Stack.fullRefs,Stack.refs,Stack.base,List.getLast?_append]

private theorem Stack.refs_injective {C : Block} : Function.Injective (@Stack.refs C) := by
  intro a
  induction a with
  | unit =>
    intro b eq
    cases b with
    | unit => rfl
    | push b x => simp [Stack.refs] at eq
  | push a x ih =>
    intro b eq
    cases b with
    | unit => simp [Stack.refs] at eq
    | push b y =>
      have ⟨e1,e2⟩ := List.append_singleton_inj.1 (show a.refs++[x]=b.refs++[y] from eq)
      rw [ih e1,e2]

theorem scope_unique {r : List O} (ne : r≠[]) (S T : Scope r) : S=T := by
  have hR := stack_last S.stack (S.refs.symm ▸ ne)
  have hT := stack_last T.stack (T.refs.symm ▸ ne)
  rw [S.refs] at hR
  rw [T.refs] at hT
  have base := Option.some.inj (hR.symm.trans hT)
  have C := (stack_segment S.legal).symm.trans ((congrArg upsilonSeg base).trans (stack_segment T.legal))
  have block_ext (X Y : Block) (eq : (X.limit,X.width)=(Y.limit,Y.width)) : X=Y := by
    rcases X with ⟨l,m,L,h⟩
    rcases Y with ⟨q,n,Q,b⟩
    have ⟨el,em⟩ := Prod.mk.inj eq
    change l=q at el
    change m=n at em
    subst q
    subst n
    rfl
  have cb := block_ext _ _ C
  clear C base hR hT
  rcases S with ⟨X,a,hA,eA⟩
  rcases T with ⟨D,b,hB,eB⟩
  change X=D at cb
  subst D
  have ee : a.fullRefs=b.fullRefs := eA.trans eB.symm
  have er := List.append_cancel_left (show segPrefix X.limit X.width++a.refs =
    segPrefix X.limit X.width++b.refs from ee)
  cases Stack.refs_injective er
  rfl

/-- Local κ/depth on verified interior inputs; a closed root endpoint has
κ-value itself. This endpoint branch does not supply any ν's depth input. -/
def scopePair {r : List O} (S : Scope r) (x : O) : Pair :=
  if h : x≤S.stack.cap ∧ x < infOp S.stack.base then
    countableLocal ⟨S.stack,x,S.legal,h.1,h.2⟩
  else if x=infOp S.stack.base ∧ S.stack=.unit then (x,0)
  else (0,0)

theorem scopePair_interior {r : List O} (S : Scope r) (s : State S.block)
    (e : s.stack=S.stack) : scopePair S s.x=countableLocal s := by
  obtain ⟨a,x,h,c,i⟩ := s
  change a=S.stack at e
  subst a
  rw [scopePair,dif_pos ⟨c,i⟩]

theorem scopePair_closed {r : List O} (S : Scope r) (rt : S.stack=.unit) :
    scopePair S (infOp S.stack.base)=(infOp S.stack.base,0) := by
  rw [scopePair,dif_neg (fun h => (lt_irrefl _ h.2)),if_pos ⟨rfl,rt⟩]

def countablePair (r : List O) (x : O) : Pair :=
  if r=[] then if h : x < ω₁ then countableGlobal x h else (0,0)
  else if h : Nonempty (Scope r) then scopePair (Classical.choice h) x
  else (0,0)

theorem countablePair_global (x : O) (h : x < ω₁) : countablePair [] x=countableGlobal x h := by
  simp [countablePair,h]

theorem countablePair_local {r : List O} (ne : r≠[]) (S : Scope r) (x : O) :
    countablePair r x=scopePair S x := by
  rw [countablePair,if_neg ne,dif_pos (show Nonempty (Scope r) from ⟨S⟩)]
  have e : Classical.choice (show Nonempty (Scope r) from ⟨S⟩)=S := scope_unique ne _ S
  rw [e]

def countableNu (r : List O) (x : O) : O :=
  if h : r≠[] ∧ Nonempty (Scope r) then
    let S := Classical.choice h.2
    if x≤S.stack.μ then
      fullNu r S.stack.base (fun y => (countablePair r y).1) (fun y => (countablePair r y).2) x
    else 0
  else 0

theorem countableNu_local {r : List O} (ne : r≠[]) (S : Scope r) {x : O} (h : x≤S.stack.μ) :
    countableNu r x=fullNu r S.stack.base
      (fun y => (scopePair S y).1) (fun y => (scopePair S y).2) x := by
  rw [countableNu,dif_pos (show r≠[] ∧ Nonempty (Scope r) from ⟨ne,⟨S⟩⟩)]
  have eq : Classical.choice (show Nonempty (Scope r) from ⟨S⟩)=S := scope_unique ne _ S
  change (if x≤(Classical.choice (show Nonempty (Scope r) from ⟨S⟩)).stack.μ then _ else _)=_
  rw [eq,if_pos h]
  apply congrArg₂ (fun k d => fullNu r S.stack.base k d x)
  · funext y; rw [countablePair_local ne S]
  · funext y; rw [countablePair_local ne S]

theorem countableNu_queries_interior {r : List O} (S : Scope r) {g : O} (gμ : g < S.stack.μ) :
    ∃ s : State S.block, s.stack=S.stack ∧ s.x=queried S.stack.base g ∧
      scopePair S (queried S.stack.base g)=countableLocal s := by
  obtain ⟨c,h⟩ := nu_query_scope S.legal gμ
  let s : State S.block := ⟨S.stack,queried S.stack.base g,S.legal,c,h⟩
  exact ⟨s,rfl,rfl,scopePair_interior S s rfl⟩

def countableOps : Operators :=
  ⟨fun r x => (countablePair r x).1,countableNu⟩

end
end LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
#print axioms Scope.ofAnchor
#print axioms scope_unique
#print axioms scopePair_interior
#print axioms countablePair_global
#print axioms countablePair_local
#print axioms countableNu_local
#print axioms countableNu_queries_interior
