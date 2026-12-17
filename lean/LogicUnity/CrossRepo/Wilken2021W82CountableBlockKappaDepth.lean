import LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards

namespace LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence (canonical_in_interval)
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (kappaPrincipal localKappaPrincipal nuPrincipal nu_domain)

noncomputable section
set_option maxHeartbeats 700000

/-- A genuine countable floor of a υ segment. -/
structure Block where
  limit : O
  width : ℕ
  valid : limit=0 ∨ IsSuccLimit limit
  small : max (upsilon (limit+(width:O))) 1 < ω₁

def Block.floor (C : Block) : O := max (upsilon (C.limit+(C.width:O))) 1

theorem Block.floorE (C : Block) : IsE1 C.floor := isE1_max (upsilon_zero_or_eps _)

inductive Stack (C : Block)
  | unit
  | push (older : Stack C) (a : O)

variable {C : Block}

def Stack.base : Stack C → O
  | .unit => C.floor
  | .push _ a => a

def Stack.refs : Stack C → List O
  | .unit => []
  | .push r a => r.refs++[a]

def Stack.bases : Stack C → List O
  | .unit => [C.floor]
  | .push r a => a::r.bases

def Stack.μ : Stack C → O
  | .unit => infOp C.floor
  | .push r a => muBase r.base a

def Stack.cap : Stack C → O
  | .unit => infOp C.floor
  | .push r a => lambdaOp (baseΩ r.base) (baseΩ a) a

def Stack.Legal : Stack C → Prop
  | .unit => True
  | .push r a =>
    r.Legal ∧ IsEps a ∧ r.base<a ∧ a < infOp r.base ∧ a≤r.μ ∧ a≤r.cap

theorem Stack.baseE {r : Stack C} (h : r.Legal) : IsE1 r.base := by
  cases r with
  | unit => exact C.floorE
  | push p a => exact .inr h.2.1

theorem Stack.base_one_le {r : Stack C} (h : r.Legal) : 1≤r.base := by
  rcases r.baseE h with h | h
  · exact h.ge
  · exact (one_lt_of_eps h).le

theorem Stack.shared_inf {r : Stack C} (h : r.Legal) : infOp r.base=infOp C.floor := by
  induction r with
  | unit => rfl
  | push r a ih =>
    exact (infOp_eq_of_mem_Ico (r.baseE h.1) (.inr h.2.1) h.2.2.1.le h.2.2.2.1).trans (ih h.1)

theorem Stack.floor_le {r : Stack C} (h : r.Legal) : C.floor ≤ r.base := by
  induction r with
  | unit => exact le_rfl
  | push p a ih => exact (ih h.1).trans h.2.2.1.le

theorem Stack.countable_base {r : Stack C} (h : r.Legal) : r.base<ω₁ := by
  have I : infOp C.floor < ω₁ := infOp_lt_omega1 C.floorE C.small
  exact (lt_infOp (r.baseE h)).trans ((r.shared_inf h).trans_lt I)

theorem Stack.bases_le {r : Stack C} (h : r.Legal) : ∀ t∈r.bases, t≤r.base := by
  induction r with
  | unit => simp [Stack.bases,Stack.base]
  | push r a ih =>
    intro t tm
    rcases List.mem_cons.1 tm with rfl | q
    · exact le_rfl
    · exact (ih h.1 t q).trans h.2.2.1.le

theorem Stack.bases_E {r : Stack C} (h : r.Legal) : ∀ t∈r.bases, IsE1 t := by
  induction r with
  | unit =>
    intro t m
    have e : t=C.floor := by simpa [Stack.bases] using m
    exact e.symm ▸ C.floorE
  | push r a ih =>
    intro t tm
    rcases List.mem_cons.1 tm with rfl | q
    · exact .inr h.2.1
    · exact ih h.1 t q

theorem Stack.base_mem (r : Stack C) : r.base∈r.bases := by cases r <;> simp [Stack.base,Stack.bases]

theorem Stack.cap_lt {r : Stack C} (h : r.Legal) (hr : r≠.unit) : r.cap < infOp r.base := by
  cases r with
  | unit => exact (hr rfl).elim
  | push p a => exact lambda_in_segment (p.baseE h.1) h.2.1 h.2.2.1 h.2.2.2.1

theorem Stack.next_mu {r : Stack C} (h : r.Legal) {x : O} (e : IsEps x)
    (l : r.base<x) (u : x < infOp r.base) (c : x≤r.cap) : x≤r.μ := by
  cases r with
  | unit => exact u.le
  | push p a =>
    exact epsilon_in_lambda_is_mu_reference (p.baseE h.1) h.2.1 e h.2.2.1 h.2.2.2.1 l c

theorem Stack.μ_core {r : Stack C} (h : r.Legal) (hr : r≠.unit) : r.μ=muBase C.floor r.base := by
  cases r with
  | unit => exact (hr rfl).elim
  | push p a =>
    cases p with
    | unit => rfl
    | push q t =>
      have it : C.floor < t := (Stack.floor_le h.1.1).trans_lt h.1.2.2.1
      have ia : a < infOp C.floor := h.2.2.2.1.trans_eq (Stack.shared_inf h.1)
      exact (muBase_between C.floorE h.1.2.1 h.2.1 it h.2.2.1 ia).symm

theorem Stack.refs_end {r : Stack C} (h : r.Legal) :
    r.refs=[] ∨ RefEnd C.floor r.refs r.base := by
  induction r with
  | unit => exact .inl rfl
  | push p a ih =>
    have ia : a < infOp C.floor := h.2.2.2.1.trans_eq (p.shared_inf h.1)
    rcases ih h.1 with ep | rp
    · exact .inr (show RefEnd C.floor (p.refs++[a]) a from by
        rw [ep,List.nil_append]
        exact .first ((show C.floor = p.base by
          cases p with
          | unit => rfl
          | push q z => simp [Stack.refs] at ep).trans_lt h.2.2.1) h.2.1 ia)
    · have np : p≠.unit := by
        intro z
        subst p
        change RefEnd C.floor [] C.floor at rp
        generalize e : ([] : List O)=v at rp
        cases rp <;> simp at e
      have m := p.μ_core h.1 np
      have am : a≤muBase C.floor p.base := m ▸ h.2.2.2.2.1
      exact .inr (.step rp h.2.2.1 h.2.1 ia am)

def Stack.fullRefs (r : Stack C) : List O := segPrefix C.limit C.width ++ r.refs

theorem Stack.refs_lam {r : Stack C} (h : r.Legal) : IsLamRS C.limit r.fullRefs :=
  ⟨C.valid,C.width,r.refs,rfl,(r.refs_end h).imp_right (fun q => ⟨_,q⟩)⟩

/-- The same checked subterm measure works in a countable υ interval. -/
structure State (C : Block) where
  stack : Stack C
  x : O
  legal : stack.Legal
  cap : x≤stack.cap
  inside : x < infOp stack.base

def State.rank (s : State C) : ℕ × ℕ :=
  (scopedLength (refScope s.stack.bases) s.stack.base s.x,s.stack.bases.length)

def State.cut (s : State C) (x : O) (h : x≤s.x) : State C :=
  ⟨s.stack,x,s.legal,h.trans s.cap,h.trans_lt s.inside⟩

def Smaller (t s : State C) : Prop := Prod.Lex (· < ·) (· < ·) t.rank s.rank

theorem wfCalls : WellFounded (@Smaller C) :=
  InvImage.wf State.rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

structure Call (s : State C) where
  dst : State C
  smaller : Smaller dst s

def cutCall (s : State C) (x : O) (le : x≤s.x)
    (h : scopedLength (refScope s.stack.bases) s.stack.base x<
      scopedLength (refScope s.stack.bases) s.stack.base s.x) : Call s :=
  ⟨s.cut x le,Prod.Lex.left _ _ h⟩

/-- The same canonical code after dropping the last reference; only the
second rank coordinate decreases. -/
def parentCall (s : State C) (lb : C.floor ≤ s.x) (h : s.x < s.stack.base) : Call s := by
  rcases s with ⟨r,x,ok,cap,inside⟩
  cases r with
  | unit =>
    exact (h.not_ge lb).elim
  | push p a =>
    change x<a at h
    have xin : x < infOp p.base := h.trans ok.2.2.2.1
    let dst : State C := ⟨p,x,ok.1,h.le.trans ok.2.2.2.2.2,xin⟩
    let H := canonical_in_interval
      (reference_policy p.bases (p.bases_E ok.1)) (p.baseE ok.1) (p.countable_base ok.1) xin
    have C := H.choose_spec.1.1
    have e := H.choose_spec.1.2
    have eq := promote_low_length p.base_mem (p.bases_le ok.1) (p.bases_E ok.1)
      ok.2.2.1 ok.2.2.2.1 ((Stack.push p a).countable_base ok) C (e.symm ▸ h)
    rw [e] at eq
    refine ⟨dst,?_⟩
    change Prod.Lex (·<·) (·<·)
      (scopedLength (refScope p.bases) p.base x,p.bases.length)
      (scopedLength (refScope (a::p.bases)) a x,(a::p.bases).length)
    rw [eq]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)

def State.enter (s : State C) : Stack C := .push s.stack s.x

theorem State.enter_legal (s : State C) (e : IsEps s.x) (l : s.stack.base < s.x) :
    s.enter.Legal := ⟨s.legal,e,l,s.inside,s.stack.next_mu s.legal e l s.inside s.cap,s.cap⟩

def epsilonCall (s : State C) (e : IsEps s.x) (l : s.stack.base < s.x) : Call s := by
  let y := lambdaOp (baseΩ s.stack.base) (baseΩ s.x) s.x
  let t : State C := ⟨s.enter,y,s.enter_legal e l,le_rfl,
    lambda_in_segment (s.stack.baseE s.legal) e l s.inside⟩
  have W := canonical_lambda_drop s.stack.base_mem (s.stack.bases_le s.legal)
    (s.stack.bases_E s.legal) e l s.inside (s.enter.countable_base (s.enter_legal e l))
  have H : scopedLength (refScope (s.x::s.stack.bases)) s.x y<
      scopedLength (refScope s.stack.bases) s.stack.base s.x := by
    change scopedLength (refScope (s.x::s.stack.bases)) s.x y+4≤_ at W
    omega
  exact ⟨t,Prod.Lex.left _ _ H⟩

theorem epsilonCall_shape (s : State C) (e : IsEps s.x) (l : s.stack.base < s.x) :
    (epsilonCall s e l).dst.stack=s.enter ∧
      (epsilonCall s e l).dst.x=lambdaOp (baseΩ s.stack.base) (baseΩ s.x) s.x := ⟨rfl,rfl⟩

private theorem Stack.end_full {r r₀ : Stack C} {a : O}
    (e : r = .push r₀ a) : ∃ z, r.fullRefs=z++[a] := by
  subst r
  refine ⟨segPrefix C.limit C.width ++ r₀.refs,?_⟩
  simp [Stack.fullRefs,Stack.refs,List.append_assoc]

theorem real_nu_index (s : State C) (e : IsEps s.x) (l : s.stack.base < s.x) :
    IsExtTS (s.enter.fullRefs++[s.enter.μ]) := by
  let P := s.enter
  have valid := s.enter_legal e l
  have bg := evalTheta (s.stack.baseE s.legal) (epsP₁₉ e) l.le s.inside
  have D := epsilon_delta_ne_zero (s.stack.baseE s.legal) e l bg
  have μw : ω≤P.μ := omega_le_muOp (baseLadder (s.stack.baseE s.legal)) (baseLadder (.inr e))
    (baseΩ_zero s.x) bg D
  have μp : IsAddPrincipal P.μ := ⟨muOp_isPrincipal,(omega0_pos.trans_le μw).ne'⟩
  have μ := P.μ_core valid (by simp [P,State.enter])
  have int : segmentMu s.x=muBase C.floor s.x := by
    change segmentMu s.x=muBase (max (upsilon (C.limit+(C.width:O))) 1) s.x
    have root_le : C.floor ≤ s.stack.base := by
      have h : ∀ (r : Stack C), r.Legal → C.floor ≤ r.base := by
        intro r h
        induction r with
        | unit => exact le_rfl
        | push r a ih => exact (ih h.1).trans h.2.2.1.le
      exact h s.stack s.legal
    exact segmentMu_interior C.valid (root_le.trans_lt l)
      (s.inside.trans_eq (s.stack.shared_inf s.legal))
  have M : IsLamTS C.limit (P.fullRefs++[P.μ]) := by
    obtain ⟨r,rr⟩ := Stack.end_full (r := P) (r₀ := s.stack) rfl
    rw [rr]
    exact (nu_domain (rr ▸ P.refs_lam valid) _).2
      ⟨μp,one_lt_omega0.trans_le μw,by rw [int]; exact μ.le⟩
  exact ⟨C.limit,M⟩

def principalκ (s : State C) : O :=
  if s.stack.fullRefs=[] then kappaPrincipal s.x
  else localKappaPrincipal C.limit C.width s.stack.refs s.x

/-- The actual branches of Def. 3.43, with an explicit verified destination
for each recursive call. Case 5 first evaluates the whole quotient log:
the sum of κ+dp on its ANF atoms is the same value by Case 2 and Case 3. -/
inductive Plan (s : State C)
  | constant (κ dp : O)
  | sum (g d : Call s)
  | copyDepth (κ : O) (p : Call s)
  | logDepth (κ : O) (p : Call s)
  | epsilonDepth (κ ν : O) (p : Call s)

def chosenCut (s : State C) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    ScopedCut (refScope s.stack.bases) s.stack.base s.x :=
  Classical.choice (scoped_cut_exists
      (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
      (s.stack.countable_base s.legal) s.inside z p)

def selectPlan (below : (x : O) → x < C.floor → O) (s : State C) : Plan s := by
  by_cases z : s.x=0
  · exact .constant 0 0
  by_cases p : IsAddPrincipal s.x
  · let k := principalκ s
    by_cases simple : s.x=1 ∨ s.x=s.stack.base
    · exact .constant k 0
    by_cases lower : s.x < s.stack.base
    · by_cases root : C.floor ≤ s.x
      · exact .copyDepth k (parentCall s root lower)
      · exact .constant k (below s.x (lt_of_not_ge root))
    have above : s.stack.base < s.x := (le_of_not_gt lower).lt_of_ne
      (fun eq => simple (.inr eq.symm))
    by_cases eps : IsEps s.x
    · exact .epsilonDepth k (nuPrincipal s.enter.fullRefs s.enter.μ) (epsilonCall s eps above)
    · have Q := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
          (s.stack.baseE s.legal) (s.stack.countable_base s.legal) above s.inside p eps
      exact .logDepth k (cutCall s _ Q.1 Q.2)
  · let A := chosenCut s z p
    exact .sum (cutCall s A.g A.gle A.g_smaller) (cutCall s A.d A.dle A.d_smaller)

abbrev Pair := O × O
abbrev Pair.total (p : Pair) : O := p.1+p.2

def body (below : (x : O) → x < C.floor → O) (s : State C) (f : (t : State C) → Smaller t s → Pair) : Pair :=
  match selectPlan below s with
  | .constant k d => (k,d)
  | .sum g d =>
    let G := f g.dst g.smaller
    let D := f d.dst d.smaller
    (G.total+D.1,D.2)
  | .copyDepth k p => (k,(f p.dst p.smaller).2)
  | .logDepth k p => (k,(f p.dst p.smaller).total)
  | .epsilonDepth k n p => (k,n+(f p.dst p.smaller).total)

/-- No fuel and no conditional assumption of termination. -/
def kappaDepth (below : (x : O) → x < C.floor → O) (s : State C) : Pair := wfCalls.fix (body below) s

theorem kappaDepth_unfold (below : (x : O) → x < C.floor → O) (s : State C) :
    kappaDepth below s=body below s (fun t _ => kappaDepth below t) :=
  WellFounded.fix_eq wfCalls (body below) s

theorem kappaDepth_sum (below : (x : O) → x < C.floor → O) (s : State C) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    let A := chosenCut s z p
    kappaDepth below s = ((kappaDepth below (s.cut A.g A.gle)).total+
      (kappaDepth below (s.cut A.d A.dle)).1,
      (kappaDepth below (s.cut A.d A.dle)).2) := by
  rw [kappaDepth_unfold,body]
  simp [selectPlan,z,p,cutCall]

theorem kappaDepth_epsilon (below : (x : O) → x < C.floor → O) (s : State C) (e : IsEps s.x) (l : s.stack.base < s.x) :
    kappaDepth below s = (principalκ s,
      nuPrincipal s.enter.fullRefs s.enter.μ + (kappaDepth below (epsilonCall s e l).dst).total) := by
  have p := epsP₁₉ e
  have one := one_lt_of_eps e
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne'
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l.not_gt,e]

theorem kappaDepth_log (below : (x : O) → x < C.floor → O) (s : State C) (p : IsAddPrincipal s.x)
    (l : s.stack.base < s.x) (e : ¬ IsEps s.x) :
    let Q := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) l s.inside p e
    kappaDepth below s = (principalκ s,(kappaDepth below (s.cut _ Q.1)).total) := by
  have one := (s.stack.base_one_le s.legal).trans_lt l
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne'
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l.not_gt,e,cutCall]

theorem kappaDepth_lower (below : (x : O) → x < C.floor → O) (s : State C) (p : IsAddPrincipal s.x)
    (one : 1 < s.x) (l : s.x < s.stack.base) (root : C.floor ≤ s.x) :
    kappaDepth below s=(principalκ s,(kappaDepth below (parentCall s root l).dst).2) := by
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l,root]

theorem kappaDepth_external (below : (x : O) → x < C.floor → O) (s : State C) (p : IsAddPrincipal s.x)
    (one : 1 < s.x) (l : s.x < s.stack.base) (root : s.x < C.floor) :
    kappaDepth below s=(principalκ s,below s.x root) := by
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l,root.not_ge]

theorem kappaDepth_zero (below : (x : O) → x < C.floor → O) (s : State C) (z : s.x=0) :
    kappaDepth below s=(0,0) := by
  rw [kappaDepth_unfold,body]
  simp [selectPlan,z]

theorem kappaDepth_simple (below : (x : O) → x < C.floor → O) (s : State C)
    (p : IsAddPrincipal s.x) (simple : s.x=1 ∨ s.x=s.stack.base) :
    kappaDepth below s=(principalκ s,0) := by
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,simple]

end
end LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth

open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
#print axioms wfCalls
#print axioms real_nu_index
#print axioms kappaDepth_sum
#print axioms kappaDepth_epsilon
#print axioms kappaDepth_log
#print axioms kappaDepth_lower
#print axioms kappaDepth_external
#print axioms kappaDepth_zero
#print axioms kappaDepth_simple
