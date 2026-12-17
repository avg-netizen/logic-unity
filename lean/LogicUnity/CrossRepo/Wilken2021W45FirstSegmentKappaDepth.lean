import LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards

namespace LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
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

inductive Stack
  | unit
  | push (older : Stack) (a : O)

def Stack.base : Stack → O
  | .unit => 1
  | .push _ a => a

def Stack.refs : Stack → List O
  | .unit => []
  | .push r a => r.refs++[a]

def Stack.bases : Stack → List O
  | .unit => [1]
  | .push r a => a::r.bases

def Stack.μ : Stack → O
  | .unit => infOp 1
  | .push r a => muBase r.base a

def Stack.cap : Stack → O
  | .unit => infOp 1
  | .push r a => lambdaOp (baseΩ r.base) (baseΩ a) a

def Stack.Legal : Stack → Prop
  | .unit => True
  | .push r a =>
    r.Legal ∧ IsEps a ∧ r.base<a ∧ a < infOp r.base ∧ a≤r.μ ∧ a≤r.cap

theorem Stack.baseE {r : Stack} (h : r.Legal) : IsE1 r.base := by
  cases r with
  | unit => exact .inl rfl
  | push p a => exact .inr h.2.1

theorem Stack.base_one_le {r : Stack} (h : r.Legal) : 1≤r.base := by
  rcases r.baseE h with h | h
  · exact h.ge
  · exact (one_lt_of_eps h).le

theorem Stack.shared_inf {r : Stack} (h : r.Legal) : infOp r.base=infOp 1 := by
  induction r with
  | unit => rfl
  | push r a ih =>
    exact (infOp_eq_of_mem_Ico (r.baseE h.1) (.inr h.2.1) h.2.2.1.le h.2.2.2.1).trans (ih h.1)

theorem Stack.countable_base {r : Stack} (h : r.Legal) : r.base<ω₁ := by
  have I : infOp (1:O)<ω₁ := infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)
  exact (lt_infOp (r.baseE h)).trans ((r.shared_inf h).trans_lt I)

theorem Stack.bases_le {r : Stack} (h : r.Legal) : ∀ t∈r.bases, t≤r.base := by
  induction r with
  | unit => simp [Stack.bases,Stack.base]
  | push r a ih =>
    intro t tm
    rcases List.mem_cons.1 tm with rfl | q
    · exact le_rfl
    · exact (ih h.1 t q).trans h.2.2.1.le

theorem Stack.bases_E {r : Stack} (h : r.Legal) : ∀ t∈r.bases, IsE1 t := by
  induction r with
  | unit =>
    intro t m
    have e : t=1 := by simpa [Stack.bases] using m
    exact .inl e
  | push r a ih =>
    intro t tm
    rcases List.mem_cons.1 tm with rfl | q
    · exact .inr h.2.1
    · exact ih h.1 t q

theorem Stack.base_mem (r : Stack) : r.base∈r.bases := by cases r <;> simp [Stack.base,Stack.bases]

theorem Stack.cap_lt {r : Stack} (h : r.Legal) (hr : r≠.unit) : r.cap < infOp r.base := by
  cases r with
  | unit => exact (hr rfl).elim
  | push p a => exact lambda_in_segment (p.baseE h.1) h.2.1 h.2.2.1 h.2.2.2.1

theorem Stack.next_mu {r : Stack} (h : r.Legal) {x : O} (e : IsEps x)
    (l : r.base<x) (u : x < infOp r.base) (c : x≤r.cap) : x≤r.μ := by
  cases r with
  | unit => exact u.le
  | push p a =>
    exact epsilon_in_lambda_is_mu_reference (p.baseE h.1) h.2.1 e h.2.2.1 h.2.2.2.1 l c

theorem Stack.μ_core {r : Stack} (h : r.Legal) (hr : r≠.unit) : r.μ=muBase 1 r.base := by
  cases r with
  | unit => exact (hr rfl).elim
  | push p a =>
    cases p with
    | unit => rfl
    | push q t =>
      have it : (1:O)<t := (Stack.base_one_le h.1.1).trans_lt h.1.2.2.1
      have ia : a < infOp 1 := h.2.2.2.1.trans_eq (Stack.shared_inf h.1)
      exact (muBase_between (.inl rfl) h.1.2.1 h.2.1 it h.2.2.1 ia).symm

theorem Stack.refs_end {r : Stack} (h : r.Legal) :
    r.refs=[] ∨ RefEnd 1 r.refs r.base := by
  induction r with
  | unit => exact .inl rfl
  | push p a ih =>
    have ia : a < infOp 1 := h.2.2.2.1.trans_eq (p.shared_inf h.1)
    rcases ih h.1 with ep | rp
    · exact .inr (show RefEnd 1 (p.refs++[a]) a from by
        rw [ep,List.nil_append]
        exact .first ((p.base_one_le h.1).trans_lt h.2.2.1) h.2.1 ia)
    · have np : p≠.unit := by
        intro z
        subst p
        change RefEnd 1 [] 1 at rp
        generalize e : ([] : List O)=v at rp
        cases rp <;> simp at e
      have m := p.μ_core h.1 np
      have am : a≤muBase 1 p.base := m ▸ h.2.2.2.2.1
      exact .inr (.step rp h.2.2.1 h.2.1 ia am)

theorem Stack.refs_lam {r : Stack} (h : r.Legal) : IsLamRS 0 r.refs := by
  refine ⟨.inl rfl,0,r.refs,rfl,?_⟩
  rcases r.refs_end h with e | p
  · exact .inl e
  · exact .inr ⟨r.base,by simpa [upsilon_zero] using p⟩

/-- Unit-core interval with the actual local λ bound. The global 1∞
endpoint can be adjoined separately, with κ(1∞)=1∞ and dp(1∞)=0. -/
structure State where
  stack : Stack
  x : O
  legal : stack.Legal
  cap : x≤stack.cap
  inside : x < infOp stack.base

def State.rank (s : State) : ℕ × ℕ :=
  (scopedLength (refScope s.stack.bases) s.stack.base s.x,s.stack.bases.length)

def State.cut (s : State) (x : O) (h : x≤s.x) : State :=
  ⟨s.stack,x,s.legal,h.trans s.cap,h.trans_lt s.inside⟩

def Smaller (t s : State) : Prop := Prod.Lex (· < ·) (· < ·) t.rank s.rank

theorem wfCalls : WellFounded Smaller :=
  InvImage.wf State.rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

structure Call (s : State) where
  dst : State
  smaller : Smaller dst s

def cutCall (s : State) (x : O) (le : x≤s.x)
    (h : scopedLength (refScope s.stack.bases) s.stack.base x<
      scopedLength (refScope s.stack.bases) s.stack.base s.x) : Call s :=
  ⟨s.cut x le,Prod.Lex.left _ _ h⟩

/-- The same canonical code after dropping the last reference; only the
second rank coordinate decreases. -/
def parentCall (s : State) (n : s.x≠0) (h : s.x<s.stack.base) : Call s := by
  rcases s with ⟨r,x,ok,cap,inside⟩
  cases r with
  | unit =>
    have q : (1:O)≤x := one_le_iff_pos.2 (pos_iff_ne_zero.2 n)
    exact (h.not_ge q).elim
  | push p a =>
    change x<a at h
    have xin : x < infOp p.base := h.trans ok.2.2.2.1
    let dst : State := ⟨p,x,ok.1,h.le.trans ok.2.2.2.2.2,xin⟩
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

def State.enter (s : State) : Stack := .push s.stack s.x

theorem State.enter_legal (s : State) (e : IsEps s.x) (l : s.stack.base<s.x) :
    s.enter.Legal := ⟨s.legal,e,l,s.inside,s.stack.next_mu s.legal e l s.inside s.cap,s.cap⟩

def epsilonCall (s : State) (e : IsEps s.x) (l : s.stack.base<s.x) : Call s := by
  let y := lambdaOp (baseΩ s.stack.base) (baseΩ s.x) s.x
  let t : State := ⟨s.enter,y,s.enter_legal e l,le_rfl,
    lambda_in_segment (s.stack.baseE s.legal) e l s.inside⟩
  have W := canonical_lambda_drop s.stack.base_mem (s.stack.bases_le s.legal)
    (s.stack.bases_E s.legal) e l s.inside (s.enter.countable_base (s.enter_legal e l))
  have H : scopedLength (refScope (s.x::s.stack.bases)) s.x y<
      scopedLength (refScope s.stack.bases) s.stack.base s.x := by
    change scopedLength (refScope (s.x::s.stack.bases)) s.x y+4≤_ at W
    omega
  exact ⟨t,Prod.Lex.left _ _ H⟩

theorem epsilonCall_shape (s : State) (e : IsEps s.x) (l : s.stack.base<s.x) :
    (epsilonCall s e l).dst.stack=s.enter ∧
      (epsilonCall s e l).dst.x=lambdaOp (baseΩ s.stack.base) (baseΩ s.x) s.x := ⟨rfl,rfl⟩

theorem real_nu_index (s : State) (e : IsEps s.x) (l : s.stack.base<s.x) :
    IsExtTS (s.enter.refs++[s.enter.μ]) := by
  let P := s.enter
  have valid := s.enter_legal e l
  have O1 := (s.stack.base_one_le s.legal).trans_lt l
  have i : s.x < infOp 1 := s.inside.trans_eq (s.stack.shared_inf s.legal)
  have bg := evalTheta (s.stack.baseE s.legal) (epsP₁₉ e) l.le s.inside
  have D := epsilon_delta_ne_zero (s.stack.baseE s.legal) e l bg
  have μw : ω≤P.μ := omega_le_muOp (baseLadder (s.stack.baseE s.legal)) (baseLadder (.inr e))
    (baseΩ_zero s.x) bg D
  have μp : IsAddPrincipal P.μ := ⟨muOp_isPrincipal,(omega0_pos.trans_le μw).ne'⟩
  have eq := P.μ_core valid (by simp [P,State.enter])
  have seg := segmentMu_one_of O1 i
  have M : IsLamTS 0 ((s.stack.refs++[s.x])++[P.μ]) :=
    (nu_domain (s := s.stack.refs) (a := s.x) (P.refs_lam valid) _).2
      ⟨μp,one_lt_omega0.trans_le μw,by rw [seg]; exact eq.le⟩
  exact ⟨0,M⟩

def principalκ (s : State) : O :=
  match s.stack with
  | .unit => kappaPrincipal s.x
  | .push _ _ => localKappaPrincipal 0 0 s.stack.refs s.x

/-- The actual branches of Def. 3.43, with an explicit verified destination
for each recursive call. Case 5 first evaluates the whole quotient log:
the sum of κ+dp on its ANF atoms is the same value by Case 2 and Case 3. -/
inductive Plan (s : State)
  | constant (κ dp : O)
  | sum (g d : Call s)
  | copyDepth (κ : O) (p : Call s)
  | logDepth (κ : O) (p : Call s)
  | epsilonDepth (κ ν : O) (p : Call s)

def chosenCut (s : State) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    ScopedCut (refScope s.stack.bases) s.stack.base s.x :=
  Classical.choice (scoped_cut_exists
      (reference_policy s.stack.bases (s.stack.bases_E s.legal)) (s.stack.baseE s.legal)
      (s.stack.countable_base s.legal) s.inside z p)

def selectPlan (s : State) : Plan s := by
  by_cases z : s.x=0
  · exact .constant 0 0
  by_cases p : IsAddPrincipal s.x
  · let k := principalκ s
    by_cases simple : s.x=1 ∨ s.x=s.stack.base
    · exact .constant k 0
    by_cases lower : s.x<s.stack.base
    · exact .copyDepth k (parentCall s z lower)
    have above : s.stack.base<s.x := (le_of_not_gt lower).lt_of_ne
      (fun eq => simple (.inr eq.symm))
    by_cases eps : IsEps s.x
    · exact .epsilonDepth k (nuPrincipal s.enter.refs s.enter.μ) (epsilonCall s eps above)
    · have Q := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
          (s.stack.baseE s.legal) (s.stack.countable_base s.legal) above s.inside p eps
      exact .logDepth k (cutCall s _ Q.1 Q.2)
  · let A := chosenCut s z p
    exact .sum (cutCall s A.g A.gle A.g_smaller) (cutCall s A.d A.dle A.d_smaller)

abbrev Pair := O × O
abbrev Pair.total (p : Pair) : O := p.1+p.2

def body (s : State) (f : (t : State) → Smaller t s → Pair) : Pair :=
  match selectPlan s with
  | .constant k d => (k,d)
  | .sum g d =>
    let G := f g.dst g.smaller
    let D := f d.dst d.smaller
    (G.total+D.1,D.2)
  | .copyDepth k p => (k,(f p.dst p.smaller).2)
  | .logDepth k p => (k,(f p.dst p.smaller).total)
  | .epsilonDepth k n p => (k,n+(f p.dst p.smaller).total)

/-- No fuel and no conditional assumption of termination. -/
def kappaDepth (s : State) : Pair := wfCalls.fix body s

theorem kappaDepth_unfold (s : State) :
    kappaDepth s=body s (fun t _ => kappaDepth t) := WellFounded.fix_eq wfCalls body s

/-- The checked unit-global computation, on the whole open first interval. -/
def global (x : O) (b : x < infOp 1) : Pair := kappaDepth ⟨.unit,x,trivial,b.le,b⟩

theorem global_zero (h : 0 < infOp 1) : global 0 h=(0,0) := by
  rw [global,kappaDepth_unfold,body]
  simp [selectPlan]

theorem global_one (h : 1 < infOp 1) : global 1 h=(kappaPrincipal 1,0) := by
  rw [global,kappaDepth_unfold,body]
  have p : IsAddPrincipal (1:O) := ⟨isPrincipal_add_one,one_ne_zero⟩
  simp [selectPlan,principalκ,p]


theorem kappaDepth_sum (s : State) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    let A := chosenCut s z p
    kappaDepth s = ((kappaDepth (s.cut A.g A.gle)).total+(kappaDepth (s.cut A.d A.dle)).1,
      (kappaDepth (s.cut A.d A.dle)).2) := by
  rw [kappaDepth_unfold,body]
  simp [selectPlan,z,p,cutCall]

theorem kappaDepth_epsilon (s : State) (e : IsEps s.x) (l : s.stack.base<s.x) :
    kappaDepth s = (principalκ s,
      nuPrincipal s.enter.refs s.enter.μ + (kappaDepth (epsilonCall s e l).dst).total) := by
  have p := epsP₁₉ e
  have one := one_lt_of_eps e
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne'
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l.not_gt,e]

theorem kappaDepth_log (s : State) (p : IsAddPrincipal s.x)
    (l : s.stack.base<s.x) (e : ¬ IsEps s.x) :
    let Q := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) l s.inside p e
    kappaDepth s = (principalκ s,(kappaDepth (s.cut _ Q.1)).total) := by
  have one := (s.stack.base_one_le s.legal).trans_lt l
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne'
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l.not_gt,e,cutCall]

theorem kappaDepth_parent (s : State) (p : IsAddPrincipal s.x)
    (one : 1<s.x) (l : s.x<s.stack.base) :
    kappaDepth s=(principalκ s,(kappaDepth (parentCall s p.2 l).dst).2) := by
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' l.ne
  rw [kappaDepth_unfold,body]
  simp [selectPlan,p.2,p,ns,l]

def globalClosed (x : O) (_ : x≤ infOp 1) : Pair :=
  if h : x < infOp 1 then global x h else (infOp 1,0)

theorem global_endpoint : globalClosed (infOp 1) le_rfl=(kappaPrincipal (infOp 1),0) := by
  rw [globalClosed,dif_neg (lt_irrefl _),←upsilon_one,LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappa_fixes_upsilon]

end
end LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth

#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.Stack.shared_inf
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.Stack.refs_lam
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.wfCalls
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.epsilonCall_shape
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.real_nu_index
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.kappaDepth_unfold
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.kappaDepth_sum
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.kappaDepth_parent
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.kappaDepth_log
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.kappaDepth_epsilon
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.global_zero
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.global_one
#print axioms LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.global_endpoint
