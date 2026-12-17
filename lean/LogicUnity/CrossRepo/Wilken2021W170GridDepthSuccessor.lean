import LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
import LogicUnity.CrossRepo.Wilken2021W63TrackingDepth

namespace LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu)
noncomputable section
set_option maxHeartbeats 1800000

def fixedDepth (g : Grid) : Option O :=
  chainDepth fixedOps (fun r x => (trackingPair r x).2) g

def setLast (g : Grid) (x : O) : Grid :=
  g.dropLast++[((g.getLastD []).dropLast)++[x]]

theorem segment_mu_principal {a : O} (e : IsEps a) (md : ¬ IsLimitUpsilonRoot a) :
    IsAddPrincipal (segmentMu a) := by
  by_cases root : a∈range upsilon
  · obtain ⟨i,rfl⟩ := eps_root_is_successor e md root
    rw [segmentMu_endpoint]
    exact epsP₁₉ (upsilon_succ_eps (i+1))
  · have N : ¬∃ i, a=upsilon (i+1) := fun ⟨i,h⟩ => root ⟨i+1,h.symm⟩
    rw [segmentMu,dif_neg N]
    exact muBase_principal _ _

private theorem rs_head_replace (p : Grid) (r : List O) (x y : O) (N : r≠[]) {j : ℕ} (J : j ≤ r.length) :
    rs (p++[r++[x]]) (p.length+1) j=rs (p++[r++[y]]) (p.length+1) j := by
  have E : headVal (r++[x])=headVal (r++[y]) := by cases r <;> simp_all [headVal]
  have B := same_head_refs p (by simp : r++[x]≠[]) (by simp : r++[y]≠[]) E
  have S : rowRefs (p++[r++[x]]) (p.length+1) j=rowRefs (p++[r++[y]]) (p.length+1) j := by
    simp [rowRefs,rowAt,List.take_append_of_le_length J]
  have fact (g : Grid) (i j : ℕ) (il : 1 ≤ i) : rs g i j=rs g i 0++rowRefs g i j := by
    by_cases Z : (unit g i).address.2=0
    · rw [rs_virtual g il j Z,rs_virtual g il 0 Z]; simp [rowRefs]
    · rw [rs_named g il j Z,rs_named g il 0 Z]; simp [rowRefs]
  exact (fact _ _ _ (by omega)).trans ((congrArg₂ List.append B S).trans (fact _ _ _ (by omega)).symm)

private theorem tail_head_replace (ops : Operators) (p : Grid) (r : List O) (x y : O)
    {j : ℕ} (jl : 1 ≤ j) (jh : j ≤ r.length) :
    tailValue ops (p++[r++[x]]) (p.length+1) j=tailValue ops (p++[r++[y]]) (p.length+1) j := by
  have E : endpoint (p++[r++[x]]) (p.length+1) j=endpoint (p++[r++[y]]) (p.length+1) j := by
    simp [endpoint,nth,entryAt,List.getElem?_append_left (by omega : j-1<r.length)]
  have R : ers (p++[r++[x]]) (p.length+1) j=ers (p++[r++[y]]) (p.length+1) j := by
    by_cases e : j=1
    · subst j
      by_cases a : p=[]
      · simp [a,ers,ref]
      · rw [appended_head_ers a,appended_head_ers a]
    · have eq : j=j-1+1 := by omega
      rw [eq,ers_row_entry _ (by omega) (by omega),ers_row_entry _ (by omega) (by omega)]
      exact rs_head_replace p r x y (List.ne_nil_of_length_pos (jl.trans jh)) (by omega)
  rw [tailValue,tailValue,evalArgument,evalArgument,E,R]

theorem value_last_nu_replacement (ops : Operators) (p : Grid) (r : List O) (x : O)
    (N : r≠[]) :
    value ops (p++[r++[x]]) =
      value ops (p++[r])+
        (ops.nu (rs (p++[r++[x]]) (p.length+1) r.length) x -
          tailValue ops (p++[r++[x]]) (p.length+1) r.length) := by
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_iff.2 N; omega : r.length≠0)
  let g := p++[r++[x]]
  have w : (rowAt g g.length).length=n+2 := by simp [g,rowAt,h]
  have ix : indexValue ops g (p.length+1) (n+2)=ops.nu (rs g (p.length+1) r.length) x := by
    unfold indexValue evalArgument
    rw [if_neg (by omega : n+2≠1),ers_row_entry _ (by omega) (by omega),h]
    congr 1
    simp [g,nth,entryAt,h]
  have before : valueAt ops g (p.length+1) r.length=value ops (p++[r]) := by
    have E := same_head_cut_eval ops p (r++[x]) (j := r.length)
      (List.length_pos_iff.2 N) (by simp)
    rw [List.take_append_of_le_length le_rfl,List.take_length] at E
    simpa [value,rowAt] using E.symm
  unfold value
  change valueAt ops g g.length (rowAt g g.length).length=_
  rw [w,show g.length=p.length+1 by simp [g],valueAt,ix]
  have E : n+1=r.length := h.symm
  rw [E,before]
  rfl

private theorem left_sub_add {a b d : O} (H : a≤b) : (b+d)-a=(b-a)+d := by
  conv_lhs => arg 1; arg 1; rw [← Ordinal.add_sub_cancel_of_le H]
  rw [add_assoc,Ordinal.add_sub_cancel]

theorem grid_depth_successor (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v : O)
    (shape : c.rows=p++[pre++[u,v]]) (sub : tEnd v < segmentMu (tEnd u)) :
    ∃ d, fixedDepth c.rows=some d ∧
      value fixedOps (setLast c.rows (v+1))=value fixedOps c.rows+d := by
  let r := pre++[u]
  let g := p++[r++[v]]
  let i := p.length+1
  let j := r.length
  let a := tEnd u
  let y := rs c.rows i j
  have Sh : c.rows=g := by simpa [g,r,List.append_assoc] using shape
  have Sh' : c.rows=p++[r++[v]] := Sh
  have il : 1 ≤ i := by simp [i]
  have ih : i≤c.rows.length := by simp [i,Sh,g]
  have jl : 1 ≤ j := by simp [j,r]
  have jh : j < (rowAt c.rows i).length := by simp [j,i,Sh,g,rowAt]
  have α : endpoint c.rows i j=a := by
    simp [endpoint,nth,entryAt,Sh,g,i,j,r,a]
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih jl jh
  rw [α] at ae mu
  have V : nth c.rows i (j+1)=v := by simp [nth,entryAt,Sh,g,i,j,r]
  rw [V] at mu
  have MD : ¬ IsLimitUpsilonRoot a := α ▸ G.2.1 i j il ih jl jh
  have v0 : v≠0 := (good_regular c G.1 nz).pos (r++[v]) (by rw [Sh]; simp [g]) _ (by simp)
  have u0 : u≠0 := (good_regular c G.1 nz).pos (r++[v]) (by rw [Sh]; simp [g]) _ (by simp [r])
  have ac : a < ω₁ := (tEnd_le u0).trans_lt (G.2.2 (r++[v]) (by rw [Sh]; simp [g]) _ (by simp [r]))
  have vlt : v < segmentMu a := mu.lt_of_ne (fun e => by
    have Q := segment_mu_principal ae MD
    rw [e,tEnd_of_principal Q.1 Q.2] at sub
    exact (lt_irrefl _) sub)
  have vi : v < infOp a := vlt.trans_le (segmentMu_le_inf ae MD)
  obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
  rw [α] at A
  obtain ⟨S,base,_⟩ := Scope.ofAnchor L A ac
  have nr : y≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl jh.le]; simp
  have Bound : v+1≤S.stack.μ := by
    rw [stack_mu S.legal (S.refs.symm ▸ nr),base]
    exact Order.add_one_le_iff.2 vlt
  let dp := fun r x => (trackingPair r x).2
  let d := nuDepth a (tEnd v) (eval y) (fixedOps.kappa y) (dp y)
  have nuEq {x : O} (hx : x ≤ S.stack.μ) :
      fixedOps.nu y x=fullNu y a (fixedOps.kappa y) (dp y) x := by
    change trackingNu y x=_
    let e : y≠[] ∧ Nonempty (Scope y) := ⟨nr,⟨S⟩⟩
    rw [trackingNu,dif_pos e]
    dsimp only
    have E : Classical.choice e.2=S := scope_unique nr _ _
    rw [E,if_pos hx,base]
    rfl
  have nv : v≤S.stack.μ := (le_self_add : v≤v+1).trans Bound
  have N : fixedOps.nu y (v+1)=fixedOps.nu y v+d := by
    rw [nuEq Bound,nuEq nv,nu_succ_add_depth (.inr ae) v0 vi]
  have low : eval y≤fixedOps.nu y v := operator_nu_base_floor ⟨S,nr,nv⟩
  have tail : tailValue fixedOps c.rows i j=eval y := nonfinal_tail_is_eval c G T nz il ih jl jh
  have dth : fixedDepth c.rows=some d := by
    unfold fixedDepth chainDepth
    change (let i₀ := c.rows.length; let w := (rowAt c.rows i₀).length; _) = _
    have len : c.rows.length=i := by simp [Sh,g,i]
    have ww : (rowAt c.rows i).length=j+1 := by simp [Sh,g,i,j,rowAt]
    have aeq : (maxBase c.rows i).value=a := by
      change (baseAt c.rows i (rowAt c.rows i).length).value=_
      rw [base_previous_column _ _ _ (by omega),ww,Nat.add_sub_cancel,α]
    have leq : lastEnd c.rows i=tEnd v := by simp [lastEnd,Sh,g,i,rowAt,List.getLastD_eq_getLast?]
    rw [len]
    dsimp only
    rw [ww,if_neg (by omega : ¬j+1≤1),aeq,guardedMu,if_pos ⟨ae,MD⟩]
    dsimp only
    rw [leq,if_pos sub,Nat.add_sub_cancel,tail]
  have A : setLast c.rows (v+1)=p++[r++[v+1]] := by simp [setLast,Sh,g]
  have E : rs (p++[r++[v+1]]) i j=y := by
    rw [show y=rs g i j from congrArg (fun q => rs q i j) Sh]
    exact rs_head_replace p r (v+1) v (by simp [r]) le_rfl
  have TV : tailValue fixedOps (p++[r++[v+1]]) i j=eval y := by
    rw [tail_head_replace fixedOps p r (v+1) v jl le_rfl,← Sh']
    exact tail
  have add : (fixedOps.nu y (v+1) - eval y)=(fixedOps.nu y v - eval y)+d := by
    rw [N,left_sub_add low]
  refine ⟨d,dth,?_⟩
  rw [A,value_last_nu_replacement fixedOps p r (v+1) (by simp [r])]
  change value fixedOps (p++[r])+(fixedOps.nu (rs (p++[r++[v+1]]) i j) (v+1)-
    tailValue fixedOps (p++[r++[v+1]]) i j)=_
  rw [E,TV,add,← add_assoc]
  congr 1
  have old := value_last_nu_replacement fixedOps p r v (by simp [r])
  rw [← Sh'] at old
  change value fixedOps c.rows=value fixedOps (p++[r])+(fixedOps.nu y v-tailValue fixedOps c.rows i j) at old
  rw [old,tail]

#print axioms grid_depth_successor
end
end LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
