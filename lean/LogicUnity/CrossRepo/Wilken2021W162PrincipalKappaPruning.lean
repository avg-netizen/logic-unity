import LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation

namespace LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval kappaCut localKappaPrincipal kappaPrincipal kappa_fixes_upsilon kappa_closed_upper kappa_equals_segment_eval)
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
noncomputable section

def globalCut (x : O) : List O :=
  let z := upsilonSeg x
  match z.2 with
  | 0 => []
  | n+1 =>
    if x=upsilon (z.1+↑(n+1 : ℕ)) then segPrefix z.1 n else segPrefix z.1 (n+1)

def evalCut (q : List O) (x : O) : O :=
  if q ≠ [] ∧ mnfHead x=evalLast q ∧ 1<(mnfFactors x).length then eval q * mnfTail x
  else eval (q++[x])

private theorem takeWhile_filter {r : List O} (H : r.Pairwise (· < ·)) (x : O) :
    r.takeWhile (fun b => decide (b < x))=r.filter (fun b => decide (b < x)) := by
  induction r with
  | nil => rfl
  | cons a u ih =>
    by_cases l : a<x
    · simp [l,ih (List.pairwise_cons.1 H).2]
    · simp only [List.takeWhile_cons,decide_eq_false l,List.filter_cons]
      apply Eq.symm
      apply List.filter_eq_nil_iff.2
      intro b bm
      have h := (List.pairwise_cons.1 H).1 _ bm
      simp [((le_of_not_gt l).trans h.le).not_gt]

theorem exact_cut {C : Block} {r : Stack C} (L : r.Legal) (x : O) :
    kappaCut C.limit C.width r.refs x=
      if C.floor < x then r.fullRefs.filter (fun b => decide (b < x)) else globalCut x := by
  have D : C.floor=1+upsilon (C.limit+(C.width:O)) := max_root _
  have part : (segPrefix C.limit C.width).filter (fun b => decide (b < x))=segPrefix C.limit C.width
      ∨ ¬ C.floor < x := by
    by_cases b : C.floor < x
    · left
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true (((segprefix_root _ _ _ am).2.trans (le_max_left _ _)).trans_lt b)
    · exact .inr b
  unfold kappaCut
  change (if evalLast r.fullRefs < x ∧ r.refs ≠ [] then r.fullRefs else _) = _
  by_cases fast : evalLast r.fullRefs < x ∧ r.refs ≠ []
  · have n : r.fullRefs ≠ [] := by
      intro z
      have e : r.refs=[] := List.append_eq_nil_iff.1 z |>.2
      exact fast.2 e
    have b : r.base < x := by
      have e := stack_last_full r n
      unfold evalLast at fast
      rw [e,Option.getD_some] at fast
      exact fast.1
    rw [if_pos fast,if_pos ((r.floor_le L).trans_lt b)]
    symm
    apply List.filter_eq_self.2
    intro a am
    rcases List.mem_append.1 am with m | m
    · exact decide_eq_true (((segprefix_root _ _ _ m).2.trans (le_max_left _ _)).trans_lt
        ((r.floor_le L).trans_lt b))
    · exact decide_eq_true ((r.bases_le L a (Wilken2021W151StackCriticalWindows.ref_is_base m)).trans_lt b)
  · rw [if_neg fast,← D]
    split
    · rename_i g
      have f := part.resolve_right (fun H => H g)
      rw [Stack.fullRefs,List.filter_append,f,takeWhile_filter (stack_order L).1]
    · rfl

private theorem epsilon_mnf {x : O} (e : IsEps x) : mnfFactors x=[x] := by
  apply mnf_unique (mnf_normal x)
  · exact ⟨by simp,by simp [epsMult₁₉ e,epsP₁₉ e]⟩
  · simp [mnf_prod (epsP₁₉ e)]

theorem global_formula {x : O} (P : IsAddPrincipal x) :
    paperGlobalPrincipal x=evalCut (globalCut x) x := by
  let z := upsilonSeg x
  have G := upsilonSeg_spec x
  have R : x∈range upsilon ↔ x=upsilon (z.1+(z.2:O)) := by
    constructor
    · rintro ⟨i,e⟩
      have j : z.1+(z.2:O)=i := by
        apply le_antisymm
        · exact upsilon_strictMono.le_iff_le.1 (e.symm ▸ G.2.1)
        · exact Order.lt_add_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 (e.symm ▸ G.2.2))
      rw [j,e]
    · intro e
      exact ⟨_,e.symm⟩
  by_cases root : x∈range upsilon
  · rw [paperGlobalPrincipal,if_pos root]
    have zEq := R.1 root
    cases wz : z.2 with
    | zero =>
      change x=evalCut (match z.2 with | 0 => [] | n+1 => _) x
      rw [wz]
      have eq : x=upsilon z.1 := by simpa [wz] using zEq
      have ht : IsEps (upsilon z.1) := upsilon_eps _ (fun e => P.2 (by simp [eq,e,upsilon_zero]))
      have ts : tsExt x=[x] := by
        rw [tsExt_eq_seg (show upsilonSeg x=(z.1,0) from Prod.ext rfl wz),if_pos rfl]
        rw [eq,tsBase_self (.inr ht)]
      have E := (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 x P
      rw [ts] at E
      simpa [evalCut] using E.symm
    | succ n =>
      have xE : IsEps x := zEq.symm ▸ (by rw [wz,Nat.cast_succ,← add_assoc]; exact upsilon_succ_eps _)
      change x=evalCut (match z.2 with | 0 => [] | n+1 => _) x
      rw [wz]
      have Eq : x=upsilon (z.1+↑(n+1 : ℕ)) := zEq.trans (by rw [wz])
      change x=evalCut (if x=upsilon (z.1+↑(n+1 : ℕ)) then segPrefix z.1 n else segPrefix z.1 (n+1)) x
      rw [if_pos Eq]
      have K := kappa_closed_upper (l := z.1) G.1 n
      rw [kappa_fixes_upsilon] at K
      rw [evalCut,epsilon_mnf xE]
      simp only [List.length_singleton,lt_irrefl,and_false,if_false]
      rw [show x=upsilon (z.1+(n:O)+1) from Eq.trans (by rw [Nat.cast_succ,add_assoc])]; exact K.symm
  · rw [paperGlobalPrincipal,if_neg root]
    change (if z.2=0 then kappaPrincipal x else localKappaPrincipal z.1 z.2 [] x)=evalCut (globalCut x) x
    have lo : upsilon (z.1+(z.2:O)) < x := G.2.1.lt_of_ne (fun e => root (R.2 e.symm))
    cases wz : z.2 with
    | zero =>
      rw [if_pos rfl]
      change kappaPrincipal x=evalCut (match z.2 with | 0 => [] | n+1 => _) x
      rw [wz]
      simpa [evalCut,segPrefix,wz] using
        kappa_equals_segment_eval (m := 0) G.1 P (by simpa [wz] using lo) (by have h : x < upsilon (z.1+↑z.2+1) := G.2.2; simpa only [wz,Nat.cast_zero,add_zero] using h.le)
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have nonroot : x≠upsilon (z.1+↑(n+1 : ℕ)) := fun e => root ⟨_,e.symm⟩
      have f : 1+upsilon (z.1+↑(n+1 : ℕ)) < x := by
        rw [← max_root]
        have lo' : upsilon (z.1+↑(n+1 : ℕ)) < x := by simpa only [wz] using lo
        have E : IsEps (upsilon (z.1+↑(n+1 : ℕ))) := by rw [Nat.cast_succ,← add_assoc]; exact upsilon_succ_eps _
        exact max_lt lo' ((one_lt_of_eps E).trans lo')
      change evalCut (kappaCut z.1 (n+1) [] x) x=evalCut (match z.2 with | 0 => [] | n+1 => _) x
      rw [wz]
      change evalCut (kappaCut z.1 (n+1) [] x) x=evalCut (if x=upsilon (z.1+↑(n+1 : ℕ)) then segPrefix z.1 n else segPrefix z.1 (n+1)) x
      rw [if_neg nonroot]
      have f' : 1+upsilon (z.1+(↑n+1)) < x := by simpa only [Nat.cast_succ] using f
      simp [kappaCut,f']

def activeCut {C : Block} (r : Stack C) (x : O) : List O :=
  if C.floor < x then r.fullRefs.filter (fun b => decide (b < x)) else globalCut x

theorem repaired_principal_cut {C : Block} (s : State C) (P : IsAddPrincipal s.x) :
    (localCountableFix s).1=evalCut (activeCut s.stack s.x) s.x := by
  rw [localCountableFix,first_of_principal _ _ P]
  by_cases e : s.stack.fullRefs=[]
  · rw [first,if_pos ⟨e,P⟩,global_formula P]
    unfold activeCut
    split
    · rename_i b
      have z : C.width=0 := by
        have H : segPrefix C.limit C.width=[] := (List.append_eq_nil_iff.1 e).1
        have eq := congrArg List.length H
        rw [Wilken2021.segPrefix_length] at eq
        exact eq
      have seg : upsilonSeg s.x=(C.limit,C.width) := upsilonSeg_unique C.valid
        ((le_max_left _ _).trans b.le)
        ((s.inside.trans_eq (s.stack.shared_inf s.legal)).trans_eq (upsilon_add_one _).symm)
      have nil : globalCut s.x=[] := by unfold globalCut; rw [seg,z]
      rw [nil,e]
      rfl
    · rfl
  · rw [first,if_neg (fun q => e q.1),principalκ,if_neg e]
    change evalCut (kappaCut C.limit C.width s.stack.refs s.x) s.x =
      evalCut (activeCut s.stack s.x) s.x
    rw [exact_cut s.legal]
    rfl

theorem principal_outside_scope {C : Block} (s : State C) (P : IsAddPrincipal s.x)
    (bound : s.x ≤ C.floor) : (localCountableFix s).1=paperGlobalPrincipal s.x := by
  rw [repaired_principal_cut s P,activeCut,if_neg bound.not_gt,global_formula P]

theorem principal_same_strict_refs {C D : Block} (s : State C) (t : State D)
    (sx : s.x=t.x) (P : IsAddPrincipal s.x)
    (ls : C.floor < s.x) (lt : D.floor < t.x)
    (Q : s.stack.fullRefs.filter (fun b => decide (b < s.x))=
      t.stack.fullRefs.filter (fun b => decide (b < t.x))) :
    (localCountableFix s).1=(localCountableFix t).1 := by
  rw [repaired_principal_cut s P,repaired_principal_cut t (sx ▸ P),activeCut,activeCut,
    if_pos ls,if_pos lt,Q,sx]

#print axioms exact_cut
#print axioms global_formula
#print axioms repaired_principal_cut
#print axioms principal_outside_scope
#print axioms principal_same_strict_refs
end
end LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
