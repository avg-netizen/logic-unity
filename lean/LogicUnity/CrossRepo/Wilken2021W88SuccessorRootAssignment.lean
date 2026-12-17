import LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands

namespace LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (value valueAt indexValue tailValue evalArgument)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth (Block Stack)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu_principal)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (nuPrincipal)
noncomputable section

private abbrev root (l : O) : O := upsilon (l+1)

def oneCell (a : O) : IndexChain := ⟨[[a]],by simp,by simp⟩
def twoCells (a b : O) : IndexChain := ⟨[[a,b]],by simp,by simp⟩

private theorem root_p (l : O) : IsAddPrincipal (root l) := epsP₁₉ (upsilon_succ_eps l)
private theorem root_end (l : O) : tEnd (root l)=root l :=
  tEnd_of_principal (root_p l).1 (root_p l).2

private theorem first_l {l : O} (L : l=0 ∨ IsSuccLimit l) (c : IndexChain)
    (head : firstVal c.rows=root l) : (initialSegment c.rows).1=l := by
  change (upsilonSeg (firstVal c.rows)).1=l
  rw [head,upsilonSeg_unique (m := 1) L (by simp) (by simpa [add_assoc] using upsilon_strictMono (lt_add_one (l+1)))]

private theorem is_segmented {l : O} (L : l=0 ∨ IsSuccLimit l) (c : IndexChain) {r : List O}
    (h : c.rows=[root l::r]) (pos : ∀ b∈r, b≠0) : Segmented c := by
  have a : firstVal c.rows=root l := by rw [h]; rfl
  have ll := first_l L c a
  unfold Segmented
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [ll,a]; exact (upsilon_strictMono (lt_add_one l)).le
  · rw [ll,a]
  · rw [ll,a]
    exact fun e => ((upsilon_strictMono (lt_add_one l)).ne' e).elim
  · right
    intro row hr t ht
    have eq : row=root l::r := by simpa [h] using hr
    rw [eq] at ht
    rcases List.mem_cons.1 ht with e|m
    · exact e.trans_ne (root_p l).2
    · exact pos t m
  · rw [h]
    simp [headSegments]
  · rw [h]
    simp [headSegments,assoc]

private theorem singleton_tracking {l : O} (L : l=0 ∨ IsSuccLimit l) : Tracking (oneCell (root l)) := by
  refine .intro _ ⟨by simp [NuRegularRows,oneCell],is_segmented L _ rfl (by simp),?_,?_⟩ ?_ ?_
  · intro i lo hi w
    have e : i=1 := by change i ≤ 1 at hi; omega
    subst i
    change 1 < (1:ℕ) at w
    omega
  · intro i lo hi; change i < 1 at hi; omega
  · intro q e
    obtain ⟨⟨i,j⟩,p,eq,ne⟩ := e
    have ii : i=0 := by
      by_contra h
      have E : ([[(root l)]] : Grid)[i]?=none := List.getElem?_eq_none (by simp; omega)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,E] at p
    subst i
    have jj : j=0 := by
      by_contra h
      have E : ([root l] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,E] at p
    subst j
    exact (ne (eq.trans rfl)).elim
  · intro _ p H
    obtain ⟨x,y,_,hy,_⟩ := H.1.1
    have E : entryAt (oneCell (root l)).rows p.1 (p.2+1)=none := by
      cases n : p.1 with
      | zero =>
        change ([root l] : List O)[p.2+1]?=none
        exact List.getElem?_eq_none (by simp)
      | succ k => simp [entryAt,oneCell]
    rw [E] at hy
    contradiction

theorem two_cell_tracking {l b : O} (L : l=0 ∨ IsSuccLimit l) (bp : IsAddPrincipal b)
    (bd : b ≤ root l) : Tracking (twoCells (root l) b) := by
  let c := twoCells (root l) b
  refine .intro _ ⟨?_,is_segmented L c rfl (by simp [bp.2]),?_,?_⟩ ?_ ?_
  · have M : b ≤ segmentMu (root l) := by rw [segmentMu_endpoint]; exact bd.trans (upsilon_strictMono (lt_add_one (l+1))).le
    have ae : IsEps (root l) := upsilon_succ_eps l
    simpa [NuRegularRows,c,twoCells,NuEdge,root_end] using And.intro ae M
  · intro i lo hi w
    change i ≤ 1 at hi
    have eq : i=1 := by omega
    subst i
    have no : ¬ (candidates c.rows 1).Nonempty := by
      rintro ⟨p,h⟩
      obtain ⟨row,e,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex p)∈candidates c.rows 1 from h)
      omega
    have ll := first_l L c rfl
    have sig : signature c.rows=[] := by
      have g : ¬root l<upsilon l := (upsilon_strictMono (lt_add_one l)).not_gt
      unfold signature
      rw [ll]
      simp [c,twoCells,assoc,headVal,scan,root_end,g]
    rw [unit_virtual no]
    unfold fallback
    simp [sig,ll]
    change 1+upsilon l < tEnd (root l)
    rw [root_end]
    exact (root_p l).1 (one_lt_of_eps (upsilon_succ_eps _)) (upsilon_strictMono (lt_add_one l))
  · intro i lo hi; change i < 1 at hi; omega
  · intro q e
    obtain ⟨⟨i,j⟩,p,eq,ne⟩ := e
    have ii : i=0 := by
      by_contra h
      have E : c.rows[i]?=none := List.getElem?_eq_none (by change 1 ≤ i; omega)
      change (entryAt c.rows i j).isSome=true at p
      simp [entryAt,E] at p
    subst i
    have jj : j < 2 := by
      by_contra! h
      have E : ([root l,b] : List O)[j]?=none := List.getElem?_eq_none (by simpa using h)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,twoCells,E] at p
    have P : j=0 ∨ j=1 := by omega
    rcases P with rfl|rfl
    · have e : q=oneCell (root l) := by cases q; simpa [indexPrefix,c,twoCells,oneCell] using eq
      exact e.symm ▸ singleton_tracking L
    · exact (ne (eq.trans rfl)).elim
  · intro h
    change (2:ℕ)=1 at h
    omega

theorem evaluate_two_cells {l b : O} (L : l=0 ∨ IsSuccLimit l) (ac : root l < ω₁)
    (p : IsAddPrincipal b) (bl : 1 < b) (bd : b ≤ root l) :
    value countableOps (twoCells (root l) b).rows=root l*b := by
  let a := root l
  let c := twoCells a b
  let C : Block := ⟨l,1,L,by simpa [a,root,max_eq_left (one_lt_of_eps (upsilon_succ_eps l)).le] using ac⟩
  let S : Scope [a] := ⟨C,.unit,trivial,by simp [Stack.fullRefs,Stack.refs,C,segPrefix,a]⟩
  have A : S.stack.base=a := by
    simp [S,Stack.base,C,Block.floor,a,max_eq_left (one_lt_of_eps (upsilon_succ_eps l)).le]
  have M : b ≤ S.stack.μ := by
    change b ≤ infOp (S.stack.base)
    rw [A]
    exact (bd.trans_lt (lt_infOp (.inr (upsilon_succ_eps l)))).le
  have N : countableOps.nu [a] b=a*b := by
    change countableNu [a] b=a*b
    rw [countableNu_local (by simp) S M,fullNu_principal _ _ _ _ p bl]
    change LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO ([a]++[b])=a*b
    have TS := (thm_3_36_quot L 0 p bl (by simpa [a,root] using bd)).1
    simp [segPrefix] at TS
    change tsExt (a*b)=[a,b] at TS
    change LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO [a,b]=a*b
    rw [← TS]
    exact (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _
      (eval_mul_principal (root_p l) p)
  have K : countableOps.kappa [] a=a := by
    change (countablePair [] a).1=a
    rw [countablePair_global _ ac,global_root ac ⟨l+1,rfl⟩]
  change valueAt countableOps [[a,b]] 1 2=a*b
  have e1 : indexValue countableOps [[a,b]] 1 1=a := by
    change countableOps.kappa [] a=a
    exact K
  have e2 : tailValue countableOps [[a,b]] 1 1=a := by
    change countableOps.kappa [] (tEnd a)=a
    rw [root_end]
    exact K
  have e3 : indexValue countableOps [[a,b]] 1 2=a*b := by
    have E : ers [[a,b]] 1 2=[a] := by
      rw [ers_row_entry _ le_rfl le_rfl]
      have no : ¬ (candidates [[a,b]] 1).Nonempty := by
        rintro ⟨p,h⟩
        obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex p)∈candidates [[a,b]] 1 from h)
        omega
      have Z : (unit [[a,b]] 1).address.2=0 := by rw [unit_virtual no]; exact fallback_zero_column _ _
      have ll := first_l L c rfl
      have sig : signature [[a,b]]=[] := by
        change signature c.rows=[]
        have g : ¬root l<upsilon l := (upsilon_strictMono (lt_add_one l)).not_gt
        unfold signature
        rw [ll]
        simp [c,twoCells,assoc,headVal,scan,root_end,g,a]
      rw [rs_virtual _ le_rfl _ Z]
      simp [virtualRefs,sig,rowRefs,rowAt,root_end,a]
    change countableOps.nu (ers [[a,b]] 1 2) b=a*b
    rw [E,N]
  rw [valueAt,valueAt,e1,e2,e3]
  have G : a ≤ a*b := by simpa using mul_le_mul_of_nonneg_left bl.le (zero_le (a := a))
  simp [valueAt,Ordinal.add_sub_cancel_of_le G]

theorem assign_principal_band {l z : O} (L : l=0 ∨ IsSuccLimit l) (ac : root l < ω₁)
    (zp : IsAddPrincipal z) (lo : root l < z) (hi : z ≤ root l*root l) :
    ∃! b : O, IsAddPrincipal b ∧ 1 < b ∧ b ≤ root l ∧ Tracking (twoCells (root l) b) ∧
      value countableOps (twoCells (root l) b).rows=z := by
  let a := root l
  obtain ⟨eq,p,bl,_⟩ := principal_quotient (root_p l) zp lo
  have bd : z/a ≤ a := (mul_le_mul_iff_of_pos_left (root_p l).2.bot_lt).1 (eq.trans_le hi)
  refine ⟨z/a,⟨p,bl,bd,two_cell_tracking L p bd,(evaluate_two_cells L ac p bl bd).trans eq⟩,?_⟩
  intro b ⟨p,bl,bd,_,ev⟩
  exact (mul_left_cancel₀ (root_p l).2) ((evaluate_two_cells L ac p bl bd).symm.trans (ev.trans eq.symm))

end
end LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
open LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
#print axioms two_cell_tracking
#print axioms evaluate_two_cells
#print axioms assign_principal_band
