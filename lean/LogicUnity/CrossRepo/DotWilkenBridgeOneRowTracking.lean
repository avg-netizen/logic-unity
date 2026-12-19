import LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration
import LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
import LogicUnity.CrossRepo.Wilken2021W63TrackingDepth

namespace LogicUnity.CrossRepo.DotWilkenBridgeOneRowTracking
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W48IndexSegmentation hiding O
open Wilken2021W49UnitsBases
open Wilken2021W50CriticalKappa
open Wilken2021W52TrackingChain
open Wilken2021W53EvaluationReferences
open Wilken2021W54TrackingEvaluation
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W88SuccessorRootAssignment (oneCell twoCells)
open Wilken2021W63TrackingDepth (rs_core_first)
open Wilken2021W37FullLocalNu hiding O

private theorem first_segment_zero {c : IndexChain} {a : O} {r : List O}
    (C : c.rows=[a::r]) (ai : a < infOp 1) :
    (initialSegment c.rows).1=0 := by
  have Z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
  change (upsilonSeg (firstVal c.rows)).1=0
  rw [C]
  change (upsilonSeg a).1=0
  rw [Z]

private theorem segmented_first {c : IndexChain} {a : O} {r : List O}
    (C : c.rows=[a::r]) (ab : 0<a) (ai : a < infOp 1) (R : ∀ x∈r, x≠0) :
    Segmented c := by
  have I := first_segment_zero C ai
  have V : firstVal c.rows=a := by rw [C]; rfl
  unfold Segmented
  dsimp only
  rw [I,V]
  refine ⟨by rw [upsilon_zero]; exact ab.le, by simpa [upsilon_one] using ai.le,?_,?_,?_,?_⟩
  · rw [upsilon_zero]
    exact fun e=> (ab.ne' e).elim
  · right
    intro row H z hz
    have H : row=a::r := by simpa [C] using H
    rw [H] at hz
    rcases List.mem_cons.1 hz with h|h
    · exact h.trans_ne ab.ne'
    · exact R z h
  · rw [C]; simp [headSegments]
  · rw [C]; simp [headSegments,assoc]

private theorem no_unit_candidate_first (r : Grid) : ¬(candidates r 1).Nonempty := by
  rintro ⟨p,h⟩
  obtain ⟨row,e,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex p)∈candidates r 1 from h)
  omega

private theorem proper_prefix_single_impossible {a : O} {p : IndexChain}
    (H : ProperPrefix p.rows (oneCell a).rows) : False := by
  obtain ⟨⟨i,j⟩,p0,E,ne⟩ := H
  have ii : i=0 := by
    by_contra h
    have B : ([[a]] : Grid)[i]?=none := List.getElem?_eq_none (by simp; omega)
    simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,B] at p0
  subst i
  have jj : j=0 := by
    by_contra h
    have B : ([a] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
    simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,B] at p0
  subst j
  exact ne (E.trans rfl)

theorem core_oneCell_tracking {a : O} (a0 : 0<a) (ai : a < infOp 1) :
    Tracking (oneCell a) := by
  refine .intro _ ⟨by simp [NuRegularRows,oneCell],segmented_first rfl a0 ai (by simp),?_,?_⟩ ?_ ?_
  · intro i lo hi w
    have e : i=1 := by change i≤1 at hi; omega
    subst i
    change 1<(1:ℕ) at w
    omega
  · intro i lo hi; change i<1 at hi; omega
  · intro q H; exact (proper_prefix_single_impossible H).elim
  · intro _ p H
    obtain ⟨x,y,_,hy,_⟩ := H.1.1
    have E : entryAt (oneCell a).rows p.1 (p.2+1)=none := by
      cases hp : p.1 with
      | zero =>
        change ([a] : List O)[p.2+1]?=none
        exact List.getElem?_eq_none (by simp)
      | succ k => simp [entryAt,oneCell]
    rw [E] at hy
    cases hy

theorem core_twoCells_tracking {a b : O} (e : IsEps a) (ai : a < infOp 1)
    (b0 : 0<b) (M : b≤muBase 1 a) :
    Tracking (twoCells a b) := by
  let c := twoCells a b
  have a1 := one_lt_of_eps e
  have a0 := zero_lt_one.trans a1
  have ea : tEnd a=a := tEnd_of_principal (principal_of_eps e) a0.ne'
  refine .intro _ ⟨?_,segmented_first rfl a0 ai (by simp [b0.ne']),?_,?_⟩ ?_ ?_
  · have T : b≤segmentMu a := (segmentMu_one_of a1 ai).symm ▸ M
    simpa [NuRegularRows,c,twoCells,NuEdge,ea] using And.intro e T
  · intro i lo hi w
    have eq : i=1 := by change i≤1 at hi; omega
    subst i
    have L := first_segment_zero (c:=c) (r:=[b]) rfl ai
    have sig : signature c.rows=[] := by
      unfold signature
      rw [L]
      simp [c,twoCells,assoc,headVal,scan,ea,upsilon_zero]
    rw [unit_virtual (no_unit_candidate_first c.rows)]
    unfold fallback
    simp [sig,L,upsilon_zero]
    change 1<tEnd a
    rwa [ea]
  · intro i lo hi; change i<1 at hi; omega
  · intro q H
    obtain ⟨⟨i,j⟩,p,eq,ne⟩ := H
    have ii : i=0 := by
      by_contra h
      have E : c.rows[i]?=none := List.getElem?_eq_none (by change (1:ℕ) ≤ i; omega)
      change (entryAt c.rows i j).isSome=true at p
      simp [entryAt,E] at p
    subst i
    have jj : j<2 := by
      by_contra! h
      have E : ([a,b] : List O)[j]?=none := List.getElem?_eq_none (by simpa using h)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,twoCells,E] at p
    have P : j=0 ∨ j=1 := by omega
    rcases P with rfl|rfl
    · have e : q=oneCell a := by cases q; simpa [indexPrefix,c,twoCells,oneCell] using eq
      exact e.symm ▸ core_oneCell_tracking a0 ai
    · exact (ne (eq.trans rfl)).elim
  · intro h
    change (2:ℕ)=1 at h
    omega

set_option pp.fullNames true in
#print axioms core_oneCell_tracking
set_option pp.fullNames true in
#print axioms core_twoCells_tracking


theorem first_sector_oneCell_core_kappa {a : O} (e : IsEps a) (ai : a < infOp 1) :
    coreOps.kappa [] a=eval [a] := by
  have S : CoreKappaScope [] a := ⟨trivial,ai.le,ai⟩
  change (corePair [] a).1=_
  rw [corePair,dif_pos S]
  let s : State := ⟨.unit,a,trivial,ai.le,ai⟩
  change (kappaDepth s).1=_
  have W := kappaDepth_epsilon s e (one_lt_of_eps e)
  rw [W]
  change kappaPrincipal a=_
  have lo : upsilon (0+(0:O))<a := by simp [upsilon_zero]; exact zero_lt_one.trans (one_lt_of_eps e)
  have hi : a≤upsilon (0+(0:O)+1) := by simpa [upsilon_one] using ai.le
  rw [kappa_equals_segment_eval (m:=0) (.inl rfl) (epsP₁₉ e) lo hi]
  rfl

theorem first_sector_twoCells_evaluate {a b : O} (e : IsEps a) (ai : a < infOp 1)
    (V : eval [a]≤coreOps.nu [a] b) :
    value coreOps (twoCells a b).rows=coreOps.nu [a] b := by
  let c := twoCells a b
  have I := first_segment_zero (c:=c) (r:=[b]) rfl ai
  have T : tEnd a=a := tEnd_of_principal (principal_of_eps e)
    (zero_lt_one.trans (one_lt_of_eps e)).ne'
  have R : rs c.rows 1 1=[a] := by
    rw [rs_core_first c.rows I]
    change [tEnd a]=[a]
    rw [T]
  have E : ers c.rows 1 2=[a] := by simpa [ers,ref] using R
  have E₁ : indexValue coreOps c.rows 1 1=coreOps.kappa [] a := rfl
  have E₂ : tailValue coreOps c.rows 1 1=coreOps.kappa [] a := by
    change coreOps.kappa [] (tEnd a)=_
    rw [T]
  have E₃ : indexValue coreOps c.rows 1 2=coreOps.nu [a] b := by
    change coreOps.nu (ers c.rows 1 2) b=_
    rw [E]
  have K := first_sector_oneCell_core_kappa e ai
  change valueAt coreOps c.rows 1 2=_
  rw [valueAt,valueAt]
  simp only [valueAt,zero_add,E₁,E₂,E₃,K]
  exact Ordinal.add_sub_cancel_of_le V

set_option pp.fullNames true in
#print axioms first_sector_oneCell_core_kappa
set_option pp.fullNames true in
#print axioms first_sector_twoCells_evaluate


theorem first_sector_actual_nu_ge_root {a : O} (e : IsEps a) (ai : a < infOp 1) :
    ∀ b≤muBase 1 a, eval [a]≤coreOps.nu [a] b := by
  have a1 := one_lt_of_eps e
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,ai,ai.le,ai.le⟩
  have root : IsExtTS [a] := by
    refine ⟨0,?_⟩
    have T := principal_segment_ts (m:=0) (l:=0) (.inl rfl) (epsP₁₉ e)
      (by simpa [upsilon_zero] using zero_lt_one.trans a1)
      (by simpa [upsilon_one] using ai.le)
    exact T
  have r : IsLamRS 0 [a] := (Stack.refs_lam legal)
  let F := fullNu [a] a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2)
  have H : ∀ b≤muBase 1 a, eval [a]≤F b := by
    intro b
    induction b using Ordinal.lt_wf.induction with
    | h b IH =>
      intro B
      change eval [a]≤fullNu [a] a (fun y => (corePair [a] y).1)
        (fun y => (corePair [a] y).2) b
      rw [fullNu.eq_def]
      split
      · exact le_rfl
      split
      · rename_i hb
        have bs : b≤segmentMu a := by rwa [segmentMu_one_of a1 ai]
        have T : IsExtTS ([a]++[b]) := by
          refine ⟨0,?_⟩
          exact (nu_domain (s:=[]) r b).2 ⟨hb.1,hb.2,bs⟩
        exact ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ root T |>.1
          (SeqLexLT.of_prefix [a] (by simp))).le
      split
      · rename_i X
        have L : X.choose<b := (lt_add_one X.choose).trans_eq X.choose_spec.symm
        exact (IH X.choose L (L.le.trans B)).trans (le_self_add.trans le_self_add)
      · dsimp only
        split
        · rename_i P
          exact (IH _ P.1 (P.1.le.trans B)).trans (le_self_add.trans le_self_add)
        · exact le_rfl
  intro b B
  have S : CoreNuScope [a] b := ⟨by simp,legal,B⟩
  change eval [a]≤(if CoreNuScope [a] b then F b else 0)
  rw [if_pos S]
  exact H b B

theorem first_sector_admitted_twoCells_evaluate {a b : O}
    (e : IsEps a) (ai : a < infOp 1) (B : b≤muBase 1 a) :
    value coreOps (twoCells a b).rows=coreOps.nu [a] b :=
  first_sector_twoCells_evaluate e ai (first_sector_actual_nu_ge_root e ai b B)

set_option pp.fullNames true in
#print axioms first_sector_actual_nu_ge_root
set_option pp.fullNames true in
#print axioms first_sector_admitted_twoCells_evaluate
end LogicUnity.CrossRepo.DotWilkenBridgeOneRowTracking
