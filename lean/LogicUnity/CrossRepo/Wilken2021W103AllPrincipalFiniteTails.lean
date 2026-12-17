import LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
import LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment

namespace LogicUnity.CrossRepo.Wilken2021W103AllPrincipalFiniteTails
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (value valueAt indexValue)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
open LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment (oneCell)
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking
open LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
open LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
noncomputable section

private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO
private abbrev repaired := LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336

private theorem unit_root (l : O) : 1+upsilon l=max (upsilon l) 1 := by
  by_cases z : l=0
  · simp [z,upsilon_zero]
  · have E := upsilon_eps l z
    rw [max_eq_left (one_lt_of_eps E).le,(epsP₁₉ E).1.add_eq_right (one_lt_of_eps E)]

private theorem one_seg : upsilonSeg (1:O)=(0,0) :=
  upsilonSeg_eq_zero_iff.2 ((lt_infOp (.inl rfl)).trans_eq upsilon_one.symm)
private theorem nat_seg (n : ℕ) : upsilonSeg (n:O)=(0,0) :=
  upsilonSeg_eq_zero_iff.2 ((natCast_lt_omega0 n).trans_le
    ((omega0_le_of_opow_self (opow_infOp (.inl rfl))).trans_eq upsilon_one.symm))

private theorem finite_end (n : ℕ) (p : 0 < n) : tEnd (n:O)=1 := by
  have e : (n:O)=1*((n-1:ℕ)+1:O) := by
    rw [one_mul]
    have Q : n-1+1=n := by omega
    exact (congrArg (fun k : ℕ => (k:O)) Q).symm.trans (Nat.cast_succ _)
  exact tEnd_eq isPrincipal_add_one one_ne_zero e

private theorem singleton_unit_at {l b : O} (h : IsLamTS l [b]) (n : ℕ) (p : 0 < n) :
    (unit [[b],[(n:O)]] 1).value=max (upsilon l) 1 := by
  have no : ¬ (candidates [[b],[(n:O)]] 1).Nonempty := by
    rintro ⟨q,hq⟩
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1
      (show toLex (ofLex q)∈candidates [[b],[(n:O)]] 1 from hq)
    omega
  rw [unit_virtual no,fallback,appended_signature h (by simp) n p]
  have E : (initialSegment [[b],[(n:O)]]).1=l := row_initial_limit h
  change 1+upsilon (initialSegment [[b],[(n:O)]]).1=_
  rw [E,unit_root]

private theorem singleton_band {l b : O} (h : IsLamTS l [b]) :
    IsAddPrincipal b ∧ upsilon l ≤ b ∧ b ≤ upsilon (l+1) := by
  obtain ⟨pr,_,lo,hi,_⟩ := ts_row_geometry h
  exact ⟨pr b (by simp),lo,hi⟩

private theorem eps_quotient_self {u b : O} (bE : IsEps b) (u1 : 1 ≤ u) (ub : u < b) : b/u=b := by
  have bp := epsP₁₉ bE
  have up := zero_lt_one.trans_le u1
  have x : u*b ≤ b := ((isNormal_mul_right up).le_iff_forall_le (isSuccLimit_of_eps bE)).2
    (fun a ha => ((epsMult₁₉ bE).1 ub ha).le)
  have y : b ≤ u*b := le_mul_of_one_le_left zero_le u1
  have e : u*b=b := le_antisymm x y
  exact (congrArg (·/u) e.symm).trans (Ordinal.mul_div_cancel b up.ne')

theorem singleton_log_depth {l b : O} (h : IsLamTS l [b]) (bc : b < ω₁) {n : ℕ}
    (qfinite : log ω (b/max (upsilon l) 1) < (n:O)) :
    (globalFix b bc).2=log ω (b/max (upsilon l) 1) := by
  let u := max (upsilon l) 1
  obtain ⟨bp,lo,hi⟩ := singleton_band h
  have ub : u ≤ b := max_le lo (one_le_iff_pos.2 bp.2.bot_lt)
  have nr : ¬ (u < b ∧ IsEps b) := by
    rintro ⟨e,B⟩
    have Q := eps_quotient_self B (le_max_right _ _) e
    have m : log ω b=b := (congrArg (log ω) B).symm.trans (log_opow one_lt_omega0 b)
    change log ω (b/u) < (n:O) at qfinite
    rw [Q,m] at qfinite
    exact ((natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self B)).not_gt qfinite
  have interior : b < upsilon (l+1) := hi.lt_of_ne (fun E => nr
    ⟨max_lt ((upsilon_strictMono (lt_add_one l)).trans_eq E.symm)
      ((one_lt_of_eps (upsilon_succ_eps l)).trans_eq E.symm),
      E.symm ▸ upsilon_succ_eps l⟩)
  have seg : upsilonSeg b=(l,0) := upsilonSeg_unique h.1 (by simpa using lo) (by simpa using interior)
  let S := rootState b bc
  have base : S.stack.base=u := by simp [S,rootState,Stack.base,Block.floor,blockOf,seg,u]
  rcases ub.eq_or_lt with e | lt
  · have bs : S.x=S.stack.base := e.symm.trans base.symm
    have W {C : Block} (s : State C) (b : (y : O) → y < C.floor → O)
        (p : IsAddPrincipal s.x) (h : s.x=s.stack.base) : (localFix b s).2=0 := by
      rw [localFix_unfold,repairedBody,body]
      have V : s.x=1 ∨ s.x=s.stack.base := Or.inr h
      simp [selectPlan,p.2,p,V]
    rw [globalFix_unfold bc bp.2,localCountableFix,W _ _ bp bs]
    change (0:O)=log ω (b/u)
    rw [e,Ordinal.div_self bp.2,log_one_right]
  · have no : ¬ IsEps S.x := fun e => nr ⟨lt,e⟩
    have up : S.stack.base < S.x := base.trans_lt lt
    rw [globalFix_unfold bc bp.2,localCountableFix,fixed_log _ _ bp up no]
    let q := log ω (b/u)
    have qO : q < ω := qfinite.trans (natCast_lt_omega0 n)
    obtain ⟨k,K⟩ := lt_omega0.1 qO
    let H := current_quotient_guard
      (LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy S.stack.bases (S.stack.bases_E S.legal))
      (S.stack.baseE S.legal) (S.stack.countable_base S.legal) up S.inside bp no
    change (localCountableFix (S.cut _ H.1)).total=q
    have nx : (S.cut _ H.1).x=(k:O) := by
      change log ω (S.x/S.stack.base)=_
      rw [base]
      exact K
    have F := fixed_nat (fun y hy => (globalFix y (hy.trans (blockOf b bc).small)).2) k (S.cut _ H.1) nx
    change localCountableFix _=_ at F
    rw [F,Pair.total,add_zero,← K]

private theorem singleton_grid {l x : O} (L : l=0 ∨ IsSuccLimit l) (xp : x≠0)
    (lo : upsilon l ≤ x) (hi : x < upsilon (l+1)) : Tracking (oneCell x) := by
  have seg : upsilonSeg x=(l,0) := upsilonSeg_unique L (by simpa using lo) (by simpa using hi)
  refine .intro _ ⟨by simp [NuRegularRows,oneCell],?_,?_,?_⟩ ?_ ?_
  · have l' : (initialSegment [[x]]).1=l := congrArg Prod.fst seg
    unfold Segmented
    change upsilon (initialSegment [[x]]).1 ≤ x ∧ x ≤ upsilon ((initialSegment [[x]]).1+1) ∧ _
    rw [l']
    exact ⟨lo,hi.le,fun _ => ⟨x,rfl⟩,.inr (by simpa [oneCell] using xp),by simp [headSegments,oneCell],by simp [headSegments,assoc,oneCell]⟩
  · intro i a b w
    have h : i=1 := by change i ≤ 1 at b; omega
    subst i; change 1 < (1:ℕ) at w; omega
  · intro i lo hi
    change i < 1 at hi
    omega
  · intro q H
    obtain ⟨⟨i,j⟩,m,p,ne⟩ := H
    have i0 : i=0 := by
      by_contra e
      have ee : ([[x]] : Grid)[i]?=none := List.getElem?_eq_none (by simp; omega)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,ee] at m
    subst i
    have j0 : j=0 := by
      by_contra e
      have ee : ([x] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
      simp [Wilken2021W48IndexSegmentation.dom,entryAt,oneCell,ee] at m
    subst j
    exact (ne (p.trans rfl)).elim
  · intro _ p H
    obtain ⟨u,v,_,hv,_⟩ := H.1.1
    have no : entryAt [[x]] p.1 (p.2+1)=none := by
      cases i : p.1 with
      | zero => exact List.getElem?_eq_none (by simp)
      | succ i => simp [entryAt]
    change entryAt [[x]] p.1 (p.2+1)=some v at hv
    rw [no] at hv
    contradiction

private theorem finite_rows_tracking {l b : O} (h : IsLamTS l [b]) (n : ℕ) (np : 0 < n)
    (fits : (n:O) < log ω (b/max (upsilon l) 1)+1) :
    Tracking (addFinite [b] n (by simp)) := by
  obtain ⟨bp,lo,hi⟩ := singleton_band h
  let c := addFinite [b] n (by simp)
  have F := row_initial_limit h
  have eB := tEnd_of_principal bp.1 bp.2
  refine .intro _ ⟨?_,?_,?_,?_⟩ ?_ ?_
  · intro row rm
    change row∈[[b],[(n:O)]] at rm
    simp at rm
    rcases rm with rfl|rfl <;> simp
  · unfold Segmented
    change upsilon (initialSegment [[b]]).1 ≤ b ∧ b ≤ upsilon ((initialSegment [[b]]).1+1) ∧ _
    rw [F]
    refine ⟨lo,hi,?_,?_,?_,?_⟩
    · intro eq
      change b=upsilon (initialSegment [[b]]).1 at eq
      rw [F] at eq
      have p : b=max (upsilon l) 1 := by
        rw [← eq,max_eq_left (one_le_iff_pos.2 bp.2.bot_lt)]
      have f : log ω (b/max (upsilon l) 1)=0 := by rw [← p,Ordinal.div_self bp.2,log_one_right]
      rw [f,zero_add] at fits
      exact (fits.not_ge (by exact_mod_cast np)).elim
    · right
      intro row R a m
      change row∈[[b],[(n:O)]] at R
      simp at R
      rcases R with rfl|rfl
      · exact (List.mem_singleton.1 m).trans_ne bp.2
      · have T : (n:O)≠0 := by exact_mod_cast (Nat.ne_of_gt np)
        exact (List.mem_singleton.1 m).trans_ne T
    · have Q : segLE (upsilonSeg (n:O)) (initialSegment [[b],[(n:O)]]) := by rw [nat_seg]; exact bot_le
      simpa [c,addFinite,headSegments,headVal] using Q
    · have Q : segLE (upsilonSeg (tEnd (n:O))) (initialSegment [[b],[(n:O)]]) := by rw [finite_end n np,show upsilonSeg (1:O)=(0,0) by simpa using nat_seg 1]; exact bot_le
      simpa [c,addFinite,assoc,headSegments,headVal] using Q
  · intro i lo hi w
    change i ≤ 2 at hi
    have H : i=1 ∨ i=2 := by omega
    rcases H with rfl|rfl <;> change 1 < (1:ℕ) at w <;> omega
  · intro i lo hi
    change i < 2 at hi
    have I : i=1 := by omega
    subst i
    have eq : critical c.rows 1=log ω (b/max (upsilon l) 1)+1 := by
      unfold critical
      have w : (rowAt c.rows 1).length ≤ 1 := le_rfl
      rw [if_pos w]
      change log ω (tEnd b/(unit [[b],[(n:O)]] 1).value)+1=_
      rw [eB,singleton_unit_at h n np]
    rw [eq]
    refine ⟨fits,fun _ E e => (natCast_lt_omega0 n).not_ge ?_⟩
    change IsEps (tEnd b) at E
    change (n:O)=tEnd b at e
    exact (omega0_le_of_opow_self E).trans_eq e.symm
  · intro q H
    obtain ⟨⟨i,j⟩,m,eq,N⟩ := H
    change (entryAt c.rows i j).isSome=true at m
    have I : i=0 ∨ i=1 := by
      by_contra v
      have E : c.rows[i]?=none := List.getElem?_eq_none (by change 2 ≤ i; omega)
      simp [entryAt,E] at m
    rcases I with rfl|rfl
    · have jz : j=0 := by
        by_contra jz
        have E : ([b] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
        change (([b] : List O)[j]?).isSome=true at m
        simp [E] at m
      subst j
      have rows : q.rows=[[b]] := eq.trans rfl
      have e : q=singleRow [b] (by simp) := by cases q; simpa [singleRow] using rows
      exact e.symm ▸ principal_tracking h (by simp)
    · have jz : j=0 := by
        by_contra jz
        have E : ([(n:O)] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
        change (([(n:O)] : List O)[j]?).isSome=true at m
        simp [E] at m
      subst j
      exact (N (eq.trans rfl)).elim
  · intro _ p H
    obtain ⟨x,y,_,hy,_⟩ := H.1.1
    have E : entryAt c.rows p.1 (p.2+1)=none := by
      cases h1 : p.1 with
      | zero => exact List.getElem?_eq_none (by simp)
      | succ i =>
        cases i with
        | zero => exact List.getElem?_eq_none (by simp)
        | succ i => simp [entryAt,c,addFinite]
    change entryAt c.rows p.1 (p.2+1)=some y at hy
    rw [E] at hy
    contradiction

theorem finite_singleton_inverse {l b : O} (h : IsLamTS l [b]) (bc : b < ω₁)
    (n : ℕ) (np : 0 < n) : ∃ c : IndexChain, Tracking c ∧ value fixedOps c.rows=ev [b]+n := by
  obtain ⟨bp,lo,hi⟩ := singleton_band h
  let q := log ω (b/max (upsilon l) 1)
  have rootVal := principal_row_value h (by simp [bc]) (by simp)
  rcases le_or_gt (n:O) q with fit|overflow
  · let c := addFinite [b] n (by simp)
    refine ⟨c,finite_rows_tracking h n np (Order.lt_add_one_iff.2 fit),?_⟩
    change valueAt fixedOps [[b],[(n:O)]] 2 1=_
    rw [valueAt,first_value_unchanged h (by simp) n np]
    have nc := (natCast_lt_omega0 n).trans omega0_lt_omega_one
    have Q : indexValue fixedOps [[b],[(n:O)]] 2 1=(n:O) := by
      change (trackingPair [] (n:O)).1=_
      rw [trackingPair,if_pos rfl,dif_pos nc,global_nat]
    rw [Q]
    change value fixedOps [[b]]+(n:O)=_
    rw [rootVal]
  · obtain ⟨k,ke⟩ := lt_omega0.1 (overflow.trans (natCast_lt_omega0 n))
    have kn : k < n := Nat.cast_lt.1 (ke.symm ▸ overflow)
    let x := b+((n-k:ℕ):O)
    have xp : x≠0 := (bp.2.bot_lt.trans_le le_self_add).ne'
    have b_lt : b < upsilon (l+1) := hi.lt_of_ne (fun e => by
      have E : IsEps b := e.symm ▸ upsilon_succ_eps _
      have u := max_lt ((upsilon_strictMono (lt_add_one l)).trans_eq e.symm)
        ((one_lt_of_eps (upsilon_succ_eps l)).trans_eq e.symm)
      have X := eps_quotient_self E (le_max_right _ _) u
      change log ω (b/max (upsilon l) 1) < (n:O) at overflow
      rw [X,show log ω b=b from (congrArg (log ω) E).symm.trans (log_opow one_lt_omega0 b)] at overflow
      exact ((natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self E)).not_gt overflow)
    have xl : x < upsilon (l+1) := (epsP₁₉ (upsilon_succ_eps l)).1 b_lt
      ((natCast_lt_omega0 (n-k)).trans_le (omega0_le_of_opow_self (upsilon_succ_eps l)))
    refine ⟨oneCell x,singleton_grid h.1 xp (lo.trans le_self_add) xl,?_⟩
    have D := singleton_log_depth h bc overflow
    change (globalFix b bc).2=q at D
    have mpos : 0 < n-k := by omega
    have xc := finite_tail_countable bp bc (n-k)
    have K : (globalFix b bc).1=ev [b] := by
      have E : value fixedOps [[b]]=(globalFix b bc).1 := by
        change valueAt fixedOps [[b]] 1 1=_
        rw [valueAt,valueAt]
        change 0+fixedOps.kappa [] b=_
        simp [fixedOps,trackingPair,bc]
      exact E.symm.trans rootVal
    change valueAt fixedOps [[x]] 1 1=_
    rw [valueAt,valueAt]
    change 0+(trackingPair [] x).1=_
    rw [zero_add,trackingPair,if_pos rfl,dif_pos xc,global_finite_tail bp bc mpos]
    simp only [Pair.total]
    rw [K,D,ke,add_assoc,← Nat.cast_add]
    have E : k+(n-k)=n := by omega
    rw [E]

theorem all_countable_principal_finite_tails {a : O} (p : IsAddPrincipal a) (ac : a < ω₁)
    (n : ℕ) (np : 0 < n) : ∃ c : IndexChain, Tracking c ∧ value fixedOps c.rows=a+n := by
  by_cases W : 1 < (tsExt a).length
  · obtain ⟨c,_,T,V⟩ := countable_wide_additive_assignment p ac W n np
    exact ⟨c,T,V⟩
  · obtain ⟨l,h⟩ := tsExt_mem_ExtTS p
    have N := lamTS_ne_nil h
    cases S : tsExt a with
    | nil => exact (N S).elim
    | cons b s =>
      have se : s=[] := by
        apply List.length_eq_zero_iff.1
        rw [S,List.length_cons] at W
        omega
      rw [se] at S
      rw [S] at h
      have bc := (tsExt_bounded p b (by simp [S])).trans_lt ac
      obtain ⟨c,T,V⟩ := finite_singleton_inverse h bc n np
      have E : ev [b]=a := S ▸ repaired.2.2.1 a p
      exact ⟨c,T,V.trans (congrArg (·+(n:O)) E)⟩

end
end LogicUnity.CrossRepo.Wilken2021W103AllPrincipalFiniteTails
open LogicUnity.CrossRepo.Wilken2021W103AllPrincipalFiniteTails
#print axioms singleton_log_depth
#print axioms finite_singleton_inverse
#print axioms all_countable_principal_finite_tails
