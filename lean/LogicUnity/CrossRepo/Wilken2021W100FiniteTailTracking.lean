import LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail

namespace LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock (mu_data)
noncomputable section

def addFinite (s : List O) (n : ℕ) (sn : s≠[]) : IndexChain :=
  ⟨[s,[(n:O)]],by simp,by simp [sn]⟩

private theorem nat_tEnd (n : ℕ) (p : 0 < n) : tEnd (n:O)=1 := by
  have e : (n:O)=1*((n-1:ℕ)+1:O) := by
    rw [one_mul]
    have Q : n-1+1=n := by omega
    exact (congrArg (fun k : ℕ => (k:O)) Q).symm.trans (Nat.cast_succ _)

  exact tEnd_eq isPrincipal_add_one one_ne_zero e

private theorem nat_segment (n : ℕ) : upsilonSeg (n:O)=(0,0) :=
  upsilonSeg_eq_zero_iff.2 ((natCast_lt_omega0 n).trans_le
    ((omega0_le_of_opow_self (opow_infOp (.inl rfl))).trans_eq upsilon_one.symm))

private theorem singleton_ts_head {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[]) :
    tEnd (headVal s)=headVal s := by
  cases s with
  | nil => contradiction
  | cons u s =>
    have P := (ts_row_geometry h).1 u (by simp)
    exact tEnd_of_principal P.1 P.2

theorem appended_signature {l : O} {s : List O} (h : IsLamTS l s)
    (ne : s≠[]) (n : ℕ) (p : 0 < n) :
    ((signature [s,[(n:O)]]).filter (fun q => decide (q.1  ≤  1)))=[] := by
  have ll := row_initial_limit h
  have lo := (ts_row_geometry h).2.2.1
  have en := nat_tEnd n p
  unfold signature
  change (scan (initialSegment [s]).1 1 none
    [headVal (s.map tEnd), tEnd (n:O)]).filter _ = []
  have H : headVal (s.map tEnd)=headVal s := by
    cases s with
    | nil => contradiction
    | cons u s => exact singleton_ts_head h ne
  rw [ll,H,en]
  simp only [scan,if_neg lo.not_gt]
  split <;> simp

private theorem rho_ge {a b : O} (e : IsEps a) (p : IsAddPrincipal b) (one : 1 < b) :
    a ≤ rhoExt (baseΩ a) b := by
  by_cases H : b=oneInf (baseΩ a)
  · rw [H,rhoExt_oneInf]
    exact (lt_infOp (.inr e)).le
  rw [rhoExt_of_ne H,rhoOp,baseΩ_zero]
  have E : 0 < logend b := by
    have S := opow_logend_of_principal p.1 p.2
    by_contra! z
    rw [le_antisymm z zero_le,opow_zero] at S
    exact one.ne' S.symm
  have C :
      1  ≤  limPart (logend b)+(logend b % ω-(chi (baseΩ a) (limPart (logend b)) : O)) := by
    apply one_le_iff_pos.2
    by_cases z : limPart (logend b)=0
    · have χ : chi (baseΩ a) 0=0 := chi_of_lt ((baseLadder (.inr e)).pos 0)
      simp only [z,χ,Nat.cast_zero,Ordinal.sub_zero,zero_add]
      have B := limPart_add_mod (logend b)
      rw [z,zero_add] at B
      exact E.trans_eq B.symm
    · exact (pos_iff_ne_zero.2 z).trans_le le_self_add
  simpa using mul_le_mul_of_nonneg_left C zero_le

private theorem scope_segmentLambda_ge {r : List O} (S : LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators.Scope r)
    (ne : r≠[]) (E : IsEps S.stack.base) : S.stack.base ≤ segmentLambda S.stack.base := by
  obtain ⟨C,R,ok,h⟩ := S
  change IsEps R.base at E
  change R.base ≤ segmentLambda R.base
  cases R with
  | unit =>
    cases m : C.width with
    | zero =>
      have eq : (Stack.unit : Stack C).fullRefs=[] := by simp [Stack.fullRefs,Stack.refs,m,segPrefix]
      exact (ne (h.symm.trans eq)).elim
    | succ j =>
      have a : C.floor=upsilon (C.limit+(j:O)+1) := by
        simp only [Block.floor,m,Nat.cast_succ,← add_assoc]
        exact max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le
      change C.floor  ≤  segmentLambda C.floor
      rw [a,segmentLambda_endpoint]
      exact (lt_infOp (.inr (upsilon_succ_eps _))).le
  | push R a =>
    let t : State C := ⟨R,a,ok.1,ok.2.2.2.2.2,ok.2.2.2.1⟩
    have m := mu_data t E ok.2.2.1
    exact m.2.2.2.1.trans_eq m.2.1.symm

private theorem finite_critical {a z : O} (e : IsEps a) (p : IsAddPrincipal z) (one : 1 < z)
    (lam : a ≤ segmentLambda a) (n : ℕ) : (n:O) < tailCritical a z := by
  have A := (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self e)
  unfold tailCritical
  split
  · split
    · exact A.trans_le le_add_self
    · exact A.trans_le ((rho_ge e p one).trans le_self_add)
  · exact A.trans_le (lam.trans le_self_add)

private theorem wide_split {l : O} {s : List O} (h : IsLamTS l s) (big : 1 < s.length) :
    ∃ p a b, s=(p++[a])++[b] ∧ IsLamRS l (p++[a]) ∧ IsEps a ∧
      IsAddPrincipal b ∧ 1 < b := by
  obtain ⟨L,b,P,H⟩ := h
  rcases H with ⟨rfl,_,_⟩ | ⟨p,a,q,R,o,_⟩
  · simp at big
  · obtain ⟨a',A⟩ := reference_anchor R
    have eq := Option.some.inj ((LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension.anchored_last A (by simp)).symm.trans List.getLast?_concat)
    subst a'
    have ae : IsEps a := by
      have B {r : List O} {a : O} (E : LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension.Anchored l r a) (ne : r≠[]) : IsEps a := by
        cases E with
        | inner m h => exact h.facts.2.2.1
        | root m =>
          cases m with
          | zero => exact (ne rfl).elim
          | succ j =>
            rw [Nat.cast_succ,← add_assoc,max_eq_left (one_lt_of_eps (upsilon_succ_eps (l+(j:O)))).le]
            exact upsilon_succ_eps _
      exact B A (by simp)
    exact ⟨p,a,b,by simpa [List.append_assoc] using q,R,ae,P,o⟩

private theorem no_candidates_first (r : Grid) : ¬ (candidates r 1).Nonempty := by
  rintro ⟨q,h⟩
  obtain ⟨_,_,b,_,_⟩ := candidate_exact.1 (show toLex (ofLex q)∈candidates r 1 from h)
  omega

private theorem endpoint1_eq_head (s : List O) (n : ℕ) :
    endpoint [s,[(n:O)]] 1 1=tEnd (headVal s) := by cases s <;> rfl

theorem finite_tail_regular {l : O} {s : List O} (h : IsLamTS l s)
    (ct : ∀ a∈s,a < ω₁) (big : 1 < s.length) (n : ℕ) (np : 0 < n) :
    KappaNuUpsilon (addFinite s n (List.ne_nil_of_length_pos (by omega))) := by
  have ne : s≠[] := List.ne_nil_of_length_pos (by omega)
  let c := addFinite s n ne
  obtain ⟨P,N,lo,hi,L⟩ := ts_row_geometry h
  have lt := L big
  have F : (initialSegment c.rows).1=l := row_initial_limit h
  have firstNu : s.dropLast.Pairwise (fun x y => tEnd x<tEnd y) ∧ s.IsChain NuEdge :=
    N s (by simp)
  obtain ⟨r,a,b,shape,rs,ae,bp,b1⟩ := wide_split h big
  obtain ⟨a',A⟩ := reference_anchor rs
  have aeq := Option.some.inj ((LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension.anchored_last A (by simp)).symm.trans List.getLast?_concat)
  subst a'
  obtain ⟨scope,base,_⟩ := LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators.Scope.ofAnchor h.1 A
    (ct a (by rw [shape]; simp))
  have aLam := scope_segmentLambda_ge scope (by simp) (base.symm ▸ ae)
  rw [base] at aLam
  refine ⟨?_,?_,?_,?_⟩
  · intro row rm
    change row∈[s,[(n:O)]] at rm
    simp at rm
    rcases rm with rfl|rfl
    · exact firstNu
    · simp
  · unfold Segmented
    change upsilon (initialSegment c.rows).1 ≤ headVal s ∧
      headVal s ≤ upsilon ((initialSegment c.rows).1+1) ∧
      (headVal s=upsilon (initialSegment c.rows).1 → ∃ y, c.rows=[[y]]) ∧ _
    rw [F]
    refine ⟨lo,hi,fun e => (lt.not_ge (e.trans_le (le_max_left _ _))).elim,?_,?_,?_⟩
    · right
      intro row hr x hx
      change row∈[s,[(n:O)]] at hr
      simp at hr
      rcases hr with rfl|rfl
      · exact (P x hx).2
      · have e : x=(n:O) := List.mem_singleton.1 hx
        rw [e]
        exact (show (0:O)<(n:O) from by exact_mod_cast np).ne'
    · have E : segLE (upsilonSeg (n:O)) (initialSegment [s,[(n:O)]]) := by rw [nat_segment]; exact bot_le
      simpa [addFinite,headSegments,headVal] using E
    · have E : segLE (upsilonSeg (tEnd (n:O))) (initialSegment [s,[(n:O)]]) := by
        rw [nat_tEnd n np]
        have E : upsilonSeg (1:O)=(0,0) := by simpa using nat_segment 1
        rw [E]
        exact bot_le
      simpa [addFinite,assoc,headSegments,headVal] using E
  · intro i il iu w
    change i  ≤  2 at iu
    have I : i=1 ∨ i=2 := by omega
    rcases I with rfl|rfl
    · change (unit [s,[(n:O)]] 1).value < endpoint [s,[(n:O)]] 1 1
      rw [unit_virtual (no_candidates_first _)]
      have U : (fallback [s,[(n:O)]] 1).value=1+upsilon l := by
        change (fallback c.rows 1).value=_
        unfold fallback
        rw [show ((signature c.rows).filter (fun q => decide (q.1 ≤ 1)))=[] from appended_signature h ne n np,F]
        rfl
      rw [U,endpoint1_eq_head,singleton_ts_head h ne]
      have Eq : 1+upsilon l=max (upsilon l) 1 := by
        by_cases Z : l=0
        · simp [Z,upsilon_zero]
        · have E := upsilon_eps l Z
          rw [max_eq_left (one_lt_of_eps E).le,(epsP₁₉ E).1.add_eq_right (one_lt_of_eps E)]
      exact Eq.symm ▸ lt
    · change 1 < (1:ℕ) at w; omega
  · intro i il iu
    change i < 2 at iu
    have e : i=1 := by omega
    subst i
    have rEq : rowAt c.rows 1=s := rfl
    have w : ¬(rowAt c.rows 1).length ≤ 1 := by rw [rEq]; exact big.not_ge
    have B : (maxBase c.rows 1).value=a := by
      unfold maxBase
      change (baseAt c.rows 1 (rowAt c.rows 1).length).value=a
      rw [base_previous_column _ _ _ (by rwa [rEq])]
      change endpoint c.rows 1 ((rowAt c.rows 1).length-1)=a
      rw [rEq]
      have K : s.length-1-1=r.length := by rw [shape]; simp
      unfold endpoint nth entryAt
      change tEnd (s[s.length-1-1]?.getD 0)=a
      rw [K,shape,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
      exact tEnd_of_principal (epsP₁₉ ae).1 (epsP₁₉ ae).2
    have E : lastEnd c.rows 1=b := by
      rw [lastEnd,rEq,shape,List.getLastD_concat]
      exact tEnd_of_principal bp.1 bp.2
    rw [critical,if_neg w,B,E]
    change (n:O) < tailCritical a b ∧ _
    refine ⟨finite_critical ae bp b1 aLam n,fun _ bE eq => (natCast_lt_omega0 n).not_ge ?_⟩
    change IsEps b at bE
    change (n:O)=b at eq
    exact (omega0_le_of_opow_self bE).trans_eq eq.symm

theorem finite_tail_tracking {l : O} {s : List O} (h : IsLamTS l s)
    (ct : ∀ a∈s,a < ω₁) (big : 1 < s.length) (n : ℕ) (np : 0 < n) :
    Tracking (addFinite s n (List.ne_nil_of_length_pos (by omega))) := by
  have ne : s≠[] := List.ne_nil_of_length_pos (by omega)
  let c := addFinite s n ne
  refine .intro _ (finite_tail_regular h ct big n np) ?_ ?_
  · intro q H
    obtain ⟨⟨i,j⟩,m,eq,N⟩ := H
    have Ii : i=0 ∨ i=1 := by
      by_contra v
      have E : c.rows[i]?=none := List.getElem?_eq_none (by change 2 ≤ i; omega)
      change (entryAt c.rows i j).isSome=true at m
      simp [entryAt,E] at m
    rcases Ii with rfl | rfl
    · change (s[j]?).isSome=true at m
      have jt : j < s.length := by
        by_contra! jh
        simp [List.getElem?_eq_none jh] at m
      change q.rows=[s.take (j+1)] at eq
      have ht := tracking_prefix_ts h (by omega : 0 < j+1) (by omega : j+1 ≤ s.length)
      have nT : s.take (j+1)≠[] := List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
      have E : q=singleRow (s.take (j+1)) nT := by cases q; simpa [singleRow] using eq
      exact E.symm ▸ principal_tracking ht nT
    · change (([(n:O)] : List O)[j]?).isSome=true at m
      have jz : j=0 := by
        by_contra jz
        have U : ([(n:O)] : List O)[j]?=none := List.getElem?_eq_none (by simp; omega)
        simp [U] at m
      subst j
      exact (N (eq.trans rfl)).elim
  · intro _ p H
    obtain ⟨x,y,hx,hy,_⟩ := H.1.1
    have i : p.1=0 := by
      by_contra q
      have E : entryAt c.rows p.1 (p.2+1)=none := by
        cases pi : p.1 with
        | zero => contradiction
        | succ i =>
          cases i with
          | zero => exact List.getElem?_eq_none (by simp)
          | succ i => simp [entryAt,c,addFinite]
      rw [E] at hy
      contradiction
    change entryAt [s,[(n:O)]] p.1 p.2=some x at hx
    change entryAt [s,[(n:O)]] p.1 (p.2+1)=some y at hy
    rw [i] at hx hy
    change s[p.2]?=some x at hx
    change s[p.2+1]?=some y at hy
    obtain ⟨_,X⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨jy,Y⟩ := List.getElem?_eq_some_iff.1 hy
    have E := List.isChain_iff_getElem.1 (((ts_row_geometry h).2.1) s (by simp)).2 p.2 jy
    rw [X,Y] at E
    have U := one_lt_of_eps E.1
    have L : endpoint c.rows c.rows.length 1=1 := nat_tEnd n np
    have R : endpoint c.rows (p.1+1) (p.2+1)=tEnd x := by
      rw [i]
      change tEnd (s[p.2]?.getD 0)=tEnd x
      rw [hx]
      rfl
    rw [L,R]
    exact U.ne

end
end LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking
open LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking
#print axioms appended_signature
#print axioms finite_tail_regular
#print axioms finite_tail_tracking
