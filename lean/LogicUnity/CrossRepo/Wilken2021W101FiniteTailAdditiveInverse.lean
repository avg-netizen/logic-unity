import LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking

namespace LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (valueAt indexValue tailValue value evalArgument)
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints (globalLambda)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored anchored_last)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization (stack_mu)
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu_principal)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (kappaPrincipal kappa_fixes_upsilon kappa_equals_segment_eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (tracking_finite_kappa)
open LogicUnity.CrossRepo.Wilken2021W100FiniteTailTracking
noncomputable section

private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO
private abbrev repaired := LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336

private theorem ev_singleton_global {l a : O} (h : IsLamTS l [a]) :
    paperGlobalPrincipal a=ev [a] := by
  obtain ⟨P,_,lo,hi,_⟩ := ts_row_geometry h
  have ap := P a (by simp)
  change upsilon l ≤ a at lo
  change a ≤ upsilon (l+1) at hi
  rcases lo.eq_or_lt with e|lt
  · subst a
    have nonzero : l≠0 := fun eq => ap.2 (by simp [eq,upsilon_zero])
    have S : upsilonSeg (upsilon l)=(l,0) := upsilonSeg_unique h.1 (by simp)
      (by simpa using upsilon_strictMono (lt_add_one l))
    have ts : tsExt (upsilon l)=[upsilon l] := by
      unfold tsExt
      rw [S]
      simp [tsBase_self (.inr (upsilon_eps l nonzero))]
    rw [paperGlobalPrincipal,if_pos (show upsilon l∈range upsilon from ⟨l,rfl⟩),← ts]
    exact (repaired.2.2.1 _ ap).symm
  · have A := kappa_equals_segment_eval (m := 0) h.1 ap (by simpa using lt) (by simpa using hi)
    have G : paperGlobalPrincipal a=kappaPrincipal a := by
      by_cases R : a∈range upsilon
      · obtain ⟨j,rfl⟩ := R
        rw [paperGlobalPrincipal,if_pos (show upsilon j∈range upsilon from ⟨j,rfl⟩),kappa_fixes_upsilon]
      · have hh : a < upsilon (l+1) := hi.lt_of_ne (fun e => R ⟨l+1,e.symm⟩)
        have S := upsilonSeg_unique (m := 0) h.1 (by simpa using lt.le) (by simpa using hh)
        simp [paperGlobalPrincipal,R,S]
    simpa [G,segPrefix] using G.trans A

private theorem nth_single {s : List O} {n : ℕ} (h : n < s.length) :
    nth [s] 1 (n+1)=s[n] := by
  simp [nth,entryAt,List.getElem?_eq_getElem h]

private theorem row_prefix_rs {l : O} {s : List O} (h : IsLamTS l s) (j : ℕ) :
    rs [s] 1 j=s.take j := by
  have no : ¬ (candidates [s] 1).Nonempty := by
    rintro ⟨u,hu⟩
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex u)∈candidates [s] 1 from hu)
    omega
  rw [rs_virtual _ le_rfl _ (by rw [unit_virtual no]; exact fallback_zero_column _ _)]
  simp only [virtualRefs,row_no_marks h,List.find?_nil,List.nil_append,rowRefs,rowAt]
  have own (r : List O) (p : ∀ x∈r, IsAddPrincipal x) : r.map tEnd=r := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      have pa := p a (by simp)
      rw [List.map_cons,tEnd_of_principal pa.1 pa.2,ih (fun x hx => p x (by simp [hx]))]
  exact own _ (fun x hx => (ts_row_geometry h).1 x (List.mem_of_mem_take hx))

private theorem first_head {l : O} {s : List O} (h : IsLamTS l s)
    (ct : ∀ x∈s,x < ω₁) (ne : s≠[]) :
    indexValue fixedOps [s] 1 1=ev (s.take 1) := by
  cases s with
  | nil => contradiction
  | cons a s =>
    have H : IsLamTS l [a] := tracking_prefix_ts h (n := 1) (by decide) (by simp)
    change fixedOps.kappa [] a=ev [a]
    have B := ct a (by simp)
    rw [fixed_kappa_global _ B ((ts_row_geometry h).1 a (by simp))]
    exact ev_singleton_global H

private theorem nu_of_ts_snoc {l b : O} {s : List O} (h : IsLamTS l (s++[b])) (ne : s≠[])
    (ct : ∀ x∈s,x < ω₁) : fixedOps.nu s b=ev (s++[b]) := by
  obtain ⟨L,z,zp,H⟩ := h
  rcases H with ⟨e,_,_⟩ | ⟨r,a,e,rs,b1,bm⟩
  · have len := congrArg List.length e
    simp at len
    exact (ne len).elim
  · have e' : s++[b]=(r++[a])++[z] := by simpa [List.append_assoc] using e
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.1 e'
    obtain ⟨a',A⟩ := reference_anchor rs
    have eq : a'=a := Option.some.inj ((anchored_last A ne).symm.trans List.getLast?_concat)
    subst a'
    obtain ⟨S,base,_⟩ := Scope.ofAnchor L A (ct a (by simp))
    have muBound : b ≤ S.stack.μ := by rw [stack_mu S.legal (S.refs.symm ▸ ne),base]; exact bm
    rw [fixed_nu_principal ne S muBound zp b1]
    rfl

theorem principal_prefix_index {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    {j : ℕ} (jp : 1 ≤ j) (jh : j ≤ s.length) : indexValue fixedOps [s] 1 j=ev (s.take j) := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact first_head h ct (List.ne_nil_of_length_pos jh)
    | succ n =>
      let j := n+1
      have g : j < s.length := by dsimp [j]; omega
      have E : ers [s] 1 (j+1)=s.take j := (ers_row_entry _ le_rfl (by omega)).trans (row_prefix_rs h j)
      have K : IsLamTS l (s.take (j+1)) := tracking_prefix_ts h (by omega) jh
      rw [List.take_succ_eq_append_getElem g] at K
      have S := nu_of_ts_snoc K (List.ne_nil_of_length_pos (by simp [List.length_take]; omega))
        (fun x hx => ct x (List.mem_of_mem_take hx))
      have J : j+1≠1 := by omega
      change indexValue fixedOps [s] 1 (j+1)=ev (s.take (j+1))
      rw [indexValue,evalArgument,if_neg J,E,nth_single g,List.take_succ_eq_append_getElem g]
      exact S

private theorem tail_eq_index {l : O} {s : List O} (h : IsLamTS l s) {j : ℕ}
    (jl : 1 ≤ j) (jh : j ≤ s.length) :
    tailValue fixedOps [s] 1 j=indexValue fixedOps [s] 1 j := by
  have e : j-1+1=j := by omega
  have p : j-1 < s.length := by omega
  have er : nth [s] 1 j=s[j-1] := (congrArg (nth [s] 1) e.symm).trans (nth_single p)
  have P := (ts_row_geometry h).1 _ (List.getElem_mem p)
  rw [tailValue,indexValue,endpoint,er,tEnd_of_principal P.1 P.2]

theorem principal_prefix_value {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    {j : ℕ} (jl : 1 ≤ j) (jh : j ≤ s.length) : valueAt fixedOps [s] 1 j=ev (s.take j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [valueAt]
      simpa [valueAt] using principal_prefix_index h ct jl jh
    | succ n =>
      let j := n+1
      have q : j < s.length := by dsimp [j]; omega
      have E : SeqLexLT (s.take j) (s.take (j+1)) := by
        rw [List.take_succ_eq_append_getElem q]
        simpa only [SeqLexLT,List.append_nil] using
          (List.Lex.append_left (· < ·) (List.Lex.nil : List.Lex (· < ·) ([] : List O) [s[j]]) (s.take j))
      have H1 := tracking_prefix_ts h (show 0 < j by omega) q.le
      have H2 := tracking_prefix_ts h (show 0 < j+1 by omega) jh
      have lt := (repaired.2.2.2.1 _ _ ⟨l,H1⟩ ⟨l,H2⟩).1 E
      change valueAt fixedOps [s] 1 (j+1)=ev (s.take (j+1))
      rw [valueAt,ih (by omega) q.le,tail_eq_index h (by omega) q.le,
        principal_prefix_index h ct (by omega) q.le,principal_prefix_index h ct (by omega) jh]
      exact Ordinal.add_sub_cancel_of_le lt.le

theorem principal_row_value {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    (ne : s≠[]) : value fixedOps [s]=ev s := by
  change valueAt fixedOps [s] 1 s.length=ev s
  simpa using principal_prefix_value h ct (List.length_pos_iff.2 ne) le_rfl

theorem fixed_principal_assignment {a : O} (p : IsAddPrincipal a) (ac : a < ω₁) :
    ∃ c : IndexChain, c.rows=[tsExt a] ∧ Tracking c ∧ value fixedOps c.rows=a := by
  obtain ⟨l,h⟩ := tsExt_mem_ExtTS p
  have ne := lamTS_ne_nil h
  have ct : ∀ x∈tsExt a,x < ω₁ := fun x hx => (tsExt_bounded p x hx).trans_lt ac
  exact ⟨singleRow _ ne,rfl,principal_tracking h ne,(principal_row_value h ct ne).trans (repaired.2.2.1 a p)⟩

private theorem rs_appended_first {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[])
    (n : ℕ) (np : 0 < n) (j : ℕ) :
    rs [s,[(n:O)]] 1 j=s.take j := by
  let r : Grid := [s,[(n:O)]]
  have sig := appended_signature h ne n np
  have no : ¬ (candidates r 1).Nonempty := by
    rintro ⟨q,hq⟩
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex q)∈candidates r 1 from hq)
    omega
  have A : (unit r 1).address=(1,0) := by
    rw [unit_virtual no,fallback]
    change (match ((signature [s,[(n:O)]]).filter _).getLast? with
      | some m => ({address := (m.1,0), value := 1+upsilon (m.2.1+(m.2.2:O))} : UnitRef)
      | none => ⟨(1,0),1+upsilon (initialSegment r).1⟩).address=_
    rw [sig]
    rfl
  have q : (signature r).find? (fun m => m.1 == 1)=none := by
    apply List.find?_eq_none.2
    intro m hm hg
    have eq : m.1=1 := by simpa using hg
    have H : m∈(signature [s,[(n:O)]]).filter (fun m => decide (m.1 ≤ 1)) :=
      List.mem_filter.2 ⟨hm,decide_eq_true (eq ▸ le_rfl)⟩
    rw [sig] at H
    simp at H
  change rs r 1 j=s.take j
  rw [rs_virtual _ le_rfl _ (by rw [A]),A]
  change virtualRefs r 1 ++ rowRefs r 1 j=s.take j
  rw [virtualRefs,q]
  have E := row_prefix_rs h j
  rw [rs_virtual _ le_rfl _ (by
    have no : ¬ (candidates [s] 1).Nonempty := by
      rintro ⟨b,hb⟩
      obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex b)∈candidates [s] 1 from hb)
      omega
    rw [unit_virtual no]
    exact fallback_zero_column _ _)] at E
  simp only [virtualRefs,row_no_marks h,List.find?_nil,List.nil_append] at E
  exact E

private theorem first_ers_unchanged {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[])
    (n : ℕ) (np : 0 < n) (j : ℕ) :
    ers [s,[(n:O)]] 1 j=ers [s] 1 j := by
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [ers_row_entry _ le_rfl (by omega),ers_row_entry _ le_rfl (by omega),
        rs_appended_first h ne n np,row_prefix_rs h]

theorem first_value_unchanged {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[])
    (n : ℕ) (np : 0 < n) (j : ℕ) :
    valueAt fixedOps [s,[(n:O)]] 1 j=valueAt fixedOps [s] 1 j := by
  have I (i : ℕ) : indexValue fixedOps [s,[(n:O)]] 1 i=indexValue fixedOps [s] 1 i := by
    rw [indexValue,evalArgument,indexValue,evalArgument,first_ers_unchanged h ne n np]
    rfl
  have T (i : ℕ) : tailValue fixedOps [s,[(n:O)]] 1 i=tailValue fixedOps [s] 1 i := by
    rw [tailValue,evalArgument,tailValue,evalArgument,first_ers_unchanged h ne n np]
    rfl
  induction j with
  | zero => simp [valueAt]
  | succ j ih =>
    cases j with
    | zero => simp [valueAt,I]
    | succ k => rw [valueAt,valueAt,ih,I,T]

theorem finite_tail_value {l : O} {s : List O} (h : IsLamTS l s) (big : 1 < s.length)
    (ct : ∀ x∈s,x < ω₁) (n : ℕ) (np : 0 < n) : value fixedOps [s,[(n:O)]]=ev s+n := by
  have ne : s≠[] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨r,a,b,shape,rs⟩ : ∃ r a b, s=(r++[a])++[b] ∧ IsLamRS l (r++[a]) := by
    obtain ⟨L,b,p,H⟩ := h
    rcases H with ⟨rfl,_,_⟩ | ⟨r,a,e,R,_,_⟩
    · simp at big
    · exact ⟨r,a,b,by simpa [List.append_assoc] using e,R⟩
  have E : ers [s,[(n:O)]] 2 1=r++[a] := by
    have F : ref [s,[(n:O)]] 2 1=(1,s.length-1) := rfl
    rw [ers,F,if_neg (by intro e; have z := congrArg Prod.snd e; change s.length-1=0 at z; omega),
      rs_appended_first h ne n np]
    have K : s.length-1=(r++[a]).length := by rw [shape]; simp
    rw [K]
    conv_lhs => rw [shape]
    exact List.take_left
  obtain ⟨u,U⟩ := reference_anchor rs
  have eq := Option.some.inj ((anchored_last U (by simp)).symm.trans List.getLast?_concat)
  subst u
  obtain ⟨S,_,_⟩ := Scope.ofAnchor h.1 U (ct a (by rw [shape]; simp))
  have nc : (n:O) < ω₁ := (natCast_lt_omega0 n).trans omega0_lt_omega_one
  have K : indexValue fixedOps [s,[(n:O)]] 2 1=(n:O) := by
    change fixedOps.kappa (ers [s,[(n:O)]] 2 1) (n:O)=_
    rw [E]
    exact tracking_finite_kappa S n nc
  change valueAt fixedOps [s,[(n:O)]] 2 1=_
  rw [valueAt]
  change valueAt fixedOps [s,[(n:O)]] 1 s.length + indexValue fixedOps [s,[(n:O)]] 2 1=_
  rw [first_value_unchanged h ne n np,K]
  change value fixedOps [s]+(n:O)=_
  rw [principal_row_value h ct ne]

theorem countable_wide_additive_assignment {a : O} (p : IsAddPrincipal a) (ac : a < ω₁)
    (wide : 1 < (tsExt a).length) (n : ℕ) (np : 0 < n) :
    ∃ c : IndexChain, c.rows=[tsExt a,[(n:O)]] ∧ Tracking c ∧ value fixedOps c.rows=a+n := by
  obtain ⟨l,h⟩ := tsExt_mem_ExtTS p
  have ct : ∀ x∈tsExt a,x < ω₁ := fun x hx => (tsExt_bounded p x hx).trans_lt ac
  refine ⟨addFinite _ _ (lamTS_ne_nil h),rfl,finite_tail_tracking h ct wide n np,?_⟩
  change value fixedOps [tsExt a,[(n:O)]]=_
  rw [finite_tail_value h wide ct n np]
  exact congrArg (·+(n:O)) (repaired.2.2.1 a p)

end
end LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
open LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
#print axioms fixed_principal_assignment
#print axioms first_value_unchanged
#print axioms finite_tail_value
#print axioms countable_wide_additive_assignment
