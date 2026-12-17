import LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition

namespace LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment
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
    indexValue countableOps [s] 1 1=ev (s.take 1) := by
  cases s with
  | nil => contradiction
  | cons a s =>
    have H : IsLamTS l [a] := tracking_prefix_ts h (n := 1) (by decide) (by simp)
    change (countablePair [] a).1=ev [a]
    have B := ct a (by simp)
    rw [countablePair_global _ B,global_principal B ((ts_row_geometry h).1 a (by simp))]
    exact ev_singleton_global H

private theorem nu_of_ts_snoc {l b : O} {s : List O} (h : IsLamTS l (s++[b])) (ne : s≠[])
    (ct : ∀ x∈s,x < ω₁) : countableNu s b=ev (s++[b]) := by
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
    rw [countableNu_local ne S muBound,fullNu_principal _ _ _ _ zp b1]
    rfl

theorem principal_prefix_index {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    {j : ℕ} (jp : 1 ≤ j) (jh : j ≤ s.length) : indexValue countableOps [s] 1 j=ev (s.take j) := by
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
      change indexValue countableOps [s] 1 (j+1)=ev (s.take (j+1))
      rw [indexValue,evalArgument,if_neg J,E,nth_single g,List.take_succ_eq_append_getElem g]
      exact S

private theorem tail_eq_index {l : O} {s : List O} (h : IsLamTS l s) {j : ℕ}
    (jl : 1 ≤ j) (jh : j ≤ s.length) :
    tailValue countableOps [s] 1 j=indexValue countableOps [s] 1 j := by
  have e : j-1+1=j := by omega
  have p : j-1 < s.length := by omega
  have er : nth [s] 1 j=s[j-1] := (congrArg (nth [s] 1) e.symm).trans (nth_single p)
  have P := (ts_row_geometry h).1 _ (List.getElem_mem p)
  rw [tailValue,indexValue,endpoint,er,tEnd_of_principal P.1 P.2]

theorem principal_prefix_value {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    {j : ℕ} (jl : 1 ≤ j) (jh : j ≤ s.length) : valueAt countableOps [s] 1 j=ev (s.take j) := by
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
      change valueAt countableOps [s] 1 (j+1)=ev (s.take (j+1))
      rw [valueAt,ih (by omega) q.le,tail_eq_index h (by omega) q.le,
        principal_prefix_index h ct (by omega) q.le,principal_prefix_index h ct (by omega) jh]
      exact Ordinal.add_sub_cancel_of_le lt.le

theorem principal_row_value {l : O} {s : List O} (h : IsLamTS l s) (ct : ∀ x∈s,x < ω₁)
    (ne : s≠[]) : value countableOps [s]=ev s := by
  change valueAt countableOps [s] 1 s.length=ev s
  simpa using principal_prefix_value h ct (List.length_pos_iff.2 ne) le_rfl

private theorem root_prefix_bound (l : O) (m : ℕ) :
    ∀ x∈segPrefix l m,x ≤ upsilon (l+(m:O)) := by
  induction m with
  | zero => simp [segPrefix]
  | succ m ih =>
    intro x hx
    rw [segPrefix,List.mem_append,List.mem_singleton] at hx
    rw [Nat.cast_succ,← add_assoc]
    exact hx.elim (fun h => (ih x h).trans (upsilon_strictMono (lt_add_one _)).le) (·.le)

theorem tsExt_bounded {a : O} (p : IsAddPrincipal a) : ∀ x∈tsExt a,x ≤ a := by
  let s := upsilonSeg a
  let u := upsilon (s.1+(s.2:O))
  let t := max u 1
  have lo : u ≤ a := (upsilonSeg_spec a).2.1
  have hi : a < infOp t := (upsilonSeg_spec a).2.2.trans_eq (upsilon_add_one _)
  have P : ∀ x∈tsBase u a,x ≤ a := by
    have ht : IsE1 t := isE1_max (upsilon_zero_or_eps _)
    obtain ⟨r,b,e,R,B⟩ := tsBase_bounded ht p (max_le lo (one_le_iff_pos.2 p.2.bot_lt)) hi
    have eq : tsBase u a=tsBase t a := by simp [tsBase,t]
    rw [eq,e]
    intro x hx
    rcases List.mem_append.1 hx with h|h
    · exact (R x h).le
    · exact (List.mem_singleton.1 h).trans_le B
  have Q : ∀ x∈segPrefix s.1 s.2,x ≤ a := fun x hx => (root_prefix_bound _ _ x hx).trans lo
  have E : tsExt a=(if s.2=0 then tsBase u a else if a=u then segPrefix s.1 s.2 else
    if a < u^ω then segPrefix s.1 s.2++[a/u] else segPrefix s.1 s.2++tsBase u a) := by
    unfold u
    unfold s
    unfold tsExt
    rcases upsilonSeg a with ⟨l,m⟩
    by_cases z : m=0 <;> simp [z]
  rw [E]
  split
  · exact P
  · split
    · exact Q
    · split
      · intro x hx
        rcases List.mem_append.1 hx with q|q
        · exact Q _ q
        · rw [List.mem_singleton.1 q]
          have no : s.1+(s.2:O)≠0 := fun h => by
            have z : s.2=0 := Nat.cast_eq_zero.1 (le_antisymm (le_add_self.trans_eq h) zero_le)
            contradiction
          exact Ordinal.div_le_of_le_mul (le_mul_of_one_le_left zero_le (one_lt_of_eps (upsilon_eps _ no)).le)
      · intro x hx; exact (List.mem_append.1 hx).elim (Q x) (P x)

theorem countable_principal_assignment {a : O} (p : IsAddPrincipal a) (ac : a < ω₁) :
    ∃ c : IndexChain, c.rows=[tsExt a] ∧ Tracking c ∧ value countableOps c.rows=a := by
  obtain ⟨l,h⟩ := tsExt_mem_ExtTS p
  have ne := lamTS_ne_nil h
  have ct : ∀ x∈tsExt a,x < ω₁ := fun x hx => (tsExt_bounded p x hx).trans_lt ac
  exact ⟨singleRow _ ne,rfl,principal_tracking h ne,(principal_row_value h ct ne).trans (repaired.2.2.1 a p)⟩

end
end LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment
#print axioms principal_prefix_index
#print axioms principal_prefix_value
#print axioms principal_row_value
#print axioms tsExt_bounded
#print axioms countable_principal_assignment
