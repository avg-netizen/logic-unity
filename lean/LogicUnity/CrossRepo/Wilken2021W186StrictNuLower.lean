import LogicUnity.CrossRepo.Wilken2021W185ZeroDepthEquivalence
namespace LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_zero fullNu_lim fullNu_principal fullNu_successor depthOffset dualAt queried)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints (IsLimitUpsilonRoot)
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
noncomputable section

private abbrev repaired := Wilken2021W25Evaluator.repaired_thm336

private theorem nonempty_scope_eps {r : List O} (S : Scope r) (N : r ≠ []) : IsEps S.stack.base := by
  rcases S.stack.baseE S.legal with h | e
  · have E := stack_last_full S.stack (S.refs.symm ▸ N)
    have H : (1:O)∈S.stack.fullRefs := h ▸ List.mem_of_getLast? E
    rcases List.mem_append.1 H with root | inner
    · obtain ⟨j,J⟩ := (segprefix_root _ _ _ root).1
      by_cases z : j=0
      · simp [z,upsilon_zero] at J
      · exact ((one_lt_of_eps (upsilon_eps j z)).ne J.symm).elim
    · exact ((inner_ref_data S.legal _ inner).1.not_ge (le_max_right _ _)).elim
  · exact e

private theorem nu_at_scope {r : List O} (S : Scope r) (N : r ≠ []) {x : O} (h : x ≤ S.stack.μ) :
    fixedOps.nu r x=fullNu r S.stack.base (fun y => (trackingPair r y).1) (fun y => (trackingPair r y).2) x := by
  change trackingNu r x=_
  let E : r≠[] ∧ Nonempty (Scope r) := ⟨N,⟨S⟩⟩
  rw [trackingNu,dif_pos E]
  dsimp only
  have Q : Classical.choice E.2=S := scope_unique N _ _
  rw [Q,if_pos h]

theorem legal_nu_step_pos {r : List O} (S : Scope r) (N : r ≠ []) {g : O}
    (G : g+1 ≤ S.stack.μ) :
    let a := S.stack.base
    let κ := fun y => (trackingPair r y).1
    let dp := fun y => (trackingPair r y).2
    fullNu r a κ dp g < fullNu r a κ dp (g+1) := by
  dsimp only
  let a := S.stack.base
  let κ := fun y => (trackingPair r y).1
  let dp := fun y => (trackingPair r y).2
  have E : IsEps a := nonempty_scope_eps S N
  have ez := (epsP₁₉ E).2.bot_lt
  have ev := (Wilken2021W25Evaluator.evalO_isAddPrincipal r).2.bot_lt
  have MD : ¬ IsLimitUpsilonRoot a := by
    cases H : S.stack with
    | push p b =>
      have F : a ∉ range upsilon := inner_ref_not_root S.legal (by simp [a,H,Stack.refs,Stack.base])
      exact fun ⟨j,_,J⟩ => F ⟨j,J.symm⟩
    | unit =>
      have n : S.block.width ≠ 0 := by
        intro z
        have Q := S.refs.symm ▸ N
        simp [H,Stack.fullRefs,Stack.refs,z,segPrefix] at Q
      obtain ⟨m,M⟩ := Nat.exists_eq_succ_of_ne_zero n
      have b : a=upsilon (S.block.limit+(m:O)+1) := by
        have L : a=S.block.floor := by rw [show a=S.stack.base from rfl,H]; rfl
        rw [L,Block.floor,M,Nat.cast_succ,← add_assoc,max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]
      rintro ⟨j,lj,J⟩
      have U := upsilon_strictMono.injective (J.symm.trans b)
      rw [U] at lj
      exact not_isSuccLimit_add_one _ lj
  have into : g < infOp a := (lt_add_one g).trans_le (G.trans
    ((stack_mu S.legal (S.refs.symm ▸ N)).trans_le (segmentMu_le_inf E MD)))
  by_cases z : g=0
  · subst g
    rw [fullNu_successor]
    have H : chiExt (baseΩ a) 0=0 := by
      rw [chiExt_of_ne (into.ne),chi_of_lt]
      rwa [baseΩ_zero]
    have D : (dualAt a 0 : O)=1 := by simp [dualAt,H]
    rw [D,one_mul]
    exact (lt_add_of_pos_right _ ev).trans_le' le_self_add
  · rw [nu_succ_add_depth (.inr E) z into]
    have P : IsAddPrincipal (tEnd g) := tEnd_spec z
    have I : tEnd g < infOp a := (tEnd_le z).trans_lt into
    have strict : 0 < nuDepth a (tEnd g) (eval r) κ dp := by
      by_cases h : chiExt (baseΩ a) (tEnd g)=0
      · simp only [nuDepth,h,Nat.sub_zero,Nat.cast_one,one_mul]
        exact ev.trans_le le_add_self
      · have h1 : chiExt (baseΩ a) (tEnd g)=1 := by
          rw [chiExt_of_ne I.ne] at h ⊢
          have V := chi_le_one (Ω := baseΩ a) (tEnd g)
          omega
        have nzq : rhoExt (baseΩ a) (tEnd g)≠0 := by
          have R := (critical_rho_transport E P I h1).1
          intro R0
          have Z : tEnd (0:O)=0 := by
            have no : ¬∃ k b, IsLastSplit k b (0:O) := by
              rintro ⟨k,b,Q⟩
              have le : b≤k+b := le_add_self
              rw [← Q.1] at le
              exact Q.2.2.1 (le_antisymm le zero_le)
            simp [tEnd,lastSplit,no]
          rw [R0,Z] at R
          exact not_lt_bot R
        have sub : tEnd g < S.stack.μ := (tEnd_le z).trans_lt ((lt_add_one g).trans_le G)
        have Q := nu_query_scope S.legal sub
        have V : ValidKappa r (rhoExt (baseΩ a) (tEnd g)) := .inr ⟨S,N,.inl Q⟩
        have Pk := tracking_kappa_positive V nzq
        unfold nuDepth
        exact Pk.trans_le (le_self_add.trans le_self_add)
    exact lt_add_of_pos_right _ strict

theorem operator_nu_strict_successor {r : List O} {g : O} (V : ValidNu r (g+1)) :
    fixedOps.nu r g < fixedOps.nu r (g+1) := by
  obtain ⟨S,N,h⟩ := V
  rw [nu_at_scope S N ((lt_add_one _).le.trans h),nu_at_scope S N h]
  exact legal_nu_step_pos S N h

private theorem lex_snoc (r : List O) (x : O) : SeqLexLT r (r++[x]) := by
  unfold SeqLexLT
  induction r with
  | nil => exact .nil
  | cons a r ih => exact .cons ih

theorem operator_nu_strict_base {r : List O} {x : O} (V : ValidNu r x) (nz : x≠0) :
    eval r < fixedOps.nu r x := by
  obtain ⟨S,N,h⟩ := V
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    by_cases sx : ∃ g : O, x=g+1
    · obtain ⟨g,rfl⟩ := sx
      exact (operator_nu_base_floor ⟨S,N,(lt_add_one _).le.trans h⟩).trans_lt
        (operator_nu_strict_successor ⟨S,N,h⟩)
    · have lim : IsSuccLimit x := by
        rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨nz,fun g hg => (Order.succ_le_of_lt hg).lt_of_ne ?_⟩
        intro E
        exact sx ⟨g,by simpa [Order.succ_eq_add_one] using E.symm⟩
      by_cases pr : IsAddPrincipal x
      · have x1 : 1<x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit lim)
        rw [fixed_nu_principal N S h pr x1]
        exact (repaired.2.2.2.1 _ _ (scope_reference_ts S N) (scope_nu_code S N pr x1 h)).1 (lex_snoc r x)
      · let g := (lastSplit x).1
        let d := (lastSplit x).2
        have ls : IsLastSplit g d x := lastSplit_spec nz
        have gn : g≠0 := by
          intro D
          apply pr
          rw [ls.1,D,zero_add]
          exact ⟨ls.2.1,ls.2.2.1⟩
        have gl : g<x := by rw [ls.1]; exact lt_add_of_pos_right _ ls.2.2.1.bot_lt
        have h' := ih g gl gn (gl.le.trans h)
        rw [nu_at_scope S N h,fullNu_lim _ _ _ _ lim ls gn]
        rw [nu_at_scope S N (gl.le.trans h)] at h'
        exact h'.trans_le (le_self_add.trans le_self_add)

#print axioms legal_nu_step_pos
#print axioms operator_nu_strict_successor
#print axioms operator_nu_strict_base
end
end LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
