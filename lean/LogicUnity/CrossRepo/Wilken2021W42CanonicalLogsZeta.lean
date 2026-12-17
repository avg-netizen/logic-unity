import LogicUnity.CrossRepo.Wilken2021W41CanonicalIota
import LogicUnity.CrossRepo.Wilken2021W34LogMeasure

namespace LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W34LogMeasure
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence

noncomputable section

private theorem base_pos {a : O} (h : IsE1 a) : 0<a := by
  rcases h with rfl | e
  · exact zero_lt_one
  · exact zero_lt_one.trans (one_lt_of_eps e)

def singletonBase (a : O) : Code := .sum (baseAtom a) (.hole 0)

theorem singletonBase_canon {s : O → O → O} {τ a : O} (ha : IsE1 a) (ac : a<ω₁)
    (h : s τ a=a) : Canon s τ (singletonBase a) := by
  let a' : Atom := ⟨a,0,.hole 0⟩
  have d : val a'.arg<thetaLimSup (baseΩ a) 1 :=
    ((baseLadder ha).pos 1).trans (Omega_lt_thetaLimSup (baseLadder ha) 0)
  have e : a'.value=a := baseAtom_value ha
  exact .cons ha ac d (by change a=(if (0:ℕ)=0 then s τ a'.value else τ); rw [if_pos rfl,e,h])
    (.nil a) (.nil τ) zero_le

theorem singletonBase_value {a : O} (h : IsE1 a) : val (singletonBase a)=a := by
  simp [singletonBase,val,baseAtom_value h]

theorem singletonBase_length (a : O) : termLength (singletonBase a)=1 := by
  simp [singletonBase,termLength,baseAtom_length]

theorem policy_unit {s : O → O → O} (S : ScopePolicy s) {τ : O} (ht : IsE1 τ) : s τ 1=1 := by
  rcases ht with rfl | e
  · exact S.stay 1 1 le_rfl
  · have q := S.descend τ 1 zero_lt_one (one_lt_of_eps e)
    exact le_antisymm q.2.1 (one_le_iff_pos.2 (base_pos q.1))

private theorem base_stable {s : O → O → O} (S : ScopePolicy s) {τ b x : O}
    (bE : IsE1 b) (bx : b=s τ x) (x0 : 0<x) : s τ b=b := by
  by_cases xt : x<τ
  · have bx' := (S.descend τ x x0 xt).2.1
    rw [←bx] at bx'
    have eq := S.coherent τ x b x0 xt (base_pos bE) bx'
    rw [←bx,S.stay b b le_rfl] at eq
    exact eq
  · have eq := bx.trans (S.stay τ x (le_of_not_gt xt))
    rw [eq,S.stay τ τ le_rfl]

private theorem lift_low_arg {s : O → O → O} (S : ScopePolicy s) {τ b : O} {c : Code}
    (bc : Canon s b c) (e : b=s τ (val (.theta b 0 c))) (small : val (.theta b 0 c)<ω₁)
    (r : val c<val (.theta b 0 c)) : Canon s τ c := by
  by_cases h : val (.theta b 0 c)<τ
  · refine recontextualize bc (r.trans small) ?_
    intro x x0 hx
    have z := S.coherent τ (val (.theta b 0 c)) x (zero_le.trans_lt r) h x0 (hx.trans r.le)
    rwa [←e] at z
  · have eq := e.trans (S.stay τ _ (le_of_not_gt h))
    exact eq ▸ bc

/-- Both logarithm codes are in the same canonical ambient scope. For the
local DP clause the chosen base is necessarily the current base, since
the principal input is strictly above it. -/
theorem canonical_log_atom {s : O → O → O} (S : ScopePolicy s) {τ : O}
    (ht : IsE1 τ) {p : Atom} (h : Canon s τ (.sum p.code (.hole 0)))
    (small : p.value<ω₁) (np : ¬ IsEps p.value) :
    ∃ l q : Code, Canon s τ l ∧ Canon s τ q ∧ val l=log ω p.value ∧
      val q=log ω (p.value/p.base) ∧
      termLength l<termLength p.code ∧ termLength q<termLength p.code := by
  generalize ec : Code.sum p.code (.hole 0)=v at h
  cases h with
  | nil => cases ec
  | @cons τ q r ha ac dom scope harg hr front_le =>
    have U : ∀ (a b : Atom), a.code=b.code → a=b := by
      intro a b e
      cases a
      cases b
      simpa [Atom.code] using e
    have ep : p=q := U _ _ (Code.sum.inj ec).1
    subst q
    rcases p with ⟨a,k,c⟩
    let L := baseLadder ha
    change a=(if k=0 then s τ (val (.theta a k c)) else τ) at scope
    have kk := (low_atom_iff ha ac dom).1 small
    change k=0 at kk
    subst k
    have bsc : val c<baseΩ a 1 := by
      by_contra j
      exact np ((thetaLim_epsilon_iff L dom).2 (le_of_not_gt j)).1
    let β : O := val (.theta a 0 c)
    change IsE1 a at ha
    change ¬ IsEps β at np
    change ∃ l q : Code, Canon s τ l ∧ Canon s τ q ∧ val l=log ω β ∧
      val q=log ω (β/a) ∧ termLength l<termLength (.theta a 0 c) ∧
      termLength q<termLength (.theta a 0 c)
    have bx : a=s τ β := by simpa using scope
    by_cases c0 : val c=0
    · have eq : β=a := by change thetaLim (baseΩ a) 0 (val c)=a; rw [c0,thetaLim_zero L,baseΩ_zero]
      have a1 : a=1 := ha.resolve_right fun e => np (Eq.mpr (congrArg IsEps eq) e)
      exact ⟨.hole 0,.hole 0,.nil τ,.nil τ,by simp [val,eq,a1],by simp [val,eq,a1],
        by simp [termLength,c0],by simp [termLength,c0]⟩
    · have βe : β=a*ω^quotientExponent a (val c) := pow_quotient_exponent ha bsc
      have xlt : val c<β := by
        change val c<thetaLim (baseΩ a) 0 (val c)
        rw [thetaLim_zero_eq_opow L _ bsc]
        exact lt_opow_expoT _ _
      have C := lift_low_arg S harg bx small xlt
      have unit : Canon s τ (singletonBase 1) :=
        singletonBase_canon (.inl rfl) ((one_le_iff_pos.2 (base_pos ha)).trans_lt ac) (policy_unit S ht)
      have exp : ∃ q, Canon s τ q ∧ val q=quotientExponent a (val c) ∧
          termLength q≤termLength c+1 := by
        unfold quotientExponent
        split
        · obtain ⟨q,hq,eq,sq⟩ := scoped_add C unit
          rw [singletonBase_value (.inl rfl)] at eq
          rw [singletonBase_length] at sq
          exact ⟨q,hq,eq,sq⟩
        · exact ⟨c,C,rfl,Nat.le_succ _⟩
      obtain ⟨q,hq,eq,sq⟩ := exp
      have qLog : val q=log ω (β/a) := by
        rw [eq,βe,Ordinal.mul_div_cancel _ (base_pos ha).ne',log_opow one_lt_omega0]
      have sz : termLength (.theta a 0 c)=termLength c+4 := by simp [termLength,c0]
      rcases ha with a1 | ep
      · have eq' : val q=log ω β := by simpa [a1] using qLog
        exact ⟨q,q,hq,hq,eq',qLog,by omega,by omega⟩
      · have A := singletonBase_canon (.inr ep) ac
          (base_stable S (.inr ep) bx ((base_pos (.inr ep)).trans_le (Omega_le_thetaLim L 0 _)))
        obtain ⟨l,hl,el,sl⟩ := scoped_add A hq
        rw [singletonBase_value (.inr ep),eq] at el
        rw [singletonBase_length] at sl
        have bpow : β=ω^(a+quotientExponent a (val c)) := by rwa [opow_add,show ω^a=a from ep]
        have el' : val l=log ω β := by rw [bpow,log_opow one_lt_omega0]; exact el
        exact ⟨l,q,hl,hq,el',qLog,by omega,by omega⟩

private theorem principal_logend {x : O} (p : IsAddPrincipal x) : logend x=log ω x := by
  obtain ⟨a,eq⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 p.1).resolve_left p.2
  change (ω : O)^a=x at eq
  rw [←eq,mu_log_pow,log_opow one_lt_omega0]

theorem canonical_logend {s : O → O → O} (S : ScopePolicy s) {τ : O} (ht : IsE1 τ)
    {c : Code} (h : Canon s τ c) (small : val c<ω₁) :
    ∃ d, Canon s τ d ∧ val d=logend (val c) ∧ termLength d≤termLength c := by
  induction h with
  | nil => exact ⟨.hole 0,.nil _,by simp [val,logend],le_rfl⟩
  | @cons τ p r hp pc d sel hc hr f _ ir =>
    by_cases z : val r=0
    · have psmall : p.value<ω₁ := le_self_add.trans_lt small
      have pv : IsAddPrincipal p.value :=
        ⟨thetaLim_principal (baseLadder hp) _ _,(thetaLim_pos (baseLadder hp) _ _).ne'⟩
      have head : Canon s τ (.sum p.code (.hole 0)) := .cons hp pc d sel hc (.nil τ) zero_le
      have ee : logend (val (.sum p.code r))=log ω p.value := by
        change logend (p.value+val r)=_
        rw [z,add_zero,principal_logend pv]
      by_cases e : IsEps p.value
      · have ep : log ω p.value=p.value := by
          conv_lhs => rw [←show ω^p.value=p.value from e,log_opow one_lt_omega0]
        refine ⟨_,head,?_,by simp [termLength]⟩
        rw [ee,ep]
        simp [val,Atom.value]
      · obtain ⟨l,q,hL,hQ,eL,eQ,sL,sQ⟩ := canonical_log_atom S ht head psmall e
        exact ⟨l,hL,eL.trans ee.symm,sL.le.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨w,h,e,s⟩ := ir ht (le_add_self.trans_lt small)
      exact ⟨w,h,e.trans (logend_add z).symm,s.trans (Nat.le_add_left _ _)⟩

theorem canonical_zeta {s : O → O → O} (S : ScopePolicy s) {τ : O} (ht : IsE1 τ)
    {Ω : ℕ → O} {β : O} {c : Code} (h : Canon s τ c) (e : val c=argE Ω β)
    (small : val c<ω₁) :
    ∃ d, Canon s τ d ∧ val d=zetaDeg Ω β ∧ termLength d≤termLength c := by
  unfold zetaDeg
  split
  · exact ⟨.hole 0,.nil τ,rfl,Nat.zero_le _⟩
  · obtain ⟨d,j,v,w⟩ := canonical_logend S ht h small
    exact ⟨d,j,v.trans (congrArg logend e),w⟩

theorem canonical_zeta_length {s : O → O → O} (S : ScopePolicy s) {τ : O} (ht : IsE1 τ)
    {Ω : ℕ → O} {β : O} {c : Code} (h : Canon s τ c) (e : val c=argE Ω β)
    (small : val c<ω₁) :
    scopedLength s τ (zetaDeg Ω β)≤scopedLength s τ (argE Ω β) := by
  obtain ⟨d,j,w,l⟩ := canonical_zeta S ht h e small
  rw [←w,←e,scopedLength_eq j,scopedLength_eq h]
  exact l

end
end LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta


#print axioms LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta.singletonBase_canon
#print axioms LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta.canonical_log_atom
#print axioms LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta.canonical_logend
#print axioms LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta.canonical_zeta
#print axioms LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta.canonical_zeta_length
