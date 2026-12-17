import LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
import LogicUnity.CrossRepo.Wilken2021MuLaws
import LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu

namespace LogicUnity.CrossRepo.Wilken2021W37FullLocalNu
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (nuPrincipal)
noncomputable section

abbrev O := Ordinal.{0}
private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

def queried (a : O) (g : O) : O := rhoExt (baseΩ a) g

def depthOffset (a : O) (κ dp : O → O) (g : O) : O :=
  κ (queried a g) + dp (queried a g)

def dualAt (a : O) (g : O) : ℕ := 1-chiExt (baseΩ a) g

/-- Definition 3.44 on the specified μ interval. The supplied κ and dp need
only be defined on their λ interval. The principal branch is Definition 3.37. -/
def fullNu (r : List O) (a : O) (κ dp : O → O) (b : O) : O :=
  if b=0 then ev r
  else if IsAddPrincipal b ∧ 1<b then nuPrincipal r b
  else if h : ∃ g : O, b=g+1 then
    let g := h.choose
    fullNu r a κ dp g + depthOffset a κ dp g + (dualAt a g : O)*ev r
  else
    let g := (lastSplit b).1
    let d := (lastSplit b).2
    if _h : g<b ∧ d<b then
      fullNu r a κ dp g + depthOffset a κ dp g + fullNu r a κ dp d
    else ev r
termination_by b
decreasing_by
  · exact (lt_add_one _).trans_eq h.choose_spec.symm
  · exact _h.1
  · exact _h.2

theorem fullNu_zero (r : List O) (a : O) (κ dp : O → O) : fullNu r a κ dp 0=ev r := by
  rw [fullNu.eq_def]
  simp

theorem fullNu_principal (r : List O) (a : O) (κ dp : O → O) {b : O}
    (p : IsAddPrincipal b) (h : 1<b) : fullNu r a κ dp b=nuPrincipal r b := by
  rw [fullNu.eq_def,if_neg p.2,if_pos ⟨p,h⟩]

private theorem lim_not_successor {b : O} (h : IsSuccLimit b) : ¬ ∃ g : O,b=g+1 := by
  rintro ⟨g,rfl⟩
  have t := h.succ_lt (lt_add_one g)
  rw [Order.succ_eq_add_one] at t
  exact (lt_irrefl _) t

theorem fullNu_successor (r : List O) (a : O) (κ dp : O → O) (g : O) :
    fullNu r a κ dp (g+1)=fullNu r a κ dp g + depthOffset a κ dp g+(dualAt a g : O)*ev r := by
  have np : ¬ (IsAddPrincipal (g+1) ∧ 1<g+1) := fun h =>
    lim_not_successor (isSuccLimit_of_isPrincipal_add h.2 h.1.1) ⟨g,rfl⟩
  have ex : ∃ g' : O, g+1=g'+1 := ⟨g,rfl⟩
  have eq : ex.choose=g := by
    have h := (Order.succ_eq_add_one g).trans (ex.choose_spec.trans (Order.succ_eq_add_one ex.choose).symm)
    exact Order.succ_injective h.symm
  rw [fullNu.eq_def,if_neg (ord_add_one_ne_zero g),if_neg np,dif_pos ex,eq]

private theorem last_parts {b g d : O} (hn : IsLastSplit g d b) (g0 : g≠0) :
    g<b ∧ d<b := by
  have gl : g<b := by
    have k := (add_lt_add_iff_left g).2 (pos_iff_ne_zero.2 hn.2.2.1)
    rwa [add_zero,←hn.1] at k
  exact ⟨gl,(Ordinal.le_of_dvd g0 hn.2.2.2).trans_lt gl⟩

/-- A nontrivial last ANF split of a limit gives clause 3, with no sentinels. -/
theorem fullNu_lim (r : List O) (a : O) (κ dp : O → O) {b g d : O}
    (lim : IsSuccLimit b) (hn : IsLastSplit g d b) (g0 : g≠0) :
    fullNu r a κ dp b = fullNu r a κ dp g + depthOffset a κ dp g + fullNu r a κ dp d := by
  have nn : b≠0 := (Ordinal.isSuccLimit_iff.1 lim).1
  have np : ¬ IsAddPrincipal b := by
    intro p
    have h : g<b ∧ d<b := last_parts hn g0
    exact (p.1 h.1 h.2).not_ge hn.1.le
  rw [fullNu.eq_def,if_neg nn,if_neg (fun h : IsAddPrincipal b ∧ 1<b => np h.1),
    dif_neg (lim_not_successor lim),lastSplit_eq hn]
  rw [dif_pos (last_parts hn g0)]

private theorem lim_of_nonzero_nonsucc {b : O} (z : b≠0) (ns : ¬ ∃ g : O,b=g+1) :
    IsSuccLimit b := by
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨z,fun g hg => ?_⟩
  have h := Order.succ_le_of_lt hg
  refine h.lt_of_ne (fun eq => ns ⟨g,?_⟩)
  simpa [Order.succ_eq_add_one] using eq.symm

private theorem infer_presentations {b : O} :
    b=0 ∨ (IsAddPrincipal b ∧ 1<b) ∨ (∃ g : O,b=g+1) ∨
      (IsSuccLimit b ∧ ¬ IsAddPrincipal b) := by
  by_cases z : b=0
  · exact .inl z
  by_cases s : ∃ g : O,b=g+1
  · exact .inr (.inr (.inl s))
  have lim := lim_of_nonzero_nonsucc z s
  by_cases p : IsAddPrincipal b
  · exact .inr (.inl ⟨p,(one_lt_omega0.trans_le (omega0_le_of_isSuccLimit lim))⟩)
  · exact .inr (.inr (.inr ⟨lim,p⟩))

private theorem inferred_last {b : O} (l : IsSuccLimit b) (np : ¬ IsAddPrincipal b) :
    (lastSplit b).1≠0 ∧ IsLastSplit (lastSplit b).1 (lastSplit b).2 b := by
  have n := lastSplit_spec (Ordinal.isSuccLimit_iff.1 l).1
  refine ⟨?_,n⟩
  intro eq
  apply np
  rw [n.1,eq,zero_add]
  exact ⟨n.2.1,n.2.2.1⟩

/-- Every implementation of the printed clauses agrees on each entire
initial interval of indices. -/
theorem fullNu_unique (r : List O) (a : O) (κ dp f : O → O) (M : O)
    (Z : f 0=ev r)
    (P : ∀ b≤M, IsAddPrincipal b → 1<b → f b=nuPrincipal r b)
    (S : ∀ g, g+1≤M → f (g+1)=f g+depthOffset a κ dp g+(dualAt a g : O)*ev r)
    (L : ∀ b≤M, ∀ g d, IsSuccLimit b → IsLastSplit g d b → g≠0 →
      f b=f g+depthOffset a κ dp g+f d)
    (b : O) : b≤M → f b=fullNu r a κ dp b := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro hb
    rcases infer_presentations (b := b) with rfl | ⟨p,h⟩ | ⟨g,rfl⟩ | ⟨l,np⟩
    · rw [Z,fullNu_zero]
    · rw [P _ hb p h,fullNu_principal _ _ _ _ p h]
    · rw [S _ hb,fullNu_successor,ih _ (lt_add_one _) ((lt_add_one _).le.trans hb)]
    · obtain ⟨g0,n⟩ := inferred_last l np
      have t := last_parts n g0
      rw [L _ hb _ _ l n g0,fullNu_lim _ _ _ _ l n g0,
        ih _ t.1 (t.1.le.trans hb),ih _ t.2 (t.2.le.trans hb)]

/-- Scope of the κ/dp inputs: values outside the stated λ interval are
irrelevant once ρ has been bounded for all smaller μ indices. -/
theorem fullNu_oracle_scope (r : List O) (a M Λ : O) (κ dp κ' dp' : O → O)
    (H : ∀ g<M, queried a g≤Λ)
    (K : ∀ x≤Λ, κ' x=κ x) (D : ∀ x≤Λ, dp' x=dp x) {b : O} (hb : b≤M) :
    fullNu r a κ' dp' b=fullNu r a κ dp b := by
  apply fullNu_unique r a κ dp _ M
  · exact fullNu_zero _ _ _ _
  · intro b _ p s
    exact fullNu_principal _ _ _ _ p s
  · intro g hg
    rw [fullNu_successor,depthOffset,depthOffset,
      K _ (H _ ((lt_add_one _).trans_le hg)),D _ (H _ ((lt_add_one _).trans_le hg))]
  · intro b hb g d l n g0
    have gl := (last_parts n g0).1
    rw [fullNu_lim _ _ _ _ l n g0,depthOffset,depthOffset,
      K _ (H _ (gl.trans_le hb)),D _ (H _ (gl.trans_le hb))]
  · exact hb

theorem interior_input_scope {Ω A : ℕ → O} {a : O} (L : Ladder Ω) (M : Ladder A)
    (base : A=baseΩ a) (T : IsTheta0 Ω a) (delta : argD Ω a≠0) {g : O}
    (h : g<muOp Ω A a) : queried a g≤lambdaOp Ω A a := by
  subst A
  have e := baseΩ_zero a
  have top := (lemma_3_7_bounds L M e T delta).2
  calc queried a g = rhoOp (baseΩ a) g := rhoExt_of_ne (h.trans top).ne
    _ ≤ lambdaOp Ω (baseΩ a) a := (lemma_3_14b L M e T delta).1 _ h.le

/-- For a υ endpoint the extended μ and λ are both a^∞ and the κ/dp
queries stay strictly below that cap. -/
theorem endpoint_input_scope {a g : O} (ha : IsE1 a) (h : g < infOp a) :
    queried a g < infOp a := by
  have hi : g<oneInf (baseΩ a) := h
  rw [queried,rhoExt_of_ne hi.ne]
  exact (lemma_3_12 g).trans_lt ((epsMult₁₉ (opow_infOp ha)).1
    (lt_infOp ha) ((logend_le_self g).trans_lt h))


theorem agrees_first_mu (r : List O) (a : O) (ha : IsE1 a) (aw : ω≤a)
    (κ dp : O → O) {b : O} (hb : b≤ω) :
    fullNu r a κ dp b =
      LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu r a κ dp b := by
  refine LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu_unique r a κ dp
    (fullNu r a κ dp) (fullNu_zero _ _ _ _) ?_ ?_ hb
  · intro g hg
    have gi : g<oneInf (baseΩ a) := (hg.trans_le aw).trans (lt_infOp ha)
    rw [fullNu_successor,depthOffset,queried,dualAt,rhoExt_of_ne gi.ne,chiExt_of_ne gi.ne,chiDual,add_assoc]
    simp only [add_assoc]
  · exact fullNu_principal _ _ _ _ ⟨isPrincipal_add_omega0,omega0_ne_zero⟩ one_lt_omega0

end
end LogicUnity.CrossRepo.Wilken2021W37FullLocalNu

#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_zero
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_principal
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_successor
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_lim
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_unique
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.fullNu_oracle_scope
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.interior_input_scope
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.endpoint_input_scope
#print axioms LogicUnity.CrossRepo.Wilken2021W37FullLocalNu.agrees_first_mu
