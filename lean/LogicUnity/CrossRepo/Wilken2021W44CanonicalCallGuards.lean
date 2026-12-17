import LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda

namespace LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open Ordinal Order
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open LogicUnity.CrossRepo.Wilken2021W41CanonicalIota
open LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta

noncomputable section

theorem canonical_size_pos {s : O → O → O} {τ : O} {c : Code}
    (hc : Canon s τ c) (n : val c≠0) : 0<termLength c := by
  cases hc with
  | nil => exact (n rfl).elim
  | @cons τ a r e cc dom sel C R f =>
    have w : 0<termLength a.code := by
      change 0 < if val a.arg=0 then 1 else termLength a.arg+4
      split <;> omega
    change 0<termLength a.code+termLength r
    omega

/-- The actual head-and-suffix ANF cut of a nonprincipal canonical code; both
parts retain their exact scoped meaning and have positive, smaller lengths. -/
theorem canonical_head_cut {s : O → O → O} {τ : O} {c : Code}
    (hc : Canon s τ c) (n : val c≠0) (p : ¬ IsAddPrincipal (val c)) :
    ∃ g d : Code, Canon s τ g ∧ Canon s τ d ∧ IsAddPrincipal (val g) ∧ val d≠0 ∧
       front d≤val g ∧ val c=val g+val d ∧
       termLength g<termLength c ∧ termLength d<termLength c := by
  cases hc with
  | nil => exact (n rfl).elim
  | @cons τ a r h cc dom sel C R f =>
    have P : IsAddPrincipal a.value :=
      ⟨thetaLim_principal (baseLadder h) _ _,(thetaLim_pos (baseLadder h) _ _).ne'⟩
    have r0 : val r≠0 := by
      intro z
      apply p
      change IsAddPrincipal (a.value+val r)
      rw [z,add_zero]
      exact P
    let g : Code := .sum a.code (.hole 0)
    have H : Canon s τ g := .cons h cc dom sel C (.nil τ) zero_le
    have vg : val g=a.value := by change a.value+0=a.value; simp
    have lg : termLength g=termLength a.code := by simp [g,termLength]
    have g0 := canonical_size_pos H (vg.symm ▸ P.2)
    have lr := canonical_size_pos R r0
    refine ⟨g,r,H,R,vg.symm ▸ P,r0,vg.symm ▸ f,?_,?_,?_⟩
    · change a.value+val r=val g+val r
      rw [vg]
    · change termLength g<termLength a.code+termLength r
      omega
    · change termLength r<termLength a.code+termLength r
      omega

/-- Semantic arguments and canonical ranks for the two nonprincipal calls
in Definition 3.43. The nonzero right suffix holds the dp value. -/
structure ScopedCut (s : O → O → O) (τ β : O) where
  g : O
  d : O
  principal : IsAddPrincipal g
  dpos : 0<d
  ordered : ∃ q : Code, Canon s τ q ∧ val q=d ∧ front q≤g
  sum_eq : g+d=β
  gle : g≤β
  dle : d≤β
  g_smaller : scopedLength s τ g<scopedLength s τ β
  d_smaller : scopedLength s τ d<scopedLength s τ β

theorem scoped_cut_exists {s : O → O → O} (S : ScopePolicy s) {τ β : O}
    (ht : IsE1 τ) (ct : τ<ω₁) (hi : β < infOp τ)
    (z : β≠0) (p : ¬ IsAddPrincipal β) :
    Nonempty (ScopedCut s τ β) := by
  obtain ⟨c,⟨hc,e⟩,_⟩ := canonical_in_interval S ht ct hi
  obtain ⟨g,d,hg,hd,pg,zd,ord,hs,lg,ld⟩ := canonical_head_cut hc (e.symm ▸ z) (e.symm ▸ p)
  have E := hs.symm.trans e
  have l : scopedLength s τ (val c)=termLength c := scopedLength_eq hc
  exact ⟨⟨val g,val d,pg,pos_iff_ne_zero.2 zd,⟨d,hd,rfl,ord⟩,E,le_self_add.trans_eq E,le_add_self.trans_eq E,
    by rw [scopedLength_eq hg,←e,l]; exact lg,by rw [scopedLength_eq hd,←e,l]; exact ld⟩⟩

private theorem atom_fields {s : O → O → O} {τ : O} {p : Atom}
    (h : Canon s τ (.sum p.code (.hole 0))) :
    IsE1 p.base ∧ p.base<ω₁ ∧ val p.arg<thetaLimSup (baseΩ p.base) (p.k+1) ∧
      p.base=(if p.k=0 then s τ p.value else τ) := by
  generalize ec : Code.sum p.code (.hole 0)=v at h
  cases h with
  | nil => cases ec
  | @cons τ q r e cc d sel C R f =>
    have U : ∀ a b : Atom, a.code=b.code → a=b := by
      intro a b eq; cases a; cases b; simpa [Atom.code] using eq
    have h := U p q (Code.sum.inj ec).1
    subst q
    exact ⟨e,cc,d,sel⟩

/-- The live non-epsilon clause of the depth operator recurses on precisely
the quotient-log in the current base; its index remains in the old domain. -/
theorem current_quotient_guard {s : O → O → O} (S : ScopePolicy s) {τ β : O}
    (ht : IsE1 τ) (ct : τ<ω₁) (l : τ<β) (u : β < infOp τ)
    (p : IsAddPrincipal β) (e : ¬ IsEps β) :
    log ω (β/τ)≤β ∧ scopedLength s τ (log ω (β/τ))<scopedLength s τ β := by
  obtain ⟨c,⟨hc,ec⟩,_⟩ := canonical_in_interval S ht ct u
  obtain ⟨a,rfl⟩ := single_of_principal hc (ec.symm ▸ p)
  have ev : a.value=β := by simpa [val,Atom.value] using ec
  obtain ⟨ha,ac,hd,hs⟩ := atom_fields hc
  have csmall : a.value<ω₁ := (ev.trans_lt u).trans (infOp_lt_omega1 ht ct)
  have K := (low_atom_iff ha ac hd).1 csmall
  have bh : a.base=τ := by rw [hs,if_pos K,ev,S.stay _ _ l.le]
  obtain ⟨_,q,_,hq,_,eq,_,sq⟩ := canonical_log_atom S ht hc csmall (ev.symm ▸ e)
  have E : val q=log ω (β/τ) := by rwa [ev,bh] at eq
  have τ1 : 1≤τ := by
    rcases ht with rfl | h
    · exact le_rfl
    · exact (one_lt_of_eps h).le
  have v : β/τ≤β := Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le τ1)
  refine ⟨(log_le_self _ _).trans v,?_⟩
  rw [←E,scopedLength_eq hq,←ec,scopedLength_eq hc]
  simpa [termLength] using sq

end
end LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards


#print axioms LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards.canonical_size_pos
#print axioms LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards.canonical_head_cut
#print axioms LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards.scoped_cut_exists
#print axioms LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards.current_quotient_guard
