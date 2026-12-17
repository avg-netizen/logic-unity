import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.RnNodeFaithfulUnitFree

namespace LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth
open Ordinal Order Set
open scoped Classical
open OriginalProblems.Patterns Proofs.N27 Proofs.N61 Alexander313.Carlson
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnNodeFaithfulUnitFree (lhVal_omega_opow kappaVal_omega_opow)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (kappaPrincipal)
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand (eps_lt_inf)

noncomputable section
abbrev O := Ordinal.{0}
private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

private theorem principal_eps0 {x : O} (hx : IsAddPrincipal x) (xe : x<ε₀) :
    kappaPrincipal x=x := by
  have xI := xe.trans (eps_lt_inf 0 zero_le)
  have seg : upsilonSeg x=(0,0) := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  have f : tsBase 1 x=[x] := tsBase_below_eps (.inl rfl) _ hx
    (Order.one_le_iff_ne_zero.2 hx.2) xI fun e he _ =>
      xe.trans_le (epsilon_zero_le_of_omega0_opow_le he.le)
  have tx : tsExt x=[x] := by
    simpa [segPrefix,upsilon_zero,f] using tsExt_eq_base seg (.inl rfl)
  unfold kappaPrincipal
  split
  · rfl
  · rw [seg]
    change ev [x]=x
    exact tx ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ hx

private theorem log_lt_eps0 {x : O} (p : IsAddPrincipal x) (hx : x<ε₀) :
    log ω x<x := by
  apply (log_le_self ω x).lt_of_ne
  intro eq
  have pow : ω ^ log ω x = x := by
    obtain ⟨b,hb⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 p.1).resolve_left p.2
    rw [←hb,log_opow one_lt_omega0]
  rw [eq] at pow
  exact hx.not_ge (epsilon_zero_le_of_omega0_opow_le pow.le)

private theorem split_lt {x : O} (hx : x≠0) (np : ¬ IsAddPrincipal x) :
    (lastSplit x).1<x ∧ (lastSplit x).2<x := by
  obtain ⟨e,p,hn,dv⟩ := lastSplit_spec hx
  have g0 : (lastSplit x).1≠0 := by
    intro z
    apply np
    rw [e,z,zero_add]
    exact ⟨p,hn⟩
  have gl : (lastSplit x).1<x := by
    have k := (add_lt_add_iff_left (lastSplit x).1).2 (pos_iff_ne_zero.mpr hn)
    rw [add_zero,←e] at k
    exact k
  exact ⟨gl,(Ordinal.le_of_dvd g0 dv).trans_lt gl⟩

/-- Unit-base Definition 3.43 below ε₀. Def. 3.37 handles principal κ.
Every decomposable case uses the last ANF summand; recursive calls decrease
the ordinal. Zero outside the specified domain is not a Wilken value. -/
def kappaDepth (x : O) : O × O :=
  if _h : x=0 ∨ ε₀≤x then (0,0)
  else if _p : IsAddPrincipal x then
    if _step : log ω x<x then
      let q := kappaDepth (log ω x)
      (kappaPrincipal x,q.1+q.2)
    else (kappaPrincipal x,0)
  else if _step : (lastSplit x).1<x ∧ (lastSplit x).2<x then
    let g := kappaDepth (lastSplit x).1
    let d := kappaDepth (lastSplit x).2
    (g.1+g.2+d.1,d.2)
  else (0,0)
termination_by x
decreasing_by
  · exact _step
  · exact _step.1
  · exact _step.2

theorem kappaDepth_zero : kappaDepth 0=(0,0) := by
  rw [kappaDepth.eq_def]
  simp

theorem kappaDepth_principal {x : O} (p : IsAddPrincipal x) (hx : x<ε₀) :
    kappaDepth x = (kappaPrincipal x,(kappaDepth (log ω x)).1+(kappaDepth (log ω x)).2) := by
  rw [kappaDepth.eq_def,dif_neg (not_or_intro p.2 hx.not_ge),dif_pos p,dif_pos (log_lt_eps0 p hx)]

theorem kappaDepth_lastSum {x : O} (hx : x<ε₀) (x0 : x≠0) (np : ¬ IsAddPrincipal x) :
    kappaDepth x =
      let g := kappaDepth (lastSplit x).1
      let d := kappaDepth (lastSplit x).2
      (g.1+g.2+d.1,d.2) := by
  rw [kappaDepth.eq_def,dif_neg (not_or_intro x0 hx.not_ge),dif_neg np,dif_pos (split_lt x0 np)]

private def native (rows : Rows) (x : O) : O × O :=
  (kappaVal rows x,lhVal x-kappaVal rows x)

private theorem eps_dom {x : O} (h : x<ε₀) : x<canonicalAnswer 2 :=
  lt_canonicalAnswer_of_le_eps0 h.le

private theorem native_sum_parts {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : O} (hx : x<ε₀) : (native rows x).1+(native rows x).2=lhVal x :=
  Ordinal.add_sub_cancel_of_le (kappaVal_le_lhVal hR (eps_dom hx))

private theorem native_sum {rows : Rows} (hR : presents (· ≤ 2) false rows) {g d : O}
    (hg : g<ε₀) (hd : d<ε₀) (dp : 0<d) :
    native rows (g+d)=((native rows g).1+(native rows g).2+(native rows d).1,(native rows d).2) := by
  rw [native_sum_parts hR hg]
  have k := kappaVal_add hR (eps_dom hg) (eps_dom hd) dp
  have v := lhVal_add (eps_dom hg) (eps_dom hd)
  have rs := native_sum_parts hR hd
  change kappaVal rows d + (lhVal d-kappaVal rows d)=lhVal d at rs
  simp only [native,k,v,Prod.mk.injEq,true_and]
  have eq : lhVal g+kappaVal rows d+(lhVal d-kappaVal rows d)=lhVal g+lhVal d := by
    rw [add_assoc,rs]
  rw [←eq,Ordinal.add_sub_cancel]

private theorem native_principal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : O} (px : IsAddPrincipal x) (hx : x<ε₀) :
    native rows x = (x,lhVal (log ω x)) := by
  obtain ⟨b,hb⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 px.1).resolve_left px.2
  change ((ω : O)^b) = x at hb
  have powe : (ω : O)^b<ε₀ := by rwa [hb]
  have be : b<ε₀ := (right_le_opow _ one_lt_omega0).trans_lt powe
  rw [←hb,log_opow one_lt_omega0]
  have kv : kappaVal rows ((ω : O)^b) = ω^b := by
    rcases eq_zero_or_pos b with rfl | bp
    · rw [opow_zero,kappaVal_one hR]
    · exact kappaVal_omega_opow hR bp be
  simp only [native,kv,lhVal_omega_opow be,Ordinal.add_sub_cancel]

/-- Literal equality of the independently defined Wilken recursion and native pure R₂ below ε₀. -/
theorem kappaDepth_eq_native {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (x : O) (hx : x<ε₀) : kappaDepth x=native rows x := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    by_cases x0 : x=0
    · subst x
      simp [kappaDepth_zero,native,kappaVal_zero hR,lhVal_zero]
    · by_cases p : IsAddPrincipal x
      · have l := log_lt_eps0 p hx
        rw [kappaDepth_principal p hx,ih _ l (l.trans hx), native_sum_parts hR (l.trans hx),
          principal_eps0 p hx,native_principal hR p hx]
      · have h := split_lt x0 p
        have hs := lastSplit_spec x0
        rw [kappaDepth_lastSum hx x0 p]
        simp only [ih _ h.1 (h.1.trans hx),ih _ h.2 (h.2.trans hx)]
        rw [←native_sum hR (h.1.trans hx) (h.2.trans hx) (pos_iff_ne_zero.mpr hs.2.2.1),←hs.1]

theorem complete_initial_agreement {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : O} (hx : x<ε₀) :
    (kappaDepth x).1=kappaVal rows x ∧ (kappaDepth x).1+(kappaDepth x).2=lhVal x := by
  rw [kappaDepth_eq_native hR x hx,native_sum_parts hR hx]
  exact ⟨rfl,rfl⟩

/-- The arbitrary ANF-cut clause follows, not just the last-summand implementation. -/
theorem arbitrary_initial_cut {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {g d : O} (hs : g+d<ε₀) (d0 : 0<d) :
    kappaDepth (g+d)=((kappaDepth g).1+(kappaDepth g).2+(kappaDepth d).1,(kappaDepth d).2) := by
  have hg := le_self_add.trans_lt hs
  have hd := le_add_self.trans_lt hs
  rw [kappaDepth_eq_native hR _ hs,kappaDepth_eq_native hR _ hg,kappaDepth_eq_native hR _ hd,
    native_sum hR hg hd d0]

theorem omegaSq_κ_dp {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    kappaDepth ((ω : O) ^ (2:O))=((ω : O) ^ (2:O),2) := by
  have n : (2 : O)<ε₀ := by simpa using natCast_lt_epsilon 2 (0:O)
  have x : (ω : O)^(2:O)<ε₀ :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 n).trans_eq (omega0_opow_epsilon 0)
  rw [kappaDepth_eq_native hR _ x, native_principal hR
    ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩ x,log_opow one_lt_omega0]
  congr 1
  simpa using lhVal_nat 2

section Numeric
open R1Calculator
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaSqTwo : NONote := ⟨.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaSqThree : NONote := ⟨.oadd nTwo.val 1 (.oadd .zero 3 .zero), by decide⟩
theorem r1calc_omegaSq_end : endpoint nOmegaSq.val = nOmegaSqTwo.val := by decide
theorem r1calc_omegaSq_within : intervalCheck nOmegaSq nOmegaSqTwo = true := by decide
theorem r1calc_omegaSq_next : intervalCheck nOmegaSq nOmegaSqThree = false := by decide
end Numeric

end
end LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth


#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_zero
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_principal
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_lastSum
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_eq_native
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.complete_initial_agreement
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.arbitrary_initial_cut
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.omegaSq_κ_dp
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.r1calc_omegaSq_end
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.r1calc_omegaSq_within
#print axioms LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.r1calc_omegaSq_next
