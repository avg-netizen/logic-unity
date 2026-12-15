import LogicUnity.CrossRepo.ReflectionOrdinaryWaveFence

/-! Elementary map at the first long wave, assembled from actual
canonical row charts. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongWave

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage
open TaggedSumGame PureGameTypes OrdinaryWaveTail OrdinaryWaveFence
open TransfiniteWaveInduction (rho D H D_mono D_normal D_zero CorrectAt cutoff
  exact_transfinite_waves nonterminal_after_three_blocks)
open PureTailChart (pushCap pushCap_old pushCap_top)

abbrev O := Ordinal.{0}
noncomputable def target : O := D (rho*2)

theorem target_formula : target=cutoff+cutoff := by
  rw [target,cutoff,D_mul,D_mul,←mul_assoc]
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem cutoff_pos : 0<cutoff := by
  change 0<D rho
  rw [←D_zero]
  exact D_mono WaveGeometry.rho_pos

theorem below_target : cutoff<target := by
  rw [target_formula]
  exact lt_add_of_pos_right _ cutoff_pos

theorem no_step_one {c : O} (bound : c≤cutoff+cutoff+cutoff)
    (xs : List O) (last : xs.getLast?=some c) : ¬ Fact xs 1 := by
  intro f
  have len := ((fact_iff_candidate last).mp f).2.1
  exact (not_lt_of_ge bound) (nonterminal_after_three_blocks f last (by omega))

theorem source_calc {j : O} (jr : j<rho) : cap j rho=cutoff := by
  rw [cap,←D_shift,add_omega0_opow jr]
  rfl

theorem target_calc {j : O} (jr : j<rho) : cap j (rho*2)=target := by
  rw [cap,←D_shift,show (2:O)=1+1 by norm_num,mul_add,mul_one,←add_assoc,add_omega0_opow jr]
  rw [target,show (2:O)=1+1 by norm_num,mul_add,mul_one]

private theorem cut_above (x : O) (xe : x<cutoff) :
    ∃ j<rho, IsSuccLimit j ∧ x<D j := by
  obtain ⟨q,qr,xq⟩ := (D_normal.lt_iff_exists_lt WaveGeometry.rho_limit).mp xe
  have qω : q<q+ω := lt_add_of_pos_right _ omega0_pos
  have ωρ : ω<rho := by
    change ω<ω^(ω:O)
    calc
      ω = ω^(1:O) := (opow_one _).symm
      _ < ω^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  have cre : q+ω<rho := (isPrincipal_add_omega0_opow (ω:O)) qr ωρ
  exact ⟨q+ω,cre,isSuccLimit_add _ isSuccLimit_omega0,xq.trans (D_mono qω)⟩

theorem pin_bound {e : O} (ep : 0<e) (n : ℕ) (pars : Fin n → Point e) :
    ∃ d<e, ∀ i, (pars i).val≤d ∨ (pars i).val=e := by
  induction n with
  | zero => exact ⟨0,ep,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨d,de,keep⟩ := ih (pars ∘ Fin.castSucc)
    let x := pars (Fin.last n)
    by_cases top : x.val=e
    · exact ⟨d,de,Fin.lastCases (Or.inr top) keep⟩
    · have xe : x.val<e := lt_of_le_of_ne x.prop top
      refine ⟨max d x.val,max_lt de xe,?_⟩
      refine Fin.lastCases (Or.inl (le_max_right ..)) (fun i => ?_)
      rcases keep i with h|h
      · exact Or.inl (h.trans (le_max_left ..))
      · exact Or.inr h

theorem long_chart (older : ∀ z<target, CorrectAt z)
    (n : ℕ) (pars : Fin n → Point cutoff) :
    Nonempty (LocalFencedChart.{1,1,1} (view Fact cutoff true) (view Fact target true)
      pars (pushCap below_target ∘ pars)) := by
  obtain ⟨d,dc,pins⟩ := pin_bound cutoff_pos n pars
  obtain ⟨j,jr,jl,dj⟩ := cut_above d dc
  have e := source_calc jr
  have c := target_calc jr
  have lift : ∀ (e' c' : O), e'=cap j rho → c'=cap j (rho*2) →
      ∀ (ec : e'<c') (a : Fin n → Point e'),
      (∀ z<e', CorrectAt z) → (∀ z<c', CorrectAt z) →
      (∀ ys, ys.getLast?=some e' → ¬ Fact ys 1) →
      (∀ ys, ys.getLast?=some c' → ¬ Fact ys 1) →
      (∀ i, (a i).val<D j ∨ (a i).val=e') →
      Nonempty (LocalFencedChart.{1,1,1} (view Fact e' true) (view Fact c' true) a (pushCap ec ∘ a)) := by
    intro e' c' es cs
    subst e' c'
    intro ec a p q skip1 skip2 fixed
    exact ⟨localChart WaveGeometry.rho_limit WaveGeometry.rho_mul_two_limit jl ec
      (fun z _ h => p z h) (fun z _ h => q z h) skip1 skip2 OrdinalSplitGame.rho_equiv a fixed⟩
  apply lift cutoff target e.symm c.symm below_target pars
  · exact fun z zc => exact_transfinite_waves z zc.le
  · exact older
  · exact no_step_one (le_self_add.trans le_self_add)
  · rw [target_formula]
    exact no_step_one le_self_add
  · intro i
    exact (pins i).imp_left (fun p => p.trans_lt dj)

noncomputable def longMap (older : ∀ z<target, CorrectAt z) : Map Fact cutoff target true :=
  elementary_of_local_charts (view Fact cutoff true) (view Fact target true)
    (pushCap below_target) (long_chart older)

/-- A cap-push elementary map realizes every legal terminal tuple
between the two caps. -/
theorem terminal_fact_from_pushCap {e c : O} (ec : e<c) (f : Map Fact e c true)
    (fn : f.fn = pushCap ec) {xs : List O} {l : ℕ}
    (head : xs.head?=some e) (last : xs.getLast?=some c)
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2≤l) :
    Fact xs l := by
  have high : (l != 1)=true := bne_iff_ne.mpr (by omega)
  apply (fact_iff_candidate last).mpr
  rw [high]
  refine ⟨⟨inc,by omega,by omega⟩,by omega,e,e,head,?_,ec,f,⟨?_,?_,?_⟩⟩
  · rwa [show xs.length-1-l=0 by omega,←List.head?_eq_getElem?]
  · intro x hx
    change (f.fn x).val=x.val
    rw [fn,pushCap_old ec x hx]
  · intro i x y hx hy
    have fit := (List.getElem?_eq_some_iff.mp hy).1
    have ez : i=0 := by omega
    subst i
    have ex : x=(⟨e,(show e≤e from le_rfl)⟩ : Point e) := by
      apply Subtype.ext
      exact Option.some.inj (hx.symm.trans (by rwa [←List.head?_eq_getElem?]))
    have ey : y=c := by
      rw [List.getLast?_eq_getElem?,show xs.length-1=l by omega] at last
      exact Option.some.inj ((by simpa only [Nat.zero_add] using hy.symm : some y=xs[l]?).trans last)
    change (f.fn x).val=y
    rw [fn,ex,pushCap_top,ey]
  · change (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c
    rw [fn,pushCap_top]

/-- The first long-wave specialization. -/
theorem first_long_wave_of_strip {xs : List O} {l : ℕ}
    (older : ∀ z<target, CorrectAt z)
    (head : xs.head?=some cutoff) (last : xs.getLast?=some target)
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2≤l) :
    Fact xs l :=
  terminal_fact_from_pushCap below_target (longMap older) rfl head last inc len l2

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongWave

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongWave.first_long_wave_of_strip
