import LogicUnity.CrossRepo.DoubleOmegaAnchorTailCopy

/-! Use the original protected pure-scale trace to isolate an
arbitrary small ordinal source coefficient beneath two anchors. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
set_option maxHeartbeats 2500000
variable {R : Rows}

noncomputable def doubleOmegaCopiesOrdinalSource (c : ℕ) (m a : O) : O :=
  doubleOmegaCopies c a+a*m

private theorem ordinal_buffer_lt_anchor {a r m : O} (ea : (ω:O)^a=a)
    (ma : m<a) (ra : r<a) : a*m+r<doubleOmegaAnchor a := by
  have s : a*m+r<a*(m+1) := by
    rw [mul_add,mul_one]
    exact (isNormal_add_right _).strictMono ra
  have s2 : a*(m+1)≤a*a := by
    rw [←Order.succ_eq_add_one]
    exact mul_le_mul_right (Order.succ_le_of_lt ma) a
  have H : a*a=a^(2:O) := by
    rw [show (2:O)=Order.succ 1 by rw [Order.succ_eq_add_one]; norm_num,opow_succ,opow_one]
  have w2 : ω≤(ω:O)*2 := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone (by norm_num : (1:O)≤2)
  have e : (2:O)<ω*2+1 := (natCast_lt_omega0 2).trans_le (w2.trans le_self_add)
  have b : a^(2:O)<doubleOmegaAnchor a := by
    simpa only [doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono e
  exact s.trans_le (s2.trans (H.symm ▸ b).le)

private noncomputable def ordinalSourceHead (e : O) : BandTerm :=
  if e=0 then .root else .node .root 1 (.old e)

private theorem ordinalSourceHead_ok {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    (ordinalSourceHead e).Valid a ∧ a≤(ordinalSourceHead e).val a ∧
      (ω:O)^((ordinalSourceHead e).val a)=a*ω^e := by
  by_cases ez : e=0
  · subst e
    simp [ordinalSourceHead,BandTerm.Valid,BandTerm.val,ea]
  have v : (ordinalSourceHead e).val a=a+e := by
    simp [ordinalSourceHead,ez,BandTerm.val,ea]
  refine ⟨?_,?_,?_⟩
  · simp only [ordinalSourceHead,if_neg ez,BandTerm.Valid,BandTerm.val,ea,Nat.cast_one,mul_one,true_and,le_refl,Nat.zero_lt_succ]
    exact ⟨eA,eA,lt_add_of_pos_right a (pos_of_ne_zero ez)⟩
  · rw [v]
    exact le_self_add
  · rw [v,opow_add,ea]

private noncomputable def sourceCoefficient (m : O) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp (div_opow_log_lt m one_lt_omega0))

private theorem sourceCoefficient_spec (m : O) : m/ω^(log ω m)=(sourceCoefficient m:O) :=
  Classical.choose_spec (Ordinal.lt_omega0.mp (div_opow_log_lt m one_lt_omega0))

private noncomputable def ordinalSourceTerm (m r : O) : BandTerm :=
  if m=0 then .old r else if m=1 ∧ r=0 then .root else
    .node (ordinalSourceHead (log ω m)) (sourceCoefficient m)
      (ordinalSourceTerm (m%ω^(log ω m)) r)
termination_by m
decreasing_by exact mod_opow_log_lt_self _ ‹m≠0›

private theorem ordinal_source_term_ok {a r m : O} (ea : (ω:O)^a=a) (ma : m<a) (ra : r<a) :
    (ordinalSourceTerm m r).Valid a ∧ (ordinalSourceTerm m r).val a=a*m+r := by
  induction m using WellFoundedLT.induction with
  | ind m ih=>
    rw [ordinalSourceTerm]
    by_cases mz : m=0
    · simp [mz,BandTerm.Valid,BandTerm.val,ra]
    by_cases mr : m=1 ∧ r=0
    · obtain ⟨rfl,rfl⟩ := mr
      simp [BandTerm.Valid,BandTerm.val]
    let e := log ω m
    let b := (ω:O)^e
    let q := m%b
    have qlt : q<m := mod_opow_log_lt_self _ mz
    have qb : q<b := Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    let n := sourceCoefficient m
    have hn : m/b=(n:O) := sourceCoefficient_spec m
    have np : 0<n := by
      have hp := div_opow_log_pos ω mz
      rw [hn] at hp
      exact_mod_cast hp
    have eq : b*(n:O)+q=m := by rw [←hn]; exact Ordinal.div_add_mod _ _
    have eA : e<a := (log_le_self _ _).trans_lt ma
    obtain ⟨pV,Plo,ex⟩ := ordinalSourceHead_ok ea eA
    obtain ⟨uV,uE⟩ := ih q qlt (qlt.trans ma)
    simp only [if_neg mz,if_neg mr]
    change (BandTerm.node (ordinalSourceHead e) n (ordinalSourceTerm q r)).Valid a ∧ _=_
    have val : (BandTerm.node (ordinalSourceHead e) n (ordinalSourceTerm q r)).val a=a*m+r := by
      change ω^((ordinalSourceHead e).val a)*(n:O)+(ordinalSourceTerm q r).val a=_
      rw [ex,uE,mul_assoc,←add_assoc,←mul_add,eq]
    have ulim : (ordinalSourceTerm q r).val a<ω^((ordinalSourceHead e).val a) := by
      rw [uE,ex]
      calc a*q+r<a*q+a := (isNormal_add_right _).strictMono ra
        _=a*Order.succ q := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _≤a*b := mul_le_mul_right (Order.succ_le_of_lt qb) _
    have high : a<a*m+r := by
      by_cases m1 : m=1
      · have rp : 0<r := pos_of_ne_zero fun h=>mr ⟨m1,h⟩
        simpa only [m1,mul_one] using lt_add_of_pos_right a rp
      · have M : (1:O)<m := lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_of_ne_zero mz)) (Ne.symm m1)
        exact (show a<a*m by simpa only [mul_one] using
          (isNormal_mul_right (epsilon_pos ea)).strictMono M).trans_le le_self_add
    exact ⟨⟨pV,uV,Plo,np,ulim,val.symm ▸ high⟩,val⟩

private noncomputable def copiesOrdinalSourceTerm (c : ℕ) (U : BandTerm) : BandTerm :=
  attachDoubleOmegaAnchors c U

private theorem copiesOrdinalSourceTerm_ok {a r m : O} (ea : (ω:O)^a=a)
    {c : ℕ} (c0 : 0<c) (ma : m<a) (ra : r<a) :
    let U := copiesOrdinalSourceTerm c (ordinalSourceTerm m r)
    U.IsNew ∧ U.Valid a ∧ U.val a=doubleOmegaCopiesOrdinalSource c m a+r := by
  let T := ordinalSourceTerm m r
  let U := copiesOrdinalSourceTerm c T
  obtain ⟨tail,te⟩ := ordinal_source_term_ok ea ma ra
  have lt : T.val a<doubleOmegaAnchor a := by
    rw [show T.val a=a*m+r from te]
    exact ordinal_buffer_lt_anchor ea ma ra
  obtain ⟨new,valid,E⟩ := attachDoubleOmegaAnchors_ok ea c0 tail lt
  exact ⟨new,valid,by rw [show U.val a=doubleOmegaCopies c a+T.val a from E,
    show T.val a=a*m+r from te, doubleOmegaCopiesOrdinalSource,add_assoc]⟩

/-- Protect the anchor copies and any fixed coefficient below the epsilon source. -/
theorem double_omega_ordinal_source_short_succ_iff (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) {m a r : O} (ea : (ω:O)^a=a) (m0 : m≠0) (ma : m<a) (ra : r<a) :
    R 1 a (doubleOmegaCopiesOrdinalSource c m a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ m<d ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopiesOrdinalSource c m d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach
    obtain ⟨q,_,_,_,qBound,_,qProtect⟩ :=
      finite_protected_pure_scale_trace hR ea le_rfl (nextEpsLevel_isLeast hR a 0).1.2
        m (pos_of_ne_zero m0) ma
    have Ga : a*m≤doubleOmegaAnchor a := by
      simpa only [add_zero] using (ordinal_buffer_lt_anchor (r:=0) ea ma (epsilon_pos ea)).le
    apply protected_two_anchor_tail_reflect hR c2 (G:=fun x=>x*m) ea ma ra Ga q
    · intro x hx
      have H := qBound x hx
      rw [ea] at H
      exact H.trans ((ordinal_buffer_lt_anchor ea ma ((scaleTail_le m).trans_lt ma)).le)
    · intro f C fix de md _
      have blocks := qProtect f C fix de md (f a) le_rfl (nextEpsLevel_isLeast hR (f a) 0).1.2
        (by rw [de,ea])
      rwa [de,ea] at blocks
    · exact reach
  · intro cof
    obtain ⟨new,vok,E⟩ := copiesOrdinalSourceTerm_ok ea c0 ma ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea vok new (by
      intro p hp
      obtain ⟨d,dp,da,md,rd,de,reach⟩ := cof p hp
      obtain ⟨_,ok,e⟩ := copiesOrdinalSourceTerm_ok de c0 md rd
      exact ⟨d,da,dp,de,ok,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_ordinal_source_short_succ_iff
