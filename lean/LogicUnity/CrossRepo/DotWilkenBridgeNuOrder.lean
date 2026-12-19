import LogicUnity.CrossRepo.DotWilkenBridgeCriticalSuccessorFactor
import LogicUnity.CrossRepo.DotWilkenBridgeNuRayReduction

namespace LogicUnity.CrossRepo.DotWilkenBridgeNuOrder
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W37FullLocalNu hiding O
open DotWilkenBridgePrincipalGridBound (fullNu_below_grid_of_depth)
noncomputable section
set_option maxHeartbeats 800000

private theorem query_add_of_below {t p x : O} (X : x≠0)
    (B : p+x < oneInf (baseΩ t)) : queried t (p+x)=queried t x := by
  have X' : x < oneInf (baseΩ t) := le_add_self.trans_lt B
  have pX : p+x≠0 := (X.bot_lt.trans_le le_add_self).ne'
  unfold queried
  rw [rhoExt_of_ne B.ne,rhoExt_of_ne X'.ne,rhoOp,rhoOp,
    ←Wilken2021W63TrackingDepth.logend_end_eq pX,tEnd_add p X,
    Wilken2021W63TrackingDepth.logend_end_eq X]

private theorem dual_add_of_below {t p x : O} (te : IsE1 t) (X : x≠0)
    (B : p+x < oneInf (baseΩ t)) : dualAt t (p+x)=dualAt t x := by
  unfold dualAt
  rw [chiExt_of_ne B.ne,chiExt_of_ne (le_add_self.trans_lt B : x < oneInf (baseΩ t)).ne,
    chi_add (baseLadder te) p X]

private theorem dual_at_most_one (t x : O) : dualAt t x=0 ∨ dualAt t x=1 := by
  unfold dualAt
  omega

/-- Before the next principal boundary d, insertion of a head prefix p
costs at most its wall plus the untranslated ν value. This is a
one-sided bound and does not assume global monotonicity. -/
theorem fullNu_prefix_upper {r : List O} {t p d M : O} {κ dp : O→O}
    (te : IsE1 t) (P : 0 < p) (D : IsAddPrincipal d) (V : d∣p) (I : M < oneInf (baseΩ t)) :
    ∀ e < d, p+e ≤ M →
      fullNu r t κ dp (p+e) ≤ fullNu r t κ dp p + depthOffset t κ dp p + fullNu r t κ dp e := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e IH =>
    intro E B
    by_cases e0 : e=0
    · subst e
      rw [add_zero]
      exact le_self_add.trans le_self_add
    by_cases es : ∃ x, e=x+1
    · obtain ⟨x,rfl⟩ := es
      by_cases x0 : x=0
      · subst x
        rw [zero_add,fullNu_successor]
        have L := fullNu_successor r t κ dp 0
        have Z : eval r ≤ fullNu r t κ dp 1 := by
          rw [←zero_add (1:O),L,fullNu_zero]
          exact le_self_add.trans le_self_add
        apply add_le_add_right
        rcases dual_at_most_one t p with h|h
        · simp [h]
        · simpa [h] using Z
      · have X := (lt_add_one x).trans E
        have BX : p+x ≤ M := by
          rw [←add_assoc] at B
          exact le_self_add.trans B
        have DQ : depthOffset t κ dp (p+x)=depthOffset t κ dp x := by
          simp only [depthOffset,query_add_of_below x0 (BX.trans_lt I)]
        rw [←add_assoc,fullNu_successor,fullNu_successor,DQ,dual_add_of_below te x0 (BX.trans_lt I)]
        simpa only [add_assoc] using
          (add_le_add_left (add_le_add_left (IH x (lt_add_one _) X BX)
            (depthOffset t κ dp x)) ((dualAt t x : O)*eval r))
    · have lim : IsSuccLimit e := by
        rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨e0,fun x X => (Order.succ_le_of_lt X).lt_of_ne ?_⟩
        intro eq
        exact es ⟨x,by simpa [Order.succ_eq_add_one] using eq.symm⟩
      have L := isSuccLimit_add p lim
      by_cases ep : IsAddPrincipal e
      · have vd := principal_dvd_of_le ep.1 ep.2 D.1 D.2 E.le
        have LL : IsLastSplit p e (p+e) := ⟨rfl,ep.1,ep.2,vd.trans V⟩
        exact (fullNu_lim r t κ dp L LL P.ne').le
      · let g := (lastSplit e).1
        let b := (lastSplit e).2
        have W : IsLastSplit g b e := lastSplit_spec e0
        have gn : g≠0 := by
          intro Z
          have J := W.1
          rw [Z,zero_add] at J
          exact ep (J.symm ▸ ⟨W.2.1,W.2.2.1⟩)
        have gx : g < e := W.lt
        have gg : p+g ≤ M := (add_le_add_right gx.le _).trans B
        have L' := IsLastSplit.append D.1 D.2 V W E
        rw [fullNu_lim r t κ dp L L' (P.trans_le le_self_add).ne',
          fullNu_lim r t κ dp lim W gn]
        have Q : depthOffset t κ dp (p+g)=depthOffset t κ dp g := by
          simp only [depthOffset,query_add_of_below gn (gg.trans_lt I)]
        rw [Q]
        simpa only [add_assoc] using
          (add_le_add_left (add_le_add_left (IH g gx (gx.trans E) gg)
            (depthOffset t κ dp g)) (fullNu r t κ dp b))

open Wilken2021W54TrackingEvaluation (Operators)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open Wilken2021W87CheckedTrackingOperands (ValidNu)
open Wilken2021W186StrictNuLower (operator_nu_strict_successor operator_nu_strict_base)

private theorem limit_or_successor {x : O} (Z : x≠0) :
    (∃ b : O,x=b+1) ∨ IsSuccLimit x := by
  by_cases h : ∃ b : O,x=b+1
  · exact .inl h
  · right
    rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨Z,fun g hg => (Order.succ_le_of_lt hg).lt_of_ne ?_⟩
    intro E
    exact h ⟨g,by simpa [Order.succ_eq_add_one] using E.symm⟩

private theorem nonprincipal_limit_parts {x : O} (L : IsSuccLimit x)
    (N : ¬IsAddPrincipal x) :
    let g := (lastSplit x).1
    let d := (lastSplit x).2
    IsLastSplit g d x ∧ g≠0 ∧ 1 < d := by
  let g := (lastSplit x).1
  let d := (lastSplit x).2
  have W : IsLastSplit g d x := lastSplit_spec (Ordinal.isSuccLimit_iff.1 L).1
  refine ⟨W,?_,?_⟩
  · intro z
    have eq := W.1
    change g=0 at z
    rw [z,zero_add] at eq
    exact N (eq.symm ▸ ⟨W.2.1,W.2.2.1⟩)
  · refine (Order.one_le_iff_ne_zero.2 W.2.2.1).lt_of_ne ?_
    intro eq
    have E := W.1
    rw [←eq] at E
    exact (not_isSuccLimit_add_one g) (E ▸ L)

private theorem public_full_nu {t : O} (S : Scope [t]) (B : S.stack.base=t)
    {x : O} (X : x ≤ S.stack.μ) :
    fixedOps.nu [t] x=fullNu [t] t (fun y => (trackingPair [t] y).1)
      (fun y => (trackingPair [t] y).2) x := by
  change trackingNu [t] x=_
  let R : [t]≠[] ∧ Nonempty (Scope [t]) := ⟨by simp,⟨S⟩⟩
  rw [trackingNu,dif_pos R]
  dsimp only
  rw [scope_unique R.1 (Classical.choice R.2) S,if_pos X,B]

/-- The principal right endpoints are the only ones needing an order
argument. All other right endpoints follow from the concrete successor
and limit formulas. -/
theorem ν_strict_of_principal_right {t : O} (te : IsEps t) (S : Scope [t])
    (B : S.stack.base=t) (M : S.stack.μ < oneInf (baseΩ t))
    (principalRight : ∀ x y, x < y → y ≤ S.stack.μ →
      IsAddPrincipal y → 1 < y → fixedOps.nu [t] x < fixedOps.nu [t] y) :
    ∀ x y, x < y → y ≤ S.stack.μ → fixedOps.nu [t] x < fixedOps.nu [t] y := by
  intro x y
  revert x
  induction y using Ordinal.lt_wf.induction with
  | h y IH =>
    intro x xy Y
    rcases limit_or_successor xy.bot_lt.ne' with ⟨g,rfl⟩|L
    · have X := Order.lt_add_one_iff.1 xy
      have step := operator_nu_strict_successor (show ValidNu [t] (g+1) from ⟨S,by simp,Y⟩)
      rcases X.lt_or_eq with H|H
      · exact (IH g (lt_add_one _) x H (le_self_add.trans Y)).trans step
      · exact H.symm ▸ step
    · by_cases p : IsAddPrincipal y
      · exact principalRight x y xy Y p (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit L))
      · let g := (lastSplit y).1
        let d := (lastSplit y).2
        have W : IsLastSplit g d y := lastSplit_spec xy.bot_lt.ne'
        obtain ⟨_,gp,d1⟩ := nonprincipal_limit_parts L p
        have gy : g < y := W.lt
        have gM := gy.le.trans Y
        have dM : d ≤ S.stack.μ := by
          calc d ≤ g+d := le_add_self
               _ = y := W.1.symm
               _ ≤ S.stack.μ := Y
        have dv : ValidNu [t] d := ⟨S,by simp,dM⟩
        have dpos : 0 < fixedOps.nu [t] d :=
          ((Wilken2021W25Evaluator.evalO_isAddPrincipal [t]).2.bot_lt).trans
            (operator_nu_strict_base dv W.2.2.1)
        have EQ := fullNu_lim [t] t (fun y => (trackingPair [t] y).1)
          (fun y => (trackingPair [t] y).2) L W gp
        rw [←public_full_nu S B Y,←public_full_nu S B gM,←public_full_nu S B dM] at EQ
        change fixedOps.nu [t] y=fixedOps.nu [t] g+DotWilkenBridgeNuRayReduction.fixedOffset t g+
          fixedOps.nu [t] d at EQ
        rcases le_or_gt x g with xg|gx
        · have T : fixedOps.nu [t] x ≤ fixedOps.nu [t] g := by
            rcases xg.lt_or_eq with z|z
            · exact (IH g gy x z gM).le
            · exact z.symm ▸ le_rfl
          rw [EQ]
          exact (T.trans le_self_add).trans_lt (lt_add_of_pos_right _ dpos)
        · let u := x-g
          have xe : g+u=x := Ordinal.add_sub_cancel_of_le gx.le
          have ud : u < d := (add_lt_add_iff_left g).1 (xe.symm ▸ (W.1 ▸ xy))
          have U := principalRight u d ud dM ⟨W.2.1,W.2.2.1⟩ d1
          have uM := ud.le.trans dM
          have xM := xy.le.trans Y
          have eqx : g+u ≤ S.stack.μ := xe.symm ▸ xM
          have K := fullNu_prefix_upper (κ:=fun y => (trackingPair [t] y).1)
            (dp:=fun y => (trackingPair [t] y).2) (r:=[t]) (.inr te) gp.bot_lt
            ⟨W.2.1,W.2.2.1⟩ W.2.2.2 M u ud eqx
          rw [←public_full_nu S B eqx,xe,←public_full_nu S B gM,←public_full_nu S B uM] at K
          rw [EQ]
          exact K.trans_lt ((add_lt_add_iff_left _).2 U)

open DotWilkenBridgeNuRayReduction (fixedOffset public_nu_finite_principal_ray)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W99UniformFiniteKappaTail (scope_nat)

private theorem singleton_two_ts {t b : O} (te : IsEps t) (I : t < infOp 1)
    (P : IsAddPrincipal b) (B : 1 < b) (M : b ≤ muBase 1 t) : IsExtTS [t,b] := by
  have R : IsLamRS 0 [t] := by
    refine ⟨.inl rfl,0,[t],rfl,.inr ⟨t,?_⟩⟩
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps te) te I)
  have C : b ≤ segmentMu t := (segmentMu_one_of (one_lt_of_eps te) I).symm ▸ M
  exact ⟨0,.inl rfl,b,P,.inr ⟨[],t,rfl,R,B,C⟩⟩

private theorem principal_ω_multiple {q m : O} (P : IsAddPrincipal q)
    (M : IsAddPrincipal m) (L : q < m) : q*ω ≤ m := by
  obtain ⟨e,E⟩ := principal_eq_opow P.1 P.2
  obtain ⟨f,F⟩ := principal_eq_opow M.1 M.2
  rw [←E,←F] at L ⊢
  rw [←opow_succ]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 ((opow_lt_opow_iff_right one_lt_omega0).1 L))

/-- A double-point comparison on principal ω-rays suffices for full strict
monotonicity of the repaired singleton ν, not only for its grid bounds. -/
theorem ν_strict_of_principal_double_comparison {t : O} (te : IsEps t)
    (ti : t < infOp 1) (S : Scope [t]) (B : S.stack.base=t)
    (cap : S.stack.μ=muBase 1 t) (inf : S.stack.μ < oneInf (baseΩ t))
    (cmp : ∀ q, IsAddPrincipal q → 1 < q → q*ω ≤ S.stack.μ →
      fixedOps.nu [t] (q*2) ≤ fixedOps.nu [t] (q*ω)) :
    ∀ x y, x < y → y ≤ S.stack.μ → fixedOps.nu [t] x < fixedOps.nu [t] y := by
  apply ν_strict_of_principal_right te S B inf
  intro x y xy M P Y
  have yvalid : ValidNu [t] y := ⟨S,by simp,M⟩
  have yval := fixed_nu_principal (by simp) S M P Y
  have py : IsAddPrincipal (fixedOps.nu [t] y) :=
    yval.symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have Z := operator_nu_strict_base yvalid P.2
  have principal (q : O) (Q : IsAddPrincipal q) (q1 : 1 < q) (qy : q < y) :
      fixedOps.nu [t] q < fixedOps.nu [t] y := by
    have m := qy.le.trans M
    rw [fixed_nu_principal (by simp) S m Q q1,yval]
    exact (repaired_thm336.2.2.2.1 _ _ (singleton_two_ts te ti Q q1 (cap ▸ m))
      (singleton_two_ts te ti P Y (cap ▸ M))).1 (SeqLexLT.mid [t] qy [] [])
  have bound (g : O) (G : g < y) : fixedOffset t g < fixedOps.nu [t] y := by
    have z0 : trackingPair [t] 0=(0,0) := by
      let N : Nonempty (Scope [t]) := ⟨S⟩
      have ne : ([t] : List O)≠[] := by simp
      rw [trackingPair,if_neg ne,dif_pos N,scope_unique ne (Classical.choice N) S]
      simpa using scope_nat S 0
    have zero_q {z : O} (zi : z < oneInf (baseΩ t)) (logz : logend z=0) :
        queried t z=0 := by rw [queried,rhoExt_of_ne zi.ne,rhoOp_of_logend_eq_zero logz]
    have ti1 : (1:O) < oneInf (baseΩ t) := (one_lt_of_eps te).trans (lt_infOp (.inr te))
    by_cases g0 : g=0
    · subst g
      simpa [fixedOffset,depthOffset,zero_q (zero_lt_one.trans ti1) (by simp [logend]),z0]
        using py.2.bot_lt
    let q := tEnd g
    have Q : IsAddPrincipal q := tEnd_spec g0
    have qy : q < y := (tEnd_le g0).trans_lt G
    have eq : fixedOffset t g=fixedOffset t q := by
      have gi := (G.trans_le M).trans inf
      have qi := (tEnd_le g0).trans_lt gi
      simp only [fixedOffset,depthOffset,queried,rhoExt_of_ne gi.ne,rhoExt_of_ne qi.ne,
        rhoOp,q,Wilken2021W63TrackingDepth.logend_end_eq g0]
    rw [eq]
    rcases (Order.one_le_iff_pos.2 Q.2.bot_lt).eq_or_lt with q1|q1
    · rw [←q1]
      simpa [fixedOffset,depthOffset,zero_q ti1 ((logend_eq_zero_iff_tEnd one_ne_zero).2 tEnd_one),z0]
        using py.2.bot_lt
    · have w := principal_ω_multiple Q P qy
      have qm := w.trans M
      have ωP := eval_mul_principal Q ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
      have ω1 := q1.trans_le (le_mul_of_one_le_right zero_le one_lt_omega0.le)
      have R := public_nu_finite_principal_ray te ti S Q q1 (cap ▸ qm) 1
      rw [Nat.cast_one,one_add_one_eq_two,mul_one] at R
      have n : 0 < fixedOps.nu [t] q :=
        ((Wilken2021W25Evaluator.evalO_isAddPrincipal [t]).2.bot_lt).trans
          (operator_nu_strict_base ⟨S,by simp,qy.le.trans M⟩ Q.2)
      have d2 : fixedOffset t q < fixedOps.nu [t] (q*2) := by
        rw [R]
        exact le_add_self.trans_lt (lt_add_of_pos_right _ n)
      have endpoint := d2.trans_le (cmp q Q q1 qm)
      rcases w.lt_or_eq with w|w
      · exact endpoint.trans (principal _ ωP ω1 w)
      · exact w ▸ endpoint
  rw [public_full_nu S B (xy.le.trans M)]
  apply fullNu_below_grid_of_depth (M:=x) py Z _ (fun g gx => bound g (gx.trans xy)) x le_rfl
  intro z zx zp z1
  have zM := zx.trans (xy.le.trans M)
  rw [←fixed_nu_principal (by simp) S zM zp z1]
  exact principal z zp z1 (zx.trans_lt xy)

#print axioms ν_strict_of_principal_double_comparison
#print axioms ν_strict_of_principal_right
#print axioms fullNu_prefix_upper
end
end LogicUnity.CrossRepo.DotWilkenBridgeNuOrder
