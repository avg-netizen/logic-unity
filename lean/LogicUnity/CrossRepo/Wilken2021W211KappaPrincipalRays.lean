import LogicUnity.CrossRepo.Wilken2021W210KappaSibling
namespace LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (nextRows nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower (operator_nu_strict_base)
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization (stack_mu)
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier

open LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixed_kappa_global)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain

open LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap

open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure (intrinsic_cut)
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair (valid_kappa_smaller)
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation (public_pair_from_any_state)
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa (tracking_kappa_positive)
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (global_nat scope_nat)
noncomputable section

private theorem principal_omega_mul {a : O} (P : IsAddPrincipal a) :
    ω ^ (log ω a+1)=a*ω := by
  obtain ⟨e,E⟩ := principal_eq_opow P.1 P.2
  rw [← E,log_opow one_lt_omega0,opow_add,opow_one]

theorem local_same_principal_band_sum {C : Block} (s : State C) {a z : O}
    (P : IsAddPrincipal a) (Z : 0<z) (sx : s.x=a+z) (upper : a+z<a*ω) :
    ∃ ha : a≤s.x, ∃ hz : z≤s.x,
      localCountableFix s=((localCountableFix (s.cut a ha)).total+
        (localCountableFix (s.cut z hz)).1,(localCountableFix (s.cut z hz)).2) := by
  have below : a<a+z := lt_add_of_pos_right _ Z
  have lg : log ω (a+z)=log ω a := by
    apply (log_eq_iff one_lt_omega0 below.bot_lt.ne' _).2
    exact ⟨(opow_log_le_self _ P.2).trans below.le,(principal_omega_mul P).symm ▸ upper⟩
  have pow : ω^log ω a=a := by
    obtain ⟨e,E⟩ := principal_eq_opow P.1 P.2
    rw [← E,log_opow one_lt_omega0]
  have N : s.x≠0 := sx.symm ▸ below.bot_lt.ne'
  have NP : ¬IsAddPrincipal s.x := by
    intro H
    have Q : ω^log ω s.x=s.x := by
      obtain ⟨e,E⟩ := principal_eq_opow H.1 H.2
      rw [← E,log_opow one_lt_omega0]
    rw [sx,lg,pow] at Q
    exact below.ne Q
  let K := chosenCut s N NP
  have F := intrinsic_cut s N NP
  have eqA : K.g=a := F.1.trans (by rw [sx,lg,pow])
  have eqZ : K.d=z := F.2.trans (by rw [sx,lg,pow,Ordinal.add_sub_cancel])
  let u := s.cut K.g K.gle
  let v := s.cut K.d K.dle
  let ha : a≤s.x := sx.symm ▸ below.le
  let hz : z≤s.x := sx.symm ▸ le_add_self
  have eu : u=s.cut a ha := by
    simp only [u,State.cut]
    congr 1
  have ev : v=s.cut z hz := by
    simp only [v,State.cut]
    congr 1
  have Step := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s N NP
  change localCountableFix s=((localCountableFix u).total+
    (localCountableFix v).1,(localCountableFix v).2) at Step
  exact ⟨ha,hz,by rwa [eu,ev] at Step⟩

theorem public_same_principal_band_sum {r : List O} {a z : O}
    (P : IsAddPrincipal a) (Z : 0<z) (upper : a+z<a*ω) (V : ValidKappa r (a+z)) :
    trackingPair r (a+z)=((trackingPair r a).total+(trackingPair r z).1,(trackingPair r z).2) := by
  rcases V with ⟨rfl,ct⟩ | ⟨S,ne,⟨cap,ins⟩|⟨roof,U⟩⟩
  · let s := rootState (a+z) ct
    obtain ⟨ha,hz,F⟩ := local_same_principal_band_sum s P Z rfl upper
    have ac : a<ω₁ := ha.trans_lt ct
    have zc : z<ω₁ := hz.trans_lt ct
    have A := virtual_state_is_global (s.cut a ha) rfl ac
    have B := virtual_state_is_global (s.cut z hz) rfl zc
    change localCountableFix (s.cut a ha)=globalFix a ac at A
    change localCountableFix (s.cut z hz)=globalFix z zc at B
    rw [trackingPair,if_pos rfl,dif_pos ct,globalFix_unfold ct (Z.trans_le le_add_self).ne',F,A,B,
      trackingPair,if_pos rfl,dif_pos ac]
    have zEq : trackingPair [] z=globalFix z zc := by rw [trackingPair,if_pos rfl,dif_pos zc]
    rw [zEq]
  · let s : State S.block := ⟨S.stack,a+z,S.legal,cap,ins⟩
    obtain ⟨ha,hz,F⟩ := local_same_principal_band_sum s P Z rfl upper
    have A := public_pair_from_any_state (s.cut a ha)
    have B := public_pair_from_any_state (s.cut z hz)
    have W := public_pair_from_any_state s
    change trackingPair S.stack.fullRefs a=localCountableFix (s.cut a ha) at A
    change trackingPair S.stack.fullRefs z=localCountableFix (s.cut z hz) at B
    change trackingPair S.stack.fullRefs (a+z)=localCountableFix s at W
    rw [S.refs] at A B W
    rw [W,F,← A,← B]
  · have L := epsP₁₉ (roof.symm ▸ opow_infOp (S.stack.baseE S.legal))
    have E : ω^(log ω a+1)=a*ω := principal_omega_mul P
    have logEq : log ω (a+z)=log ω a := (log_eq_iff one_lt_omega0
      (Z.trans_le le_add_self).ne' _).2 ⟨(opow_log_le_self _ P.2).trans le_self_add,E.symm ▸ upper⟩
    obtain ⟨k,K⟩ := principal_eq_opow L.1 L.2
    have e1 : log ω (a+z)=k := by rw [← K,log_opow one_lt_omega0]
    have h : a+z=a := by
      calc
        a+z=ω^k := K.symm
        _=ω^log ω a := congrArg (fun q : O => ω^q) (e1.symm.trans logEq)
        _=a := by
          obtain ⟨g,G⟩ := principal_eq_opow P.1 P.2
          rw [← G,log_opow one_lt_omega0]
    exact ((lt_add_of_pos_right a Z).ne h.symm).elim

theorem public_kappa_finite_ray {r : List O} {a : O} (P : IsAddPrincipal a) (n : ℕ)
    (V : ValidKappa r (a*((n:O)+1))) :
    trackingPair r (a*((n:O)+1))=
      ((trackingPair r a).total*(n:O)+(trackingPair r a).1,(trackingPair r a).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := a*((n:O)+1)
    have Ze : a*((n.succ:O)+1)=a+z := by
      rw [Nat.cast_succ,show (n:O)+1+1=1+((n:O)+1) by
        rw [← Nat.cast_succ,← Nat.cast_succ,← Nat.cast_one,← Nat.cast_add]
        congr 1
        omega,mul_add,mul_one]
    have pos : 0<z := mul_pos P.2.bot_lt (lt_add_one (n:O)).bot_lt
    have lt : a+z<a*ω := by
      rw [← Ze]
      exact mul_lt_mul_of_pos_left (by simpa only [Nat.cast_succ] using natCast_lt_omega0 n.succ.succ) P.2.bot_lt
    have low := valid_kappa_smaller V (show z≤a*((n.succ:O)+1) by rw [Ze]; exact le_add_self)
    have k := ih low
    change trackingPair r z=_ at k
    rw [Ze,public_same_principal_band_sum P pos lt (Ze ▸ V),k,Nat.cast_succ,mul_add,mul_one]
    have comm : (trackingPair r a).total*((n:O)+1)=
        (trackingPair r a).total+(trackingPair r a).total*(n:O) := by
      rw [← Nat.cast_succ,show n.succ=1+n by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    rw [← mul_one ((trackingPair r a).total),mul_one]
    congr 1
    exact (add_assoc _ _ _).symm.trans (congrArg (fun q : O => q+(trackingPair r a).1)
      (comm.symm.trans (mul_add_one _ _)))

theorem kappa_finite_ray_sup {r : List O} {a : O} (P : IsAddPrincipal a)
    (V : ValidKappa r (a*ω)) :
    (⨆ n : ℕ, fixedOps.kappa r (a*((n:O)+1)))=(trackingPair r a).total*ω := by
  let b := (trackingPair r a).total
  let k := (trackingPair r a).1
  have kB : k≤b := le_self_add
  have E (n : ℕ) : fixedOps.kappa r (a*((n:O)+1))=b*(n:O)+k := by
    have L : a*((n:O)+1)≤a*ω := mul_le_mul_right
      (show (n:O)+1≤ω from (natCast_lt_omega0 n.succ).le) a
    exact congrArg Prod.fst (public_kappa_finite_ray P n (valid_kappa_smaller V L))
  simp only [E]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    calc
      b*(n:O)+k ≤ b*(n:O)+b := add_le_add_right kB _
      _ = b*((n:O)+1) := (mul_add_one _ _).symm
      _ ≤ b*ω := mul_le_mul_right (show (n:O)+1≤ω from (natCast_lt_omega0 n.succ).le) b
  · rw [← iSup_natCast,Ordinal.mul_iSup]
    exact Ordinal.iSup_le (fun n => le_self_add.trans (Ordinal.le_iSup (fun m : ℕ => b*(m:O)+k) n))

theorem corollary_347_kappa_iff_ray_continuity {r : List O} {a : O} (P : IsAddPrincipal a)
    (V : ValidKappa r (a*ω)) :
    fixedOps.kappa r (a*ω)=(trackingPair r a).total*ω ↔
      fixedOps.kappa r (a*ω)=(⨆ n : ℕ, fixedOps.kappa r (a*((n:O)+1))) := by
  rw [kappa_finite_ray_sup P V]

theorem principal_gap_necessary {r : List O} {a b : O} (P : IsAddPrincipal a)
    (Q : IsAddPrincipal b) (H : a<b) (V : ValidKappa r b)
    (strict : ∀ x, x<b → fixedOps.kappa r x<fixedOps.kappa r b) :
    (trackingPair r a).total*ω ≤ fixedOps.kappa r b := by
  have L : a*ω≤b := by
    obtain ⟨e,E⟩ := principal_eq_opow P.1 P.2
    obtain ⟨f,F⟩ := principal_eq_opow Q.1 Q.2
    rw [← E,← F] at H ⊢
    have A : ω^e * ω = ω^(e+1) := by rw [opow_add,opow_one]
    rw [A]
    exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 ((opow_lt_opow_iff_right one_lt_omega0).1 H))
  rw [← kappa_finite_ray_sup P (valid_kappa_smaller V L)]
  apply Ordinal.iSup_le
  intro n
  exact (strict _ ((mul_lt_mul_of_pos_left (by simpa only [Nat.cast_succ] using natCast_lt_omega0 n.succ) P.2.bot_lt).trans_le L)).le


/-- The nontrivial gap is between *principal operand blocks*, not between their successors. -/
def PrincipalGaps (r : List O) (cap : O) : Prop :=
  ∀ a b : O, IsAddPrincipal a → IsAddPrincipal b → a<b → b≤cap →
    (trackingPair r a).total*ω ≤ fixedOps.kappa r b

private theorem public_kappa_zero (r : List O) (V : ValidKappa r 0) :
    trackingPair r 0=(0,0) := by
  rcases V with ⟨rfl,c⟩ | ⟨S,ne,⟨_,_⟩|⟨H,_⟩⟩
  · rw [trackingPair,if_pos rfl,dif_pos c]
    exact global_nat 0 c
  · rw [trackingPair,if_neg ne]
    split
    · exact scope_nat _ 0
    · rfl
  · exact ((opow_infOp (S.stack.baseE S.legal) |> one_lt_of_eps).bot_lt.ne' H.symm).elim

private theorem split_principal_band {x : O} (N : x≠0) (NP : ¬IsAddPrincipal x) :
    ∃ a z : O, IsAddPrincipal a ∧ 0<z ∧ a<x ∧ z<x ∧ x=a+z ∧ x<a*ω := by
  let a := ω^log ω x
  let z := x-a
  have P : IsAddPrincipal a := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have ae : a≤x := opow_log_le_self _ N
  have L := ae.lt_of_ne (fun e => NP (e ▸ P))
  have Z : 0<z := pos_iff_ne_zero.2 (fun n => L.not_ge (Ordinal.sub_eq_zero_iff_le.1 n))
  have E : a+z=x := Ordinal.add_sub_cancel_of_le ae
  have H : z<x := by
    have le : z≤x := E ▸ le_add_self
    refine le.lt_of_ne ?_
    intro ez
    have aAbs : a+x=x := ez ▸ E
    have u : a*ω≤x := Ordinal.add_eq_right_iff_mul_omega0_le.1 aAbs
    have L : x<a*ω := by
      change x < ω^log ω x*ω
      simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 x
    exact L.not_ge u
  have upper : x<a*ω := by
    change x < ω^log ω x*ω
    simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 x
  exact ⟨a,z,P,Z,L,H,E.symm,upper⟩

theorem total_below_principal_of_gaps {r : List O} {cap : O}
    (V : ValidKappa r cap) (G : PrincipalGaps r cap) {b : O} (P : IsAddPrincipal b) (B : b≤cap) :
    ∀ x<b, (trackingPair r x).total < fixedOps.kappa r b := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro X
    by_cases N : x=0
    · subst x
      rw [public_kappa_zero r (valid_kappa_smaller V (zero_le : (0:O)≤cap))]
      simp only [Pair.total,zero_add]
      exact tracking_kappa_positive (valid_kappa_smaller V B) P.2
    · by_cases XP : IsAddPrincipal x
      · have LH : 0<(trackingPair r x).total :=
          (tracking_kappa_positive (valid_kappa_smaller V (X.le.trans B)) N).trans_le le_self_add
        have M : (trackingPair r x).total < (trackingPair r x).total*ω := by
          simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 LH)
        exact M.trans_le (G x b XP P X B)
      · obtain ⟨a,z,A,Z,ax,zx,e,upper⟩ := split_principal_band N XP
        have Q := public_same_principal_band_sum A Z (e ▸ upper)
          (valid_kappa_smaller V (e ▸ X.le.trans B))
        rw [← e] at Q
        rw [Q]
        change (trackingPair r a).total+(trackingPair r z).1+(trackingPair r z).2 < _
        rw [add_assoc]
        have Abs := Ordinal.add_eq_right_iff_mul_omega0_le.2 (G a b A P (ax.trans X) B)
        exact ((add_lt_add_iff_left _).2 (ih z zx (zx.trans X))).trans_eq Abs

theorem kappa_strict_iff_principal_gaps {r : List O} {cap : O} (V : ValidKappa r cap) :
    (∀ x y : O, x<y → y≤cap → fixedOps.kappa r x<fixedOps.kappa r y) ↔ PrincipalGaps r cap := by
  constructor
  · intro M a b A B H U
    exact principal_gap_necessary A B H (valid_kappa_smaller V U) (fun x X => M x b X U)
  · intro G x y
    revert x
    induction y using Ordinal.lt_wf.induction with
    | h y ih =>
      intro x xy Y
      by_cases P : IsAddPrincipal y
      · exact (show fixedOps.kappa r x≤(trackingPair r x).total from le_self_add).trans_lt
          (total_below_principal_of_gaps V G P Y x xy)
      · obtain ⟨a,z,A,Z,ay,zy,ye,upper⟩ := split_principal_band xy.bot_lt.ne' P
        have S := congrArg Prod.fst (public_same_principal_band_sum A Z (ye ▸ upper)
          (valid_kappa_smaller V (ye ▸ Y)))
        change fixedOps.kappa r (a+z)=(trackingPair r a).total+fixedOps.kappa r z at S
        rw [← ye] at S
        have Zp := tracking_kappa_positive (valid_kappa_smaller V (zy.le.trans Y)) Z.ne'
        have aM : fixedOps.kappa r a<fixedOps.kappa r y := by
          rw [S]
          exact (show fixedOps.kappa r a≤(trackingPair r a).total from le_self_add).trans_lt
            (lt_add_of_pos_right _ Zp)
        rcases lt_trichotomy x a with lt | eq | gt
        · have E := total_below_principal_of_gaps V G A (ay.le.trans Y) x lt
          exact (show fixedOps.kappa r x≤(trackingPair r x).total from le_self_add).trans_lt (E.trans aM)
        · exact eq.symm ▸ aM
        · let t := x-a
          have xe : x=a+t := (Ordinal.add_sub_cancel_of_le gt.le).symm
          have tp : 0<t := pos_iff_ne_zero.2 (fun N => gt.not_ge (Ordinal.sub_eq_zero_iff_le.1 N))
          have here := xy
          rw [xe,ye] at here
          have tz : t<z := (add_lt_add_iff_left _).1 here
          have K := congrArg Prod.fst (public_same_principal_band_sum A tp
            (xe ▸ xy.trans upper) (valid_kappa_smaller V (xe ▸ xy.le.trans Y)))
          change fixedOps.kappa r (a+t)=(trackingPair r a).total+fixedOps.kappa r t at K
          rw [← xe] at K
          rw [K,S]
          exact (add_lt_add_iff_left _).2 (ih z zy t tz (zy.le.trans Y))


theorem kappa_strict_from_principal_order_and_shell_lower {r : List O} {cap : O}
    (V : ValidKappa r cap)
    (M : ∀ a b : O, IsAddPrincipal a → IsAddPrincipal b → a≤b → b≤cap →
      fixedOps.kappa r a≤fixedOps.kappa r b)
    (Shell : ∀ a : O, IsAddPrincipal a → a*ω≤cap →
      (trackingPair r a).total*ω≤fixedOps.kappa r (a*ω)) :
    ∀ x y : O, x<y → y≤cap → fixedOps.kappa r x<fixedOps.kappa r y := by
  apply (kappa_strict_iff_principal_gaps V).2
  intro a b A B H U
  have Q : IsAddPrincipal (a*ω) := by
    rw [← principal_omega_mul A]
    exact ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have ab : a*ω≤b := by
    obtain ⟨e,E⟩ := principal_eq_opow A.1 A.2
    obtain ⟨f,F⟩ := principal_eq_opow B.1 B.2
    rw [← E,← F] at H ⊢
    have W : ω^e*ω = ω^(e+1) := by rw [opow_add,opow_one]
    rw [W]
    exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 ((opow_lt_opow_iff_right one_lt_omega0).1 H))
  exact (Shell a A (ab.trans U)).trans (M (a*ω) b Q B ab U)

#print axioms kappa_strict_from_principal_order_and_shell_lower

#print axioms total_below_principal_of_gaps
#print axioms kappa_strict_iff_principal_gaps
#print axioms public_same_principal_band_sum
#print axioms public_kappa_finite_ray
#print axioms kappa_finite_ray_sup
#print axioms corollary_347_kappa_iff_ray_continuity
#print axioms principal_gap_necessary
end
end LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
