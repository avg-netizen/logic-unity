import LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
import LogicUnity.CrossRepo.Wilken2021W32IotaMeasure
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.RnKappaRecursion

namespace LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth
open Ordinal Order Set
open scoped Classical Ordinal
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W41CanonicalIota
open LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta
open LogicUnity.CrossRepo.Wilken2021W34LogMeasure (baseAtom baseAtom_value)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents hiding O
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness (rows1_trans')
open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1)
noncomputable section

private abbrev E : O := ε_ ω
private abbrev zstack : Stack := .push .unit E
private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO
private theorem eE : IsEps E := omega0_opow_epsilon ω
private theorem E1 : 1<E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Ei : E < infOp 1 := eps_lt_inf ω le_rfl
private theorem oneI : 1 < infOp 1 := lt_infOp (.inl rfl)

private theorem tsExt_of_unit {x : O} (h : x < infOp 1) : tsExt x=tsBase 1 x := by
  have s := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  simpa [segPrefix,upsilon_zero] using tsExt_eq_base s (.inl rfl)

private theorem evE : ev [E]=E := by
  have h : tsExt E=[E] := (tsExt_of_unit Ei).trans (ts_base_band ω le_rfl)
  exact h ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ eE)

private theorem evOne : ev [1]=1 := by
  have h : tsExt 1=[1] := by
    rw [tsExt_of_unit oneI]
    exact tsBase_small (.inl rfl) (by simp) (fun q => (lt_irrefl _) q.2)
  exact h ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _
    ⟨isPrincipal_add_one,one_ne_zero⟩

private theorem κGlobalE : kappaPrincipal E=E := by
  have lo : upsilon (0+(0 : O))<E := by simp [upsilon_zero]
  have hi : E≤upsilon (0+(0 : O)+1) := by simpa [upsilon_one] using Ei.le
  rw [kappa_equals_segment_eval (m := 0) (.inl rfl) (epsP₁₉ eE) lo hi]
  exact evE

private theorem κLocalE : localKappaPrincipal 0 0 [E] E=E := by
  unfold localKappaPrincipal
  have cut : kappaCut 0 0 [E] E=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,E1]
  rw [cut]
  simpa using evE

private theorem κLocalOne : localKappaPrincipal 0 0 [E] 1=1 := by
  have seg : upsilonSeg 1=(0,0) := upsilonSeg_eq_zero_iff.2 (oneI.trans_eq upsilon_one.symm)
  unfold localKappaPrincipal
  have cut : kappaCut 0 0 [E] 1=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,seg,E1.not_gt]
  rw [cut]
  simpa using evOne

private theorem dp_simple (s : State) (p : IsAddPrincipal s.x) (h : s.x=1 ∨ s.x=s.stack.base) :
    kappaDepth s=(principalκ s,0) := by rw [kappaDepth_unfold,body]; simp [selectPlan,p,p.2,h]

private theorem local_eval_E (s : State) (h : s.stack=zstack) (x : s.x=E) :
    kappaDepth s=(E,0) := by
  have p : IsAddPrincipal s.x := x.symm ▸ epsP₁₉ eE
  rw [dp_simple s p (.inr (by rw [h,x]; rfl)),principalκ,h,x]
  exact congrArg (fun a : O => (a,0)) κLocalE

private theorem local_eval_one (s : State) (h : s.stack=zstack) (x : s.x=1) :
    kappaDepth s=(1,0) := by
  have p : IsAddPrincipal s.x := x.symm ▸ ⟨isPrincipal_add_one,one_ne_zero⟩
  rw [dp_simple s p (.inl x),principalκ,h,x]
  exact congrArg (fun a : O => (a,0)) κLocalOne

private theorem prepend_normal_atom {sel : O → O → O} {τ : O} {p : Atom} {r : Code}
    (h : Canon sel τ (.sum p.code (.hole 0))) (hr : Canon sel τ r) (b : front r≤p.value) :
    Canon sel τ (.sum p.code r) := by
  generalize e : Code.sum p.code (.hole 0)=c at h
  cases h with
  | nil => cases e
  | @cons τ q t eq ca d s ha ht f =>
    have U : ∀ (a b : Atom), a.code=b.code → a=b := by
      intro a b e; cases a; cases b; simpa [Atom.code] using e
    have ep := U p q (Code.sum.inj e).1
    subst q
    exact .cons eq ca d s ha hr b

/-- The actual chosen cut must use the first canonical atom and the actual
canonical remainder. No arbitrary decomposition is used in the calculation. -/
theorem chosenCut_is_canonical_head (s : State) (z : s.x≠0) (p : ¬IsAddPrincipal s.x)
    {a : Atom} {r : Code}
    (h : Canon (refScope s.stack.bases) s.stack.base (.sum a.code r))
    (v : val (.sum a.code r)=s.x) :
    (chosenCut s z p).g=a.value ∧ (chosenCut s z p).d=val r := by
  let C := chosenCut s z p
  obtain ⟨g,⟨hg,eg⟩,_⟩ := canonical_in_interval
    (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) (C.gle.trans_lt s.inside)
  obtain ⟨b,rfl⟩ := single_of_principal hg (eg.symm ▸ C.principal)
  obtain ⟨q,hq,eq,ord⟩ := C.ordered
  have bg : val b.code=C.g := by simpa [val] using eg
  have T := prepend_normal_atom hg hq (ord.trans_eq bg.symm)
  have e : val (.sum b.code q)=val (.sum a.code r) := by
    change val b.code+val q=_
    rw [bg,eq,C.sum_eq,v]
  have cc := Code.sum.inj (canon_unique T h e)
  exact ⟨bg.symm.trans (congrArg val cc.1),eq.symm.trans (congrArg val cc.2)⟩

private theorem plus_one_nonprincipal {a : O} (pa : IsAddPrincipal a) :
    ¬ IsAddPrincipal (a+1) := by
  intro p
  have ap : a<a+1 := lt_add_one _
  have op : (1:O)<a+1 := one_le_iff_pos.2 (pos_iff_ne_zero.2 pa.2) |>.trans_lt ap
  exact (p.1 ap op).not_ge le_rfl

theorem local_lambda_value (s : State) (hot : s.stack=zstack) (hex : s.x=E+1) :
    kappaDepth s=(E+1,0) := by
  let κ := refScope s.stack.bases
  let a : Atom := ⟨E,0,.hole 0⟩
  let r := singletonBase 1
  have ht : IsE1 E := .inr eE
  have ca : E<ω₁ := Ei.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have eb : s.stack.base=E := by rw [hot]; rfl
  have H := reference_policy s.stack.bases (s.stack.bases_E s.legal)
  have one : Canon κ E r := singletonBase_canon (.inl rfl) (E1.trans ca) (policy_unit H ht)
  have aE := baseAtom_value ht
  have rV := singletonBase_value (.inl rfl : IsE1 (1:O))
  have rF : front r=1 := baseAtom_value (.inl rfl)
  have h : Canon κ s.stack.base (.sum a.code r) := by
    rw [eb]
    refine .cons ht ca ((baseLadder ht).pos 1 |>.trans (Omega_lt_thetaLimSup (baseLadder ht) 0))
      ?_ (.nil E) one ?_
    · change E=(if (0:ℕ)=0 then refScope s.stack.bases E a.value else E)
      have ee : a.value=E := aE
      rw [if_pos rfl,ee,refScope_stay _ le_rfl]
    · change front r ≤ val (baseAtom E)
      rw [rF,aE]
      exact E1.le
  have v : val (.sum a.code r)=s.x := by change val (baseAtom E)+val r=s.x; rw [aE,rV,hex]
  have z : s.x≠0 := by rw [hex]; exact ord_add_one_ne_zero E
  have p : ¬ IsAddPrincipal s.x := by rw [hex]; exact plus_one_nonprincipal (epsP₁₉ eE)
  let C := chosenCut s z p
  have ⟨eq,er⟩ := chosenCut_is_canonical_head s z p h v
  have gE : C.g=E := eq.trans aE
  have d1 : C.d=1 := er.trans rV
  have G := local_eval_E (s.cut C.g C.gle) hot gE
  have R := local_eval_one (s.cut C.d C.dle) hot d1
  calc kappaDepth s=((kappaDepth (s.cut C.g C.gle)).total+(kappaDepth (s.cut C.d C.dle)).1,
      (kappaDepth (s.cut C.d C.dle)).2) := kappaDepth_sum s z p
    _ = (E+1,0) := by rw [G,R]; simp [Pair.total]

theorem epsilonOmega_kappaDepth : global E Ei=(E,E*(ω+1)+1) := by
  let s : State := ⟨.unit,E,trivial,Ei.le,Ei⟩
  let C := epsilonCall s eE E1
  have ⟨S,x⟩ := epsilonCall_shape s eE E1
  have x' : C.dst.x=E+1 := by
    change (epsilonCall s eE E1).dst.x=_
    rw [x]
    change lambdaOp (baseΩ 1) (baseΩ E) E=E+1
    rw [baseΩ_one]
    exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega
  have L := local_lambda_value C.dst S x'
  have n : nuPrincipal s.enter.refs s.enter.μ=E*ω := by
    change nuPrincipal [E] (muBase 1 E)=E*ω
    rw [mu_band ω le_rfl,nu_band_top ω le_rfl]
  calc global E Ei = (kappaPrincipal E,nuPrincipal s.enter.refs s.enter.μ +(kappaDepth C.dst).total) :=
    kappaDepth_epsilon s eE E1
    _ = (E,E*(ω+1)+1) := by rw [κGlobalE,n,L]; simp [Pair.total,mul_add_one,add_assoc]

theorem epsilonOmega_total : (global E Ei).total=E*(ω+1)+1 := by
  rw [epsilonOmega_kappaDepth,Pair.total,←add_assoc]
  have eq : E+E*(ω+1)=E*(ω+1) := by
    calc E+E*(ω+1)=E*1+E*(ω+1) := congrArg (fun x : O => x+E*(ω+1)) (mul_one E).symm
      _ = E*(1+(ω+1)) := (mul_add _ _ _).symm
      _ = _ := by rw [one_add_of_omega0_le le_self_add]
  exact congrArg (fun z : O => z+1) eq

/-- Independent native lower reach: pure R₂ reaches the last ν block
endpoint. This does not, by itself, supply the extra successor. -/
theorem epsilonOmega_native_reach {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 E (E*(ω+1)) := by
  let D := blockData_eps_omega hR
  have s := D.chain_omega hR (j := 1) le_rfl
  rw [Nat.cast_one,mul_one] at s
  exact rows1_trans' hR s (rows2_rows1 hR (pair_eps_omega hR))


private theorem finite_lambda (n : ℕ) :
    lambdaOp (baseΩ 1) (baseΩ (ε_ (n:O))) (ε_ (n:O))=ε_ (n:O) := by
  let a : O := ε_ (n:O)
  have e : IsEps a := omega0_opow_epsilon _
  have h1 : IsE1 (1:O) := .inl rfl
  have an : (n:O)≤ω := (natCast_lt_omega0 n).le
  have ia : a < infOp 1 := eps_lt_inf _ an
  have a1 : 1<a := one_lt_of_eps e
  have T := evalTheta h1 (epsP₁₉ e) a1.le ia
  have D := LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero h1 e a1 T
  have nΩ : (n : O)<stdΩ 1 := by
    have w : (ω : O)<stdΩ 1 := by
      rw [←Cardinal.ord_aleph0,←stdLadder.card_ord 0,Cardinal.ord_lt_ord]
      exact stdLadder.aleph0_lt 0
    exact (natCast_lt_omega0 n).trans w
  have H : TLim stdΩ 1 (stdΩ 1) := by
    rw [←thetaLim_zero stdLadder 1]
    exact TLim.high le_rfl (stdLadder.pos 3) (TLim.lowΩ (stdLadder.pos 1))
  have dom := dom_add stdLadder H nΩ (stdLadder.principal 2 (stdLadder.lt_succ 1)
    (nΩ.trans (stdLadder.lt_succ 1)))
  have eta : argE (baseΩ 1) a=n := by
    change argE (baseΩ 1) (ε_ (n:O))=(n:O)
    rw [baseΩ_one,←theta_band (n:O) an,argE,arg0_thetaLim stdLadder dom]
    exact (lvl_split0 stdLadder (dvd_refl _) nΩ).2
  have ln : logend (n : O)=0 := by
    cases n with
    | zero => simp [logend]
    | succ k => rw [Nat.cast_succ,logend_add_one]
  have Z : zetaDeg (baseΩ 1) a=0 := by simp [zetaDeg,eta,ln]
  have rr : rhoOp (baseΩ a) (ω : O)=a := by
    have g : logend (ω : O)=1 := by simpa only [opow_one] using mu_log_pow 1
    rw [rhoOp_eq (k := 1) (dvd_zero ω) (by simpa using g),chi_of_lt ((baseLadder (.inr e)).pos 0)]
    simp
  have step := (lemma_3_14a (baseLadder h1) (baseLadder (.inr e)) (baseΩ_zero a) T D).2
  change lambdaOp (baseΩ 1) (baseΩ a) a = rhoOp (baseΩ a) (muBase 1 a) + zetaDeg (baseΩ 1) a at step
  change lambdaOp (baseΩ 1) (baseΩ a) a=a
  rw [step,mu_band _ an,rr,Z,add_zero]

private theorem ev_eps_band (η : O) (hη : η≤ω) : ev [ε_ η]=ε_ η := by
  have h : tsExt (ε_ η : O)=[ε_ η] := (tsExt_of_unit (eps_lt_inf η hη)).trans (ts_base_band η hη)
  exact h ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _
    (epsP₁₉ (omega0_opow_epsilon η))

private theorem globalκ_eps_band (η : O) (hη : η≤ω) : kappaPrincipal (ε_ η)=ε_ η := by
  have e : IsEps (ε_ η : O) := omega0_opow_epsilon η
  have l : upsilon (0+(0 : O))<ε_ η := by simp [upsilon_zero]
  have u : ε_ η≤upsilon (0+(0 : O)+1) := by simpa [upsilon_one] using (eps_lt_inf η hη).le
  rw [kappa_equals_segment_eval (m := 0) (.inl rfl) (epsP₁₉ e) l u]
  exact ev_eps_band η hη

private theorem localκ_eps_band (η : O) (hη : η≤ω) : localKappaPrincipal 0 0 [ε_ η] (ε_ η)=ε_ η := by
  unfold localKappaPrincipal
  have one : (1:O)<ε_ η := one_lt_of_eps (omega0_opow_epsilon η)
  have cut : kappaCut 0 0 [ε_ η] (ε_ η)=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,one]
  rw [cut]
  simpa using ev_eps_band η hη

/-- Every finite epsilon index reaches the base case of its extended κ/depth
call, in contrast to the first limit index at ε_ω. -/
theorem finite_epsilon_kappaDepth (n : ℕ) (i : (ε_ (n:O) : O) < infOp 1) :
    global (ε_ (n:O)) i=(ε_ (n:O),ε_ (n:O)*(ω+1)) := by
  let a : O := ε_ (n:O)
  have an : (n:O)≤ω := (natCast_lt_omega0 n).le
  let s : State := ⟨.unit,a,trivial,i.le,i⟩
  have e : IsEps s.x := omega0_opow_epsilon _
  have l : s.stack.base<s.x := one_lt_of_eps e
  let C := epsilonCall s e l
  obtain ⟨hs,xx⟩ := epsilonCall_shape s e l
  have hx : C.dst.x=a := xx.trans (finite_lambda n)
  have pa : IsAddPrincipal C.dst.x := hx.symm ▸ epsP₁₉ (omega0_opow_epsilon (n:O))
  have hh : C.dst.x=C.dst.stack.base := by rw [hx,hs]; rfl
  have ks : principalκ C.dst=a := by
    unfold principalκ
    rw [hs,hx]
    exact localκ_eps_band (n:O) an
  have w := dp_simple C.dst pa (.inr hh)
  rw [ks] at w
  have nν : nuPrincipal s.enter.refs s.enter.μ = a*ω := by
    change nuPrincipal [a] (muBase 1 a)=a*ω
    rw [mu_band _ an,nu_band_top _ an]
  have H := kappaDepth_epsilon s e l
  change global a i=(a,a*(ω+1))
  calc global a i = (kappaPrincipal a, nuPrincipal s.enter.refs s.enter.μ + (kappaDepth C.dst).total) := H
    _ = (a,a*(ω+1)) := by rw [globalκ_eps_band _ an,nν,w]; simp [Pair.total,mul_add_one,a]

theorem first_epsilon_actual_agreement {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (h : (ε₀ : O) < infOp 1) :
    (global ε₀ h).1=LogicUnity.CrossRepo.RnKappaRecursion.kappaVal rows ε₀ ∧
      (global ε₀ h).total=LogicUnity.CrossRepo.RnKappaRecursion.lhVal ε₀ := by
  have eq : global ε₀ h=(ε₀,ε₀*(ω+1)) := by
    have k := finite_epsilon_kappaDepth 0 (by simpa using h)
    simpa only [Nat.cast_zero] using k
  rw [eq,LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_eps0 hR,
    LogicUnity.CrossRepo.RnKappaRecursion.lhVal_eps0]
  refine ⟨rfl,?_⟩
  change ε₀+ε₀*(ω+1)=ε₀*(ω+1)
  calc ε₀+ε₀*(ω+1)=ε₀*1+ε₀*(ω+1) := congrArg (fun x : O => x+ε₀*(ω+1)) (mul_one _).symm
    _ = ε₀*(1+(ω+1)) := (mul_add _ _ _).symm
    _ = _ := by rw [one_add_of_omega0_le le_self_add]

end
end LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth

#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.chosenCut_is_canonical_head
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.local_lambda_value
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.epsilonOmega_kappaDepth
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.epsilonOmega_total
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.epsilonOmega_native_reach
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.finite_epsilon_kappaDepth
#print axioms LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth.first_epsilon_actual_agreement
