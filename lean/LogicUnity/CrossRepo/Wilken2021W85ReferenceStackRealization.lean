import LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
import LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
import LogicUnity.CrossRepo.Wilken2021W37FullLocalNu

namespace LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (queried interior_input_scope endpoint_input_scope)
noncomputable section

section
variable {Ω A B : ℕ → O} (L : Ladder Ω) (M : Ladder A)
private theorem hullMove (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ} (h : 0 < m)
    {H g a b z} (p : Hull Ω n m H g a b z) : Hull A n m H g a b z := by
  induction p with
  | lowΩ l => exact .lowΩ (by cases m with | zero => omega | succ i => rwa [s])
  | lowβ l => exact .lowβ l
  | add _ _ i j => exact .add i j
  | high l u v _ i => exact .high l u (by rw [s]; exact v) i
  | self l _ i => exact .self l i

private theorem levelMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) (H) :
    collapseLevel Ω n m H = collapseLevel A n m H := by
  funext a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [collapseLevel_eq,collapseLevel_eq (Ω := A)]
    refine (collapseStep_congr (fun _ _ => rfl) ih).trans ?_
    have E : ∀ b z, Hull Ω n m H (collapseLevel A n m H) a b z = Hull A n m H (collapseLevel A n m H) a b z :=
      fun _ _ => propext ⟨hullMove s h,hullMove (fun i => (s i).symm) h⟩
    simp only [collapseStep,Candidate,E,s]

private theorem thetaMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1,theta.eq_1 A]
  split
  · rw [levelMove s n m h]
    congr 1
    funext k
    split
    · rename_i l
      exact thetaMove s n k (h.trans l)
    · rfl
  · rfl
termination_by n-m

private theorem bigMove (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (h : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1,bigTheta.eq_1 A,thetaMove s n m h]
  split
  · rw [bigMove s n k (m+1) (by omega)]
  · rfl
termination_by n-m

private theorem supMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) :
    thetaSup Ω n (m+1) = thetaSup A n (m+1) := by
  unfold thetaSup
  exact congrArg iSup (funext fun k => bigMove s n k _ (by omega))

private theorem itMove (s : ∀ i, A (i+1) = Ω (i+1)) {n a b} (p : IT Ω B n a b) : IT A B n a b := by
  induction p with
  | par l => exact .par l
  | add l u v w z _ _ i j k => exact .add l u v w z j k i
  | @theta n k a b d _ i =>
    have R : thetaLimSup Ω (k+2) = thetaLimSup A (k+2) := by simp only [thetaLimSup,supMove s]
    simp only [thetaLim,limIndex,supMove s,thetaMove s _ (k+1) (Nat.succ_pos k)]
    exact .theta (R ▸ d) i

include L in
private theorem tail_data {β d r} (h : IsTheta0 Ω β) (e : argD Ω β = d)
    (hr : r ≤ argE Ω β) : d + r < thetaLimSup Ω 1 ∧
    IsTheta0 Ω (thetaLim Ω 0 (d+r)) ∧ argD Ω (thetaLim Ω 0 (d+r)) = d ∧
    argE Ω (thetaLim Ω 0 (d+r)) = r ∧
    (r < argE Ω β → thetaLim Ω 0 (d+r) < β) ∧ (r = argE Ω β → thetaLim Ω 0 (d+r) = β) := by
  subst d
  obtain ⟨hd, _, he⟩ := h.spec L
  rw [← argD_add_argE β] at hd he
  have dv : Ω 1 ∣ argD Ω β := lvl_dvd 0 _
  have hl := argE_lt_self L h
  have h1 := hl.trans h.2.2.2
  have hrd := dom0_le L dv h1 hd hr
  have ht := (TLim_zero_iff_lt_oneInf L (hr.trans_lt h1)).2
    ((hr.trans_lt hl).trans ((TLim_zero_iff_lt_oneInf L h.2.2.2).1 h.1))
  refine ⟨hrd, ⟨.high le_rfl ((dom0_iff L).1 hrd).2 (.add (argD_mem_TRestr L h).1 ht),
    thetaLim_principal L _ _, Omega_le_thetaLim L _ _, thetaLim_lt L hrd⟩, ?_, ?_,
    fun lt => (thetaLim_add_lt L dv lt h1 hd).trans_eq he, fun eq => by rw [eq, he]⟩
  · unfold argD at hrd ⊢; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).1
  · unfold argE; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).2

private theorem absorb {c p x : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hc : c < p)
    (hx : p ≤ x) : c + x = x := by
  calc
    c + x = c + (p + (x-p)) := by rw [Ordinal.add_sub_cancel_of_le hx]
    _ = x := by rw [← add_assoc, hp.add_eq_right hc, Ordinal.add_sub_cancel_of_le hx]

include M in
private theorem sup_tail {β c r} (g : IsTheta0 A β) (dn : argD A β ≠ 0)
    (hc : c = 0 ∨ c = A 0) (low : ∀ u < c, thetaLim Ω 0 (argD Ω β+u) < A 0)
    (eq : ∀ u ≤ argE A β, thetaLim Ω 0 (argD Ω β + (c+u)) = thetaLim A 0 (argD A β + u))
    (hr : r ≤ argE A β) : IsSupPt Ω (argD Ω β) (c+r) ↔ IsSupPt A (argD A β) r := by
  obtain ⟨_, t, df, _⟩ := tail_data M g rfl zero_le
  have l := (eps_of_argD_ne_zero M t (by rwa [df])).2
  have hcp := (hc.elim (fun e => e.le.trans zero_le) (·.le)).trans_lt l
  constructor
  · intro h u hu
    have h0 := h _ (add_lt_add_right (zero_le.trans_lt hu) c)
    rw [eq 0 zero_le] at h0
    have er : r = c+r := add_left_cancel (absorb t.2.1 hcp h0).symm
    have hh := h _ (add_lt_add_right hu c)
    rw [eq u (hu.le.trans hr)] at hh
    exact hh.trans_eq er.symm
  · intro h u hu
    rcases lt_or_ge u c with lt | ge
    · have he : c = A 0 := hc.resolve_left (fun e => lt.not_ge (e.le.trans zero_le))
      exact (low u lt).le.trans (he.ge.trans le_self_add)
    · rw [← Ordinal.add_sub_cancel_of_le ge] at hu ⊢
      have lt := (add_lt_add_iff_left c).mp hu
      rw [eq _ (lt.le.trans hr)]
      exact (h _ lt).trans le_add_self

end

theorem lambda_between {t a b : O} (tE : IsE1 t) (aE : IsEps a) (bE : IsEps b)
    (ta : t < a) (ai : a < infOp t) (ab : a < b) (bm : b ≤ muBase t a) (bi : b < infOp t) :
    lambdaOp (baseΩ t) (baseΩ b) b=lambdaOp (baseΩ a) (baseΩ b) b := by
  let L := baseLadder tE
  let M := baseLadder (.inr aE)
  let N := baseLadder (.inr bE)
  have s : ∀ i, baseΩ a (i+1)=baseΩ t (i+1) := by
    have C : baseCard a=baseCard t := by
      have h := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (ai.trans (infOp_lt_baseΩ_one tE)))
      exact le_antisymm (max_le (le_max_left _ _) h) (max_le_max le_rfl (card_le_card ta.le))
    intro i
    rw [baseΩ_succ,baseΩ_succ,C]
  have h := evalTheta tE (epsP₁₉ aE) ta.le ai
  have d := epsilon_delta_ne_zero tE aE ta h
  have high := (lemma_3_7_bounds L M (baseΩ_zero a) h d).1
  have ab' : baseΩ a 0 < b := by simpa only [baseΩ_zero] using ab
  have low : b < alphaPlus (baseΩ t) (baseΩ a 0) := by rw [baseΩ_zero]; exact bm.trans_lt high
  have hh : IsTheta0 (baseΩ t) (baseΩ a 0) := by rwa [baseΩ_zero]
  have dd : argD (baseΩ t) (baseΩ a 0) ≠ 0 := by rwa [baseΩ_zero]
  obtain ⟨hB,gB⟩ := theta_trans L M s hh dd ab' low (principal_of_eps bE)
  have dt := epsilon_delta_ne_zero tE bE (ta.trans ab) hB
  have da := epsilon_delta_ne_zero (.inr aE) bE ab gB
  have de := argD_trans L M s hB gB (by simpa only [baseΩ_zero] using ta.trans ab) ab'
  obtain ⟨c,hc,lo,er,eq⟩ := tail_trans L M s hh dd ab' low (principal_of_eps bE) dt
  have S := sup_tail M gB da hc lo eq le_rfl
  have Z : zetaDeg (baseΩ t) b=zetaDeg (baseΩ a) b := by
    unfold zetaDeg
    rw [er, if_congr S rfl rfl]
    split
    · rfl
    · rename_i hn
      exact logend_add (fun e => hn (fun u hu => absurd hu (not_lt.mpr (e.le.trans zero_le))))
  have aShared := infOp_eq_of_mem_Ico tE (.inr aE) ta.le ai
  have bI : baseΩ b 0 < oneInf (baseΩ t) := by rw [baseΩ_zero]; exact bi
  have aI : baseΩ b 0 < oneInf (baseΩ a) := bI.trans_eq aShared.symm
  obtain ⟨_,_,v⟩ := IT.total L N bI hB.2.2.1 (argD_mem_TRestr L hB)
  rw [baseΩ_zero] at v
  rw [lambdaOp_of_eps dt,lambdaOp_of_eps da,Z,← de,iotaT_eq L N bI v,iotaT_eq M N aI (itMove s v)]

private theorem interior_global {C : Block} {x : O} (lo : C.floor < x) (hi : x < infOp C.floor) :
    globalLambda x=lambdaOp (baseΩ C.floor) (baseΩ x) x := by
  have ulo : upsilon (C.limit+(C.width:O)) < x := (le_max_left _ _).trans_lt lo
  have uhi : x < upsilon (C.limit+(C.width:O)+1) := hi.trans_eq (upsilon_add_one _).symm
  have n : ¬∃ i, x=upsilon i := by
    rintro ⟨i,eq⟩
    rw [eq] at ulo uhi
    exact (upsilon_strictMono.lt_iff_lt.1 ulo).not_ge
      (Order.lt_add_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 uhi))
  rw [globalLambda_nonroot n, LogicUnity.CrossRepo.Wilken2021W50CriticalKappa.segmentLambda,
    if_neg (fun ⟨i,e⟩ => n ⟨i+1,e⟩)]
  simp [LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.floorBase,Block.floor,upsilonSeg_unique C.valid ulo.le uhi]

theorem stack_cap {C : Block} {r : Stack C} (ok : r.Legal) : r.cap=ceiling r.base := by
  cases r with
  | unit =>
    exact (upsilon_add_one _).symm.trans (root_ceiling C.valid C.width).symm
  | push s a =>
    change lambdaOp (baseΩ s.base) (baseΩ a) a=ceiling a
    have fa := (Stack.floor_le ok.1).trans_lt ok.2.2.1
    have ai := ok.2.2.2.1.trans_eq (Stack.shared_inf ok.1)
    rw [ceiling, if_neg (one_lt_of_eps ok.2.1).ne',interior_global fa ai]
    cases s with
    | unit => rfl
    | push q b =>
      symm
      have m := (Stack.push q b).μ_core ok.1 (by simp)
      exact lambda_between C.floorE ok.1.2.1 ok.2.1
        ((Stack.floor_le ok.1.1).trans_lt ok.1.2.2.1)
        (ok.1.2.2.2.1.trans_eq (Stack.shared_inf ok.1.1)) ok.2.2.1
        (ok.2.2.2.2.1.trans_eq m) ai

theorem stack_interior_mu {C : Block} {r : Stack C} (ok : r.Legal) (h : r≠.unit) :
    r.μ=segmentMu r.base := by
  rw [r.μ_core ok h]
  symm
  cases r with
  | unit => exact (h rfl).elim
  | push p a =>
    exact segmentMu_interior C.valid ((Stack.floor_le ok.1).trans_lt ok.2.2.1)
      (ok.2.2.2.1.trans_eq (Stack.shared_inf ok.1))

theorem stack_mu {C : Block} {r : Stack C} (ok : r.Legal) (h : r.fullRefs≠[]) :
    r.μ=segmentMu r.base := by
  by_cases n : r≠.unit
  · exact stack_interior_mu ok n
  · have eq : r=.unit := not_ne_iff.1 n
    subst r
    cases m : C.width with
    | zero => simp [Stack.fullRefs,Stack.refs,m,segPrefix] at h
    | succ k =>
      have a : C.floor=upsilon (C.limit+(k:O)+1) := by
        simp only [Block.floor,m,Nat.cast_succ,← add_assoc]
        exact max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le
      change infOp C.floor=segmentMu C.floor
      rw [a,segmentMu_endpoint,upsilon_add_one (C.limit+(k:O)+1),
        max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]

theorem nu_query_scope {C : Block} {r : Stack C} (ok : r.Legal) {g : O} (h : g < r.μ) :
    queried r.base g ≤ r.cap ∧ queried r.base g < infOp r.base := by
  cases r with
  | unit =>
    have a := endpoint_input_scope C.floorE h
    exact ⟨a.le,a⟩
  | push p a =>
    have e := ok.2.1
    have T := evalTheta (p.baseE ok.1) (epsP₁₉ e) ok.2.2.1.le ok.2.2.2.1
    have d := epsilon_delta_ne_zero (p.baseE ok.1) e ok.2.2.1 T
    have V := interior_input_scope (baseLadder (p.baseE ok.1)) (baseLadder (.inr e)) rfl T d h
    exact ⟨V,V.trans_lt (Stack.cap_lt ok (by simp))⟩

theorem realize_tail {C : Block} {s : List O} {a : O} (h : RefEnd C.floor s a) :
    ∃ r : Stack C, r.Legal ∧ r.refs=s ∧ r.base=a ∧ r≠.unit := by
  induction h with
  | first ta aE ai =>
    exact ⟨.push .unit _,⟨trivial,aE,ta,ai,ai.le,ai.le⟩,rfl,rfl,by simp⟩
  | @step s a b h ab bE bi bm ih =>
    obtain ⟨r,ok,refs,rb,rn⟩ := ih
    have rμ : r.μ=muBase C.floor a := (r.μ_core ok rn).trans (congrArg (muBase C.floor) rb)
    have B : b ≤ r.μ := bm.trans_eq rμ.symm
    have Q : b < infOp r.base := bi.trans_eq (r.shared_inf ok).symm
    have ab' : r.base < b := rb.trans_lt ab
    have bc : b ≤ r.cap := by
      have rE := rb.symm ▸ h.facts.2.2.1
      rw [stack_cap ok,ceiling,if_neg (one_lt_of_eps rE).ne']
      have μ : b ≤ segmentMu r.base := B.trans_eq (stack_interior_mu ok rn)
      have n : ¬ IsLimitUpsilonRoot r.base := by
        rintro ⟨i,il,eq⟩
        have lo : upsilon (C.limit+(C.width:O)) < r.base :=
          (le_max_left _ _).trans_lt (rb.symm ▸ h.facts.2.1)
        have hi : r.base < upsilon (C.limit+(C.width:O)+1) :=
          (rb.symm ▸ (h.facts.2.2.2.1.trans_eq (upsilon_add_one _).symm))
        rw [eq] at lo hi
        exact (upsilon_strictMono.lt_iff_lt.1 lo).not_ge (Order.lt_add_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 hi))
      exact epsilon_below_globalLambda rE bE ab' μ n
    exact ⟨.push r b,⟨ok,bE,ab',Q,B,bc⟩,by simp [Stack.refs,refs],rfl,by simp⟩

theorem realize_anchor {l a : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (H : Anchored l r a) (ac : a < ω₁) :
    ∃ C : Block, ∃ R : Stack C, R.Legal ∧ R.fullRefs=r ∧ R.base=a ∧ R.cap=ceiling a := by
  cases H with
  | root m =>
    let C : Block := ⟨l,m,L,ac⟩
    exact ⟨C,.unit,trivial,by simp [Stack.fullRefs,Stack.refs,C],rfl,stack_cap trivial⟩
  | @inner m s a h =>
    let C : Block := ⟨l,m,L,h.facts.2.1.trans ac⟩
    obtain ⟨R,ok,rr,ra,_⟩ := realize_tail (C := C) h
    exact ⟨C,R,ok,by simp [Stack.fullRefs,C,rr],ra,(stack_cap ok).trans (congrArg ceiling ra)⟩

end
end LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
#print axioms lambda_between
#print axioms stack_cap
#print axioms stack_interior_mu
#print axioms realize_tail
#print axioms realize_anchor
#print axioms stack_mu
#print axioms nu_query_scope
