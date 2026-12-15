import LogicUnity.CrossRepo.AppMovingSameCapSubsumes
import LogicUnity.CrossRepo.AppMovingSameCapLow

/-! The realized-domain version of the moving obstruction.

Raw rank existence only ever follows `lift_raw`, whose targets carry
`Realized` witnesses. So it suffices that the moving order is
well-founded on *realizable* states (states carrying a realized valid
pattern). This file proves that reduction, the realized-domain
dichotomy (transported cap / same cap), its exact numeric form on the
set `RealKey` of realized keys, and a combinatorial necessary condition
on realized keys: the 2-adic valuation of a realized reverse depth is
the critical point of the cap word, which is a chart pin, hence is
`≤ κ₁` or `≥` the stage pivot. The resulting key family `ValKey`
also contains the dyadic copies of realized caps, so one numeric
statement `ValBlock` (formally weaker than `SameCapBlock`) gives
general rank existence under total F. -/
namespace LogicUnity.CrossRepo.AppMovingRealized

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open LogicUnity.Lanes.AstraA2 RawMacroLeaves RawBLPWellFormed RawCallOrder AppRibbonCopy AppMixedSuffix
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift
open AppMovingCapFrontier AppMovingCapDichotomy AppMovingSameCapNumeric AppMovingSameCapSubsumes
open AppHigherMovingShoulder AppMovingObserver
open AppFirstMovingCap (depth pivot)

variable {H : Leveled}

/-! ### 1. The realized-domain reduction. -/

/-- A state carrying a realized valid pattern. -/
def Realizable (S : State H) : Prop := ∃ P, Nonempty (Realized S P)

/-- Rail-bounded realizable states. -/
def RState (H : Leveled) (r : ℕ) : Type := {S : State H // Under r S ∧ Realizable S}

/-- The moving order restricted to realizable rail-`r` states. -/
def RBelow (r : ℕ) (X Y : RState H r) : Prop := Below X.val Y.val

theorem realizable_next {S : State H} (h : Realizable S) : Realizable S.next := by
  obtain ⟨P,⟨R⟩⟩ := h
  exact ⟨P,⟨R.next⟩⟩

theorem realizable_future {S : State H} (h : Realizable S) (e : ℕ) : Realizable (S.future e) := by
  obtain ⟨P,⟨R⟩⟩ := h
  exact ⟨P,⟨R.future e⟩⟩

private theorem realized_accessibility {r : ℕ} {Z : RState H r} (a : Acc (RBelow r) Z) :
    ∀ P, Realized Z.val P → Acc (StepR rawStep) P := by
  induction a with
  | intro Z _ ih =>
    intro P R
    refine Acc.intro _ ?_
    rintro Q ⟨j,run⟩
    obtain ⟨X,go,⟨R'⟩⟩ := lift_raw R run
    exact ih ⟨X,under_below Z.prop.1 go,⟨Q,⟨R'⟩⟩⟩ go Q R'

/-- **Realized-domain reduction.** Well-foundedness of the moving order on
realizable rail-bounded states suffices for raw rank existence. -/
theorem general_rank_of_realized_wf (H : Leveled)
    (wf : ∀ r, WellFounded (RBelow (H:=H) r)) : ∀ P, Valid P → Ranked P := by
  intro P v
  obtain ⟨S,under,⟨R⟩⟩ := root_rail H v
  exact (ranked_iff_acc v).mpr
    (realized_accessibility ((wf (P.length-1)).apply ⟨S,under,⟨P,⟨R⟩⟩⟩) P R)

/-- **Realized-domain dichotomy.** The two halves of `obstruction_dichotomy`,
each only on realizable rail-`r` states, suffice. -/
theorem realized_wf_of_two (r : ℕ)
    (top : WellFounded (fun (X Y : RState H r) => CapLT X.val Y.val))
    (same : WellFounded (fun (X Y : RState H r) => SameCapLess X.val Y.val)) :
    WellFounded (RBelow (H:=H) r) := by
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  rcases obstruction_dichotomy (fun i => (w i).val) step with ⟨f,_,h⟩|⟨N,k⟩
  · exact (not_acc_iff_exists_descending_chain.mpr ⟨w ∘ f,rfl,h⟩) (top.apply (w (f 0)))
  · exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun i => w (N+i),rfl,fun i => by simpa only [Nat.add_assoc] using k (N+i) (by omega)⟩)
      (same.apply (w (N+0)))

/-! ### 2. Exact numeric form on realized keys. -/

/-- Keys of realizable rail-`r` states. -/
def RealKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  ∃ S : State H, Under r S ∧ Realizable S ∧ AppMovingSameCapNumeric.key S = x

theorem realizedSameCap_wf_iff (H : Leveled) (r : ℕ) :
    WellFounded (fun (X Y : RState H r) => SameCapLess X.val Y.val) ↔
      WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // RealKey H r x}) => NumLess H x.val y.val) := by
  constructor
  · intro wf
    let f (x : {x : ℕ × ℕ × ℕ // RealKey H r x}) : RState H r :=
      ⟨x.prop.choose,x.prop.choose_spec.1,x.prop.choose_spec.2.1⟩
    apply (InvImage.wf f wf).mono
    intro x y h
    change SameCapLess x.prop.choose y.prop.choose
    rw [sameCapLess_iff,x.prop.choose_spec.2.2,y.prop.choose_spec.2.2]
    exact h
  · intro wf
    let f (X : RState H r) : {x : ℕ × ℕ × ℕ // RealKey H r x} :=
      ⟨AppMovingSameCapNumeric.key X.val,X.val,X.prop.1,X.prop.2,rfl⟩
    apply (InvImage.wf f wf).mono
    intro X Y h
    exact sameCapLess_iff.mp h

/-- The realized same-cap statement. -/
def RealizedBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // RealKey H r x}) => NumLess H x.val y.val)

theorem general_rank_of_realized (H : Leveled)
    (top : ∀ r, WellFounded (fun (X Y : RState H r) => CapLT X.val Y.val))
    (block : RealizedBlock H) : ∀ P, Valid P → Ranked P :=
  general_rank_of_realized_wf H
    (fun r => realized_wf_of_two r (top r) ((realizedSameCap_wf_iff H r).mpr (block r)))

/-- Realized keys are closed under transport (`future`). -/
theorem realKey_transport {r : ℕ} {x : ℕ × ℕ × ℕ} (h : RealKey H r x) (e : ℕ) :
    RealKey H r (x.1+e,topIter H x.1 x.2.1 e,depthIter H x.1 x.2.1 x.2.2 e) := by
  obtain ⟨S,u,R,rfl⟩ := h
  obtain ⟨t,d⟩ := future_top_depth S e
  refine ⟨S.future e,under_future u e,realizable_future R e,?_⟩
  change ((S.future e).stage,(S.future e).localCap.top,depth (S.future e).localCap)=_
  rw [State.future_stage,t,d]
  rfl

/-! ### 3. Realized keys, combinatorially. -/

/-- The 2-adic valuation of a reverse depth is the critical point of the
cap word: for `t ≤ top`, `2^t ∣ depth ↔ t ≤ crit word`. -/
theorem pow_dvd_depth_iff (C : Capped (canonicalAlgebra H)) {t : ℕ} (ht : t≤C.top) :
    2^t ∣ depth C ↔ t≤(canonicalAlgebra H).crit C.word := by
  have r := evalL_range C.top (read C.word)
  have dt : 2^t ∣ 2^C.top := pow_dvd_pow 2 ht
  have sub : 2^t ∣ depth C ↔ 2^t ∣ evalL C.top (read C.word) := by
    unfold depth
    constructor
    · intro h
      have := Nat.dvd_sub dt h
      rwa [Nat.sub_sub_self r.2] at this
    · intro h
      exact Nat.dvd_sub dt h
  rw [sub,eval_dvd _ ht,sig_zero H _ t,canonical_critical_read]

private theorem pins_low {S : State H} {P : Pat} (R : Realized S P) :
    R.chart.pins 0=kappa (canonicalAlgebra H) generator 0 ∧
      R.chart.pins 1=kappa (canonicalAlgebra H) generator 1 ∧
      R.chart.pins 2=pivot H S.stage := by
  refine ⟨?_,?_,?_⟩
  · rw [R.low 0 (by decide)]; rfl
  · rw [R.low 1 (by decide)]; rfl
  · rw [R.low 2 (by decide)]
    change kappa _ _ (sourceIndex (S.stage+1) 2)=kappa _ _ (S.stage+2)
    unfold sourceIndex
    congr 1

/-- A realized cap lies strictly above its stage pivot. -/
theorem realized_pivot_lt {S : State H} {P : Pat} (R : Realized S P) :
    pivot H S.stage<S.localCap.top := by
  have len := R.chart.valid.base_len
  rw [←R.aligned,R.chart.top,←(pins_low R).2.2]
  exact R.chart.mono (by change 2<P.length+1; omega)

/-- The critical point of a realized cap word is a chart pin: `κ₀`, `κ₁`,
or at least the stage pivot (nothing strictly between). -/
theorem realized_crit {S : State H} {P : Pat} (R : Realized S P) :
    (canonicalAlgebra H).crit S.localCap.word=kappa (canonicalAlgebra H) generator 0 ∨
      (canonicalAlgebra H).crit S.localCap.word=kappa (canonicalAlgebra H) generator 1 ∨
      pivot H S.stage≤(canonicalAlgebra H).crit S.localCap.word := by
  have lst := R.chart.last
  rw [R.aligned] at lst
  obtain ⟨row,_,⟨⟨h0,crit⟩,_⟩⟩ := R.chart.rows.last lst
  rw [crit,List.getElem_map]
  obtain ⟨p0,p1,p2⟩ := pins_low R
  generalize row.1[0]'(by simpa using h0) = a
  rcases a with _|_|a
  · exact Or.inl p0
  · exact Or.inr (Or.inl p1)
  · right; right
    rw [←p2]
    exact R.chart.mono.monotone (by omega)

/-- Valuation-admissible keys: admissible, above the pivot, and the
2-adic valuation of the depth is `≤ κ₁` or `≥ pivot`. -/
def ValKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  Admissible H r x ∧ pivot H x.1<x.2.1 ∧
    (2^(kappa (canonicalAlgebra H) generator 1+1) ∣ x.2.2 → 2^(pivot H x.1) ∣ x.2.2)

private theorem kappa1_lt_pivot (n : ℕ) :
    kappa (canonicalAlgebra H) generator 1<pivot H n :=
  kappa_strictMono _ _ (by omega)

theorem realKey_valKey {r : ℕ} {x : ℕ × ℕ × ℕ} (h : RealKey H r x) : ValKey H r x := by
  obtain ⟨S,u,⟨P,⟨R⟩⟩,rfl⟩ := h
  have pt := realized_pivot_lt R
  refine ⟨key_admissible u,pt,?_⟩
  intro dv
  change 2^(pivot H S.stage) ∣ depth S.localCap
  change 2^(kappa (canonicalAlgebra H) generator 1+1) ∣ depth S.localCap at dv
  have k1 := kappa1_lt_pivot (H:=H) S.stage
  have k01 : kappa (canonicalAlgebra H) generator 0<kappa (canonicalAlgebra H) generator 1 :=
    kappa_strictMono _ _ (by omega)
  have big := (pow_dvd_depth_iff S.localCap (by omega)).mp dv
  rcases realized_crit R with c|c|c
  · omega
  · omega
  · exact (pow_dvd_depth_iff S.localCap pt.le).mpr c

/-- The valuation block: one numeric statement on `ValKey`. -/
def ValBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // ValKey H r x}) => NumLess H x.val y.val)

theorem valBlock_of_sameCapBlock (b : SameCapBlock H) : ValBlock H := fun r =>
  (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // ValKey H r x} =>
    (⟨x.val,x.prop.1⟩ : {x : ℕ × ℕ × ℕ // Admissible H r x})) (b r)).mono
    (fun _ _ h => h)

theorem realizedBlock_of_valBlock (b : ValBlock H) : RealizedBlock H := fun r =>
  (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // RealKey H r x} =>
    (⟨x.val,realKey_valKey x.prop⟩ : {x : ℕ × ℕ × ℕ // ValKey H r x})) (b r)).mono
    (fun _ _ h => h)

/-- The dyadic copy of a realized rail-`r` cap is a valuation key on rail `r+1`. -/
theorem dyadic_valKey {r : ℕ} (X : RState H r) :
    ValKey H (r+1) (X.val.stage,railCap H (r+1) X.val.stage,2^X.val.localCap.top) := by
  obtain ⟨P,⟨R⟩⟩ := X.prop.2
  have pt := realized_pivot_lt R
  have rl : railCap H r X.val.stage<railCap H (r+1) X.val.stage :=
    kappa_strictMono _ _ (by omega)
  refine ⟨⟨le_rfl,Nat.two_pow_pos _,Nat.pow_lt_pow_right (by decide) (X.prop.1.trans_lt rl)⟩,
    ?_,fun _ => pow_dvd_pow 2 pt.le⟩
  change pivot H X.val.stage<railCap H (r+1) X.val.stage
  exact kappa_strictMono _ _ (by omega)

theorem capLT_realized_of_valBlock (b : ValBlock H) (r : ℕ) :
    WellFounded (fun (X Y : RState H r) => CapLT X.val Y.val) := by
  let f (X : RState H r) : {x : ℕ × ℕ × ℕ // ValKey H (r+1) x} := ⟨_,dyadic_valKey X⟩
  apply (InvImage.wf f (b (r+1))).mono
  intro X Y go
  have s := capLT_to_sameCap (X:=⟨X.val,X.prop.1⟩) (Y:=⟨Y.val,Y.prop.1⟩) go
  rw [sameCapLess_iff,key_dyadicCopy,key_dyadicCopy] at s
  exact s

/-- **`ValBlock` alone gives raw rank existence**; the transported-cap half is
absorbed by dyadic copies, which are valuation keys. -/
theorem general_rank_of_valBlock (H : Leveled) (b : ValBlock H) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_realized H (capLT_realized_of_valBlock b) (realizedBlock_of_valBlock b)

theorem general_rank_of_F_and_valBlock (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (b : ValBlock (leveled_of_F h)) : ∀ P, Valid P → Ranked P :=
  general_rank_of_valBlock _ b

#print axioms general_rank_of_realized_wf
#print axioms realized_wf_of_two
#print axioms realizedSameCap_wf_iff
#print axioms general_rank_of_realized
#print axioms realKey_transport
#print axioms pow_dvd_depth_iff
#print axioms realized_pivot_lt
#print axioms realized_crit
#print axioms realKey_valKey
#print axioms valBlock_of_sameCapBlock
#print axioms realizedBlock_of_valBlock
#print axioms capLT_realized_of_valBlock
#print axioms general_rank_of_valBlock
#print axioms general_rank_of_F_and_valBlock

end LogicUnity.CrossRepo.AppMovingRealized
