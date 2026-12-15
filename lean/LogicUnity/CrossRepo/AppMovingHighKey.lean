import LogicUnity.CrossRepo.AppMovingCapWF
import LogicUnity.CrossRepo.AppMovingRealizedSplit

/-! The HighKey half of the valuation block, read directly in Laver-table
terms.

1. The pointwise antitone law `e_(s+k) ≤ e_s` of the transport maps is
   exactly the *square law* `act (t·t) ≤ act t` for every transition word
   `t = u_(s+2)` (`antitone_iff_sqLaw`). In the canonical algebra the square
   law for a term `a` is exactly a period inequality at every finite level,
   `π_n(a) ≤ π_n(a·a)` (`action_le_iff_periods`). So the antitone law is one
   closed Π⁰₁ statement about the Laver tables `A_n`, independent of the
   totality hypothesis (`UChainPeriods`, `antitone_iff_uChain`); its analogue
   at the generator is `π_n(1) ≤ π_n(2)` (`sqLaw_generator_iff`).
2. HighKey well-foundedness on every rail gives every band
   (`bandWF_of_highKey`), hence the antitone law, hence `UChainPeriods`
   (`uChain_of_highKey`, `uChain_of_valBlock`).
3. The transport identities used so far (strict monotonicity, fixing below
   the pivot, the κ-shift, intertwining) together with the antitone law do
   NOT imply even band 0: the doubling system `dbl` satisfies all of them
   and has an infinite band-0 descent (`transport_laws_insufficient`). -/
namespace LogicUnity.CrossRepo.AppMovingHighKey

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppRank
open AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingRawLift AppMovingCapDichotomy AppMovingCapFrontier
open AppMovingIterationInterface AppHigherMovingShoulder AppSourceSupply
open AppMovingCapWF AppMovingSameCapNumeric AppMovingSameCapSubsumes
open AppMovingRealized AppMovingRealizedSplit AppMovingObserver
open AppFirstMovingCap (pivot)

/-! ### 1. The square law -/

section Pure

variable (E : EmbeddingAlgebra ℕ) (g : E.A)

/-- The square law at `a`: `a·a` acts pointwise below `a`. -/
def SqLaw (a : E.A) : Prop := ∀ y, E.act (E.app a a) y≤E.act a y

/-- On the image of `a` the square acts exactly as `a`. -/
theorem sq_on_image (a : E.A) (x : ℕ) :
    E.act (E.app a a) (E.act a x)=E.act a (E.act a x) := E.act_app a a x

/-- Below the critical point of `a·a` the square law is automatic. -/
theorem sq_below (a : E.A) {y : ℕ} (hy : y<E.crit (E.app a a)) :
    E.act (E.app a a) y≤E.act a y := by
  rw [E.crit_fix _ _ hy]
  exact (E.act_strictMono a).id_le y

theorem step_succ_eq (s y : ℕ) :
    step E g (s+1) y=E.act (E.app (transition E g s) (transition E g s)) y := by
  unfold step
  rw [transition_iterates]

/-- The antitone law is exactly the square law along the transition words. -/
theorem antitone_iff_sqLaw :
    (∀ s k y, step E g (s+k) y≤step E g s y) ↔ ∀ s, SqLaw E (transition E g s) := by
  constructor
  · intro h s y
    have := h s 1 y
    rwa [step_succ_eq] at this
  · intro h s k
    induction k with
    | zero => exact fun y => le_rfl
    | succ k ih =>
      intro y
      have a := h (s+k) y
      rw [← step_succ_eq] at a
      exact a.trans (ih y)

/-- Iterated transport, one stage at a time. -/
theorem step_iterate_succ (n e k : ℕ) :
    (step E g n)^[e+1] k=step E g (n+e) ((step E g n)^[e] k) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    calc (step E g n)^[e+1+1] k=step E g n ((step E g n)^[e+1] k) :=
          Function.iterate_succ_apply' _ _ _
      _ = step E g n (step E g (n+e) ((step E g n)^[e] k)) := by rw [ih]
      _ = step E g (n+e+1) (step E g n ((step E g n)^[e] k)) :=
          (step_intertwine E g n e _).symm
      _ = step E g (n+(e+1)) ((step E g n)^[e+1] k) := by
          rw [Function.iterate_succ_apply' (f:=step E g n)]; rfl

end Pure

/-! ### 2. The square law as a period inequality -/

section Periods

variable {H : Leveled}

/-- Periods of literal dyadic rows are powers of two. -/
theorem period_pow {n a p : ℕ} (ap : 0<a) (ab : a≤2^n)
    (h : FirstHit (2^n) a p) : ∃ t≤n, p=2^t := by
  have pD := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ ap ab h
  exact (Nat.dvd_prime_pow Nat.prime_two).mp pD

/-- `act a (y) ≥ n` iff the level-`n` period of `a` divides `2^y`. -/
theorem le_action_iff (H : Leveled) {a : LTerm} {n p : ℕ}
    (hp : FirstHit (2^n) (evalL n a) p) (y : ℕ) :
    n≤action H a y ↔ p ∣ 2^y := by
  unfold action
  rw [← sig_zero H _ n]
  exact action_zero hp y

theorem exists_period (n : ℕ) (a : LTerm) : ∃ p, FirstHit (2^n) (evalL n a) p := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  exact firstHit_any_row ap ab

/-- **Square law ⟺ periods.** One term acts pointwise below another
exactly when its period is at least the other's at every finite level. -/
theorem action_le_iff_periods (H : Leveled) (a b : LTerm) :
    (∀ y, action H b y≤action H a y) ↔
      ∀ n p q, FirstHit (2^n) (evalL n a) p → FirstHit (2^n) (evalL n b) q → p≤q := by
  constructor
  · intro h n p q hp hq
    obtain ⟨bp,bb⟩ := evalL_range n b
    obtain ⟨u,_,eu⟩ := period_pow bp bb hq
    have nb : n≤action H b u := (le_action_iff H hq u).mpr (eu ▸ dvd_rfl)
    have na := (le_action_iff H hp u).mp (nb.trans (h u))
    rw [eu]
    exact Nat.le_of_dvd (Nat.two_pow_pos u) na
  · intro h y
    let n := action H b y
    obtain ⟨p,hp⟩ := exists_period n a
    obtain ⟨q,hq⟩ := exists_period n b
    obtain ⟨ap,ab⟩ := evalL_range n a
    obtain ⟨bp,bb⟩ := evalL_range n b
    obtain ⟨t,_,et⟩ := period_pow ap ab hp
    obtain ⟨u,_,eu⟩ := period_pow bp bb hq
    have qd : q ∣ 2^y := (le_action_iff H hq y).mp le_rfl
    have pq := h n p q hp hq
    rw [et,eu] at pq
    have tu : t≤u := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pq
    have pd : p ∣ 2^y := by
      rw [et]
      exact (pow_dvd_pow 2 tu).trans (eu ▸ qd)
    exact (le_action_iff H hp y).mpr pd

theorem act_uWord (H : Leveled) (m y : ℕ) :
    (canonicalAlgebra H).act (uWord (canonicalAlgebra H) generator m) y=action H (uL m) y := by
  rw [uWord_canonical]
  rfl

/-- The closed Laver-table statement equivalent to the antitone law:
along the right-nested words, the period never drops from `u_(s+2)` to
`u_(s+3) = u_(s+2)·u_(s+2)`, at any finite level. It mentions no totality
hypothesis. -/
def UChainPeriods : Prop :=
  ∀ s n p q, FirstHit (2^n) (evalL n (uL (s+2))) p →
    FirstHit (2^n) (evalL n (uL (s+3))) q → p≤q

/-- **The antitone law is exactly `UChainPeriods`** (for any `H`). -/
theorem antitone_iff_uChain (H : Leveled) :
    (∀ s k y, step (canonicalAlgebra H) generator (s+k) y≤step (canonicalAlgebra H) generator s y)
      ↔ UChainPeriods := by
  rw [antitone_iff_sqLaw]
  apply forall_congr'
  intro s
  unfold SqLaw
  have e : ∀ y, (canonicalAlgebra H).act ((canonicalAlgebra H).app
      (transition (canonicalAlgebra H) generator s) (transition (canonicalAlgebra H) generator s)) y
        =action H (uL (s+3)) y := by
    intro y
    rw [← transition_iterates]
    exact act_uWord H (s+1+2) y
  have e' : ∀ y, (canonicalAlgebra H).act (transition (canonicalAlgebra H) generator s) y
      =action H (uL (s+2)) y := fun y => act_uWord H (s+2) y
  simp only [e,e']
  exact action_le_iff_periods H (uL (s+2)) (uL (s+3))

/-- The generator instance of the square law is `π_n(1) ≤ π_n(2)`. -/
def GenPeriods : Prop :=
  ∀ n p q, FirstHit (2^n) (evalL n LTerm.gen) p →
    FirstHit (2^n) (evalL n (uL 1)) q → p≤q

theorem sqLaw_generator_iff (H : Leveled) :
    SqLaw (canonicalAlgebra H) generator ↔ GenPeriods := by
  unfold SqLaw
  have e : ∀ y, (canonicalAlgebra H).act ((canonicalAlgebra H).app generator generator) y
      =action H (uL 1) y := fun y => act_uWord H 1 y
  have e' : ∀ y, (canonicalAlgebra H).act generator y=action H (uL 0) y :=
    fun y => act_uWord H 0 y
  simp only [e,e']
  exact action_le_iff_periods H (uL 0) (uL 1)

end Periods

/-! ### 3. HighKey gives every band, hence the antitone law -/

section HighKey

variable {H : Leveled}

theorem topMap_eq_step (n k : ℕ) :
    topMap H n k=step (canonicalAlgebra H) generator n k := by
  unfold topMap tr step
  rw [← canonical_read_action]

theorem topIter_eq_iterate (n k e : ℕ) :
    topIter H n k e=(step (canonicalAlgebra H) generator n)^[e] k := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change topMap H (n+e) (topIter H n k e)=_
    rw [topMap_eq_step, ih, step_iterate_succ]

/-- A band-`b` point's dyadic copy is a HighKey on rail `b+1`. -/
theorem band_highKey {b : ℕ} {p : ℕ × ℕ} (hp : Band (canonicalAlgebra H) generator b p) :
    HighKey H (b+1) (p.1,railCap H (b+1) p.1,2^p.2) := by
  obtain ⟨lo,hi⟩ := hp
  have hi' : p.2<railCap H (b+1) p.1 := hi
  have pv : pivot H p.1≤p.2 :=
    ((kappa_strictMono (canonicalAlgebra H) generator).monotone (show p.1+2≤p.1+2+b by omega)).trans lo
  have dv : 2^(pivot H p.1) ∣ 2^p.2 := pow_dvd_pow 2 pv
  refine ⟨⟨⟨le_rfl,Nat.two_pow_pos _,Nat.pow_lt_pow_right (by decide) hi'⟩,?_,fun _ => dv⟩,dv⟩
  change kappa (canonicalAlgebra H) generator (p.1+2)<kappa (canonicalAlgebra H) generator (p.1+2+(b+1))
  exact kappa_strictMono (canonicalAlgebra H) generator (by omega)

/-- **HighKey well-foundedness on every rail gives every band.** -/
theorem bandWF_of_highKey
    (hi : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // HighKey H r x}) => NumLess H x.val y.val))
    (b : ℕ) : BandWF (canonicalAlgebra H) generator b := by
  let f (p : {p : ℕ × ℕ // Band (canonicalAlgebra H) generator b p}) :
      {x : ℕ × ℕ × ℕ // HighKey H (b+1) x} := ⟨_,band_highKey p.2⟩
  apply (InvImage.wf f (hi (b+1))).mono
  rintro ⟨⟨sX,xX⟩,_⟩ ⟨⟨sY,xY⟩,bY⟩ ⟨d,hs,hx⟩
  simp only at hs hx
  have under : xY<railCap H (b+1) sY := bY.2
  obtain ⟨_,dep⟩ := dyadic_depthIter (H:=H) (n:=sY) under d
  refine ⟨d,hs,?_,?_⟩
  · change railCap H (b+1) sX=topIter H sY (railCap H (b+1) sY) d
    rw [rail_topIter,hs]
  · change 2^xX<depthIter H sY (railCap H (b+1) sY) (2^xY) d
    rw [dep,topIter_eq_iterate]
    exact Nat.pow_lt_pow_right (by decide) hx

theorem antitone_of_highKey
    (hi : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // HighKey H r x}) => NumLess H x.val y.val))
    (s k y : ℕ) :
    step (canonicalAlgebra H) generator (s+k) y≤step (canonicalAlgebra H) generator s y :=
  step_antitone_of_wf _ _ (dlim_wf_of_bands _ _ (bandWF_of_highKey hi)) s k y

/-- **A necessary Laver-table condition for the HighKey half.** -/
theorem uChain_of_highKey
    (hi : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // HighKey H r x}) => NumLess H x.val y.val)) :
    UChainPeriods :=
  (antitone_iff_uChain H).mp (antitone_of_highKey hi)

/-- The valuation block (A-R1070's sufficient input) already forces
`UChainPeriods`. -/
theorem uChain_of_valBlock (b : ValBlock H) : UChainPeriods :=
  uChain_of_highKey ((valBlock_iff_split H).mp b).1

end HighKey

/-! ### 4. The transport identities plus the antitone law do not give band 0 -/

section Doubling

/-- A pure transport system: `x` below `2^(s+2)` fixed, doubled above. -/
def dbl (s x : ℕ) : ℕ := if x<2^(s+2) then x else 2*x

/-- The direct-limit order of an arbitrary transport system. -/
def DLimOf (e : ℕ → ℕ → ℕ) (X Y : ℕ × ℕ) : Prop :=
  ∃ d, X.1=Y.1+d ∧ X.2<(e Y.1)^[d] Y.2

theorem dLim_eq (E : EmbeddingAlgebra ℕ) (g : E.A) : DLim E g=DLimOf (step E g) := rfl

theorem dbl_strictMono (s : ℕ) : StrictMono (dbl s) := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold dbl
  split_ifs <;> omega

theorem dbl_fix {s x : ℕ} (h : x<2^(s+2)) : dbl s x=x := if_pos h

theorem dbl_kappa {s m : ℕ} (h : s+2≤m) : dbl s (2^m)=2^(m+1) := by
  have : 2^(s+2)≤2^m := Nat.pow_le_pow_right (by decide) h
  unfold dbl
  rw [if_neg (by omega), pow_succ]
  ring

theorem dbl_intertwine (s k x : ℕ) : dbl (s+k+1) (dbl s x)=dbl s (dbl (s+k) x) := by
  have c : 2^(s+2)≤2^(s+k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have C : 2^(s+k+1+2)=2*2^(s+k+2) := by
    rw [show s+k+1+2=(s+k+2)+1 by omega, pow_succ]; ring
  unfold dbl
  rw [C]
  split_ifs <;> omega

theorem dbl_antitone (s k x : ℕ) : dbl (s+k) x≤dbl s x := by
  have c : 2^(s+2)≤2^(s+k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold dbl
  split_ifs <;> omega

/-- Band 0 of the doubling system, `[2^(s+2), 2^(s+3))`, carries an
infinite descent: the bottom gap recurs at every stage. -/
theorem dbl_band0_descent (i : ℕ) :
    DLimOf dbl (i+1,2^(i+1+2)+1) (i,2^(i+2)+1) := by
  refine ⟨1,rfl,?_⟩
  change 2^(i+1+2)+1<dbl i (2^(i+2)+1)
  have e : 2^(i+1+2)=2*2^(i+2) := by rw [show i+1+2=(i+2)+1 by omega, pow_succ]; ring
  unfold dbl
  rw [if_neg (by omega), e]
  omega

/-- **The transport laws and the antitone law do not imply band 0.** The
doubling system is strictly increasing, fixes everything below `2^(s+2)`,
shifts the sequence `κ_m = 2^m` from the pivot on, intertwines as
`e_(s+k+1) ∘ e_s = e_s ∘ e_(s+k)`, is pointwise antitone, and its direct
limit restricted to band 0 is ill-founded. Any proof of `BandWF 0` from
the antitone law must use more of the canonical algebra than these laws. -/
theorem transport_laws_insufficient :
    (∀ s, StrictMono (dbl s)) ∧
    (∀ s x, x<2^(s+2) → dbl s x=x) ∧
    (∀ s m, s+2≤m → dbl s (2^m)=2^(m+1)) ∧
    (∀ s k x, dbl (s+k+1) (dbl s x)=dbl s (dbl (s+k) x)) ∧
    (∀ s k x, dbl (s+k) x≤dbl s x) ∧
    ¬WellFounded (fun (X Y : {p : ℕ × ℕ // 2^(p.1+2)≤p.2 ∧ p.2<2^(p.1+3)}) =>
      DLimOf dbl X.1 Y.1) := by
  refine ⟨dbl_strictMono,fun _ _ h => dbl_fix h,fun _ _ h => dbl_kappa h,dbl_intertwine,
    dbl_antitone,?_⟩
  intro wf
  have mem (i : ℕ) : 2^(i+2)≤2^(i+2)+1 ∧ 2^(i+2)+1<2^(i+3) := by
    have e : 2^(i+3)=2*2^(i+2) := by rw [show i+3=(i+2)+1 by omega, pow_succ]; ring
    have f : 2^2≤2^(i+2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at f
    exact ⟨Nat.le_succ _,by omega⟩
  let z (i : ℕ) : {p : ℕ × ℕ // 2^(p.1+2)≤p.2 ∧ p.2<2^(p.1+3)} := ⟨(i,2^(i+2)+1),mem i⟩
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨z,rfl,fun i => dbl_band0_descent i⟩) (wf.apply (z 0))

end Doubling

#print axioms antitone_iff_sqLaw
#print axioms step_iterate_succ
#print axioms action_le_iff_periods
#print axioms antitone_iff_uChain
#print axioms sqLaw_generator_iff
#print axioms bandWF_of_highKey
#print axioms antitone_of_highKey
#print axioms uChain_of_highKey
#print axioms uChain_of_valBlock
#print axioms transport_laws_insufficient

end LogicUnity.CrossRepo.AppMovingHighKey
