import LogicUnity.CrossRepo.DotRecoverFullAgreementAge
import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.RoadRecoverApply
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullCompositionAge
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullAgreementAge DotRecoverFullMixedTable RealizeAbstractRestriction
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
variable (a b : Self ho)

/-- Two Hurwitz moves of the pair preserve its composition.
The left factor is the high-critical factor throughout. -/
noncomputable def pair : ℕ → Self ho × Self ho
  | 0 => (a,b)
  | n+1 =>
    let p := pair n
    let low := (Alg).app p.1 p.2
    ((Alg).app low p.1,low)
noncomputable def high (n : ℕ) := (pair a b n).1
noncomputable def low (n : ℕ) := (pair a b n).2
theorem high_succ (n : ℕ) : high a b (n+1)=(Alg).app (low a b (n+1)) (high a b n) := rfl
theorem low_succ (n : ℕ) : low a b (n+1)=(Alg).app (high a b n) (low a b n) := rfl

theorem comp_inv (n : ℕ) : (Cmp).comp (high a b n) (low a b n)=(Cmp).comp a b := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [high_succ,←(universeLaws ho).braid,low_succ,←(universeLaws ho).braid]
    exact IH

theorem middle_comp (n : ℕ) :
    (Cmp).comp (low a b (n+1)) (high a b n)=(Cmp).comp a b := by
  rw [low_succ,←(universeLaws ho).braid,comp_inv]

theorem moves_above (g : Self ho) (x : O) (H : (Alg).crit g≤x) :
    x<(Alg).act g x := by
  apply lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
  intro E
  exact H.not_gt ((DotRecoverFullOrbitAtlas.fixed_iff g x).mp E.symm)

variable (Small : (universeAlgebra ho).crit b<(universeAlgebra ho).crit a)
include Small in
/-- The high criticals are not merely increasing: they
strictly dominate the critical sequence of the fixed
composition. Hence they are cofinal, without a monogenic
assumption on the two original movers. -/
theorem high_cofinal_bound (n : ℕ) :
    kappa Alg ((Cmp).comp a b) n < (Alg).crit (high a b n) := by
  induction n with
  | zero =>
    change (Alg).crit ((Cmp).comp a b)<(Alg).crit a
    rw [(Cmp).crit_comp,min_eq_right Small.le]
    exact Small
  | succ n IH =>
    change (Alg).act ((Cmp).comp a b) (kappa Alg ((Cmp).comp a b) n)<(Alg).crit (high a b (n+1))
    have E := congrArg (fun g : Self ho=>(Alg).act g (kappa Alg ((Cmp).comp a b) n)) (middle_comp a b n).symm
    rw [(Cmp).act_comp (low a b (n+1)) (high a b n),(Alg).crit_fix _ _ IH] at E
    rw [E,high_succ,(Alg).crit_app]
    exact (Alg).act_strictMono (low a b (n+1)) IH

/-- The forward transport of the lower factor along the
successive left applications. -/
noncomputable def transport : ℕ → O → O
  | 0 => id
  | n+1 => (Alg).act (high a b n) ∘ transport n

theorem transport_mono (n : ℕ) : StrictMono (transport a b n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n IH => exact ((Alg).act_strictMono (high a b n)).comp IH

theorem transport_kappa (n k : ℕ) :
    transport a b n (kappa Alg b k)=kappa Alg (low a b n) k := by
  induction n with
  | zero => rfl
  | succ n IH =>
    change (Alg).act (high a b n) (transport a b n (kappa Alg b k))=_
    rw [IH,low_succ,kappa_app]

theorem transport_shows {I : Type} {W : Set Code} {P : Pattern I} {x : I → O}
    (S : Shows Cmp b W P x) (n : ℕ) :
    Shows Cmp (low a b n) W P (fun i=>transport a b n (x i)) := by
  induction n with
  | zero => exact S
  | succ n IH => exact (shows_app Cmp (universeLaws ho) (high a b n) (low a b n) W P _).mp IH

theorem low_age {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) (n : ℕ) :
    Observes Cmp (low a b n) W P↔Observes Cmp b W P := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [low_succ]
    exact (app_observes_iff (high a b n) (low a b n) F P).trans IH

include Small in
/-- Composition of arbitrary actual strong movers with the
higher-critical map on the left has exactly the lower
factor's full finite signed observation age. This does NOT
require the factors to lie in one generated algebra. -/
theorem high_low_age {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) :
    Observes Cmp ((Cmp).comp a b) W P↔Observes Cmp b W P := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  constructor
  · rintro ⟨x,S⟩
    choose k K using fun i=>orbit_cofinal ((Cmp).comp a b) (x i)
    let n := Finset.univ.sup k
    have Bound (i : I) : x i≤kappa Alg ((Cmp).comp a b) n :=
      (K i).le.trans ((kappa_strictMono Alg ((Cmp).comp a b)).monotone (Finset.le_sup (f:=k) (Finset.mem_univ i)))
    have Q : Agree Alg (kappa Alg ((Cmp).comp a b) n) ((Cmp).comp a b) (low a b n) := by
      have H : Agree Alg (kappa Alg ((Cmp).comp a b) n) ((Cmp).comp (high a b n) (low a b n)) (low a b n) :=
        high_comp_left (universeLaws ho) (high_cofinal_bound a b Small n)
      rw [comp_inv] at H
      exact H
    exact (low_age a b F P n).mp ⟨x,(shows_agree (universeLaws ho) Q Bound).mp S⟩
  · rintro ⟨x,S⟩
    choose k K using fun i=>orbit_cofinal b (x i)
    let n := Finset.univ.sup k
    have Bound (i : I) : x i≤kappa Alg b n :=
      (K i).le.trans ((kappa_strictMono Alg b).monotone (Finset.le_sup (f:=k) (Finset.mem_univ i)))
    have Q : Agree Alg (kappa Alg ((Cmp).comp a b) n) ((Cmp).comp a b) (low a b n) := by
      have H : Agree Alg (kappa Alg ((Cmp).comp a b) n) ((Cmp).comp (high a b n) (low a b n)) (low a b n) :=
        high_comp_left (universeLaws ho) (high_cofinal_bound a b Small n)
      rw [comp_inv] at H
      exact H
    have E : kappa Alg ((Cmp).comp a b) n=kappa Alg (low a b n) n := kappa_agree Q n le_rfl
    have Bound' (i : I) : transport a b n (x i)≤kappa Alg ((Cmp).comp a b) n := by
      rw [E,←transport_kappa]
      exact (transport_mono a b n).monotone (Bound i)
    exact ⟨_,(shows_agree (universeLaws ho) Q Bound').mpr (transport_shows a b S n)⟩

/-- Full finite observation age follows the smaller critical
factor of a composition; equality of the criticals selects
the left factor. The other ordering is converted by one
Hurwitz move, then high_low_age applies. -/
theorem composition_age {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) :
    Observes Cmp ((Cmp).comp a b) W P↔
      if (Alg).crit b<(Alg).crit a then Observes Cmp b W P else Observes Cmp a W P := by
  classical
  by_cases H : (Alg).crit b<(Alg).crit a
  · simpa only [if_pos H] using high_low_age a b H F P
  · rw [if_neg H,(universeLaws ho).braid]
    have Big : (Alg).crit a<(Alg).crit ((Alg).app a b) := by
      rw [(Alg).crit_app]
      exact ((Alg).crit_lt a).trans_le (((Alg).act_strictMono a).monotone (le_of_not_gt H))
    exact high_low_age ((Alg).app a b) a Big F P

/-- All mixed compiler expressions, including arbitrary
composition, produce exactly the full observation class of
their common original mover. No finite-table atlas equality
assumption needed. The unresolved case is unrelated roots. -/
theorem all_generated {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) (w : Code) :
    Observes Cmp (RealizeQiSource.eval Cmp a w) W P↔Observes Cmp a W P := by
  classical
  induction w with
  | gen => rfl
  | app u v A B =>
    exact (app_observes_iff (RealizeQiSource.eval Cmp a u) (RealizeQiSource.eval Cmp a v) F P).trans B
  | comp u v A B =>
    rw [RealizeQiSource.eval,composition_age (RealizeQiSource.eval Cmp a u) (RealizeQiSource.eval Cmp a v) F P]
    split <;> assumption

#print axioms high_cofinal_bound
#print axioms high_low_age
#print axioms composition_age
#print axioms all_generated
end LogicUnity.CrossRepo.DotRecoverFullCompositionAge
