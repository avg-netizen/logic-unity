import LogicUnity.CrossRepo.DotRecoverFullCompositionAge
import LogicUnity.CrossRepo.RoadRecoverApplyFactors
import LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullReducedPowers
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullCompositionAge
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "κ" => kappa Alg z
local notation "O" => Set.Iio o

noncomputable def powMove : ℕ → Self ho
  | 0 => z
  | m+1 => (Cmp).comp z (powMove m)

theorem pow_act (m k : ℕ) :
    (Alg).act (powMove z m) (κ k)=κ (k+(m+1)) := by
  induction m with
  | zero => rfl
  | succ m IH =>
    rw [powMove,(Cmp).act_comp,IH]
    rfl
theorem pow_crit (m : ℕ) : (Alg).crit (powMove z m)=κ 0 := by
  induction m with
  | zero => rfl
  | succ m IH =>
    rw [powMove,(Cmp).crit_comp,IH]
    exact min_self _
theorem pow_orbit (m n : ℕ) : kappa Alg (powMove z m) n=κ ((m+1)*n) := by
  induction n with
  | zero => exact pow_crit z m
  | succ n IH => rw [kappa,IH,pow_act,Nat.mul_succ]

/-- The support of every positive power contains the entire
tail from its exponent onward. A single explicit ordinal
witness at κ_(i-p) distinguishes the two omission applications. -/
theorem spectrum_pow_tail (m i : ℕ) (H : m+1 ≤ i) :
    i ∈ spectrum z (powMove z m) := by
  let k := i-(m+1)
  have Ki : k < i := by dsimp [k];omega
  have E : k+(m+1)=i := by dsimp [k];omega
  let D := uWord Alg z
  have A : (Alg).act (D i) (κ k)=κ k := (Alg).crit_fix _ _ (by rw [crit_uWord];exact kappa_strictMono Alg z Ki)
  have B : (Alg).act (D (i+1)) (κ k)=κ k := (Alg).crit_fix _ _ (by rw [crit_uWord];exact kappa_strictMono Alg z (Ki.trans (Nat.lt_succ_self i)))
  have V : (Alg).act (powMove z m) (κ k)=κ i := by rw [pow_act,E]
  have P : (Alg).act ((Alg).app (D i) (powMove z m)) (κ k)=κ (i+1) := by
    calc
      _=(Alg).act ((Alg).app (D i) (powMove z m)) ((Alg).act (D i) (κ k)) := congrArg _ A.symm
      _=(Alg).act (D i) ((Alg).act (powMove z m) (κ k)) := (Alg).act_app _ _ _
      _=κ (i+1) := by rw [V];exact DotRecoverFullActualSupportProfiles.shift z i i le_rfl
  have Q : (Alg).act ((Alg).app (D (i+1)) (powMove z m)) (κ k)=κ i := by
    calc
      _=(Alg).act ((Alg).app (D (i+1)) (powMove z m)) ((Alg).act (D (i+1)) (κ k)) := congrArg _ B.symm
      _=(Alg).act (D (i+1)) ((Alg).act (powMove z m) (κ k)) := (Alg).act_app _ _ _
      _=κ i := by rw [V];apply (Alg).crit_fix;rw [crit_uWord];exact kappa_lt_succ Alg z i
  intro H
  have F := congrArg (fun a : Self ho=>(Alg).act a (κ k)) H
  rw [P,Q] at F
  exact (kappa_lt_succ Alg z i).ne F.symm

noncomputable def pick (m : ℕ) : ℕ ↪o ℕ := ((factors z).symm (powMove z m)).1
noncomputable def reduced (m : ℕ) : {w : Self ho // Reduced z w} := ((factors z).symm (powMove z m)).2

theorem factor_eq (m : ℕ) : along z (pick z m) (reduced z m).val=powMove z m :=
  (factors z).apply_symm_apply _
theorem pick_tail (m i : ℕ) (H : m+1 ≤ i) : i ∈ Set.range (pick z m) := by
  change i ∈ Set.range (((factors z).symm (powMove z m)).1 : ℕ → ℕ)
  rw [factor_range z]
  exact spectrum_pow_tail z m i H

/-- A strictly increasing map of naturals whose range contains
a tail is eventually a fixed translation. -/
theorem step_of_tail (p : ℕ ↪o ℕ) (N : ℕ) (H : ∀ i ≥ N,i ∈ Set.range p)
    (k : ℕ) (K : N ≤ k) : p (k+1)=p k+1 := by
  have L : N ≤ p k:=K.trans p.strictMono.le_apply
  obtain ⟨j,J⟩:=H (p k+1) (L.trans (Nat.le_succ _))
  have R : k<j := p.strictMono.lt_iff_lt.mp (J.symm ▸ Nat.lt_succ_self (p k))
  have A := p.strictMono.monotone (Nat.succ_le_of_lt R)
  rw [J] at A
  have B := p.strictMono (Nat.lt_succ_self k)
  change p (k+1) ≤ p k+1 at A
  change p k < p (k+1) at B
  omega

theorem add_of_tail (p : ℕ ↪o ℕ) (N : ℕ) (H : ∀ i ≥ N,i ∈ Set.range p)
    (k l : ℕ) (K : N ≤ k) : p (k+l)=p k+l := by
  induction l with
  | zero => rfl
  | succ l IH =>
    rw [show k+(l+1)=k+l+1 by omega,step_of_tail p N H _ (by omega),IH]
    omega

theorem pre_tail (p : ℕ ↪o ℕ) (N : ℕ) (H : ∀ i ≥ N,i ∈ Set.range p)
    (x : ℕ) (X : p N ≤ x) : ∃ k ≥ N,p k=x := by
  obtain ⟨k,K⟩:=H x ((p.strictMono.le_apply (x:=N)).trans X)
  exact ⟨k,p.strictMono.le_iff_le.mp (K.symm ▸ X),K⟩

/-- If a critical orbit point of an along-mover has a known
name in the reindexed critical sequence, its preimage is the
corresponding original critical point. -/
theorem along_kappa (p : ℕ ↪o ℕ) (v : Self ho) (n k : ℕ)
    (H : kappa Alg (along z p v) n=κ (p k)) : kappa Alg v n=κ k := by
  by_cases E : (p : ℕ → ℕ)=id
  · have P := (same_id p).mp E
    subst p
    rwa [along_id] at H
  · rw [along_ne z p E,orbit_image] at H
    have K := Reindex.arrow_act z p.strictMono E k
    exact ((Alg).act_strictMono (Reindex.arrow z p.strictMono E)).injective (H.trans K.symm)

theorem reduced_at (m n k : ℕ) (H : pick z m k=(m+1)*n) :
    kappa Alg (reduced z m).val n=κ k := by
  apply along_kappa z (pick z m) (reduced z m).val n k
  rw [factor_eq,pow_orbit,H]

/-- Infinitely many PAIRWISE DISTINCT reduced movers in one
and the same full finite observation age. The reduction of
the pth positive composition power has eventual critical-name
slope p, since the support omitted only finitely many positions.
The slopes cannot agree for distinct powers. -/
theorem reduced_injective : Function.Injective (reduced z) := by
  intro m l E
  let p := pick z m
  let q := pick z l
  let j := max (p (m+1)) (q (l+1))
  have A : p (m+1) ≤ (m+1)*j :=
    (show p (m+1) ≤ j from le_max_left _ _).trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ m+1 by omega))
  have B : q (l+1) ≤ (l+1)*j :=
    (show q (l+1) ≤ j from le_max_right _ _).trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ l+1 by omega))
  obtain ⟨k,K,P⟩:=pre_tail p (m+1) (pick_tail z m) _ A
  obtain ⟨t,T,Q⟩:=pre_tail q (l+1) (pick_tail z l) _ B
  have E₀ := reduced_at z m j k P
  have E₁ := reduced_at z l j t Q
  rw [E] at E₀
  have Kt : k=t := (kappa_strictMono Alg z).injective (E₀.symm.trans E₁)
  subst t
  have P' : p (k+(m+1))=(m+1)*(j+1) := by
    rw [add_of_tail p (m+1) (pick_tail z m) k _ K,P,Nat.mul_succ]
  have Q' : q (k+(l+1))=(l+1)*(j+1) := by
    rw [add_of_tail q (l+1) (pick_tail z l) k _ T,Q,Nat.mul_succ]
  have F₀ := reduced_at z m (j+1) (k+(m+1)) P'
  have F₁ := reduced_at z l (j+1) (k+(l+1)) Q'
  rw [E] at F₀
  have N := (kappa_strictMono Alg z).injective (F₀.symm.trans F₁)
  omega

/-- Every member of the infinite family has exactly the
original mover's FULL unlabelled finite signed age. -/
theorem reduced_age (m : ℕ) {I : Type} [Finite I] {W : Set Code} (F : W.Finite) (P : Pattern I) :
    Observes Cmp (reduced z m).val W P↔Observes Cmp z W P := by
  have A : Observes Cmp (powMove z m) W P↔Observes Cmp z W P := by
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [powMove,composition_age z (powMove z m) F P]
      split
      · exact IH
      · rfl
  have H := along_observes z (pick z m) (reduced z m).val F P
  rw [factor_eq z m] at H
  exact H.symm.trans A

#print axioms spectrum_pow_tail
#print axioms reduced_injective
#print axioms reduced_age
end LogicUnity.CrossRepo.DotRecoverFullReducedPowers
