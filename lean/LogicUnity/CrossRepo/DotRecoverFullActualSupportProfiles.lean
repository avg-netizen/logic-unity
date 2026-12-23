import LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore
import LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff
import LogicUnity.CrossRepo.DotRecoverFullActualOrbitBound
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open DotRecoverFullActualOrbitIff DotRecoverFullActualOrbitBound DotRecoverFullSupportProfileCore
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "κ" => kappa Alg z
local notation "O" => Set.Iio o

def ui (i : ℕ) : Option Code := some (RealizeQiComparison.pure (uL i))
def vi (i : ℕ) : Option Code :=
  some (.app (RealizeQiComparison.pure (uL i)) (RealizeQiComparison.pure (uL i)))

theorem ui_action (i : ℕ) (x : O) : (actualCore z).act (ui i) x=(Alg).act (uWord Alg z i) x := by
  change (Alg).act (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (uL i))) x=_
  rw [RealizeQiUniversality.eval_pure (C:=Cmp) (j:=z),u_eval]
theorem vi_action (i : ℕ) (x : O) : (actualCore z).act (vi i) x=(Alg).act ((Alg).app (uWord Alg z i) (uWord Alg z i)) x := by
  change (Alg).act ((Alg).app (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (uL i)))
    (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (uL i)))) x=_
  rw [RealizeQiUniversality.eval_pure (C:=Cmp) (j:=z),u_eval]

theorem shift (i j : ℕ) (H : i≤j) : (Alg).act (uWord Alg z i) (κ j)=κ (j+1) := by
  induction i generalizing j with
  | zero => rfl
  | succ i IH =>
    cases j with
    | zero => omega
    | succ j =>
      change (Alg).act ((Alg).app z (uWord Alg z i)) ((Alg).act z (κ j))=(Alg).act z (κ (j+1))
      rw [(Alg).act_app,IH j (by omega)]

theorem vi_shift (i j : ℕ) (H : i<j) : (actualCore z).act (vi i) (κ j)=κ (j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [vi_action,←shift z i j (by omega)]
    rw [(Alg).act_app,shift z i j (by omega),shift z i (j+1) (by omega)]

theorem ui_fixed (i : ℕ) (x : O) (H : x<κ i) : (actualCore z).act (ui i) x=x := by
  rw [ui_action]
  exact (Alg).crit_fix _ _ (by rwa [crit_uWord])
theorem vi_fixed (i : ℕ) (x : O) (H : x<κ (i+1)) : (actualCore z).act (vi i) x=x := by
  rw [vi_action]
  apply (Alg).crit_fix
  rw [(Alg).crit_app,crit_uWord,shift z i i le_rfl]
  exact H

noncomputable def supportData : DotRecoverFullSupportProfileCore.Data (Option Code) O where
  act := (actualCore z).act
  c := κ
  tag := (data z).natO 1
  add := (data z).addO
  u := ui
  v := vi
  c_mono := kappa_strictMono Alg z
  tag_small := (natCast_lt_omega0 1).trans (Strong.above_omega z.prop)
  act_strict := (actualCore z).act_strict
  tag_fixed := fun a=>(arithmetic z).nat a 1
  image_add := (arithmetic z).plus
  add_right x := fun a b H=>(Ordinal.isNormal_add_right x.val).strictMono H
  closed n a b A B := by
    change a.val+b.val<(κ n).val
    exact (kappa_add z n) A B
  u_fixed := ui_fixed z
  v_fixed := vi_fixed z
  u_shift i j H := (ui_action z i (κ j)).trans (shift z i j H)
  v_shift := vi_shift z
  tag_order x := by
    change x.val<x.val+(1:ℕ)
    simpa only [add_zero,Nat.cast_one] using (Ordinal.isNormal_add_right x.val).strictMono (show (0:Ordinal.{u})<1 from zero_lt_one)
  add_left_le x y := Ordinal.le_add_right x.val y.val

noncomputable def witness (m : ℕ) (s : Fin m → Bool) : O := point (supportData z) m s

/-- Any m-bit profile is realized by a point with the same
leading critical. Each bit independently toggles a comparison
of a critical-omission word with its self-application. -/
theorem support_test (m : ℕ) (s : Fin m → Bool) (i : Fin m) :
    (actualCore z).act (vi i.val) (witness z m s)<(actualCore z).act (ui i.val) (witness z m s)↔s i=true :=
  point_test (supportData z) s i

theorem same_band (m : ℕ) (c : Option Code) :
    ∃ p,∀ s : Fin m → Bool,γ p<(actualCore z).act c (witness z m s)∧(actualCore z).act c (witness z m s)<γ (p+1) := by
  obtain ⟨p,P⟩ : ∃ p,(actualCore z).act c (κ m)=γ p := by
    rw [kappa_address z m,named_action z (levelled z)]
    exact ⟨_,rfl⟩
  have C : γ p<γ (p+1) := RealizeAbstractTables.strict Alg z (Nat.lt_succ_self p)
  refine ⟨p,fun s=>?_⟩
  obtain ⟨E,_,T,L⟩:=point_image (supportData z) m s c
  have E₀ : (actualCore z).act c (witness z m s)=(data z).addO ((actualCore z).act c (κ m)) ((actualCore z).act c (tail (supportData z) (extend s) m)) := E
  change (actualCore z).act c (tail (supportData z) (extend s) m)<(actualCore z).act c (κ m) at T
  change (actualCore z).act c (κ m)<(actualCore z).act c (witness z m s) at L
  rw [P] at E₀ T L
  exact ⟨L,E₀.trans_lt ((data z).plus (p+1) C (T.trans C))⟩

/-- Exponentially many genuinely different onepoint profiles
lie in one SINGLE named-threshold equivalence class, even
after every compiler word and comparison to every critical
name. This is a uniform obstruction to any name-band-only
classification of RECOVER, while giving a common family of
at least 2^m profiles in every mover. -/
theorem exponential_band (m : ℕ) :
    (∀ s r : Fin m → Bool,∀ c n,
      ((actualCore z).act c (witness z m s)<γ n↔(actualCore z).act c (witness z m r)<γ n) ∧
      ((actualCore z).act c (witness z m s)=γ n↔(actualCore z).act c (witness z m r)=γ n)) ∧
    Injective (fun s : Fin m→Bool=>fun i : Fin m=>(actualCore z).act (vi i.val) (witness z m s)<(actualCore z).act (ui i.val) (witness z m s)) := by
  refine ⟨?_ ,profile_injective (supportData z) m⟩
  intro s r c n
  obtain ⟨p,P⟩:=same_band z m c
  have F (t : O) (L : γ p<t) (U : t<γ (p+1)) :
      (t<γ n↔p<n)∧t≠γ n := by
    by_cases H : p<n
    · have Q := U.trans_le ((RealizeAbstractTables.strict Alg z).monotone H)
      exact ⟨iff_of_true Q H,Q.ne⟩
    · have Q := ((RealizeAbstractTables.strict Alg z).monotone (Nat.le_of_not_gt H)).trans_lt L
      exact ⟨iff_of_false Q.not_gt H,Q.ne.symm⟩
  have A:=F _ (P s).1 (P s).2
  have B:=F _ (P r).1 (P r).2
  exact ⟨A.1.trans B.1.symm,iff_of_false A.2 B.2⟩

#print axioms support_test
#print axioms same_band
#print axioms exponential_band
end LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
