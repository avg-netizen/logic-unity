import LogicUnity.CrossRepo.RealizeOrbitSchedule

/-!
# Limit of a system of full iterated ultrapowers and its exact speed test

All structure maps are actual movers in the algebra. The limit receives
the transported application and composition maps, and their answers.
The converse obstructs arbitrary increasing cocones into this same order.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme

open LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeClosedShifts RealizeDyadicApplication RealizeDyadicLift RealizeSlotLimit
open TriplesMeasureSeeds SubtleOmega CompletionLos AlgebraGappedShift ImageMover

universe u v
variable (S : Scheme) {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "s" => seed (M:=U)

noncomputable def act (a : Active S.H) := shift U a.val a.prop.1.mono
noncomputable def bond (n : ℕ) := S.act U (S.step n)
noncomputable def leg (fast : S.Fast) (n : ℕ) := S.act U (S.into fast n)
noncomputable def through (n r : ℕ) := shift U (S.run n r) (S.run_closed n r).mono

theorem bond_seed (n i : ℕ) : S.bond U n (s i) = s ((S.step n).val i) := shift_seed U _ _ _

theorem leg_seed (fast : S.Fast) (n i : ℕ) :
    S.leg U fast n (s i) = s (S.settle fast n i) := shift_seed U _ _ _

theorem act_faithful : Function.Injective (S.act U) := by
  intro a b e
  exact Subtype.ext ((lift_eq U (system S.H) (a:=a) (b:=b)).mp e)

theorem act_comp (a b : Active S.H) (x : IterUlt U) :
    S.act U (compose a b) x = S.act U a (S.act U b x) :=
  shift_comp U _ _ a.prop.1.mono b.prop.1.mono _

theorem leg_bond (fast : S.Fast) (n : ℕ) (x : IterUlt U) :
    S.leg U fast (n+1) (S.bond U n x) = S.leg U fast n x := by
  unfold leg bond
  rw [←S.act_comp,S.into_bond]

theorem act_leg (fast : S.Fast) (n : ℕ) (a : Active S.H) (x : IterUlt U) :
    S.act U (S.promote fast n a) (S.leg U fast n x) = S.leg U fast n (S.act U a x) :=
  lift_app U (system S.H) (S.into fast n) a x

theorem leg_through (fast : S.Fast) (n r : ℕ) (x : IterUlt U) :
    S.leg U fast (n+r) (S.through U n r x) = S.leg U fast n x := by
  change shift U (S.settle fast (n+r)) (S.settle_closed fast _).mono
    (shift U _ (S.run_closed n r).mono x) =
    shift U (S.settle fast n) (S.settle_closed fast _).mono x
  rw [←shift_comp]
  congr 1
  exact S.run_compatible fast n r

theorem stable (fast : S.Fast) {n : ℕ} {x : IterUlt U} (l : x < s (S.point (S.d n))) :
    S.bond U n x = x ∧ S.leg U fast n x = x :=
  ⟨shift_fix_lt_seed U _ _ _ (S.step_crit n).1 l,shift_fix_lt_seed U _ _ _ (S.settle_fix fast n) l⟩

theorem reaches_fixed (fast : S.Fast) (n : ℕ) (x : IterUlt U) :
    ∃ r, S.through U n r x < s (S.point (S.d (n+r))) := by
  obtain ⟨i,hx⟩ := exhaustive U x
  obtain ⟨r,hr⟩ := S.reached fast n i
  refine ⟨r,?_⟩
  have t := shift_strictMono U _ (S.run_closed n r).mono hx
  rw [shift_seed] at t
  exact t.trans (seed_strictMono U hr)

variable {Y : Type v}

theorem compatible_run (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (S.bond U n x) = F n x) (n r : ℕ) (x : IterUlt U) :
    F (n+r) (S.through U n r x) = F n x := by
  induction r with
  | zero => exact congrArg (F n) (shift_id U x)
  | succ r ih =>
    have e : S.through U n (r+1) x = S.bond U (n+r) (S.through U n r x) :=
      shift_comp U _ _ (S.step (n+r)).prop.1.mono (S.run_closed n r).mono x
    rw [e,←Nat.add_assoc,compat,ih]

private theorem later (fast : S.Fast) (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (S.bond U n x) = F n x)
    (m n : ℕ) (le : m ≤ n) (x : IterUlt U) (l : x < s (S.point (S.d m))) :
    F n x = F m x := by
  induction n,le using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have e := compat n x
    have p := l.trans_le ((seed_strictMono U).monotone
      (S.point_mono.monotone (S.inc.monotone h)))
    rw [(S.stable U fast p).1] at e
    exact e.trans ih

/-- Universal property for all compatible functions, without a regularity
assumption on the functions or an order assumption on the target. -/
theorem directLimit (fast : S.Fast) (F : ℕ → IterUlt U → Y)
    (compat : ∀ n x, F (n+1) (S.bond U n x) = F n x) :
    ∃! G : IterUlt U → Y, ∀ n x, G (S.leg U fast n x) = F n x := by
  have up (i : ℕ) : i ≤ S.point (S.d i) := (S.inc.id_le i).trans (S.point_mono.id_le _)
  obtain ⟨G,e,_⟩ := direct_limit U (fun n x => F n x.val)
    (fun m n h x => S.later U fast F compat m n h x.val
      (x.prop.trans_le ((seed_strictMono U).monotone (up m))))
  have fix : ∀ n x, x < s (S.point (S.d n)) → G x = F n x := by
    intro n x hx
    exact (e _ ⟨x,hx⟩).trans (S.later U fast F compat n _ (up n) x hx)
  have all : ∀ n x, G (S.leg U fast n x) = F n x := by
    intro n x
    obtain ⟨r,hr⟩ := S.reaches_fixed U fast n x
    rw [←S.leg_through U fast n r x,(S.stable U fast hr).2,fix _ _ hr,
      S.compatible_run U F compat]
  refine ⟨G,all,?_⟩
  intro T h
  funext x
  obtain ⟨n,hn⟩ := exhaustive U x
  have l := hn.trans_le ((seed_strictMono U).monotone (up n))
  have eq := (h n x).trans (all n x).symm
  rwa [(S.stable U fast l).2] at eq

variable [WellFoundedLT Ω]

theorem movers (fast : S.Fast) (n : ℕ) :
    MoverI (S.bond U n) (s (S.point (S.d n))) ∧
    MoverI (S.leg U fast n) (s (S.point (S.d n))) :=
  ⟨shift_moverI U _ _ (S.step_crit n).1 (S.step_crit n).2,
   shift_moverI U _ _ (S.settle_first fast n).1 (S.settle_first fast n).2⟩

theorem leg_fact (fast : S.Fast) (n : ℕ) (xs : List (IterUlt U)) (l : ℕ) :
    SubtleOmega.Fact (xs.map (S.leg U fast n)) l ↔ SubtleOmega.Fact xs l :=
  fact_shift (S.settle_closed fast n).mono _ _

theorem leg_completion (fast : S.Fast) (n : ℕ) (a : Active S.H) (z : IterUlt U)
    (xs us : List (IterUlt U)) (l : ℕ) :
    let f := S.leg U fast n
    let g := S.act U a
    let h := S.act U (S.promote fast n a)
    (Answer (BelowR SubtleOmega.Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      SubtleOmega.Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact z) xs l us (us.map g) ∧
      SubtleOmega.Fact (fList xs us (us.map g) l) (l + us.length)) :=
  completion U (system S.H) (S.into fast n) a _ _ _ _

/-- For this orbit family an increasing cocone into the same ultrapower
exists exactly for unbounded excess. No shift condition on the cocone. -/
theorem cocone_iff :
    (∃ F : ℕ → IterUlt U → IterUlt U, (∀ n, StrictMono (F n)) ∧
      ∀ n x, F (n+1) (S.bond U n x) = F n x) ↔ S.Fast := by
  refine ⟨?_,fun h => ⟨S.leg U h,fun n => (S.movers U h n).2.mono,S.leg_bond U h⟩⟩
  rintro ⟨F,m,eq⟩
  unfold Fast
  by_contra! slow
  obtain ⟨q,hq⟩ := slow
  have same (n : ℕ) : F n (s (S.point (n+q))) = F 0 (s (S.point q)) := by
    induction n with
    | zero => rw [zero_add]
    | succ n ih =>
      have e := eq n (s (S.point (n+q)))
      rw [S.bond_seed,S.orbit,if_neg (not_lt.mpr (hq n).le)] at e
      rw [show n+1+q=n+q+1 by omega,e,ih]
  obtain ⟨i,h⟩ := exhaustive U (F 0 (s (S.point q)))
  have high : i ≤ S.point (i+q) := (Nat.le_add_right ..).trans (S.point_mono.id_le _)
  have le := ((seed_strictMono U).monotone high).trans ((m i).le_apply)
  exact h.not_ge (le.trans_eq (same i))

end LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme

#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.act_leg
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.directLimit
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.movers
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.leg_fact
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.leg_completion
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.cocone_iff
