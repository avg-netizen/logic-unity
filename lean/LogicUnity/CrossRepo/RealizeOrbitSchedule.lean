import LogicUnity.CrossRepo.RealizeQiSource

/-!
# Which schedules of moving critical points settle on the original slots?

At stage n use uWord d(n) of a fixed active map. It shifts every
orbit index at or above d(n) by one. When the excess d(n) - n is
unbounded, every finite support stabilizes. The maps into the limit
are themselves active maps of the same closed algebra.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitSchedule

open LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeClosedShifts RealizeDyadicApplication

private theorem left_comp {H : Leveled} (a b c : Active H) :
    applyActive a (applyActive b c) = applyActive (compose a b) c := by
  apply Subtype.ext
  dsimp only [applyActive,compose]
  exact (a.prop.1.comp_left b.prop.1 c.prop.1).symm

private theorem right_comp {H : Leveled} (a b c : Active H) :
    applyActive a (compose b c) = compose (applyActive a b) (applyActive a c) := by
  apply Subtype.ext
  dsimp only [applyActive,compose]
  exact a.prop.1.comp_right b.prop.1 c.prop.1

structure Scheme where
  H : Leveled
  base : Active H
  d : ℕ → ℕ
  inc : StrictMono d

namespace Scheme

variable (S : Scheme)

def Fast := ∀ q, ∃ n, n+q ≤ S.d n

noncomputable def point := kappa (system S.H) S.base

noncomputable def step (n : ℕ) : Active S.H := uWord (system S.H) S.base (S.d n)

noncomputable def run (n : ℕ) : ℕ → Map
  | 0 => id
  | r+1 => (S.step (n+r)).val ∘ run n r

theorem point_mono : StrictMono S.point := kappa_strictMono _ _

theorem orbit (n i : ℕ) :
    (S.step n).val (S.point i) = S.point (if i < S.d n then i else i+1) :=
  AppSourceSupply.orbit_shift (system S.H) S.base _ _

theorem step_crit (n : ℕ) : First (S.step n).val (S.point (S.d n)) := by
  have e : cut (S.step n) = S.point (S.d n) := crit_uWord (system S.H) S.base _
  rw [←e]
  exact first_cut _

theorem run_closed (n r : ℕ) : Closed S.H (S.run n r) := by
  induction r with
  | zero => exact unit _
  | succ r ih => exact (S.step (n+r)).prop.1.comp ih

theorem run_succ (n r : ℕ) : S.run n (r+1) = S.run (n+1) r ∘ (S.step n).val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run,ih,run,show n+(r+1) = n+1+r by omega]
    rfl

theorem run_increase (n i : ℕ) : Monotone fun r => S.run n r i := by
  apply monotone_nat_of_le_succ
  intro r
  exact (S.step (n+r)).prop.1.mono.id_le _

theorem run_low (n r i : ℕ) (h : i < S.point (S.d n)) : S.run n r i = i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run,Function.comp_apply,ih]
    exact (S.step_crit _).1 _ (h.trans_le (S.point_mono.monotone
      (S.inc.monotone (Nat.le_add_right ..))))

theorem run_stop (n r i : ℕ) (h : S.run n r i < S.point (S.d (n+r))) :
    ∀ k ≥ r, S.run n k i = S.run n r i := by
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [run,Function.comp_apply,ih]
    exact (S.step_crit _).1 _ (h.trans_le (S.point_mono.monotone
      (S.inc.monotone (by omega))))

theorem run_bound (n r i : ℕ) : S.run n r i < S.point (r+(i+1)) := by
  induction r with
  | zero =>
    rw [zero_add]
    exact lt_of_lt_of_le (Nat.lt_succ_self i) (S.point_mono.id_le _)
  | succ r ih =>
    have h := (S.step (n+r)).prop.1.mono ih
    rw [S.orbit] at h
    exact h.trans_le (S.point_mono.monotone (by split <;> omega))

theorem reached (fast : S.Fast) (n i : ℕ) :
    ∃ r, S.run n r i < S.point (S.d (n+r)) := by
  obtain ⟨r,hr⟩ := fast (i+1)
  exact ⟨r,(S.run_bound n r i).trans_le
    (S.point_mono.monotone (hr.trans (S.inc.monotone (by omega))))⟩

theorem settled (fast : S.Fast) (n i : ℕ) :
    ∃ x, ∀ᶠ r in Filter.atTop, S.run n r i = x := by
  obtain ⟨r,hr⟩ := S.reached fast n i
  exact ⟨_,Filter.eventually_atTop.mpr ⟨r,S.run_stop n r i hr⟩⟩

noncomputable def settle (fast : S.Fast) (n i : ℕ) := (S.settled fast n i).choose

theorem eventual (fast : S.Fast) (n i : ℕ) :
    ∀ᶠ r in Filter.atTop, S.run n r i = S.settle fast n i :=
  (S.settled fast n i).choose_spec

theorem settle_fix (fast : S.Fast) (n i : ℕ) (h : i < S.point (S.d n)) :
    S.settle fast n i = i := by
  obtain ⟨r,hr⟩ := (S.eventual fast n i).exists
  exact hr.symm.trans (S.run_low n r i h)

theorem settle_bond (fast : S.Fast) (n i : ℕ) :
    S.settle fast (n+1) ((S.step n).val i) = S.settle fast n i := by
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.mp (S.eventual fast (n+1) ((S.step n).val i))
  obtain ⟨p,hp⟩ := Filter.eventually_atTop.mp (S.eventual fast n i)
  rw [←hr (r+p) (by omega),←hp (r+p+1) (by omega),run_succ]
  rfl

theorem settle_closed (fast : S.Fast) (n : ℕ) : Closed S.H (S.settle fast n) := by
  apply of_finite
  intro N
  have ev : ∀ᶠ r in Filter.atTop, ∀ i ∈ Finset.range (N+1), S.run n r i = S.settle fast n i :=
    (Filter.eventually_all_finset _).mpr fun i _ => S.eventual fast n i
  obtain ⟨r,hr⟩ := ev.exists
  exact ⟨_,S.run_closed n r,fun i l => (hr i (by simp; omega)).symm⟩

theorem settle_first (fast : S.Fast) (n : ℕ) :
    First (S.settle fast n) (S.point (S.d n)) := by
  refine ⟨S.settle_fix fast n,?_⟩
  rw [←S.settle_bond fast n]
  exact (S.step_crit n).2.trans_le ((S.settle_closed fast _).mono.id_le _)

noncomputable def into (fast : S.Fast) (n : ℕ) : Active S.H :=
  ⟨S.settle fast n,S.settle_closed fast n,(S.settle_first fast n).ne⟩

theorem into_bond (fast : S.Fast) (n : ℕ) :
    compose (S.into fast (n+1)) (S.step n) = S.into fast n :=
  Subtype.ext (funext (S.settle_bond fast n))

theorem run_compatible (fast : S.Fast) (n r : ℕ) :
    S.settle fast (n+r) ∘ S.run n r = S.settle fast n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run,←Function.comp_assoc,←Nat.add_assoc]
    rw [show S.settle fast (n+r+1) ∘ (S.step (n+r)).val = S.settle fast (n+r)
      from funext (S.settle_bond fast _),ih]

/-- The stage embedding of the algebra is given by the same application. -/
noncomputable def promote (fast : S.Fast) (n : ℕ) (a : Active S.H) :=
  applyActive (S.into fast n) a

theorem promote_injective (fast : S.Fast) (n : ℕ) : Function.Injective (S.promote fast n) := by
  intro a b e
  apply Subtype.ext
  funext i
  apply (S.settle_closed fast n).mono.injective
  rw [←(S.settle_closed fast n).intertwines a.prop.1,←(S.settle_closed fast n).intertwines b.prop.1]
  exact congrArg (fun t : Active S.H => t.val (S.settle fast n i)) e

theorem promote_bond (fast : S.Fast) (n : ℕ) (a : Active S.H) :
    S.promote fast (n+1) (applyActive (S.step n) a) = S.promote fast n a := by
  rw [promote,left_comp,S.into_bond]
  rfl

theorem promote_app (fast : S.Fast) (n : ℕ) (a b : Active S.H) :
    S.promote fast n (applyActive a b) = applyActive (S.promote fast n a) (S.promote fast n b) :=
  Subtype.ext ((S.into fast n).prop.1.ld a.prop.1 b.prop.1)

theorem promote_comp (fast : S.Fast) (n : ℕ) (a b : Active S.H) :
    S.promote fast n (compose a b) = compose (S.promote fast n a) (S.promote fast n b) :=
  right_comp _ _ _

theorem promote_dense (fast : S.Fast) (a : Active S.H) (i : ℕ) :
    ∀ᶠ n in Filter.atTop, (S.promote fast n a).val i = a.val i := by
  filter_upwards [Filter.eventually_gt_atTop (a.val i)] with n hn
  have hi : a.val i < S.point (S.d n) :=
    hn.trans_le ((S.inc.id_le _).trans (S.point_mono.id_le _))
  have e := (S.settle_closed fast n).intertwines a.prop.1 i
  rw [S.settle_fix fast n i ((a.prop.1.mono.id_le i).trans_lt hi),
    S.settle_fix fast n _ hi] at e
  exact e

end Scheme

def roof (H : Leveled) (a : Active H) : Scheme :=
  ⟨H,a,fun n => 2*n,fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)⟩

theorem roof_fast (H : Leveled) (a : Active H) : (roof H a).Fast := fun q => ⟨q,by
  change q+q ≤ 2*q
  omega⟩

end LogicUnity.CrossRepo.RealizeOrbitSchedule

#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.settle_bond
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.settle_closed
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.promote_bond
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.promote_app
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.promote_comp
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.promote_injective
#print axioms LogicUnity.CrossRepo.RealizeOrbitSchedule.Scheme.promote_dense
