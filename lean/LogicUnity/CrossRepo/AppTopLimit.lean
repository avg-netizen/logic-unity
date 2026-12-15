import LogicUnity.CrossRepo.AppTopFinite

/-! Adjoin the finite stages' first limit without treating application at that
limit as unrestricted. A check on literal raw calls and a separate no-go law. -/
namespace LogicUnity.CrossRepo.AppTopLimit

open Ordinal LaverFBridge AppRank
open LogicUnity.TrackA.Raw RawCallOrder

/-- Initial cut completion: `none` is the joint top of the finite stages. -/
abbrev Label (S : LevelSystem) := Option (AppTopFinite.Label S)

def Below {S : LevelSystem} : Label S → Label S → Prop
  | some x, some y => AppTopFinite.Below x y
  | some _, none => True
  | _, _ => False

def bound {S : LevelSystem} : Label S → Ordinal.{0}
  | some x => (AppTopFinite.key x : Ordinal.{0})
  | none => Ordinal.omega0

theorem bound_lt {S : LevelSystem} {x y : Label S} (h : Below x y) :
    bound x < bound y := by
  cases x <;> cases y
  · exact h.elim
  · exact h.elim
  · exact Ordinal.natCast_lt_omega0 _
  · rename_i x y
    change (AppTopFinite.key x : Ordinal.{0}) < (AppTopFinite.key y : Ordinal.{0})
    exact_mod_cast AppTopFinite.key_lt h

instance (S : LevelSystem) : IsWellFounded (Label S) Below :=
  ⟨(InvImage.wf bound wellFounded_lt).mono (fun _ _ h => bound_lt h)⟩

noncomputable def height {S : LevelSystem} (x : Label S) : Ordinal.{0} :=
  IsWellFounded.rank Below x

theorem height_le_bound {S : LevelSystem} (x : Label S) : height x ≤ bound x := by
  induction x using (IsWellFounded.wf (α := Label S) (r := Below)).induction with
  | h x ih =>
    show IsWellFounded.rank Below x ≤ _
    rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    intro y
    rw [Order.succ_le_iff]
    exact (ih _ y.property).trans_lt (bound_lt y.property)

/-- The two active terms in a block at stage `k+2`. Listing them in reverse
order gives an actual application edge inside each block. -/
def high (k : ℕ) : AppTopFinite.Label laverLevels :=
  ⟨k + 2, rT 1, by
    have hn : 2 < (2:ℕ)^(k+2) := by
      apply lt_of_lt_of_le (show (2:ℕ) < 2^2 by decide)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change evalL (k+2) (rT 1) % 2^(k+2) ≠ 0
    rw [evalL_rT _ _ (by omega), Nat.mod_eq_of_lt hn]
    decide⟩

def low (k : ℕ) : AppTopFinite.Label laverLevels :=
  ⟨k + 2, .gen, by
    have hn : 1 < (2:ℕ)^(k+2) := by
      apply lt_of_lt_of_le (show (1:ℕ) < 2^2 by decide)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change evalL (k+2) (rT 0) % 2^(k+2) ≠ 0
    rw [evalL_rT _ _ (by omega), Nat.mod_eq_of_lt hn]
    decide⟩

def root (n : ℕ) : Label laverLevels :=
  some (if n % 2 = 0 then high (n/2) else low (n/2))

theorem root_succ (n : ℕ) : Below (root n) (root (n+1)) := by
  unfold root
  by_cases hn : n % 2 = 0
  · have hn' : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos hn, if_neg hn']
    have h : (n+1)/2 = n/2 := by omega
    rw [h]
    exact Or.inr ⟨rfl, .gen, fun _ => rfl⟩
  · have hn' : (n + 1) % 2 = 0 := by omega
    rw [if_neg hn, if_pos hn']
    exact Or.inl (show n/2+2 < (n+1)/2+2 by omega)

theorem root_double_application (k : ℕ) :
    root (2*k) = some (high k) ∧ root (2*k+1) = some (low k) ∧
    (high k).top = (low k).top ∧
    ∀ n, laverLevels.val n (high k).term =
      laverLevels.val n (laverLevels.dot (low k).term LTerm.gen) := by
  have h0 : (2*k)%2 = 0 := by omega
  have h2 : (2*k)/2 = k := by omega
  have h3 : (2*k+1)/2 = k := by omega
  exact ⟨by simp [root, h0, h2], by simp [root, h3], rfl, fun _ => rfl⟩

theorem root_below (n : ℕ) : Below (root n) none := trivial

theorem root_height_ge (n : ℕ) : (n : Ordinal.{0}) ≤ height (root n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : height (root n) < height (root (n+1)) :=
      IsWellFounded.rank_lt_of_rel (r := Below) (root_succ n)
    exact_mod_cast Order.add_one_le_of_lt (ih.trans_lt h)

theorem top_height : height (none : Label laverLevels) = Ordinal.omega0 := by
  apply le_antisymm (height_le_bound none)
  apply le_of_forall_lt
  intro o ho
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact (root_height_ge n).trans_lt
    (IsWellFounded.rank_lt_of_rel (r := Below) (root_below n))

/-- The labels really compare the literal calls, with every other root
successor using same-top application. No use of raw ranks to define labels. -/
theorem literal_first_limit_calls :
    (∀ n, Below (root n) (root (n+1)) ∧
      rawStep (succPat (n+1)) 0 = some (succPat n)) ∧
    (∀ m, Below (root (2^(m+1))) none ∧
      rawStep AppTopFinite.firstLimit m = some (succPat (2^(m+1)))) :=
  ⟨fun n => ⟨root_succ n, AppTopFinite.successor_call n⟩,
    fun m => ⟨root_below _, AppTopFinite.firstLimit_child m⟩⟩

/-- The next literal root row is already beyond the single cut. This is a
stress test of the order itself, independent of our chosen root labels. -/
def afterFirstLimit : Pat := AppTopFinite.firstLimit ++ [nodeRow 0 5]

theorem after_limit_call :
    rawStep afterFirstLimit 0 = some AppTopFinite.firstLimit := by decide

theorem after_limit_rank : HasRankRaw afterFirstLimit (Ordinal.omega0 + 1) := by
  apply HasRankRaw.succ (by decide)
  simpa [afterFirstLimit, List.dropLast_concat] using AppTopFinite.firstLimit_rank

theorem no_after_limit_simulation {S : LevelSystem} (f : Pat → Label S)
    (hroot : ∀ n, Below (f (succPat n)) (f (succPat (n+1))))
    (hlim : ∀ m, Below (f (succPat (2^(m+1)))) (f AppTopFinite.firstLimit))
    (hnext : Below (f AppTopFinite.firstLimit) (f afterFirstLimit)) : False := by
  have hcap : ∀ x : Label S, bound x ≤ Ordinal.omega0 := by
    intro x
    cases x
    · exact le_rfl
    · exact (Ordinal.natCast_lt_omega0 _).le
  have hb : bound (f AppTopFinite.firstLimit) < Ordinal.omega0 :=
    (bound_lt hnext).trans_le (hcap _)
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hb
  have hg : ∀ n : ℕ, (n : Ordinal.{0}) ≤ bound (f (succPat n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact_mod_cast Order.add_one_le_of_lt (ih.trans_lt (bound_lt (hroot n)))
  have hh := (hg (2^(m+1))).trans_lt (bound_lt (hlim m))
  rw [hm] at hh
  have hn : 2^(m+1) < m := by exact_mod_cast hh
  have hp := Nat.lt_two_pow_self (n := m+1)
  omega

/-- An application-closed limit stratum cannot be well founded. This needs
only the orbit of the generator, not closure under general right arguments,
not any unlevelled term, and not a failure of projectivity. -/
theorem not_acc_of_generator_orbit {α : Type*} {R : α → α → Prop}
    (f : ℕ → α) (h : ∀ n, R (f (n+1)) (f n)) : ¬ Acc R (f 0) := by
  intro ha
  have aux : ∀ x, Acc R x → ∀ n, x = f n → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro n hn
      exact ih (f (n+1)) (hn ▸ h n) (n+1) rfl
  exact aux _ ha 0 rfl

theorem no_unrestricted_limit_stratum {α : Type*} {R : α → α → Prop}
    (labelAtLimit : LTerm → α)
    (h : ∀ t, R (labelAtLimit (LTerm.dot t LTerm.gen)) (labelAtLimit t)) :
    ¬ Acc R (labelAtLimit .gen) :=
  not_acc_of_generator_orbit (fun n => labelAtLimit (rT n)) (fun n => h (rT n))

/-- All witnesses in the bad orbit are known to be nonzero at a finite
coordinate, without assuming totality of Laver's F. -/
def orbitTerm (k : ℕ) : Leveled laverLevels :=
  ⟨rT k, k+1, by
    have h : k+1 < (2:ℕ)^(k+1) := Nat.lt_two_pow_self
    change evalL (k+1) (rT k) % 2^(k+1) ≠ 0
    rw [evalL_rT _ _ h.le, Nat.mod_eq_of_lt h]
    omega⟩

theorem no_unrestricted_leveled_stratum {α : Type*} {R : α → α → Prop}
    (labelAtLimit : Leveled laverLevels → α)
    (h : ∀ x y : Leveled laverLevels,
      x.1 = LTerm.dot y.1 .gen → R (labelAtLimit x) (labelAtLimit y)) :
    ¬ Acc R (labelAtLimit (orbitTerm 0)) :=
  not_acc_of_generator_orbit (fun n => labelAtLimit (orbitTerm n))
    (fun n => h (orbitTerm (n+1)) (orbitTerm n) rfl)

end LogicUnity.CrossRepo.AppTopLimit

#print axioms LogicUnity.CrossRepo.AppTopLimit.bound_lt
#print axioms LogicUnity.CrossRepo.AppTopLimit.height_le_bound
#print axioms LogicUnity.CrossRepo.AppTopLimit.root_succ
#print axioms LogicUnity.CrossRepo.AppTopLimit.root_double_application
#print axioms LogicUnity.CrossRepo.AppTopLimit.top_height
#print axioms LogicUnity.CrossRepo.AppTopLimit.literal_first_limit_calls
#print axioms LogicUnity.CrossRepo.AppTopLimit.no_unrestricted_limit_stratum
#print axioms LogicUnity.CrossRepo.AppTopLimit.no_after_limit_simulation
#print axioms LogicUnity.CrossRepo.AppTopLimit.after_limit_rank
#print axioms LogicUnity.CrossRepo.AppTopLimit.no_unrestricted_leveled_stratum
