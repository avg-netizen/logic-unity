import LogicUnity.CrossRepo.AppDyadicBoundedPaths

namespace LogicUnity.CrossRepo.RawZeroPrefixRecovery

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawCallOrder RawStableFrontier RawStablePrefixAccess
open RawLiteralReach RawPersistentPrefix
open RawMinimalBadSpine AppDyadicBoundedPaths AppDyadicCritical AppDyadicOutputBound
open CheckedRawCallOrder AppDyadicFuel

/-- Zero-index calls only, in forward path order. -/
inductive ZeroPath : ℕ → Pat → Pat → Prop
  | nil (P) : ZeroPath 0 P P
  | cons {n P Q R} : R <+: P → rawStep P 0 = some Q → ZeroPath n Q R → ZeroPath (n+1) P R

theorem ZeroPath.reaches {n P R} (h : ZeroPath n P R) : Reaches P R := by
  induction h with
  | nil P => exact .refl P
  | cons _ go _ ih => exact (Reaches.call ⟨0,go⟩).trans ih

/-- Stop at the requested length; no positive raw index is ever queried.
The zero-fuel case may still return an already attained prefix. -/
def trim (k : ℕ) : ℕ → Pat → Option Pat
  | 0, P => if P.length = k then some P else none
  | n+1, P =>
    if P.length = k then some P
    else (rawStep P 0).bind (trim k n)

private theorem zero_required {P : Pat} (n : 2 < P.length) :
    needs P 0 := by
  have nonzero : case P ≠ .zero := by
    intro eq
    have size : P.length ≠ 2 := by omega
    unfold case at eq
    rw [if_neg size] at eq
    split at eq
    · contradiction
    unfold kind at eq
    rw [if_neg size] at eq
    cases last : P.getLast? with
    | none => simp [last] at eq
    | some r =>
      rcases r with ⟨t,step⟩
      simp only [last] at eq
      split at eq
      · contradiction
      · split at eq <;> contradiction
  cases c : case P <;> simp_all [needs]

/-- Fuel decreases across actual calls (not cuts) while the chosen
prefix survives every interim row. -/
theorem trim_chart (H : Leveled) (k : ℕ) (base : 2 ≤ k) :
    ∀ (fuel : ℕ) (P : Pat) (C : Chart H 1 P), Stable P → k ≤ P.length →
    fuelKey C.cap ≤ fuel →
    trim k fuel P = some (P.take k) ∧ ∃ n ≤ fuel, ZeroPath n P (P.take k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P C st fit hf
    by_cases same : P.length = k
    · simp only [trim,same,if_true,List.take_of_length_le same.le]
      exact ⟨trivial,0,le_rfl,.nil P⟩
    · have lt : k < P.length := lt_of_le_of_ne fit (Ne.symm same)
      obtain ⟨Q,run,_⟩ := required_valid_call C.valid (zero_required (base.trans_lt lt))
      obtain ⟨D,_,hkey⟩ := C.edge (dyadic_shortens H) run (fun _ => le_rfl)
      omega
  | succ fuel ih =>
    intro P C st fit hf
    by_cases same : P.length = k
    · simp only [trim,same,if_true,List.take_of_length_le same.le]
      exact ⟨trivial,0,zero_le,.nil P⟩
    · have lt : k < P.length := lt_of_le_of_ne fit (Ne.symm same)
      obtain ⟨Q,run,_⟩ := required_valid_call C.valid (zero_required (base.trans_lt lt))
      obtain ⟨D,_,hkey⟩ := C.edge (dyadic_shortens H) run (fun _ => le_rfl)
      have keep := stable_step_prefix C.valid st ⟨0,run⟩
      have fitD : k ≤ P.dropLast.length := by rw [List.length_dropLast]; omega
      have eq : P.take k = Q.take k :=
        (prefix_take (List.dropLast_prefix P) fitD).symm.trans (prefix_take keep fitD)
      obtain ⟨ev,n,nle,path⟩ := ih Q D (raw_stable C.valid st ⟨0,run⟩)
        (fitD.trans keep.length_le) (by omega)
      have pre : P.take k <+: P := List.take_prefix ..
      rw [eq] at pre ⊢
      refine ⟨?_,n+1,Nat.succ_le_succ nle,.cons pre run path⟩
      simp [trim,same,run,ev]

def TotalF : Prop := ∀ k, ∃ q, evalL q (uL k) ≠ 2^q

theorem trim_of_F (h : TotalF) {P : Pat} (v : Valid P) (st : Stable P)
    {k : ℕ} (base : 2 ≤ k) (fit : k ≤ P.length) :
    let B := 2^(sig (leveled_of_F h) (uL (1+P.length))+1)
    trim k B P = some (P.take k) ∧ ∃ n ≤ B, ZeroPath n P (P.take k) := by
  obtain ⟨C,cap⟩ := initial (leveled_of_F h) v (by decide : 0 < 1)
  exact trim_chart _ k base _ _ C st fit (cap ▸ C.fuel_lt.le)

/-- The actual level number is executable input. Any certified separation
level (not necessarily the first one) supplies a simple upper budget. -/
theorem trim_of_separation (h : TotalF) {P : Pat} (v : Valid P) (st : Stable P)
    {k q : ℕ} (base : 2 ≤ k) (fit : k ≤ P.length)
    (sep : evalL q (uL (1+P.length)) ≠ 2^q) :
    trim k (2^q) P = some (P.take k) ∧ ∃ n ≤ 2^q, ZeroPath n P (P.take k) := by
  let H := leveled_of_F h
  obtain ⟨C,cap⟩ := initial H v (by decide : 0 < 1)
  have level : sig H (uL (1+P.length)) < q :=
    lt_of_not_ge (fun le => sep ((sig_zero H _ _).2 le))
  have hf : fuelKey C.cap ≤ 2^q :=
    C.fuel_lt.le.trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
      (cap.symm ▸ Nat.succ_le_of_lt level))
  exact trim_chart H k base _ P C st fit hf

theorem prefix_reached_zero (h : TotalF) {P R : Pat}
    (v : Valid P) (st : Stable P) (pre : R <+: P) (base : 2 ≤ R.length) :
    ∃ n ≤ 2^(sig (leveled_of_F h) (uL (1+P.length))+1), ZeroPath n P R := by
  have out := (trim_of_F h v st base pre.length_le).2
  have eq := List.prefix_iff_eq_take.mp pre
  rwa [←eq] at out

theorem cut_realizes (h : TotalF) {P R : Pat} (v : Valid P) (st : Stable P)
    (cut : CutMove R P) :
    ∃ j Q n, rawStep P j = some Q ∧ ZeroPath n Q R ∧
      n ≤ 2^(sig (leveled_of_F h) (uL (1+Q.length))+1) := by
  obtain ⟨Q,⟨j,run⟩,pre,base⟩ := cut
  obtain ⟨n,hn,steps⟩ := prefix_reached_zero h (raw_call_valid v run)
    (raw_stable v st ⟨j,run⟩) pre base
  exact ⟨j,Q,n,run,steps,hn⟩

theorem opening_realizes_at_chosen_width (h : TotalF) {P R Q : Pat} {j : ℕ}
    (p : FirstBad P) (r : FirstBad R) (run : rawStep P j = some Q)
    (pre : R <+: Q) : ∃ n, ZeroPath n Q R ∧
      n ≤ 2^(sig (leveled_of_F h) (uL (1+Q.length))+1) := by
  obtain ⟨n,hn,np⟩ := prefix_reached_zero h (raw_call_valid p.valid run)
    (raw_stable p.valid p.complete ⟨j,run⟩) pre r.valid.base_len
  exact ⟨n,np,hn⟩

/-- Every edge of the first-bad projection can now be read as a finite
nonempty segment of actual raw calls. Its last part has only index zero. -/
theorem bad_spine_segmented (h : TotalF) (w : ℕ → Pat) (bad : ∀ i, FirstBad (w i))
    (moves : ∀ i, CutMove (w (i+1)) (w i)) :
    ∃ (width : ℕ → ℕ) (opened : ℕ → Pat) (trimLength : ℕ → ℕ), ∀ i,
      rawStep (w i) (width i) = some (opened i) ∧
      ZeroPath (trimLength i) (opened i) (w (i+1)) ∧
      trimLength i ≤ 2^(sig (leveled_of_F h) (uL (1+(opened i).length))+1) := by
  classical
  have H (i : ℕ) := cut_realizes h (bad i).valid (bad i).complete (moves i)
  choose width opened trimLength cert using H
  exact ⟨width,opened,trimLength,cert⟩

def Opening (R P : Pat) (j : ℕ) : Prop :=
  ∃ Q, rawStep P j = some Q ∧ R <+: Q

instance openingDecidable (R P : Pat) (j : ℕ) : Decidable (Opening R P j) := by
  unfold Opening
  cases h : rawStep P j with
  | none => exact isFalse (by simp)
  | some Q =>
    letI : Decidable (R <+: Q) := inferInstance
    by_cases hp : R <+: Q
    · exact isTrue ⟨Q,rfl,hp⟩
    · exact isFalse (by rintro ⟨Y,hy,keep⟩; cases Option.some.inj hy; exact hp keep)

theorem opening_exists {P R : Pat} (m : CutMove R P) : ∃ j, Opening R P j := by
  obtain ⟨Q,⟨j,run⟩,pre,_⟩ := m
  exact ⟨j,Q,run,pre⟩

noncomputable def leastIndex {P R : Pat} (m : CutMove R P) : ℕ :=
  Nat.find (opening_exists m)

/-- In the actual segmented replay, the exceptional indices may be
chosen least, not gratuitously large. Even those least indices have
no bounded tail. The intervening trimming calls all have index zero. -/
theorem bad_spine_least_segmented (h : TotalF) (w : ℕ → Pat)
    (bad : ∀ i, FirstBad (w i)) (moves : ∀ i, CutMove (w (i+1)) (w i)) :
    (∀ i, ∃ Q n, rawStep (w i) (leastIndex (moves i)) = some Q ∧
      ZeroPath n Q (w (i+1))) ∧
    (∀ B N : ℕ, ∃ i ≥ N, case (w i) = .limit ∧ B < leastIndex (moves i)+1) := by
  have ho (i : ℕ) : Opening (w (i+1)) (w i) (leastIndex (moves i)) :=
    Nat.find_spec (opening_exists (moves i))
  constructor
  · intro i
    obtain ⟨Q,run,pre⟩ := ho i
    obtain ⟨n,trace,_⟩ := opening_realizes_at_chosen_width h (bad i) (bad (i+1)) run pre
    exact ⟨Q,n,run,trace⟩
  · intro B N
    obtain ⟨i,hi,nomove⟩ := first_bad_unbounded_required_width h w bad (B+1) N (by omega)
    obtain ⟨Q,run,pre⟩ := ho i
    have nofit : ¬ (case (w i) = .limit → leastIndex (moves i)+1 ≤ B+1) :=
      fun fit => nomove ⟨_,Q,run,fit,pre,(bad (i+1)).valid.base_len⟩
    push Not at nofit
    exact ⟨i,hi,nofit.1,by have := nofit.2; omega⟩

end LogicUnity.CrossRepo.RawZeroPrefixRecovery

#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.trim_chart
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.trim_of_F
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.cut_realizes
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.opening_realizes_at_chosen_width
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.trim_of_separation
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.bad_spine_segmented
#print axioms LogicUnity.CrossRepo.RawZeroPrefixRecovery.bad_spine_least_segmented

