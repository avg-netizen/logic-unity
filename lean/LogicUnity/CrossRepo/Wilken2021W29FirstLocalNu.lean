import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

namespace LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand (nu_band_top mu_band)
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness

noncomputable section
abbrev O := Ordinal.{0}
private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

/-- Definitions 3.43/3.44: hold the last base and the initial ordinal separate. -/
def nuFinite (a v : O) (κ dp : O → O) : ℕ → O
  | 0 => v
  | n+1 => nuFinite a v κ dp n + κ (rhoOp (baseΩ a) (n : O)) +
      dp (rhoOp (baseΩ a) (n : O)) + (chiDual (baseΩ a) (n : O) : O) * v

private theorem logend_nat (n : ℕ) : logend (n : O)=0 := by
  cases n with
  | zero => simp [logend]
  | succ k => rw [Nat.cast_succ, logend_add_one]

theorem nuFinite_step {a v : O} {κ dp : O → O} (ha : ω≤a) (k0 : κ 0=0) (d0 : dp 0=0) (n : ℕ) :
    nuFinite a v κ dp (n+1)=nuFinite a v κ dp n+v := by
  have c : chiDual (baseΩ a) (n : O)=1 :=
    chiDual_of_lt (by rw [baseΩ_zero]; exact (natCast_lt_omega0 n).trans_le ha)
  rw [nuFinite, rhoOp_of_logend_eq_zero (logend_nat n), k0, d0, c]
  simp

theorem nuFinite_eq {a v : O} {κ dp : O → O} (ha : ω≤a) (k0 : κ 0=0) (d0 : dp 0=0) (n : ℕ) :
    nuFinite a v κ dp n=v*((n+1:ℕ) : O) := by
  induction n with
  | zero => simp [nuFinite]
  | succ n ih =>
    rw [nuFinite_step ha k0 d0, ih]
    exact (mul_add_one _ _).symm.trans (by simp only [Nat.cast_add,Nat.cast_one])

private def finiteIndex (b : O) : ℕ :=
  if h : b<ω then Classical.choose (lt_omega0.1 h) else 0

private theorem finiteIndex_cast (n : ℕ) : finiteIndex (n : O)=n := by
  unfold finiteIndex
  rw [dif_pos (natCast_lt_omega0 n)]
  exact (Nat.cast_inj (R := O)).1 (Classical.choose_spec (lt_omega0.1 (natCast_lt_omega0 n))).symm

/-- Full first ν domain: finite indices use the printed successor clause,
and the only positive principal limit is handled by the repaired evaluator.
Values outside this domain are not part of the theorem. -/
def firstLocalNu (r : List O) (a : O) (κ dp : O → O) (b : O) : O :=
  if b<ω then nuFinite a (ev r) κ dp (finiteIndex b) else nuPrincipal r b

theorem firstLocalNu_nat (r : List O) (a : O) (κ dp : O → O) (n : ℕ) :
    firstLocalNu r a κ dp (n : O)=nuFinite a (ev r) κ dp n := by
  rw [firstLocalNu, if_pos (natCast_lt_omega0 n),finiteIndex_cast]

theorem firstLocalNu_omega (r : List O) (a : O) (κ dp : O → O) :
    firstLocalNu r a κ dp ω=nuPrincipal r ω := if_neg (lt_irrefl _)

theorem firstLocalNu_zero (r : List O) (a : O) (κ dp : O → O) :
    firstLocalNu r a κ dp 0=ev r := by
  simpa [nuFinite] using firstLocalNu_nat r a κ dp 0

theorem firstLocalNu_succ (r : List O) (a : O) (κ dp : O → O) {b : O} (h : b<ω) :
    firstLocalNu r a κ dp (b+1)=firstLocalNu r a κ dp b + κ (rhoOp (baseΩ a) b) +
      dp (rhoOp (baseΩ a) b) + (chiDual (baseΩ a) b : O) * ev r := by
  obtain ⟨n,rfl⟩ := lt_omega0.1 h
  rw [←Nat.cast_succ,firstLocalNu_nat,firstLocalNu_nat,nuFinite]

/-- No decomposable positive ANF limit occurs in the first μ-domain.
Both parts of a nontrivial ANF split are strictly smaller than the sum. -/
theorem no_decomposed_limit {b g d : O} (h : b≤ω) (lim : IsSuccLimit b)
    (glt : g<b) (dlt : d<b) : g+d≠b := by
  have bw : b=ω := le_antisymm h (omega0_le_of_isSuccLimit lim)
  subst b
  exact (isPrincipal_add_omega0 glt dlt).ne

theorem firstLocalNu_unique (r : List O) (a : O) (κ dp f : O → O)
    (base : f 0=ev r)
    (step : ∀ b< (ω : O), f (b+1)=f b + κ (rhoOp (baseΩ a) b) +
      dp (rhoOp (baseΩ a) b) + (chiDual (baseΩ a) b : O) * ev r)
    (top : f ω=nuPrincipal r ω) {b : O} (hb : b≤ω) :
    f b=firstLocalNu r a κ dp b := by
  have fin : ∀ n : ℕ, f (n : O)=firstLocalNu r a κ dp (n : O) := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero,firstLocalNu_zero] using base
    | succ n ih =>
      rw [Nat.cast_succ, step _ (natCast_lt_omega0 n), firstLocalNu_succ _ _ _ _ (natCast_lt_omega0 n), ih]
  rcases hb.eq_or_lt with rfl | lt
  · rw [top,firstLocalNu_omega]
  · obtain ⟨n,rfl⟩ := lt_omega0.1 lt
    exact fin n

private theorem ev_eps (η : O) (hη : η≤ω) : ev [ε_ η]=ε_ η := by
  have z := LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf η hη
  have seg := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  have t : tsExt (ε_ η : O)=[ε_ η] := by
    simpa [segPrefix,upsilon_zero,LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.ts_base_band η hη]
      using tsExt_eq_base seg (.inl rfl)
  have e : IsEps (ε_ η : O) := omega0_opow_epsilon η
  exact t ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _
    (epsP₁₉ e)

/-- The complete first-band local ν, independent of the as-yet unimported positive κ/dp values. -/
def epsNu (η : O) (b : O) := firstLocalNu [ε_ η] (ε_ η) (fun _ => 0) (fun _ => 0) b

theorem epsNu_nat (η : O) (hη : η≤ω) (n : ℕ) : epsNu η (n : O) = ε_ η * ((n+1:ℕ) : O) := by
  rw [epsNu,firstLocalNu_nat,nuFinite_eq (omega0_lt_epsilon η).le rfl rfl,ev_eps η hη]

theorem epsNu_omega (η : O) (hη : η≤ω) : epsNu η ω=ε_ η*ω := by
  rw [epsNu,firstLocalNu_omega,nu_band_top η hη]

/-- Strictly increasing and continuous on the entire first μ-domain, not just principal indices. -/
theorem epsNu_eq (η : O) (hη : η≤ω) {b : O} (hb : b≤ω) :
    epsNu η b = ε_ η * (1+b) := by
  rcases hb.eq_or_lt with rfl | lt
  · rw [epsNu_omega η hη, one_add_of_omega0_le le_rfl]
  · obtain ⟨n,rfl⟩ := lt_omega0.1 lt
    rw [epsNu_nat η hη, Nat.cast_succ]
    congr 1
    exact_mod_cast Nat.add_comm n 1

theorem epsNu_strict (η : O) (hη : η≤ω) {b c : O} (bc : b<c) (cw : c≤ω) :
    epsNu η b<epsNu η c := by
  rw [epsNu_eq η hη (bc.le.trans cw),epsNu_eq η hη cw]
  exact (mul_lt_mul_iff_right₀ (epsilon_pos η)).2 ((add_lt_add_iff_left _).2 bc)

theorem epsNu_main_line {rows : Rows} (hR : presents (· ≤ 2) false rows) {x : O}
    (hx : x≤epsNu ω ω) :
    rows 1 x (epsNu ω ω) ↔ ∃ b≤(ω : O), x=epsNu ω b := by
  have D := blockData_eps_omega hR
  have et := epsNu_omega ω le_rfl
  rw [et] at hx ⊢
  constructor
  · intro reach
    rcases hx.eq_or_lt with rfl | lt
    · exact ⟨ω,le_rfl,et.symm⟩
    · obtain ⟨j,hj,ej⟩ := D.reacher_eq hR lt le_rfl (D.hYmul_omega x lt) lt reach
      obtain ⟨n,rfl⟩ : ∃ n, j=n+1 := ⟨j-1,by omega⟩
      exact ⟨n,(natCast_lt_omega0 n).le,ej.trans (epsNu_nat ω le_rfl n).symm⟩
  · rintro ⟨b,hb,rfl⟩
    rcases hb.eq_or_lt with rfl | lt
    · rw [et]; exact LogicUnity.CrossRepo.RnSerialCalibration.rows_refl hR one_pos (by decide) _
    · obtain ⟨n,rfl⟩ := lt_omega0.1 lt
      rw [epsNu_nat ω le_rfl n]
      exact D.chain_omega hR (show 1≤n+1 by omega)


/-- The nontrivial continuity equation on [0,ω]. -/
theorem epsNu_iSup (η : O) (hη : η≤ω) :
    (⨆ n : ℕ, epsNu η (n : O))=epsNu η ω := by
  rw [epsNu_omega η hη]
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (le_of_forall_lt fun x hx => ?_)
  · rw [epsNu_nat η hη]
    exact (mul_nat_lt_omega (epsilon_pos η) (n+1)).le
  · obtain ⟨k, _, hk⟩ := exists_nat_gt (epsilon_pos η) hx
    have m : ε_ η * (k : O) ≤ ε_ η * ((k+1:ℕ) : O) :=
      mul_le_mul_right (by exact_mod_cast Nat.le_succ k) _
    exact (hk.trans_le m).trans_le (by rw [←epsNu_nat η hη]; exact Ordinal.le_iSup _ k)

section Numeric
open R1Calculator
private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
theorem r1calc_zero_end : endpoint nZero.val = nZero.val := by decide
theorem r1calc_zero_one : intervalCheck nZero nOne = false := by decide
end Numeric

end
end LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu

#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.nuFinite_step
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.nuFinite_eq
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu_zero
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu_succ
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu_omega
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.no_decomposed_limit
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.firstLocalNu_unique
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.epsNu_eq
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.epsNu_strict
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.epsNu_iSup
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.epsNu_main_line
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.r1calc_zero_end
#print axioms LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu.r1calc_zero_one
