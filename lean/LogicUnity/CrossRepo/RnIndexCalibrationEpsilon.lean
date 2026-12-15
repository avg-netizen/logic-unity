import LogicUnity.CrossRepo.RnIndexCalibrationCore
import LogicUnity.CrossRepo.RnAnFamilyPlacement
import LogicUnity.CrossRepo.RnEncoderFamilies
import LogicUnity.CrossRepo.RnEpsilonLowerBound

/-!
# Index calibration: `ι(T₁) = ε₀`, the serial family, the `A n` family

Lane: I-1 / II-3 / component 8. Draft note:
`tracks/A-reflection-algebra/notes/drafts/I1-RN-INDEX-CALIBRATION-draft.md`.

`ι = valueIndex` (position in the complete original order-two image `S`).
Uses the general laws of `RnIndexCalibrationCore` and the pure-R₁ endpoint calculator.

* `hardWall_of_endpointClosed`: below `ε₀`, every endpoint-closed ordinal
  (`R1Calculator.EndpointClosed`) is a Wilken hard wall (row one agrees with pure R₁
  at targets `≤ P`, `agree_P`; the endpoint is the exact R₁ horizon, `endpoint_semantic`).
* `principalSum_mem`: every principal-sum output `principalSum e`, `e < ε₀`, is a value.
* `lt_epsilon_of_mem`: no value lies in `[ε₀, T₁)`, `T₁ = P = ε₀·(ω+1)`.
* **`valueIndex_P`: `ι(T₁) = ε₀`.** Lower bound: `e ↦ principalSum e` is strictly
  increasing from `ε₀` into the values below `T₁`. Upper bound: `ι w ≤ w < ε₀`.
* **`valueIndex_serial`: `ι(V(k,n)) = ε₀·k + n`** (`V(k,n) = Bw k + n`, `k ≥ 1`), hence
  **`encoder_extends_serial`**: the order-type continuous encoder (A-R1053) keeps every
  serial V value.
* **`valueIndex_an`: `ι(A 0) = ε₀`, `ι(A (n+1)) = ε₀·ω^(n+1)`** (block law at `val n`).
* **`answer_gt`: `ε₀·ω^ω < canonicalAnswer 2`**, and `ε₀·ω^ω ≤ ι(W(k,n))` for `k ≥ 2`.
-/

namespace LogicUnity.CrossRepo.RnIndexCalibration

open OriginalProblems.Patterns Ordinal Proofs.N61 R1Calculator
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnSerialCalibration
open scoped Ordinal

local notation "hRW" => RnWilken313.presents_rows

/-! ### 1. The serial values as members of the image -/

theorem serial_mem {k n : ℕ} (hpos : 0 < 3 * k + n) : RnCompositionalCode.value k n ∈ S :=
  ⟨RnCompositionalCode.serialCode k n, RnCompositionalCode.serialCode_pattern hpos, rfl⟩

theorem Bw_eq_mul : ∀ k : ℕ, Bw k = P * (k : Ord)
  | 0 => by simp [Bw]
  | k + 1 => by rw [Bw_succ, Bw_eq_mul k, Nat.cast_succ, mul_add_one]

theorem P_mem : P ∈ S := by
  have h := RnSerialCalibration.value_eq hRW (show 0 < 1 by decide) 0
  have hP : RnCompositionalCode.value 1 0 = P := by
    rw [h, Bw_eq_mul]; simp
  exact hP ▸ serial_mem (by decide)

theorem one_mem : (1 : Ord) ∈ S := by
  have h := RnSerialCalibration.value_eq hRW (show 0 < 1 by decide) 1
  have hP : RnCompositionalCode.value 1 1 = P + 1 := by
    rw [h, Bw_eq_mul]; simp
  exact sub_mem P_mem (hP ▸ serial_mem (by decide))

theorem eps_lt_P : (ε₀ : Ord) < P := e_lt_w.trans w_lt_P

theorem lt_coreBound_of_lt_P {x : Ord} (hx : x < P) : x < Alexander313.Carlson.coreBound :=
  hx.trans (mem_iff.1 P_mem).1

/-! ### 2. Hard walls below ε₀ -/

/-- **Endpoint-closed ordinals below ε₀ are hard walls.** -/
theorem hardWall_of_endpointClosed {c : Ord} (hc : c < ε₀) (hcl : EndpointClosed c) :
    HardWall RnWilken313.rows c := by
  intro u hu y hy h1
  have hc1 : c + 1 ≤ P := (Order.add_one_le_of_lt hc).trans eps_lt_P.le
  have h1' : RnWilken313.rows 1 u (c + 1) :=
    RnAnFamily.rows1_between hRW (hu.trans le_self_add) (Order.add_one_le_of_lt hy) h1
  have hpure : PureR1.R1 u (c + 1) := (agree_P hRW hc1).1 h1'
  obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon (hu.trans_lt hc)
  subst ha
  have hend := ((PureR1.endpoint_semantic a (c + 1)).1 hpure).2
  have hle := hcl a.val a.property hu
  exact (not_lt.2 (hend.trans hle)) (lt_add_one c)

theorem principalSum_lt_epsilon (e : NONote) : (principalSum e.val).repr < ε₀ :=
  RnLowChains.note_repr_lt_epsilon (principalSum e.val)

/-- Every principal-sum output below ε₀ is an attained value. -/
theorem principalSum_mem (e : NONote) : (principalSum e.val).repr ∈ S := by
  have hlt := principalSum_lt_epsilon e
  exact mem_iff.2 ⟨lt_coreBound_of_lt_P (hlt.trans eps_lt_P),
    hardWall_of_endpointClosed hlt (principalSum_endpointClosed e.property)⟩

/-- **Gap.** No value lies in `[ε₀, T₁)`. -/
theorem lt_epsilon_of_mem {w : Ord} (hw : w ∈ S) (hwP : w < P) : w < ε₀ := by
  by_contra hge
  push Not at hge
  have hreach : RnWilken313.rows 1 ε₀ (w + 1) :=
    (agree_P hRW (Order.add_one_le_of_lt hwP)).2
      (RnFirstPairWitness.epsilon_reaches (hge.trans le_self_add))
  exact hardWall_of_mem hw ε₀ hge (w + 1) (lt_add_one w) hreach

/-! ### 3. `ι(T₁) = ε₀` -/

/-- `T₁ = P = ε₀·(ω+1)` as a member of the image. -/
noncomputable def Pv : canonicalRange 2 := ⟨P, P_mem⟩

/-- A normal note for each ordinal below ε₀. -/
noncomputable def note (α : Ord) (h : α < ε₀) : NONote :=
  Classical.choose (RnEpsilonLowerBound.exists_note_of_lt_epsilon h)

theorem note_repr (α : Ord) (h : α < ε₀) : (note α h).repr = α :=
  Classical.choose_spec (RnEpsilonLowerBound.exists_note_of_lt_epsilon h)

/-- The principal-sum enumeration of hard walls below ε₀. -/
noncomputable def psv (α : Ord) : canonicalRange 2 :=
  if h : α < ε₀ then ⟨(principalSum (note α h).val).repr, principalSum_mem _⟩ else Pv

theorem psv_lt_P (α : Ord) (h : α < ε₀) : psv α < Pv := by
  rw [psv, dif_pos h]
  exact (principalSum_lt_epsilon _).trans eps_lt_P

theorem psv_strictMono {α β : Ord} (hαβ : α < β) (hβ : β < ε₀) : psv α < psv β := by
  have hα : α < ε₀ := hαβ.trans hβ
  rw [psv, psv, dif_pos hα, dif_pos hβ]
  show (principalSum (note α hα).val).repr < (principalSum (note β hβ).val).repr
  apply principalSum_strictMono_repr (note α hα).property (note β hβ).property
  change (note α hα).repr < (note β hβ).repr
  rw [note_repr, note_repr]; exact hαβ

/-- **`ι(T₁) = ε₀`.** -/
theorem valueIndex_P : valueIndex Pv = ε₀ := by
  apply le_antisymm
  · apply valueIndex_le_of
    intro w hw
    exact (valueIndex_le_val w).trans_lt (lt_epsilon_of_mem w.property hw)
  · exact valueIndex_ge_of_strictMono Pv ε₀ psv (fun α β h hβ => psv_strictMono h hβ)
      (fun α hα => psv_lt_P α hα)

/-! ### 4. The serial family `V(k,n)` -/

theorem valueIndex_Bw (k : ℕ) (c : canonicalRange 2) (hc : c.val = Bw k) :
    valueIndex c = ε₀ * (k : Ord) := by
  rw [valueIndex_mul_nat Pv k c (by rw [hc, Bw_eq_mul]; rfl), valueIndex_P]

/-- **`ι(V(k,n)) = ε₀·k + n`** for `k ≥ 1`. -/
theorem valueIndex_serial {k : ℕ} (hk : 0 < k) (n : ℕ) (c : canonicalRange 2)
    (hc : c.val = RnCompositionalCode.value k n) :
    valueIndex c = ε₀ * (k : Ord) + (n : Ord) := by
  have hv := RnSerialCalibration.value_eq hRW hk n
  let b : canonicalRange 2 := ⟨Bw k, by rw [Bw_eq_mul]; exact mul_mem P_mem k⟩
  let m : canonicalRange 2 := ⟨(n : Ord), nat_mem one_mem n⟩
  rw [valueIndex_add b m c (by rw [hc, hv]), valueIndex_Bw k b rfl,
    valueIndex_nat one_mem n m rfl]

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- The serial keys sit at their rank positions. -/
theorem serial_index_eq_rank (k n : ℕ) :
    valueIndex (RnEncoderFamilies.familyValue (.serial k n)) = rank (.serial k n) := by
  rw [valueIndex_serial (k := k + 1) (by omega) n _ rfl]
  rfl

open LogicUnity.CrossRepo.RnSharedRootBoundary in
/-- **The order-type continuous encoder keeps every serial V value** (A-R1053's
`encoder_extends_iff` at every serial key). -/
theorem encoder_extends_serial (k n : ℕ) :
    ∃ h : LogicUnity.TrackA.U.t (source (.serial k n)) < canonicalAnswer 2,
      RnEncoderUnitForest.encoder 2 (source (.serial k n)) h =
        RnEncoderFamilies.familyValue (.serial k n) := by
  have h : LogicUnity.TrackA.U.t (source (.serial k n)) < canonicalAnswer 2 := by
    rw [source_value, ← serial_index_eq_rank]; exact valueIndex_lt_answer _
  exact ⟨h, (RnEncoderFamilies.encoder_extends_iff _ h).2 (serial_index_eq_rank k n)⟩

/-! ### 5. The `A n` family -/

theorem an_eq (n : ℕ) : RnAnFamily.val n = canonicalValue 2 (RnAnFamily.anCode n) :=
  orderTwo_value_eq_any hRW (RnAnFamily.anCode_pattern n) (RnAnFamily.an_valueIs hRW n)

/-- `A n` as a member of the image. -/
noncomputable def An (n : ℕ) : canonicalRange 2 :=
  ⟨RnAnFamily.val n, ⟨RnAnFamily.anCode n, RnAnFamily.anCode_pattern n, (an_eq n).symm⟩⟩

/-- No value lies in `[W n, A n)`: the root `W n` reaches across it in row one. -/
theorem lt_W_of_mem_lt_val (n : ℕ) {w : Ord} (hw : w ∈ S) (hlt : w < RnAnFamily.val n) :
    w < RnAnFamily.W n := by
  by_contra hge
  push Not at hge
  have L := RnAnFamily.level hRW n
  have hsum : RnAnFamily.W n + (w - RnAnFamily.W n) = w := Ordinal.add_sub_cancel_of_le hge
  have hd : w - RnAnFamily.W n < RnAnFamily.D n := by
    apply (add_lt_add_iff_left (RnAnFamily.W n)).1
    rw [hsum]; exact hlt
  have hreach := L.reach (w - RnAnFamily.W n + 1) (Order.add_one_le_of_lt hd)
  rw [← add_assoc, hsum] at hreach
  exact hardWall_of_mem hw _ hge (w + 1) (lt_add_one w) hreach

/-- **Block step:** `ι(A (n+1)) = ι(A n)·ω`. -/
theorem valueIndex_An_succ (n : ℕ) : valueIndex (An (n + 1)) = valueIndex (An n) * ω := by
  apply valueIndex_block (An n) (An (n + 1)) (RnAnFamily.val_pos n)
  · intro k
    exact (RnAnFamily.mul_nat_lt_mul_omega (RnAnFamily.val_pos n) k).trans_le
      (RnAnFamily.W_le_val (n + 1))
  · intro w hw
    exact lt_W_of_mem_lt_val (n + 1) w.property hw

theorem An_zero_eq : An 0 = Pv := by
  apply Subtype.ext
  change RnAnFamily.val 0 = P
  rw [RnAnFamily.val_zero, P_eq]

/-- **`ι(A n) = ε₀·ω^n`** (`ι(A 0) = ι(T₁) = ε₀`). -/
theorem valueIndex_An : ∀ n : ℕ, valueIndex (An n) = ε₀ * ω ^ n
  | 0 => by rw [An_zero_eq, valueIndex_P, pow_zero, mul_one]
  | n + 1 => by rw [valueIndex_An_succ, valueIndex_An n, pow_succ, mul_assoc]

/-! ### 6. Lower bounds -/

/-- Shared-root values `W(k,n)` for `k ≥ 2` as members of the image. -/
noncomputable def Wv (k n : ℕ) : canonicalRange 2 :=
  ⟨RnSharedRootCode.value k n, ⟨RnSharedRootCode.sharedCode k n,
    RnSharedRootCode.sharedCode_pattern k n, rfl⟩⟩

/-- **`ε₀·ω^ω ≤ ι(W(k,n))`** for every `k ≥ 2`. -/
theorem valueIndex_W_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (ε₀ : Ord) * ω ^ ω ≤ valueIndex (Wv k n) := by
  apply le_of_forall_lt
  intro γ hγ
  obtain ⟨m, hm⟩ := (lt_isLUB_iff RnAnFamily.val_isLUB).1 hγ
  obtain ⟨j, rfl⟩ := hm.1
  have h1 : γ < ε₀ * ω ^ (j + 2) := by
    have := hm.2.trans (RnAnFamily.val_lt_W_succ j)
    rwa [RnAnFamily.W_succ_eq] at this
  rw [← valueIndex_An (j + 2)] at h1
  exact h1.trans ((valueIndex_lt_iff _ _).2
    ((RnAnFamily.val_lt_sup (j + 2)).trans (RnAnFamily.sup_lt_shared hRW hk n)))

/-- **`ε₀·ω^ω < canonicalAnswer 2`** (previously `ω^(ω+1) ≤ canonicalAnswer 2`). -/
theorem answer_gt : (ε₀ : Ord) * ω ^ ω < canonicalAnswer 2 :=
  (valueIndex_W_ge (le_refl 2) 0).trans_lt (valueIndex_lt_answer _)

/-- Every rank below `ε₀·ω^ω` is encodable (A-R1053 `encoder` domain). -/
theorem eps_omega_pow_omega_le_answer : (ε₀ : Ord) * ω ^ ω ≤ canonicalAnswer 2 :=
  answer_gt.le

/-! ### 7. Calculator checks below ε₀ (`decide`, closed instances only) -/

/-- `principalSum ω = ω + 1`: the hard wall `ω+1` is the principal-sum image of `ω`. -/
example : principalSum (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero) =
    ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero) := by
  decide

/-- `ω ≤₁ ω+1` but not `ω ≤₁ ω+2`: `ω+1` is a hard wall, `ω` is not. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by decide

example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero),
      by decide⟩ = false := by decide

/-- `principalSum (ω·2) = ω·2 + 1` (the next hard wall after the `ω+k`). -/
example : principalSum (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 2 ONote.zero) =
    ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 2 (ONote.oadd ONote.zero 1 ONote.zero) := by
  decide

end LogicUnity.CrossRepo.RnIndexCalibration

#print axioms LogicUnity.CrossRepo.RnIndexCalibration.hardWall_of_endpointClosed
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.lt_epsilon_of_mem
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_P
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_serial
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.encoder_extends_serial
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_An
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_W_ge
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.answer_gt
