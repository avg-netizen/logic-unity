-- Origin: logic-unity, module LogicUnity.CrossRepo.RnIndexCalibrationEpsilon; 69 of 273 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnIndexCalibrationCore
import LogicUnity.CrossRepo.RnSerialCalibration

/-! # RnIndexCalibrationEpsilon

16 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnIndexCalibration:
`P_mem`, `eps_lt_P`, `Pv`, `valueIndex_P`.
-/

namespace LogicUnity.CrossRepo.RnIndexCalibration

open OriginalProblems.Patterns Ordinal Proofs.N61 R1Calculator

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnSerialCalibration

open scoped Ordinal

local notation "hRW" => RnWilken313.presents_rows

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

end LogicUnity.CrossRepo.RnIndexCalibration
