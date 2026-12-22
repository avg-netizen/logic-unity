import LogicUnity.CrossRepo.PointerCoverNormalIso

/-!
# Distinguishing a code's ordinal position from the rank of its tape
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}

noncomputable abbrev E : K → K := fun x => ε_ x

noncomputable def size : K := Ordinal.type (before (B := epsStep 5))

noncomputable def idx (A : QiCode) : K := Ordinal.typein before A

noncomputable def raw (A : QiCode) : K := value E A

theorem idx_lt (A : QiCode) : idx A < size := Ordinal.typein_lt_type _ _

theorem exists_at (l : x < size) : ∃ A : QiCode, idx A = x :=
  Ordinal.typein_surj before l

theorem idx_iff : idx A < idx B ↔ raw A < raw B :=
  (Ordinal.typein_lt_typein _).trans (before_iff epsilon_jump _ _)

theorem idx_le : idx A ≤ idx B ↔ raw A ≤ raw B := le_iff_le_iff_lt_iff_lt.mpr idx_iff

theorem idx_inj : Function.Injective idx := Ordinal.typein_injective _

theorem idx_upper {r : QiCode → K}
    (v : ∀ A B, raw A < raw B → r A < r B) (A : QiCode) : idx A ≤ r A := by
  suffices l : ∀ x : K, ∀ B : QiCode, idx B = x → x ≤ r B from l _ _ rfl
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro B u
    subst x
    apply le_of_forall_lt
    intro y m
    obtain ⟨C,e⟩ := exists_at (m.trans (idx_lt _))
    exact (ih y m C e).trans_lt (v _ _ (idx_iff.mp (e.trans_lt m)))

theorem size_upper {r : QiCode → K}
    (v : ∀ A B, raw A < raw B → r A < r B) (l : ∀ A, r A < x) : size ≤ x := by
  apply le_of_forall_lt
  intro y m
  obtain ⟨C,rfl⟩ := exists_at m
  exact (idx_upper v _).trans_lt (l _)

theorem is_raw (A : QiCode) : HasRankRaw A.val (raw A) := (represents epsilon_jump A).2

def desc (A : QiCode) := form (unpack A)

theorem desc_eq (A : QiCode) : (desc A).val E = raw A := (form_data epsilon_jump _).2.2

theorem desc_clean (A : QiCode) : Clean E (desc A) := (form_data epsilon_jump _).1

theorem desc_print (A : QiCode) : Printable 0 (desc A) :=
  form_printable (unpack_data epsilon_jump A).1

theorem raw_min (A : QiCode) : coreBound ≤ raw A := by
  rw [← desc_eq]
  exact Expr.val_ge_coreBound epsilon_jump _

theorem raw_eps (A : QiCode) : (ω:K) ^ raw A = raw A := by
  rw [← desc_eq]
  exact Expr.val_eps epsilon_jump _

theorem raw_add (v : x < raw A) (w : y < raw A) : x+y < raw A := by
  rw [← desc_eq] at v w ⊢
  exact Expr.val_add_principal epsilon_jump _ v w

def firstCode : QiCode := ⟨emitTape (epsStep 5) .seed,standard_emit epsilon_jump (p := .seed) True.intro⟩

theorem raw_first : raw firstCode = coreBound := value_pack epsilon_jump (p := .seed) True.intro

theorem first_le (A : QiCode) : raw firstCode ≤ raw A := raw_first.trans_le (raw_min A)

theorem idx_first : idx firstCode = 0 := by
  apply le_antisymm _ zero_le
  apply le_of_forall_lt
  intro x v
  obtain ⟨B,rfl⟩ := exists_at (v.trans (idx_lt _))
  exact ((idx_le.mpr (first_le B)).not_gt v).elim

#print axioms idx_iff
#print axioms idx_upper
#print axioms size_upper
#print axioms desc_eq
#print axioms idx_first

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
