import LogicUnity.CrossRepo.StepwiseCarlsonReach

/-! The executable core order and its order embedding into a
source interpretation. The linear order dictionaries perform
no ordinal comparison at runtime. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open Ordinal

@[simp] theorem Code.cmp_self (x : Code) : x.cmp x=.eq := by
  induction x with
  | zero => rw [Code.cmp]
  | cons i a r ah rh => simp [Code.cmp,ah,rh]

theorem Code.eq_of_cmp_eq (x y : Code) (h : x.cmp y=.eq) : x=y := by
  cases x with
  | zero => cases y <;> simp [Code.cmp] at h ⊢
  | cons i a r =>
    cases y with
    | zero => simp [Code.cmp] at h
    | cons j b s =>
      rw [Code.cmp] at h
      split at h
      · contradiction
      · contradiction
      · rename_i ij
        obtain rfl := Nat.compare_eq_eq.mp ij
        dsimp only at h
        split at h
        · rename_i ab
          rw [Code.eq_of_cmp_eq a b ab,Code.eq_of_cmp_eq r s h]
        · split at h <;> contradiction
termination_by x.bulk+y.bulk
decreasing_by all_goals subst_vars; simp only [Code.bulk]; omega

theorem Code.cmp_eq_iff (x y : Code) : x.cmp y=.eq ↔ x=y :=
  ⟨Code.eq_of_cmp_eq x y,fun q=>q ▸ x.cmp_self⟩

abbrev Core := {x : Code // x.core=true}

theorem Core.good (M : Presentation) (x : Core) : x.val.Good M.toPrimitive := by
  exact (Code.valid_iff_good M _).mp (((Bool.and_eq_true _ _).mp x.2).1)

theorem Core.banded (M : Presentation) (x : Core) : x.val.eval M.toPrimitive < M.omega 1 :=
  (Code.belowBand_sound (x.good M) _).mp (((Bool.and_eq_true _ _).mp x.2).2)

def Core.zero : Core := ⟨.zero,rfl⟩

def Core.scan (n : ℕ) : Core :=
  let x := Code.decode n
  if h : x.core=true then ⟨x,h⟩ else Core.zero

theorem Core.scan_encode (x : Core) : Core.scan x.val.encode=x := by
  simp [Core.scan,Code.decode_encode,x.2]

noncomputable def Core.value (M : Presentation) (x : Core) : O := x.val.eval M.toPrimitive

theorem Core.compare_lt (M : Presentation) (x y : Core) :
    x.val.cmp y.val=.lt ↔ x.value M < y.value M :=
  (cmp_sound M _ _ (x.good M) (y.good M)).1

theorem Core.compare_eq (M : Presentation) (x y : Core) :
    x.val.cmp y.val=.eq ↔ x.value M=y.value M :=
  (cmp_sound M _ _ (x.good M) (y.good M)).2

theorem Core.value_injective (M : Presentation) : Function.Injective (Core.value M) :=
  fun _ _ h=>Subtype.ext (Code.eq_of_cmp_eq _ _ ((Core.compare_eq M _ _).mpr h))

theorem Core.compare_le (M : Presentation) (x y : Core) :
    x.val.cmp y.val ≠ .gt ↔ x.value M ≤ y.value M := by
  rw [le_iff_lt_or_eq,←Core.compare_lt M,←Core.compare_eq M]
  cases x.val.cmp y.val <;> decide

@[reducible] def Core.order (M : Presentation) : LinearOrder Core where
  le x y := x.val.cmp y.val ≠ .gt
  lt x y := x.val.cmp y.val = .lt
  le_refl x := (Core.compare_le M x x).mpr le_rfl
  le_trans x y z h k :=
    (Core.compare_le M x z).mpr (((Core.compare_le M x y).mp h).trans ((Core.compare_le M y z).mp k))
  le_antisymm x y h k :=
    Core.value_injective M (le_antisymm ((Core.compare_le M x y).mp h) ((Core.compare_le M y x).mp k))
  le_total x y := (le_total (x.value M) (y.value M)).imp
    (Core.compare_le M x y).mpr (Core.compare_le M y x).mpr
  lt_iff_le_not_ge x y := by
    rw [Core.compare_lt M,Core.compare_le M,Core.compare_le M,lt_iff_le_not_ge]
  toDecidableLE x y := inferInstanceAs (Decidable (x.val.cmp y.val ≠ .gt))
  toDecidableLT x y := inferInstanceAs (Decidable (x.val.cmp y.val = .lt))
  toDecidableEq := inferInstance

noncomputable def Core.valueEmbedding (M : Presentation) :
    @OrderEmbedding Core O (Core.order M).toLE inferInstance where
  toFun := Core.value M
  inj' := Core.value_injective M
  map_rel_iff' := (Core.compare_le M _ _).symm

theorem Core.zero_iff (M : Presentation) (x : Core) :
    x.val=.zero ↔ x.value M=0 :=
  ⟨fun h=>by simp [Core.value,h,Code.eval],fun h=>congrArg Subtype.val
    (Core.value_injective M (a₂:=Core.zero) h)⟩

theorem Core.add_iff (M : Presentation) (x y z : Core) :
    x.val.plus y.val=z.val ↔ x.value M+y.value M=z.value M := by
  have p := Code.plus_kernel M (x.good M) (y.good M)
  constructor
  · intro eq
    simp only [Core.value,←p.2.1,eq]
  · intro eq
    apply Code.eq_of_cmp_eq
    apply (cmp_sound M _ _ p.1 (z.good M)).2.mpr
    exact p.2.1.trans eq

#print axioms Core.order
#print axioms Core.valueEmbedding
#print axioms Core.add_iff
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
