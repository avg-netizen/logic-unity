import LogicUnity.CrossRepo.StepwiseCollapsingSemantics
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Nat.Pairing

/-! Arithmetic and exhaustive natural-number input
for the uniform collapsing syntax. The core test
checks normal form and membership in the countable
band, not an ad hoc bound on collapsing indices. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open Ordinal
open scoped Ordinal
variable {A : Primitive} {M : Presentation} {x y : Code}

theorem Code.belowBand_sound (u : x.Good A) (i : ℕ) :
    x.belowBand i=true ↔ x.eval A < A.omega i := by
  cases x with
  | zero => simp [Code.belowBand,Code.eval,A.pos]
  | cons j a r =>
    rw [Code.belowBand,decide_eq_true_eq]
    constructor
    · intro hi
      have ji : j + 1 ≤ i := by omega
      have hd := (A.bands u.2.2.1).2.trans_le (A.increasing.monotone ji)
      exact Code.eval_lt_principal u hd (A.omega_principal i)
    · intro small
      by_contra! bad
      have lower := (A.increasing.monotone bad).trans (A.bands u.2.2.1).1
      exact small.not_ge (lower.trans (Code.head_le _))

private theorem Code.tailOK (M : Presentation) {i : ℕ} {a r : Code}
    (aok : a.Good M.toPrimitive) (rok : r.Good M.toPrimitive)
    (argLt : a.eval M.toPrimitive < M.omega (i+2)) :
    (match r with
      | .zero => true
      | .cons j b _ => (Code.theta i a).cmp (Code.theta j b) != .lt)=true ↔
    r.headValue M.toPrimitive≤M.theta i (a.eval M.toPrimitive) := by
  cases r with
  | zero => simp [Code.headValue]
  | cons j b s =>
    have hag : (Code.theta i a).Good M.toPrimitive := ⟨aok,trivial,argLt,zero_le⟩
    have cmp := (cmp_sound M _ _ hag rok.head).1
    simpa [Code.theta,Code.headValue,Code.eval,not_lt] using not_congr cmp

theorem Code.valid_iff_good (M : Presentation) (x : Code) :
    x.valid=true ↔ x.Good M.toPrimitive := by
  induction x with
  | zero => simp [Code.valid,Code.Good]
  | cons i a r ai ri =>
    simp only [Code.valid, Bool.and_eq_true,ai,ri]
    constructor
    · rintro ⟨⟨⟨av,rv⟩,band⟩,last⟩
      have da := (Code.belowBand_sound av _).mp band
      exact ⟨av,rv,da,(Code.tailOK M av rv da).mp (by cases r <;> exact last)⟩
    · rintro ⟨av,rv,da,last⟩
      exact ⟨⟨⟨av,rv⟩,(Code.belowBand_sound av _).mpr da⟩,by
        have h := (Code.tailOK M av rv da).mpr last
        cases r <;> exact h⟩

theorem Code.plus_kernel (M : Presentation) (u : x.Good M.toPrimitive) (v : y.Good M.toPrimitive) :
    (x.plus y).Good M.toPrimitive ∧ (x.plus y).eval M.toPrimitive=x.eval M.toPrimitive+y.eval M.toPrimitive ∧
      (x.plus y).headValue M.toPrimitive=max (x.headValue M.toPrimitive) (y.headValue M.toPrimitive) := by
  let A := M.toPrimitive
  induction x with
  | zero => simpa [Code.plus,Code.eval,Code.headValue] using v
  | cons i a r _ ih =>
    cases y with
    | zero => simpa [Code.plus,Code.eval,Code.headValue] using u
    | cons j b s =>
      have hc := (cmp_sound M _ _ u.head v.head).1
      have eq : (Code.theta i a).cmp (Code.theta j b)=.lt ↔ A.theta i (a.eval A)<A.theta j (b.eval A) :=
        by simpa only [Code.theta,Code.eval,add_zero] using hc
      rw [Code.plus]
      split
      · rename_i shift
        have lt := eq.mp shift
        have p := A.principal v.2.2.1
        have absorb : (.cons i a r : Code).eval A+A.theta j (b.eval A)=A.theta j (b.eval A) :=
          p.add_eq_right (Code.eval_lt_principal u lt p)
        exact ⟨v,by
          change A.theta j (b.eval A)+s.eval A=(.cons i a r : Code).eval A+(A.theta j (b.eval A)+s.eval A)
          rw [←add_assoc,absorb],by change _=max (A.theta i (a.eval A)) (A.theta j (b.eval A));rw [max_eq_right lt.le];rfl⟩
      · rename_i keep
        have le : A.theta j (b.eval A)≤A.theta i (a.eval A) := le_of_not_gt (fun g=>keep (eq.mpr g))
        obtain ⟨ok,out,hd⟩ := ih u.2.1
        have cap : (r.plus (.cons j b s)).headValue A≤A.theta i (a.eval A) :=
          hd.trans_le (max_le u.2.2.2 le)
        exact ⟨⟨u.1,ok,u.2.2.1,cap⟩,by
          change A.theta i (a.eval A)+(r.plus (.cons j b s)).eval A=
            (A.theta i (a.eval A)+r.eval A)+(.cons j b s : Code).eval A
          rw [out,add_assoc],by change _=max (A.theta i (a.eval A)) (A.theta j (b.eval A));rw [max_eq_left le];rfl⟩

def Code.encode : Code → ℕ
  | .zero=>0
  | .cons i a r=>Nat.pair i (Nat.pair a.encode r.encode)+1

def Code.decode (n : ℕ) : Code :=
  match n with
  | 0=>.zero
  | k+1=>.cons (Nat.unpair k).1 (Code.decode (Nat.unpair (Nat.unpair k).2).1)
    (Code.decode (Nat.unpair (Nat.unpair k).2).2)
termination_by n
decreasing_by
  · exact ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)).trans_lt (Nat.lt_succ_self _)
  · exact ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)).trans_lt (Nat.lt_succ_self _)

theorem Code.decode_encode (x : Code) : Code.decode x.encode=x := by
  induction x with
  | zero => rw [Code.encode,Code.decode]
  | cons i a r ih ja =>
    rw [Code.encode,Code.decode,Nat.unpair_pair,Nat.unpair_pair,ih,ja]

theorem Code.encode_injective : Function.Injective Code.encode :=
  (show Function.LeftInverse Code.decode Code.encode from Code.decode_encode).injective

def finiteCore (n : ℕ) : List Code :=
  ((List.range n).map Code.decode).filter fun x=>x.valid && x.belowBand 1

theorem core_eventual {x : Code} (v : x.Good M.toPrimitive) (lt : x.eval M.toPrimitive < M.omega 1)
    {n : ℕ} (large : x.encode < n) : x∈finiteCore n := by
  apply List.mem_filter.mpr
  refine ⟨?_,(Bool.and_eq_true _ _).mpr ⟨(Code.valid_iff_good M x).mpr v,(Code.belowBand_sound v _).mpr lt⟩⟩
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr large,Code.decode_encode x⟩

theorem finiteCore_sound {n : ℕ} {x : Code} (hx : x∈finiteCore n) :
    x.Good M.toPrimitive ∧ x.eval M.toPrimitive < M.omega 1 := by
  obtain ⟨_,bits⟩ := List.mem_filter.mp hx
  obtain ⟨v,b⟩ := (Bool.and_eq_true _ _).mp bits
  have v0 := (Code.valid_iff_good M x).mp v
  exact ⟨v0,(Code.belowBand_sound v0 1).mp b⟩

#print axioms Code.valid_iff_good
#print axioms Code.plus_kernel
#print axioms core_eventual
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
