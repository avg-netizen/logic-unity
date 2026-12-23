import LogicUnity.CrossRepo.RoadCrossRootOpsNam

/-!
# CROSS-ROOT: the laws of the arithmetic on canonical names, as equalities of names

Associativity is in the `AddMonoid` instance of `CNam`. No hypothesis is needed where none is stated.
* Sum: **`add_left_cancel'`**, `add_lt_iff`, `add_mono`, **`cmp_add_left`** (against `cmpE`), `lt_succ`.
* Left subtraction: **`add_sub_of_le`**, `add_sub_left`, **`sub_unique`**, `sub_le_iff`, `sub_sub'`, `sub_zero_iff`.
* Predecessor and kinds: **`succ_iff`**, `pred_succ`, `zero_iff`, **`limit_iff`**, all stated in the order of the names.
* ·ω: **`lt_mulW`** (the supremum of the `n • a`), `add_mulW`, `mulW_nsmul`, **`mulW_add`**, `mulW_mono`, `kind_mulW`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
variable {i j : CutAddr}

namespace CNam
variable {a b c d : CNam} {m n : ℕ}

/-! ## Sum -/

/-- **Left cancellation.** -/
theorem add_left_cancel' : a+b = a+c ↔ b = c := by simp only [ord_iff,ord_add,add_right_inj]
theorem add_lt_iff : a+b < a+c ↔ b < c := by simp only [lt_ord,ord_add,add_lt_add_iff_left]
theorem add_le_iff : a+b ≤ a+c ↔ b ≤ c := by simp only [le_ord,ord_add,add_le_add_iff_left]

/-- **Monotone in both arguments.** -/
theorem add_mono (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  rw [le_ord,ord_add,ord_add]; exact add_le_add h k

/-- The comparison program and the order. -/
theorem cmpE_cmp (a b : CNam) : cmpE epsStep a.1 b.1 = _root_.cmp a b := (cmp_names a b).cmp_eq.symm

/-- **A common left summand does not change the comparison.** -/
theorem cmp_add_left (a b c : CNam) : cmpE epsStep (a+b).1 (a+c).1 = cmpE epsStep b.1 c.1 := by
  rw [cmpE_cmp,cmpE_cmp]
  exact StrictMono.cmp_map_eq (f:=fun b => a+b) (fun _ _ h => add_lt_iff.mpr h) b c

theorem zero_le' (a : CNam) : 0 ≤ a := by rw [le_ord,ord_zero]; exact zero_le
theorem le_add_right' (a b : CNam) : a ≤ a+b := by rw [le_ord,ord_add]; exact le_self_add
theorem le_add_left' (a b : CNam) : b ≤ a+b := by rw [le_ord,ord_add]; exact le_add_self
theorem lt_succ : a < b+1 ↔ a ≤ b := by
  rw [lt_ord,le_ord,ord_add,ord_one]; exact Order.lt_add_one_iff

/-- **The order from the sum.** -/
theorem le_iff_add : a ≤ b ↔ ∃ c, b = a+c := by
  constructor
  · intro h
    refine ⟨b-a,ord_inj ?_⟩
    rw [ord_add,ord_sub,Ordinal.add_sub_cancel_of_le h]
  · rintro ⟨c,rfl⟩; exact le_add_right' a c

/-! ## Finite multiples -/

theorem nsmul_lt (h : 0 < a) : m • a < n • a ↔ m < n := by
  rw [lt_ord,ord_zero] at h
  rw [lt_ord,ord_nsmul,ord_nsmul,(isNormal_mul_right h).strictMono.lt_iff_lt,Nat.cast_lt]

theorem nsmul_mono (n : ℕ) (h : a ≤ b) : n • a ≤ n • b := by
  rw [le_ord,ord_nsmul,ord_nsmul]; exact mul_le_mul_left (le_ord.mp h) _

/-! ## Left subtraction -/

/-- **`a - b` is what must be added to `b`.** -/
theorem add_sub_of_le (h : b ≤ a) : b+(a-b) = a := ord_inj (by rw [ord_add,ord_sub,Ordinal.add_sub_cancel_of_le h])
theorem add_sub_left (a b : CNam) : a+b-a = b := ord_inj (by rw [ord_sub,ord_add,Ordinal.add_sub_cancel])

/-- **For `b ≤ a` there is exactly one `z` with `b + z = a`, namely `a - b`.** -/
theorem sub_unique (h : b ≤ a) : b+c = a ↔ c = a-b :=
  ⟨fun e => by rw [← e,add_sub_left],fun e => e ▸ add_sub_of_le h⟩

theorem sub_le_iff : a-b ≤ c ↔ a ≤ b+c := by rw [le_ord,le_ord,ord_sub,ord_add]; exact Ordinal.sub_le
theorem sub_sub' (a b c : CNam) : a-b-c = a-(b+c) := ord_inj (by simp only [ord_sub,ord_add,Ordinal.sub_sub])
theorem add_sub_add (a b c : CNam) : a+b-(a+c) = b-c := ord_inj (by simp only [ord_sub,ord_add,Ordinal.add_sub_add_cancel])
theorem sub_zero_iff : a-b = 0 ↔ a ≤ b := by rw [ord_iff,ord_sub,ord_zero,Ordinal.sub_eq_zero_iff_le,le_ord]
theorem add_sub_assoc' (h : c ≤ b) (a : CNam) : c+(b-c+a) = b+a := by rw [← add_assoc,add_sub_of_le h]

/-! ## Kinds and the predecessor -/

theorem zero_iff : a.kindC = .zero ↔ a = 0 := by rw [kindC_spec,ord_iff,ord_zero]; rfl

/-- **Successor.** -/
theorem succ_iff : a.kindC = .succ ↔ ∃ b : CNam, a = b+1 := by
  rw [kindC_spec]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨b,rfl⟩ := ord_onto (x:=z) ((lt_add_one z).trans (e ▸ a.ord_lt))
    exact ⟨b,ord_inj (by rw [ord_add,ord_one,e])⟩
  · rintro ⟨b,rfl⟩; exact ⟨b.ord,by rw [ord_add,ord_one]⟩

theorem pred_succ (a : CNam) : (a+1).predC = a := ord_inj (ord_predC (by rw [ord_add,ord_one]))

/-- **A successor is its predecessor plus one.** -/
theorem succ_pred (h : a.kindC = .succ) : a.predC+1 = a := by
  obtain ⟨b,rfl⟩ := succ_iff.mp h
  rw [pred_succ]

/-- **Limit.** -/
theorem limit_iff : a.kindC = .limit ↔ a ≠ 0 ∧ ∀ b < a, b+1 < a := by
  constructor
  · intro h
    refine ⟨fun e => (by rw [zero_iff.mpr e] at h; cases h),fun b l => ?_⟩
    refine lt_of_le_of_ne ?_ fun e => by rw [succ_iff.mpr ⟨b,e.symm⟩] at h; cases h
    rw [le_ord,ord_add,ord_one]; exact Order.add_one_le_of_lt l
  · rintro ⟨z,h⟩
    cases e : a.kindC with
    | zero => exact absurd (zero_iff.mp e) z
    | succ =>
      obtain ⟨b,rfl⟩ := succ_iff.mp e
      exact absurd (h b (lt_succ.mpr le_rfl)) (lt_irrefl _)
    | limit => rfl

theorem kind_add_one (a : CNam) : (a+1).kindC = .succ := succ_iff.mpr ⟨a,rfl⟩

/-- The kind of a sum is that of the right summand, if this is not zero. -/
theorem kind_add (a : CNam) (h : b ≠ 0) : (a+b).kindC = b.kindC := by
  cases e : b.kindC with
  | zero => exact absurd (zero_iff.mp e) h
  | succ => obtain ⟨c,rfl⟩ := succ_iff.mp e; rw [← add_assoc,kind_add_one]
  | limit =>
    rw [kindC_spec] at e ⊢
    rw [ord_add]; exact isSuccLimit_add _ e

/-! ## Multiplication by ω -/

/-- **`mulW a` is the supremum of the finite multiples of `a`.** -/
theorem lt_mulW : b < a.mulW ↔ ∃ n : ℕ, b < n • a := by
  simp only [lt_ord,ord_mulW,ord_nsmul,Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0]
  constructor
  · rintro ⟨x,l,h⟩
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩; exact ⟨n,natCast_lt_omega0 n,h⟩

theorem mulW_mono (h : a ≤ b) : a.mulW ≤ b.mulW := by rw [le_ord,ord_mulW,ord_mulW]; exact mul_le_mul_left (le_ord.mp h) _
theorem mulW_zero : (0 : CNam).mulW = 0 := ord_inj (by rw [ord_mulW,ord_zero,zero_mul])

/-- **x + x·ω = x·ω.** -/
theorem add_mulW (a : CNam) : a+a.mulW = a.mulW :=
  ord_inj (by rw [ord_add,ord_mulW]; nth_rw 1 [← mul_one a.ord]; rw [← mul_add,one_add_omega0])

/-- **(x·n)·ω = x·ω for n > 0.** -/
theorem mulW_nsmul (h : 0 < n) (a : CNam) : (n • a).mulW = a.mulW :=
  ord_inj (by rw [ord_mulW,ord_nsmul,ord_mulW,mul_assoc,natCast_mul_omega0 h])

/-- **(x + y)·ω = max(x,y)·ω.** -/
theorem mulW_add (a b : CNam) : (a+b).mulW = (max a b).mulW := by
  refine le_antisymm ?_ (mulW_mono (max_le (le_add_right' a b) (le_add_left' a b)))
  rw [← mulW_nsmul (n:=2) (by decide) (max a b),two_nsmul]
  exact mulW_mono (add_mono (le_max_left _ _) (le_max_right _ _))

theorem kind_mulW (h : a ≠ 0) : a.mulW.kindC = .limit := by
  rw [kindC_spec,ord_mulW]
  refine isSuccLimit_mul_right (pos_iff_ne_zero.mpr fun e => h (ord_inj ?_)) isSuccLimit_omega0
  rw [e,ord_zero]

/-- Every name is a sum of a name of zero or of a limit and a finite multiple of `1`: undo successors. -/
theorem limit_part (a : CNam) : ∃ b : CNam, ∃ n : ℕ, a = b+n • (1:CNam) ∧ b.kindC ≠ .succ := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : a.kindC = .succ
    · obtain ⟨b,rfl⟩ := succ_iff.mp h
      obtain ⟨c,n,e,k⟩ := ih b (lt_succ.mpr le_rfl)
      exact ⟨c,n+1,by rw [succ_nsmul,← add_assoc,← e],k⟩
    · exact ⟨a,0,by rw [zero_nsmul,add_zero],h⟩

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.limit_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.lt_mulW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.cmp_add_left
