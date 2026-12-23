import LogicUnity.CrossRepo.RoadCrossRootOpsNsum

/-!
# CROSS-ROOT: division with remainder on canonical names, by ω and by n

* `omW`: the name of ω^ω, from the tape of a term. `powW k`: the name of ω^k, `k` steps of ·ω from 1. **`indec_small`**: the indecomposable names
  below `omW` are exactly the `powW k`.
* **`wmul a`** (`ord_wmul`: ω·x) and **`lmulN n a`** (`ord_lmulN`: n·x): left multiplication, part by part. Only parts below ω^ω change.
* `divW`, `modW`, `divN`, `modN`: programs. **`divW_unique`**: `a = ω·q + r` with `r` finite has exactly the solution `divW a`, `modW a`;
  **`divN_unique`**: for `n > 0`, `a = n·q + r` with `r < n` exactly `divN n a`, `modN n a`. `ord_divW`, `ord_divN`: ordinal division.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
variable {x y : O}

namespace CNam
variable {a b c p q r : CNam} {l : List CNam} {m n k : ℕ}

/-! ## Finite names and powers of ω -/

/-- The name of `n`. -/
theorem ord_nat (n : ℕ) : (n • (1:CNam)).ord = n := by rw [ord_nsmul,ord_one,one_mul]
theorem one_indec : Indec (1:CNam) := indec_pow.mpr ⟨0,by rw [ord_one,opow_zero]⟩
theorem parts_nat (n : ℕ) : (n • (1:CNam)).parts = List.replicate n 1 := by
  have h : IsParts (List.replicate n (1:CNam)) :=
    ⟨List.pairwise_replicate.mpr (.inr le_rfl),fun q m => (List.eq_of_mem_replicate m) ▸ one_indec⟩
  have := parts_of_sum h
  rwa [List.sum_replicate] at this

/-- **The finite names** are those below `ω`; the number is the length of the list of parts. -/
theorem finite_iff : a < (1:CNam).mulW ↔ a = a.parts.length • (1:CNam) := by
  constructor
  · intro h
    rw [lt_ord,ord_mulW,ord_one,one_mul] at h
    obtain ⟨n,e⟩ := lt_omega0.mp h
    obtain rfl : a = n • (1:CNam) := ord_inj (by rw [e,ord_nat])
    rw [parts_nat,List.length_replicate]
  · intro h
    rw [h,lt_ord,ord_nat,ord_mulW,ord_one,one_mul]; exact natCast_lt_omega0 _

/-- The name of ω^k. -/
def powW : ℕ → CNam
  | 0 => 1
  | k+1 => (powW k).mulW
theorem ord_powW : ∀ k : ℕ, (powW k).ord = ω^(k:O)
  | 0 => by rw [powW,ord_one,Nat.cast_zero,opow_zero]
  | k+1 => by rw [powW,ord_mulW,ord_powW k,Nat.cast_succ,opow_add_one]

/-- The term of ω^ω. -/
def termW : Te Ix := .pw (.pw (.pw .z .z) .z) .z
theorem termW_val : vl termW = (ω:O)^(ω:O) := by
  change (ω:O)^((ω:O)^((ω:O)^(0:O)+0)+0)+0 = _
  simp only [opow_zero,add_zero,opow_one]
theorem termW_nf : Nz termW := by
  have v1 : vl (.pw .z .z) = 1 := by change (ω:O)^(0:O)+0 = _; rw [opow_zero,add_zero]
  have v2 : vl (.pw (.pw .z .z) .z) = ω := by
    change (ω:O)^vl (.pw .z .z)+0 = _; rw [v1,opow_one,add_zero]
  have p : ∀ u : O, (0:O) < ω^u := fun u => opow_pos u omega0_pos
  refine ⟨⟨⟨trivial,trivial,p _,?_⟩,trivial,p _,?_⟩,trivial,p _,?_⟩
  · change (ω:O)^(0:O) ≠ 0; exact (p 0).ne'
  · change (ω:O)^vl (.pw .z .z) ≠ vl (.pw .z .z); rw [v1,opow_one]; exact one_lt_omega0.ne'
  · change (ω:O)^vl (.pw (.pw .z .z) .z) ≠ vl (.pw (.pw .z .z) .z); rw [v2]
    refine ne_of_gt ?_
    calc (ω:O) = ω^(1:O) := (opow_one _).symm
      _ < ω^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
theorem termW_in : OrdK (tapeZ termW) := ((tapeZ_iff termW_nf).mpr ((inzB_iff termW_nf).mp (by decide +kernel))).toK

/-- **The name of ω^ω.** -/
def omW : CNam := ofTape (tapeZ termW) termW_in
theorem ord_omW : omW.ord = (ω:O)^(ω:O) := ord_ofTape _ (termW_val ▸ (tapeZ_rank termW).2)

/-- **The indecomposable names below ω^ω are the ω^k.** -/
theorem indec_small : Indec p ∧ p < omW ↔ ∃ k : ℕ, p = powW k := by
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨e,w⟩ := indec_pow.mp h
    rw [lt_ord,w,ord_omW,opow_lt_opow_iff_right one_lt_omega0] at l
    obtain ⟨k,rfl⟩ := lt_omega0.mp l
    exact ⟨k,ord_inj (by rw [w,ord_powW])⟩
  · rintro ⟨k,rfl⟩
    refine ⟨indec_pow.mpr ⟨k,ord_powW k⟩,?_⟩
    rw [lt_ord,ord_powW,ord_omW,opow_lt_opow_iff_right one_lt_omega0]; exact natCast_lt_omega0 k

/-! ## Left multiplication -/

theorem sum_mapO {f : CNam → CNam} {t : O} : ∀ {l : List CNam}, (∀ p ∈ l, (f p).ord = t*p.ord) → (l.map f).sum.ord = t*l.sum.ord
  | [], _ => by rw [List.map_nil,List.sum_nil,ord_zero,mul_zero]
  | p::l, h => by
    rw [List.map_cons,List.sum_cons,List.sum_cons,ord_add,ord_add,mul_add,h p List.mem_cons_self,
      sum_mapO fun q m => h q (List.mem_cons_of_mem _ m)]

/-- ω·p for a part `p`: one step of ·ω below ω^ω, no change from there on. -/
def upW (p : CNam) : CNam := if p < omW then p.mulW else p
theorem ord_upW (h : Indec p) : p.upW.ord = ω*p.ord := by
  obtain ⟨e,w⟩ := indec_pow.mp h
  have s : (ω:O)*ω^e = ω^(1+e) := by rw [opow_add,opow_one]
  rw [upW]
  split
  · next l =>
    obtain ⟨k,rfl⟩ := indec_small.mp ⟨h,l⟩
    rw [ord_mulW,ord_powW,← opow_add_one,← opow_one_add]
    congr 1
    exact_mod_cast Nat.add_comm k 1
  · next l =>
    have l := not_lt.mp l
    rw [le_ord,ord_omW,w,opow_le_opow_iff_right one_lt_omega0] at l
    rw [w,s,one_add_of_omega0_le l]

/-- **ω·x**, part by part. -/
def wmul (a : CNam) : CNam := (a.parts.map upW).sum
theorem ord_wmul (a : CNam) : a.wmul.ord = ω*a.ord := by
  rw [wmul,sum_mapO fun p m => ord_upW ((parts_is a).2 p m),parts_sum]

/-- n·p for a part `p`: only the part 1 changes. -/
def upN (n : ℕ) (p : CNam) : CNam := if n = 0 then 0 else if p = 1 then n • 1 else p
theorem ord_upN (n : ℕ) (h : Indec p) : (p.upN n).ord = n*p.ord := by
  rw [upN]
  split
  · next z => rw [z,ord_zero,Nat.cast_zero,zero_mul]
  · next z =>
    split
    · next e => rw [e,ord_nat,ord_one,mul_one]
    · next e =>
      obtain ⟨u,w⟩ := indec_pow.mp h
      have u0 : u ≠ 0 := by
        rintro rfl
        exact e (ord_inj (by rw [w,ord_one,opow_zero]))
      have s : u = 1+(u-1) := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr u0))).symm
      rw [w,s,opow_add,opow_one,← mul_assoc,natCast_mul_omega0 (Nat.pos_of_ne_zero z)]

/-- **n·x**, part by part. -/
def lmulN (n : ℕ) (a : CNam) : CNam := (a.parts.map (upN n)).sum
theorem ord_lmulN (n : ℕ) (a : CNam) : (lmulN n a).ord = n*a.ord := by
  rw [lmulN,sum_mapO fun p m => ord_upN n ((parts_is a).2 p m),parts_sum]

/-- **Left multiplication distributes over the sum**; so does `lmulN n`. -/
theorem wmul_add (a b : CNam) : (a+b).wmul = a.wmul+b.wmul := ord_inj (by simp only [ord_wmul,ord_add,mul_add])
theorem lmulN_add (n : ℕ) (a b : CNam) : lmulN n (a+b) = lmulN n a+lmulN n b := ord_inj (by simp only [ord_lmulN,ord_add,mul_add])
theorem wmul_lt : a.wmul < b.wmul ↔ a < b := by
  rw [lt_ord,lt_ord,ord_wmul,ord_wmul]; exact (isNormal_mul_right omega0_pos).strictMono.lt_iff_lt

/-! ## Division -/

theorem div_low (a : CNam) (h : x ≠ 0) : a.ord/x < height εF :=
  ((Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr h)).trans (Ordinal.mul_div_le _ _)).trans_lt a.ord_lt

theorem divW_cut (a : CNam) : a.ord/ω < height εF ∧ Cut epsStep (a.ord/ω) (onN fun c => decide (a < c.wmul)) :=
  ⟨div_low a omega0_ne_zero,onN_cut fun c => by rw [decide_eq_true_iff,lt_ord,ord_wmul,Ordinal.lt_mul_iff_div_lt omega0_ne_zero]⟩

/-- **The quotient by ω**, found from the test `a < ω·c`. -/
def divW (a : CNam) : CNam := ofCut (onN fun c => decide (a < c.wmul)) ⟨_,divW_cut a⟩
theorem ord_divW (a : CNam) : a.divW.ord = a.ord/ω := ord_ofCut _ (divW_cut a).1 (divW_cut a).2

/-- The finite remainder. -/
def modW (a : CNam) : ℕ := (a-a.divW.wmul).parts.length
theorem modW_spec (a : CNam) : a-a.divW.wmul = a.modW • (1:CNam) := finite_iff.mp (by
  rw [lt_ord,ord_sub,ord_wmul,ord_divW,ord_mulW,ord_one,one_mul]
  exact Ordinal.mod_lt a.ord omega0_ne_zero)

/-- **a = ω·(a / ω) + r.** -/
theorem divW_add (a : CNam) : a.divW.wmul+a.modW • (1:CNam) = a := by
  rw [← modW_spec,add_sub_of_le]
  rw [le_ord,ord_wmul,ord_divW]; exact Ordinal.mul_div_le _ _

/-- **Quotient and remainder are unique.** -/
theorem divW_unique : a = q.wmul+n • (1:CNam) ↔ q = a.divW ∧ n = a.modW := by
  constructor
  · intro h
    have e : q = a.divW := ord_inj (by
      rw [ord_divW,h,ord_add,ord_wmul,ord_nat,Ordinal.mul_add_div _ omega0_ne_zero,Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 n),add_zero])
    refine ⟨e,?_⟩
    rw [modW,← e]
    nth_rw 1 [h]
    rw [add_sub_left,parts_nat,List.length_replicate]
  · rintro ⟨rfl,rfl⟩; exact (divW_add a).symm

theorem divN_cut (h : n ≠ 0) (a : CNam) : a.ord/n < height εF ∧ Cut epsStep (a.ord/n) (onN fun c => decide (a < lmulN n c)) := by
  have z : (n:O) ≠ 0 := by exact_mod_cast h
  exact ⟨div_low a z,onN_cut fun c => by rw [decide_eq_true_iff,lt_ord,ord_lmulN,Ordinal.lt_mul_iff_div_lt z]⟩

/-- **The quotient by n**, found from the test `a < n·c`; zero for `n = 0`. -/
def divN (n : ℕ) (a : CNam) : CNam := if h : n = 0 then 0 else ofCut (onN fun c => decide (a < lmulN n c)) ⟨_,divN_cut h a⟩
theorem ord_divN (n : ℕ) (a : CNam) : (divN n a).ord = a.ord/n := by
  rw [divN]
  split
  · next h => rw [h,ord_zero,Nat.cast_zero,Ordinal.div_zero]
  · next h => exact ord_ofCut _ (divN_cut h a).1 (divN_cut h a).2

/-- The remainder. -/
def modN (n : ℕ) (a : CNam) : ℕ := (a-lmulN n (divN n a)).parts.length

theorem modN_ord (h : n ≠ 0) (a : CNam) : (a-lmulN n (divN n a)).ord < n := by
  rw [ord_sub,ord_lmulN,ord_divN]; exact Ordinal.mod_lt a.ord (by exact_mod_cast h)
theorem modN_spec (h : n ≠ 0) (a : CNam) : a-lmulN n (divN n a) = modN n a • (1:CNam) := finite_iff.mp (by
  rw [lt_ord,ord_mulW,ord_one,one_mul]; exact (modN_ord h a).trans (natCast_lt_omega0 n))
theorem modN_lt (h : n ≠ 0) (a : CNam) : modN n a < n := by
  have := modN_ord h a
  rw [modN_spec h,ord_nat] at this
  exact_mod_cast this

/-- **a = n·(a / n) + r**, for `n > 0`. -/
theorem divN_add (h : n ≠ 0) (a : CNam) : lmulN n (divN n a)+modN n a • (1:CNam) = a := by
  rw [← modN_spec h,add_sub_of_le]
  rw [le_ord,ord_lmulN,ord_divN]; exact Ordinal.mul_div_le _ _

/-- **Quotient and remainder are unique**, for `n > 0`. -/
theorem divN_unique (h : n ≠ 0) : a = lmulN n q+m • (1:CNam) ∧ m < n ↔ q = divN n a ∧ m = modN n a := by
  constructor
  · rintro ⟨e,l⟩
    have z : (n:O) ≠ 0 := by exact_mod_cast h
    have d : q = divN n a := ord_inj (by
      rw [ord_divN,e,ord_add,ord_lmulN,ord_nat,Ordinal.mul_add_div _ z,Ordinal.div_eq_zero_of_lt (by exact_mod_cast l),add_zero])
    refine ⟨d,?_⟩
    rw [modN,← d]
    nth_rw 1 [e]
    rw [add_sub_left,parts_nat,List.length_replicate]
  · rintro ⟨rfl,rfl⟩; exact ⟨(divN_add h a).symm,modN_lt h a⟩

/-- n·(ω·q) = ω·q for `n > 0`. -/
theorem lmulN_wmul (h : n ≠ 0) (q : CNam) : lmulN n q.wmul = q.wmul :=
  ord_inj (by rw [ord_lmulN,ord_wmul,← mul_assoc,natCast_mul_omega0 (Nat.pos_of_ne_zero h)])

theorem lmulN_nat (n m : ℕ) : lmulN n (m • (1:CNam)) = (n*m) • (1:CNam) := ord_inj (by rw [ord_lmulN,ord_nat,ord_nat,Ordinal.natCast_mul])

/-- **Division by `n` acts on the finite remainder**: with `a = ω·q + r`, the quotient is `ω·q + r / n` and the remainder `r % n`. -/
theorem divN_finite (h : n ≠ 0) (a : CNam) : divN n a = a.divW.wmul+(a.modW/n) • (1:CNam) ∧ modN n a = a.modW%n := by
  have := (divN_unique (a:=a) (q:=a.divW.wmul+(a.modW/n) • (1:CNam)) (m:=a.modW%n) h).mp ⟨by
    rw [lmulN_add,lmulN_wmul h,lmulN_nat,add_assoc,← add_nsmul,Nat.div_add_mod,divW_add],Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
  exact ⟨this.1.symm,this.2.symm⟩

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.divW_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.divN_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.divN_finite
