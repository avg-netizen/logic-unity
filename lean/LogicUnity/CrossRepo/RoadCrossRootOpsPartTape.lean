import LogicUnity.CrossRepo.RoadCrossRootOpsQuot

/-!
# CROSS-ROOT: parts, natural sum and division on tapes of `OrdK`

The programs on canonical names, applied to any tapes of `OrdK`. The proofs of membership are not used in the run; all resulting tapes are canonical.
* `indecK` (**`indecK_spec`**), **`partsK`** (`partsK_spec`, **`partsK_unique`**): the parts as canonical tapes.
* **`nsumK_spec`**: the natural sum; `nsumK_comm`, `nsumK_assoc`, `nsumK_cancel`.
* **`divWK_spec`**, `divWK_unique`, **`divNK_spec`**, `divNK_unique`: x = ω·q + r and x = n·q + r, the remainder as a number.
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
open CNam
variable {P Q R : Pat} {x y z : O} {n m : ℕ}

/-! ## Parts -/

/-- Whether the rank is additively indecomposable. -/
def indecK (P : Pat) (p : OrdK P) : Bool := decide (Indec (ofTape P p))
theorem indecK_spec (p : OrdK P) (r : HasRankRaw P x) : indecK P p = true ↔ x ≠ 0 ∧ ∀ y < x, y+x = x := by
  rw [indecK,decide_eq_true_iff,indec_iff_ord,ord_ofTape p r]
theorem indecK_pow (p : OrdK P) (r : HasRankRaw P x) : indecK P p = true ↔ ∃ e : O, x = ω^e := by
  rw [indecK,decide_eq_true_iff,indec_pow,ord_ofTape p r]

/-- **The tapes of the parts**, the largest first. -/
def partsK (P : Pat) (p : OrdK P) : List Pat := (ofTape P p).parts.map tapeC

/-- The list of ranks of a list of tapes. -/
def RanksL (l : List Pat) (v : List O) : Prop := List.Forall₂ HasRankRaw l v

theorem ranks_map : ∀ l : List CNam, RanksL (l.map tapeC) (l.map ord)
  | [] => .nil
  | a::l => .cons (tapeC_rank a) (ranks_map l)

theorem ord_sum : ∀ l : List CNam, l.sum.ord = (l.map ord).sum
  | [] => ord_zero
  | a::l => by rw [List.sum_cons,ord_add,ord_sum l,List.map_cons,List.sum_cons]

/-- Non-increasing lists of powers of ω. -/
def PowL (v : List O) : Prop := v.Pairwise (fun a b => b ≤ a) ∧ ∀ y ∈ v, ∃ e : O, y = ω^e

theorem powL_iff {l : List CNam} : PowL (l.map ord) ↔ IsParts l := by
  unfold PowL IsParts
  rw [List.pairwise_map]
  refine and_congr Iff.rfl ?_
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,indec_pow]

/-- **The tapes of `partsK` are canonical tapes of `OrdK`; their ranks are powers of ω, do not increase, and have sum `x`.** -/
theorem partsK_spec (p : OrdK P) (r : HasRankRaw P x) : (∀ Q ∈ partsK P p, ∃ q : OrdK Q, canonK Q q = Q) ∧
    ∃ v, RanksL (partsK P p) v ∧ PowL v ∧ v.sum = x := by
  refine ⟨fun Q m => ?_,_,ranks_map _,powL_iff.mpr (parts_is _),by rw [← ord_sum,parts_sum,ord_ofTape p r]⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact tapeC_canon.mp ⟨a,rfl⟩

theorem canon_list : ∀ {l : List Pat}, (∀ Q ∈ l, ∃ q : OrdK Q, canonK Q q = Q) → ∃ l' : List CNam, l = l'.map tapeC
  | [], _ => ⟨[],rfl⟩
  | Q::l, h => by
    obtain ⟨a,e⟩ := tapeC_canon.mpr (h Q List.mem_cons_self)
    obtain ⟨l',e'⟩ := canon_list fun R m => h R (List.mem_cons_of_mem _ m)
    exact ⟨a::l',by rw [List.map_cons,← e,← e']⟩

theorem ranks_unique : ∀ {l : List Pat} {v w : List O}, RanksL l v → RanksL l w → v = w
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons k u => by rw [hasRankRaw_unique h k,ranks_unique t u]

/-- **It is the only list of canonical tapes with these properties.** -/
theorem partsK_unique (p : OrdK P) (r : HasRankRaw P x) {l : List Pat} (h : ∀ Q ∈ l, ∃ q : OrdK Q, canonK Q q = Q)
    {v : List O} (s : RanksL l v) (w : PowL v) (e : v.sum = x) : l = partsK P p := by
  obtain ⟨l,rfl⟩ := canon_list h
  obtain rfl := ranks_unique s (ranks_map l)
  rw [partsK,← parts_unique.mp ⟨powL_iff.mp w,ord_inj ?_⟩]
  rw [ord_sum,e,ord_ofTape p r]

/-! ## Natural sum -/

def nsumK (P Q : Pat) (p : OrdK P) (q : OrdK Q) : Pat := tapeC (nsum (ofTape P p) (ofTape Q q))

/-- **The natural sum of two tapes of `OrdK`**: a tape of `OrdK` whose rank is the natural sum. -/
theorem nsumK_spec (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) :
    OrdK (nsumK P Q p q) ∧ HasRankRaw (nsumK P Q p q) (hsum x y) :=
  ⟨tapeC_in _,tapeC_iff.mpr (by rw [ord_nsum,ord_ofTape p r,ord_ofTape q s])⟩
theorem nsumK_canon (p : OrdK P) (q : OrdK Q) (h : OrdK (nsumK P Q p q)) : canonK _ h = nsumK P Q p q := canonK_tapeC _ _

/-- **Commutative**, as an equality of tapes. -/
theorem nsumK_comm (p : OrdK P) (q : OrdK Q) : nsumK P Q p q = nsumK Q P q p := by rw [nsumK,nsum_comm]; rfl
/-- **Associative.** -/
theorem nsumK_assoc (p : OrdK P) (q : OrdK Q) (r : OrdK R) (h : OrdK (nsumK P Q p q)) (k : OrdK (nsumK Q R q r)) :
    nsumK (nsumK P Q p q) R h r = nsumK P (nsumK Q R q r) p k := by
  unfold nsumK at h k ⊢
  rw [ofTape_tapeC,ofTape_tapeC,nsum_assoc]
/-- **Cancellative.** -/
theorem nsumK_cancel (p : OrdK P) (q : OrdK Q) (r : OrdK R) : nsumK P Q p q = nsumK P R p r ↔ canonK Q q = canonK R r := by
  rw [nsumK,nsumK,tapeC_inj,nsum_cancel,canonK_iff_name]

/-! ## Division -/

def divWK (P : Pat) (p : OrdK P) : Pat := tapeC (ofTape P p).divW
def modWK (P : Pat) (p : OrdK P) : ℕ := (ofTape P p).modW
def divNK (n : ℕ) (P : Pat) (p : OrdK P) : Pat := tapeC (divN n (ofTape P p))
def modNK (n : ℕ) (P : Pat) (p : OrdK P) : ℕ := modN n (ofTape P p)

/-- **x = ω·q + r**: `q` the rank of the tape `divWK`, `r` the number `modWK`. -/
theorem divWK_spec (p : OrdK P) (r : HasRankRaw P x) : OrdK (divWK P p) ∧ ∃ y, HasRankRaw (divWK P p) y ∧ x = ω*y+modWK P p := by
  refine ⟨tapeC_in _,_,tapeC_rank _,?_⟩
  have h := congrArg ord (divW_add (ofTape P p))
  rw [ord_add,ord_wmul,ord_nat,ord_ofTape p r] at h
  exact h.symm

/-- **Every solution** is this one. -/
theorem divWK_unique (p : OrdK P) (r : HasRankRaw P x) (e : x = ω*y+n) : HasRankRaw (divWK P p) y ∧ n = modWK P p := by
  have l : y < height εF := by
    refine lt_of_le_of_lt (b:=x) (by rw [e]; exact (Ordinal.le_mul_right y omega0_pos).trans le_self_add) ?_
    rw [← ord_ofTape p r]; exact ord_lt _
  obtain ⟨q,rfl⟩ := ord_onto l
  obtain ⟨a,b⟩ := divW_unique.mp (ord_inj (by rw [ord_ofTape p r,ord_add,ord_wmul,ord_nat]; exact e) : ofTape P p = q.wmul+n • (1:CNam))
  exact ⟨tapeC_iff.mpr (by rw [← a]),b⟩

/-- **x = n·q + r with r < n**, for `n > 0`. -/
theorem divNK_spec (h : n ≠ 0) (p : OrdK P) (r : HasRankRaw P x) :
    OrdK (divNK n P p) ∧ modNK n P p < n ∧ ∃ y, HasRankRaw (divNK n P p) y ∧ x = n*y+modNK n P p := by
  refine ⟨tapeC_in _,modN_lt h _,_,tapeC_rank _,?_⟩
  have h := congrArg ord (divN_add h (ofTape P p))
  rw [ord_add,ord_lmulN,ord_nat,ord_ofTape p r] at h
  exact h.symm

/-- **Every solution** is this one. -/
theorem divNK_unique (h : n ≠ 0) (p : OrdK P) (r : HasRankRaw P x) (e : x = n*y+m) (l : m < n) :
    HasRankRaw (divNK n P p) y ∧ m = modNK n P p := by
  have z : (0:O) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have w : y < height εF := by
    refine lt_of_le_of_lt (b:=x) (by rw [e]; exact (Ordinal.le_mul_right y z).trans le_self_add) ?_
    rw [← ord_ofTape p r]; exact ord_lt _
  obtain ⟨q,rfl⟩ := ord_onto w
  obtain ⟨a,b⟩ := (divN_unique h).mp
    ⟨(ord_inj (by rw [ord_ofTape p r,ord_add,ord_lmulN,ord_nat]; exact e) : ofTape P p = lmulN n q+m • (1:CNam)),l⟩
  exact ⟨tapeC_iff.mpr (by rw [← a]),b⟩

theorem divWK_canon (p : OrdK P) (h : OrdK (divWK P p)) : canonK _ h = divWK P p := canonK_tapeC _ _
theorem divNK_canon (p : OrdK P) (h : OrdK (divNK n P p)) : canonK _ h = divNK n P p := canonK_tapeC _ _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.partsK_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nsumK_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.divWK_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.divNK_unique
