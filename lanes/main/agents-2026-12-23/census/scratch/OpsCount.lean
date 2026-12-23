import LogicUnity.CrossRepo.RoadCrossRootWqoXfast
/-!
# CROSS-ROOT: the list of the valid tapes with a given number of rows, and a faster test for `OrdC`

* **`tapes_iff`**: `tapes k` is exactly the list of the valid tapes with `k+2` rows; `tapes_nodup`: without repetition.
* **`leafCS_eq`**: the leaf test of `OrdC` with the shape of a cut tested before its parts. A no takes one look at each cut, where `leafCF` reads all parts first.
* `walk_in`: a tape whose unary calls lead to the base is in `OrdZ`, so in all classes that contain it. `walk` computes this.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff)
namespace Count
variable {P Q : Pat} {n k : ℕ}

/-! ## All rows -/

/-- The increasing lists of numbers below `n`. -/
def subs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => subs n ++ (subs n).map (· ++ [n])

theorem subs_iff : ∀ (n : ℕ) (s : List ℕ), s ∈ subs n ↔ s.Pairwise (·<·) ∧ ∀ x ∈ s, x < n
  | 0, s => by
    rw [subs,List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_,h⟩
      exact List.eq_nil_iff_forall_not_mem.mpr fun x m => Nat.not_lt_zero _ (h x m)
  | n+1, s => by
    rw [subs,List.mem_append,List.mem_map,subs_iff n s]
    constructor
    · rintro (⟨p,h⟩|⟨t,m,rfl⟩)
      · exact ⟨p,fun x m => (h x m).trans (Nat.lt_succ_self n)⟩
      · obtain ⟨p,h⟩ := (subs_iff n t).mp m
        refine ⟨List.pairwise_append.mpr ⟨p,List.pairwise_singleton _ _,fun x m y e => ?_⟩,fun x m => ?_⟩
        · rw [List.mem_singleton.mp e]; exact h x m
        · rcases List.mem_append.mp m with m|m
          · exact (h x m).trans (Nat.lt_succ_self n)
          · rw [List.mem_singleton.mp m]; exact Nat.lt_succ_self n
    · rintro ⟨p,h⟩
      by_cases m : n ∈ s
      · right
        have ne : s ≠ [] := List.ne_nil_of_mem m
        have e := List.dropLast_append_getLast ne
        rw [← e] at p m h
        obtain ⟨p1,_,p2⟩ := List.pairwise_append.mp p
        have l := h _ (List.mem_append_right _ (List.mem_singleton_self _))
        have q : s.getLast ne = n := by
          rcases List.mem_append.mp m with m|m
          · have := p2 _ m _ (List.mem_singleton_self _); omega
          · exact (List.mem_singleton.mp m).symm
        refine ⟨s.dropLast,(subs_iff n _).mpr ⟨p1,fun x m => ?_⟩,by rw [← q]; exact e⟩
        have := p2 x m _ (List.mem_singleton_self _); omega
      · left
        refine ⟨p,fun x a => ?_⟩
        have := h x a
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp this) fun e => m (e ▸ a)

/-- The rows that may stand at place `i`. -/
def rowsAt (i : ℕ) : List (Row×ℕ) :=
  ((subs i).flatMap fun s => (List.range (i+2)).map fun l => (s++[i,i+1],l)).filter (OmegaLinedSeeds.rowSyntax i)

theorem rowsAt_iff {i : ℕ} (r : Row×ℕ) : r ∈ rowsAt i ↔ RowAt i r := by
  rw [rowsAt,List.mem_filter,rowSyntax_iff,and_iff_right_iff_imp]
  intro h
  obtain ⟨r,l⟩ := r
  have n3 : 3 ≤ r.length := h.nontrivial
  have own : r.getD (r.length-2) 0 = i := h.own
  have next : r.getD (r.length-1) 0 = i+1 := h.next
  rw [List.getD_eq_getElem _ _ (by omega)] at own next
  have e : r = r.take (r.length-2) ++ [i,i+1] := by
    refine List.ext_getElem (by simp; omega) fun j a b => ?_
    by_cases c : j < r.length-2
    · rw [List.getElem_append_left (by simp; omega),List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have d : j = r.length-2 ∨ j = r.length-1 := by omega
      rcases d with rfl|rfl
      · simp [own]
      · simp [next,show r.length-1-(r.length-2) = 1 by omega]
  have inc : r.Pairwise (·<·) := h.increasing
  rw [e] at inc
  obtain ⟨p1,_,p2⟩ := List.pairwise_append.mp inc
  have small : ∀ x ∈ r.take (r.length-2), x < i := fun x m => p2 x m i (by simp)
  have len : (r.take (r.length-2)).length ≤ i := by
    have nd : (r.take (r.length-2)).Nodup := p1.imp fun h => ne_of_lt h
    have := (List.subperm_of_subset nd (l₂:=List.range i) fun x m => List.mem_range.mpr (small x m)).length_le
    simpa using this
  have st : StepAllowed r.length l := h.step
  have st := (stepAllowed_iff_numeric n3).mp st
  rw [List.length_take] at len
  have bl : l < i+2 := by split at st <;> [skip; split at st] <;> omega
  refine List.mem_flatMap.mpr ⟨_,(subs_iff i _).mpr ⟨p1,small⟩,List.mem_map.mpr ⟨l,List.mem_range.mpr bl,?_⟩⟩
  rw [← e]

/-- **All valid tapes with `k+2` rows.** -/
def tapes : ℕ → List Pat
  | 0 => [base]
  | k+1 => (tapes k).flatMap fun P => (rowsAt (k+3)).map fun r => P ++ [r]

theorem tapes_iff : ∀ (k : ℕ) (P : Pat), P ∈ tapes k ↔ Valid P ∧ P.length = k+2
  | 0, P => by
    rw [tapes,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨valid_iff_syntax.mpr (by decide),rfl⟩
    · rintro ⟨v,l⟩
      exact (v.starts.eq_of_length (by rw [l]; rfl)).symm
  | k+1, P => by
    rw [tapes,List.mem_flatMap]
    constructor
    · rintro ⟨Q,m,h⟩
      obtain ⟨v,l⟩ := (tapes_iff k Q).mp m
      obtain ⟨r,a,rfl⟩ := List.mem_map.mp h
      refine ⟨valid_snoc v ?_,by rw [List.length_append,l]; rfl⟩
      rw [l]; exact (rowsAt_iff r).mp a
    · rintro ⟨v,l⟩
      have ne : P ≠ [] := by rintro rfl; simp at l
      have e := List.dropLast_append_getLast ne
      have d : P.dropLast.length = k+2 := by rw [List.length_dropLast,l]; rfl
      refine ⟨P.dropLast,(tapes_iff k _).mpr ⟨v.dropLast (by omega),d⟩,List.mem_map.mpr ⟨P.getLast ne,(rowsAt_iff _).mpr ?_,e⟩⟩
      have w : P.length-1 = k+2 := by omega
      have := v.rows (P.length-1) (by omega)
      rw [List.getLast_eq_getElem]
      rw [show k+3 = P.length-1+1 by omega]
      exact this

/-! ## The leaf test -/

def cutS (rec : Pat → Bool) (U : Pat) (i : ℕ) : Bool :=
  decide (0 < i ∧ i < U.length) &&
    ((decide (U = product (U.take i) (unlayer 0 i (U.drop i))) && (rec (U.take i) && rec (unlayer 0 i (U.drop i)))) ||
      (decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i))) && (rec (U.take i) && rec (unlayer 1 i (U.drop i)))))
theorem cutS_eq : cutS = cutC := by
  funext rec U i
  unfold cutS cutC
  cases rec (U.take i) <;> simp

/-- `blkCB` with the shape first. -/
def blkS (lf : Pat → Bool) : ℕ → Pat → Bool
  | 0, _ => false
  | k+1, U => lf U || (decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) && blkS lf k U.dropLast) ||
      (List.range U.length).any (cutS (blkS lf k) U)
theorem blkS_eq (lf : Pat → Bool) : ∀ k, blkS lf k = blkCB lf k
  | 0 => rfl
  | k+1 => by funext U; rw [blkS,blkCB,blkS_eq lf k,cutS_eq]

def leafCS (P : Pat) : Bool := Tool.leafKR Tool.reader P ||
  (decide (P = stem ++ P.drop 3) && blkS Wide.leafBF ((P.drop 3).length+1) (P.drop 3))
/-- **The test for the leaves of `OrdC`.** -/
theorem leafCS_eq : leafCS = leafC := by
  rw [← Wide.leafCF_eq]
  funext P
  rw [leafCS,Wide.leafCF,blkS_eq]

/-- A finished search with this test decides membership in `OrdC`, for every tape. -/
theorem inC_yes (h : askB leafCS k P = some true) : OrdC P := clsC_iff.mp (leafCS_eq ▸ askB_in k h)
theorem inC_no (h : askB leafCS k P = some false) : ¬ OrdC P := fun c => askB_cls (clsC_iff.mpr c) k (leafCS_eq ▸ h)

/-! ## Chains of unary calls -/

/-- The unary calls from `P` lead to `Q` within `k` calls. -/
def walk (Q : Pat) : ℕ → Pat → Bool
  | 0, P => decide (P = Q)
  | k+1, P => decide (P = Q) || match childOf P with
    | some R => walk Q k R
    | none => false

theorem walk_in (q : OrdZ Q) : ∀ (k : ℕ) {P : Pat}, Valid P → walk Q k P = true → OrdZ P
  | 0, P, _, h => by rw [walk,decide_eq_true_eq] at h; exact h ▸ q
  | k+1, P, v, h => by
    rw [walk,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact h ▸ q
    · cases e : childOf P with
      | none => rw [e] at h; cases h
      | some R =>
        rw [e] at h
        have u := childOf_iff.mp e
        exact .back (walk_in q k (raw_call_valid v (Joint.unary_step u)) h) v u

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
