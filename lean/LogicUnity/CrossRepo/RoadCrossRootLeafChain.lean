import LogicUnity.CrossRepo.RoadCrossRootLeafHalt
import LogicUnity.CrossRepo.RawCompletionCost

/-!
# CROSS-ROOT: the images along a chain of unary calls

* `growL L = 2 L (2 L + 1)`. **`M_length_le`**: a transient call takes a valid tape with `L` rows to
  one with at most `growL L` rows. `uch k P`: the image after `k` unary calls (deletion, transient,
  successor). **`uch_length`**: it has at most `growL^[k] |P|` rows.
* `uch_ends`: on a valid ranked tape the chain ends. `moves P h`: the number of its calls, by
  search. **`chain_images`**: every image on the chain has at most `growL^[moves] |P|` rows.
* **`uniform_moves`**: a number for each `L` bounds the calls of all ranked tapes with at most `L`
  rows. It exists because there are finitely many such tapes; no value is computed.
* `OrdL.chain`: a tape whose chain meets the class lies in the class.

The length is bounded from the tape and the number of calls. The number of calls is found by
search.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff)
open RawCompletionCost (rowCost total M_cost)
variable {P Q R : Pat} {x y : O} {j k L : ℕ}

/-! ## The length of one image -/

theorem optMap_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β},
    optMap f l = some r → r.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    rw [optMap] at h
    split at h
    next y ys _ e => cases h; rw [List.length_cons,List.length_cons,optMap_length e]
    next => cases h

theorem copied_length (h : copied P = some Q) : Q.length ≤ 2*P.length := by
  unfold copied at h
  split at h
  · cases h
  split at h
  · cases h
  unfold copiedWith at h
  split at h
  · cases h
  obtain ⟨r,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have := optMap_length e
  rw [List.length_append,this,List.length_take,List.length_drop,List.length_dropLast]
  omega

theorem chainXs_length (P : Pat) (lo : ℕ) : ∀ f z, (chainXs P lo f z).length ≤ f+1
  | 0, _ => le_rfl
  | f+1, z => by
    rw [chainXs]
    split
    · rw [List.length_cons]; exact Nat.succ_le_succ (chainXs_length P lo f _)
    · exact Nat.succ_le_succ (Nat.zero_le _)

theorem rowCost_le (v : Valid P) {i : ℕ} (l : i < P.length) : rowCost P i ≤ P.length := by
  simp only [rowCost,List.getD_eq_getElem _ _ l]
  split
  next s =>
    have b := (gap_bounds (v.rows i l) s).2.1
    have c := chainXs_length P (gapLo P[i]) (gapHi P[i]) (gapHi P[i])
    unfold inserted
    rw [List.length_dropLast,List.length_drop]
    omega
  next => exact Nat.zero_le _

theorem total_le (v : Valid P) : ∀ n, n ≤ P.length → total P n ≤ n*P.length
  | 0, _ => Nat.zero_le _
  | n+1, l => by
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (total_le v n (by omega)) (rowCost_le v (by omega))

def growL (L : ℕ) : ℕ := 2*L*(2*L+1)

theorem growL_mono {L M : ℕ} (h : L ≤ M) : growL L ≤ growL M :=
  Nat.mul_le_mul (by omega) (by omega)

theorem growL_ge (L : ℕ) : L ≤ growL L := by
  unfold growL
  exact (by omega : L ≤ 2*L).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- **The rows of the image of a transient call.** -/
theorem M_length_le (v : Valid P) (h : M P = some Q) : Q.length ≤ growL P.length := by
  obtain ⟨C,c,e⟩ := M_cost v h
  have a := copied_length c
  have b := total_le (copied_valid v c) C.length le_rfl
  rw [e]
  unfold growL
  calc C.length + total C C.length ≤ C.length*(C.length+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul a (by omega)

/-! ## Chains -/

/-- The image after `k` unary calls. -/
def uch : ℕ → Pat → Option Pat
  | 0, P => some P
  | k+1, P => (childOf P).bind (uch k)

theorem childOf_step (h : childOf P = some Q) : rawStep P 0 = some Q :=
  Joint.unary_step (childOf_iff.mp h)

theorem childOf_length (v : Valid P) (h : childOf P = some Q) : Q.length ≤ growL P.length := by
  have g := growL_ge P.length
  rcases childOf_iff.mp h with ⟨_,rfl⟩|⟨_,e⟩|⟨_,rfl⟩
  · rw [List.length_dropLast]; omega
  · exact M_length_le v e
  · rw [List.length_dropLast]; omega

/-- **The rows of every image, from the tape and the number of calls.** -/
theorem uch_length : ∀ (k : ℕ) {P Q : Pat}, Valid P → uch k P = some Q →
    Q.length ≤ growL^[k] P.length
  | 0, _, _, _, h => by cases h; exact le_rfl
  | k+1, P, Q, v, h => by
    obtain ⟨R,c,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Function.iterate_succ_apply]
    exact (uch_length k (raw_call_valid v (childOf_step c)) h).trans
      ((show Monotone growL from fun _ _ => growL_mono).iterate k (childOf_length v c))

theorem uch_ends (v : Valid P) (r : Ranked P) : ∃ k, uch k P = none := by
  have a := (ranked_iff_acc v).mp r
  clear r
  induction a with
  | intro P _ ih =>
    cases e : childOf P with
    | none => exact ⟨1,by rw [uch,e]; rfl⟩
    | some Q =>
      have s := childOf_step e
      obtain ⟨k,h⟩ := ih Q ⟨0,s⟩ (raw_call_valid v s)
      exact ⟨k+1,by rw [uch,e]; exact h⟩

theorem uch_none : ∀ {j k : ℕ}, j ≤ k → ∀ {P : Pat}, uch j P = none → uch k P = none
  | 0, _, _, _, h => by cases h
  | j+1, 0, l, _, _ => absurd l (by omega)
  | j+1, k+1, l, P, h => by
    rw [uch] at h ⊢
    cases e : childOf P with
    | none => rfl
    | some Q => rw [e] at h; exact uch_none (by omega) (P:=Q) h

/-- The number of images on the chain of `P`, itself included. Found by search. -/
def moves (P : Pat) (h : ∃ k, uch k P = none) : ℕ := Nat.find h

/-- **All images on the chain are bounded by the tape and the number found.** -/
theorem chain_images (v : Valid P) (h : ∃ k, uch k P = none) (e : uch k P = some Q) :
    k < moves P h ∧ Q.length ≤ growL^[moves P h] P.length := by
  have l : k < moves P h := by
    by_contra c
    have := uch_none (not_lt.mp c) (Nat.find_spec h)
    rw [e] at this; cases this
  refine ⟨l,(uch_length k v e).trans ?_⟩
  exact Function.monotone_iterate_of_id_le (f:=growL) (fun L => growL_ge L) l.le _

/-- A tape whose chain meets the class lies in the class. -/
theorem OrdL.chain : ∀ (k : ℕ) {P Q : Pat}, Valid P → uch k P = some Q → OrdL Q → OrdL P
  | 0, _, _, _, h, q => by cases h; exact q
  | k+1, _, _, v, h, q => by
    obtain ⟨R,c,h⟩ := Option.bind_eq_some_iff.mp h
    exact .back (OrdL.chain k (raw_call_valid v (childOf_step c)) h q) v (childOf_iff.mp c)

/-- The same for `OrdZ`. -/
theorem OrdZ.chain : ∀ (k : ℕ) {P Q : Pat}, Valid P → uch k P = some Q → OrdZ Q → OrdZ P
  | 0, _, _, _, h, q => by cases h; exact q
  | k+1, _, _, v, h, q => by
    obtain ⟨R,c,h⟩ := Option.bind_eq_some_iff.mp h
    exact .back (OrdZ.chain k (raw_call_valid v (childOf_step c)) h q) v (childOf_iff.mp c)

theorem finite_tapes (L : ℕ) : {P : Pat | Valid P ∧ P.length ≤ L}.Finite := by
  by_contra c
  obtain ⟨t,s,e⟩ := Set.Infinite.exists_subset_card_eq c (validBound L+1)
  have := nodup_valid_length_le (L:=L) t.nodup_toList fun P h => s (by simpa using h)
  rw [Finset.length_toList] at this
  omega

/-- **A bound by the number of rows exists** for all ranked tapes; it is not computed here. -/
theorem uniform_moves (L : ℕ) : ∃ B, ∀ P, Valid P → Ranked P → P.length ≤ L → uch B P = none := by
  have f := (finite_tapes L).subset (show {P : Pat | (Valid P ∧ P.length ≤ L) ∧ Ranked P} ⊆ _ from fun _ h => h.1)
  have each : ∀ P : Pat, ∃ k, (Valid P ∧ P.length ≤ L) ∧ Ranked P → uch k P = none := fun P => by
    by_cases c : (Valid P ∧ P.length ≤ L) ∧ Ranked P
    · obtain ⟨k,h⟩ := uch_ends c.1.1 c.2
      exact ⟨k,fun _ => h⟩
    · exact ⟨0,fun h => absurd h c⟩
  choose g hg using each
  refine ⟨f.toFinset.sup g,fun P v r l => ?_⟩
  exact uch_none (Finset.le_sup (f:=g) (f.mem_toFinset.mpr ⟨⟨v,l⟩,r⟩)) (hg P ⟨⟨v,l⟩,r⟩)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.M_length_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uch_length
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.chain_images
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uniform_moves
