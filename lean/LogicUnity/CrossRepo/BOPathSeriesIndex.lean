import LogicUnity.CrossRepo.BOPathSeriesEnumerate

/-!
# Inverting the enumeration and normalizing a raw address

All searches have explicit bounds. On a live address the output index
names exactly the same rank as the original finite walk.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

variable {p : ℕ → Pat} {f : ℕ → O}

def index (p : ℕ → Pat) (k : ℕ) :=
  (List.range (k+1)).findIdx fun i => decide (k ≤ select p i)

def encode (p : ℕ → Pat) (k : ℕ) := index p (canon p k)

theorem Chain.index_pr (h : Chain p f) : Primrec (index p) :=
  list_findIdx (list_range.comp Primrec.succ)
    (nat_le.decide.comp fst (h.select_pr.comp snd)).to₂

theorem Chain.encode_pr (h : Chain p f) : Primrec (encode p) :=
  h.index_pr.comp h.canon_pr

theorem Chain.index_le (h : Chain p f) : index p k ≤ n ↔ k ≤ select p n := by
  have e : ∃ i, k ≤ select p i := ⟨_,(h.bounds k).1⟩
  have v : Nat.find e < (List.range (k+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e (h.bounds k).1)
  have eq : index p k = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨decide_eq_true (Nat.find_spec e),fun _ l => decide_eq_false (Nat.find_min e l)⟩
  rw [eq]
  exact ⟨fun l => (Nat.find_spec e).trans (h.mono.monotone l),fun t => Nat.find_min' e t⟩

theorem Chain.index_select (h : Chain p f) (n : ℕ) : index p (select p n) = n :=
  le_antisymm (h.index_le.mpr le_rfl) (h.mono.le_iff_le.mp (h.index_le.mp le_rfl))

theorem Chain.select_index (h : Chain p f) (v : good p k = true) :
    select p (index p k) = k := by
  refine le_antisymm ?_ (h.index_le.mp le_rfl)
  generalize e : index p k = n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have l : select p n < k := lt_of_not_ge fun t =>
      Nat.not_succ_le_self n (e.symm.trans_le (h.index_le.mpr t))
    rw [select_step]
    exact (h.next_iff _).2.2 _ l v

theorem Chain.encode_correct (h : Chain p f) (t : names p n a) :
    least p (select p (encode p n)) a := by
  have l := h.least_canon t
  rw [encode,h.select_index (h.good_iff.mpr ⟨_,l⟩)]
  exact l


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.encode_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.index_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.index_select
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.select_index
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.encode_correct
