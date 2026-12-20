import LogicUnity.CrossRepo.BOPathSeriesOrder

/-!
# A primitive recursive order of type C times ε₀

The n-th root is its own canonical name. Both root positions and
the height of each successfully evaluated path are computed as
indices in this same relation.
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

open Above (tape size power top)
open Alexander313.Carlson (coreBound)

abbrev below := precedes tape

instance standard : IsWellOrder ℕ below := system.well

theorem primitive : PrimrecRel below := system.precedes_pr

theorem order_type : Ordinal.type below = coreBound * ε₀ :=
  system.exact_type.trans Above.sup_size

theorem position (n : ℕ) : Ordinal.typein below n = system.val n := system.exact_pos n

def atRoot (n : ℕ) := index tape (baseCode n)

theorem atRoot_pr : Primrec atRoot :=
  system.index_pr.comp (Primrec₂.natPair.comp Primrec.id (const 0))

theorem atRoot_spec (n : ℕ) : select tape (atRoot n) = baseCode n :=
  system.select_index (system.first_ok n)

theorem atRoot_pos (n : ℕ) : Ordinal.typein below (atRoot n) = coreBound * power n := by
  rw [position]
  have e := (system.rep (atRoot n)).1
  rw [atRoot_spec] at e
  exact unique e (system.first n).1

theorem atRoot_cofinal (i : ℕ) : ∃ n, below i (atRoot n) := by
  obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp (system.val_lt i)
  refine ⟨n,system.ord.mpr ?_⟩
  rw [← position (atRoot n),atRoot_pos]
  exact l

theorem atRoot_bound (n : ℕ) : n ≤ atRoot n ∧ atRoot n ≤ n*n+n := by
  have e := system.bounds (atRoot n)
  rw [atRoot_spec] at e
  exact ⟨baseCode_mono.le_iff_le.mp e.2,e.1.trans_eq (baseCode_eq n)⟩

theorem path_pos (e : walk rawStep (tape n) xs = some P) (r : HasRankRaw P a) :
    Ordinal.typein below (encode tape (pack n xs)) = a := by
  rw [position]
  exact system.encoded (pack_iff.mpr ⟨P,e,r⟩)


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.primitive
#print axioms LogicUnity.CrossRepo.BOPath.Series.order_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.position
#print axioms LogicUnity.CrossRepo.BOPath.Series.atRoot_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.atRoot_pos
#print axioms LogicUnity.CrossRepo.BOPath.Series.atRoot_cofinal
#print axioms LogicUnity.CrossRepo.BOPath.Series.atRoot_bound
#print axioms LogicUnity.CrossRepo.BOPath.Series.path_pos
