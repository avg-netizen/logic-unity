import LogicUnity.CrossRepo.BOPathSeriesChain

/-!
# A single finite scan across all of the cones

Different indices are permitted on the two sides. The conclusion
compares the actual ranks of the two final tapes.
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

def live (p : ℕ → Pat) (n : ℕ) := (walk rawStep (root p n) (word n)).isSome

def earlierAt (p : ℕ → Pat) (m n : ℕ) :=
  scan ((word m).length + (word n).length) (root p m) (root p n) (word m) (word n)

def matchAt (p : ℕ → Pat) (m n : ℕ) :=
  live p m && !earlierAt p m n && !earlierAt p n m

theorem Chain.live_iff (h : Chain p f) : live p n = true ↔ ∃ a,names p n a := by
  constructor
  · intro t
    obtain ⟨Q,k⟩ := Option.isSome_iff_exists.mp t
    obtain ⟨a,_,r⟩ := rank_below_reaches (h.rank n.unpair.1)
      (ConeDownJointStack.walk_iff.mp ⟨_,k⟩)
    exact ⟨a,Q,k,r⟩
  rintro ⟨_,Q,k,_⟩
  exact Option.isSome_iff_exists.mpr ⟨Q,k⟩

theorem Chain.lt (h : Chain p f) (r : names p m a) (t : names p n b) :
    earlierAt p m n = true ↔ a < b :=
  scan_iff (h.roots _) (h.roots _) (h.nested _ _) r t le_rfl

theorem Chain.match_iff (h : Chain p f) (t : names p n a) :
    matchAt p m n = true ↔ names p m a := by
  simp only [matchAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,l⟩,q⟩
    obtain ⟨b,r⟩ := h.live_iff.mp v
    have eq : b = a := le_antisymm (le_of_not_gt fun d => q ((h.lt t r).mpr d))
      (le_of_not_gt fun d => l ((h.lt r t).mpr d))
    exact eq ▸ r
  intro r
  exact ⟨⟨h.live_iff.mpr ⟨_,r⟩,fun e => lt_irrefl a ((h.lt r t).mp e)⟩,
    fun e => lt_irrefl a ((h.lt t r).mp e)⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.live_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.lt
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.match_iff
