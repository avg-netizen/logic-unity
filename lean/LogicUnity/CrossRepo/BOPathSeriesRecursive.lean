import LogicUnity.CrossRepo.BOPathSeriesCanonical

/-!
# Primitive recursion and the density of canonical roots

The empty path at level n is the least representative of its own
rank. Its number gives a quadratic bound for the next valid address.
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

theorem word_pr : Primrec word := Primitive.paths.comp (snd.comp Primrec.unpair)

theorem Chain.root_pr (h : Chain p f) : Primrec (root p) :=
  h.pr.comp (fst.comp Primrec.unpair)

theorem Chain.live_pr (h : Chain p f) : Primrec (live p) :=
  option_isSome.comp (Primitive.walks.comp h.root_pr word_pr)

theorem Chain.lt_pr (h : Chain p f) : Primrec₂ (earlierAt p) :=
  Primitive.compare_pr
    (nat_add.comp (list_length.comp (word_pr.comp fst)) (list_length.comp (word_pr.comp snd)))
    (h.root_pr.comp fst) (h.root_pr.comp snd) (word_pr.comp fst) (word_pr.comp snd)

theorem Chain.match_pr (h : Chain p f) : Primrec₂ (matchAt p) :=
  Primrec.and.comp
    (Primrec.and.comp (h.live_pr.comp fst) (Primrec.not.comp h.lt_pr))
    (Primrec.not.comp (h.lt_pr.comp snd fst))

theorem Chain.canon_pr (h : Chain p f) : Primrec (canon p) :=
  list_findIdx (list_range.comp Primrec.succ) (h.match_pr.comp snd fst).to₂

theorem Chain.good_pr (h : Chain p f) : Primrec (good p) :=
  Primrec.and.comp h.live_pr (Primrec.eq.comp h.canon_pr Primrec.id).decide

def baseCode (n : ℕ) := Nat.pair n 0

theorem baseCode_eq (n : ℕ) : baseCode n = n*n+n := by simp [baseCode,Nat.pair]

theorem baseCode_mono : StrictMono baseCode := fun _ _ l => Nat.pair_lt_pair_left 0 l

theorem Chain.first (h : Chain p f) (n : ℕ) : least p (baseCode n) (f n) := by
  refine ⟨pack_iff (m:=n) (xs:=[]) |>.mpr ⟨_,rfl,h.rank _⟩,?_⟩
  intro j w
  refine (baseCode_mono.monotone (h.strict.le_iff_le.mp (h.bound w))).trans ?_
  have s : StrictMono (Nat.pair j.unpair.1) := fun _ _ l => Nat.pair_lt_pair_right _ l
  exact (s.monotone (Nat.zero_le j.unpair.2)).trans_eq (Nat.pair_unpair j)

theorem Chain.first_ok (h : Chain p f) (n : ℕ) : good p (baseCode n) = true :=
  h.good_iff.mpr ⟨_,h.first n⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.lt_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.canon_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.good_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.baseCode_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.first
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.first_ok
