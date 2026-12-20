import LogicUnity.CrossRepo.BOPathSeriesTapes

/-!
# Coding the union of a strictly nested sequence of literal cones

One address pairs a finite root index with a finite raw path.
The empty word includes the root itself.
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

structure Chain (p : ℕ → Pat) (f : ℕ → O) : Prop where
  pr : Primrec p
  roots : ∀ n, Root (p n)
  rank : ∀ n, HasRankRaw (p n) (f n)
  ordered : ∀ {m n}, m ≤ n → p m <+: p n
  grows : StrictMono fun n => (p n).length

theorem system : Chain Above.tape Above.size := by
  refine ⟨tape_pr,Above.roots,Above.ranks,fun l => Above.prefix_of_le l,?_⟩
  intro m n l
  simp only [Above.tape,List.length_append,Above.climb_len]
  omega

variable {p : ℕ → Pat} {f : ℕ → O}

theorem Chain.nested (h : Chain p f) (m n : ℕ) : Nested (p m) (p n) :=
  (le_total m n).imp (fun t => h.ordered t) (fun t => h.ordered t)

theorem Chain.strict (h : Chain p f) : StrictMono f :=
  fun i j l => (h.nested i j).lt (h.grows l) (h.roots i) (h.roots j)
    (xs:=[]) ⟨p i,rfl,h.rank i⟩ (h.rank j)

theorem Chain.bounded (h : Chain p f) (n : ℕ) : f n < ⨆ j,f j :=
  (h.strict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n+1))

def root (p : ℕ → Pat) (n : ℕ) := p n.unpair.1
def word (n : ℕ) := pathOf n.unpair.2
def pack (m : ℕ) (xs : List ℕ) := Nat.pair m (number xs)
def names (p : ℕ → Pat) (n : ℕ) (a : O) := Result (root p n) (word n) a

theorem pack_iff : names p (pack m xs) a ↔ Result (p m) xs a := by
  simp [names,root,word,pack]

theorem unique (w : names p n a) (v : names p n b) : a = b := Result.unique w v

theorem Chain.bound (h : Chain p f) (t : names p n a) : a ≤ f n.unpair.1 :=
  Result.le t (h.rank _)

theorem Chain.covers (h : Chain p f) : (∃ n, names p n a) ↔ a < ⨆ j,f j := by
  constructor
  · rintro ⟨n,t⟩
    exact (h.bound t).trans_lt (h.bounded _)
  intro l
  obtain ⟨j,d⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨P,e,r⟩ := realize_of_le_rank (h.rank j) d.le
  obtain ⟨xs,u⟩ := ConeDownJointStack.walk_iff.mpr e
  exact ⟨pack j xs,pack_iff.mpr ⟨P,u,r⟩⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.system
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.strict
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.bounded
#print axioms LogicUnity.CrossRepo.BOPath.Series.pack_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.covers
