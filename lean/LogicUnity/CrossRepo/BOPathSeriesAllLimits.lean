import LogicUnity.CrossRepo.BOPathSeriesReserve

/-!
# Every nonzero limit rank in a stable deletion-free cone gives an exact primitive recursive order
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

open Ordinal
open LogicUnity.TrackA

def children (P : Pat) (n : ℕ) := (E P (n+1)).getD []

theorem children_pr (P : Pat) : Primrec (children P) :=
  option_getD.comp (Primitive.expansion.comp (const P) Primrec.succ) (const [])

theorem limit_chain (v : Root P) (l : Raw.case P=.limit) (r : HasRankRaw P a) :
    ∃ f, Chain (children P) f ∧ a=⨆ n,f n := by
  obtain ⟨f,q,w,d,g⟩ := Above.Product.rank_lim l r
  have k (n : ℕ) : children P n=q n := by rw [children,d];rfl
  have t (n : ℕ) : E P (n+1)=some (children P n) := by rw [k];exact d _
  refine ⟨f,⟨children_pr P,?_,?_,?_,?_⟩,w⟩
  · intro n
    exact v.child (i:=n) (by simpa [rawStep,l] using t n)
  · intro n
    rw [k];exact g _
  · intro i j u
    exact DotConeDescent.E_prefix_at (Nat.succ_le_succ u) (t _) (t _)
  apply strictMono_nat_of_lt_succ
  intro n
  exact longer v.valid l (t n) (t (n+1))

theorem at_limit (v : Root P) (r : HasRankRaw P a) (l : Order.IsSuccLimit a) :
    ∃ Q f, Reaches P Q ∧ Raw.case Q=.limit ∧ Chain (children Q) f ∧ a=⨆ n,f n := by
  induction r with
  | zero _ => exact False.elim (l.ne_bot rfl)
  | del z _ _ => exact False.elim (v.free.here z)
  | @succ P a _ _ _ => exact False.elim ((l.add_one_lt (lt_add_one a)).false)
  | @lim P f q c e d _ =>
    obtain ⟨g,t,h⟩ := limit_chain v c (.lim f q c e d)
    exact ⟨_,_,.refl _,c,t,h⟩
  | @trans P R b c e _ ih =>
    have z : rawStep P 0=some R := by simpa [rawStep,c] using e
    obtain ⟨Q,f,b,g,t,h⟩ := ih (v.child z) l
    exact ⟨Q,f,.tail b ⟨_,z⟩,g,t,h⟩

theorem limit_numeric (v : Root P) (r : HasRankRaw P a) (l : Order.IsSuccLimit a) :
    ∃ Q, Reaches P Q ∧ PrimrecRel (precedes (children Q)) ∧
      ∃ w : IsWellOrder ℕ (precedes (children Q)), @Ordinal.type ℕ (precedes (children Q)) w=a := by
  obtain ⟨Q,f,s,_,h,t⟩ := at_limit v r l
  letI := h.well
  exact ⟨Q,s,h.precedes_pr,h.well,h.exact_type.trans t.symm⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.children_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.limit_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.at_limit
#print axioms LogicUnity.CrossRepo.BOPath.Series.limit_numeric
