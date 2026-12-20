import LogicUnity.CrossRepo.BOPathCompare

/-!
# Successor addresses for every ordinal below any raw rank

A name for a is a finite path to a successor call of rank a+1.
Its immediate child has rank a. This uses the literal recursion
for every constructor, including deletion and the transient case.
No stability or validity assumption is needed for coverage.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


def Names (P : Pat) (xs : List ℕ) (a : O) :=
  ∃ Q, walk rawStep P xs=some Q ∧ Raw.case Q=.successor ∧ HasRankRaw Q.dropLast a

theorem Names.result (t : Names P xs a) : Result P xs (a+1) := by
  obtain ⟨Q,w,c,r⟩ := t
  exact ⟨Q,w,.succ c r⟩

theorem Names.lt (t : Names P xs b) (r : HasRankRaw P a) : b<a :=
  (lt_add_one b).trans_le (t.result.le r)

theorem Names.unique (t : Names P xs a) (v : Names P xs b) : a=b := by
  obtain ⟨Q,w,_,r⟩ := t
  obtain ⟨R,u,_,s⟩ := v
  have e := Option.some.inj (u.symm.trans w)
  subst R
  exact hasRankRaw_unique r s

theorem Names.nil (t : Names P [] a) : Raw.case P=.successor ∧ HasRankRaw P.dropLast a := by
  obtain ⟨Q,w,c,r⟩ := t
  exact (Option.some.inj w).symm ▸ And.intro c r

theorem Names.tail (t : Names P (i::xs) a) :
    ∃ Q, rawStep P i=some Q ∧ Names Q xs a := by
  obtain ⟨R,e,c,r⟩ := t
  obtain ⟨Q,q,f⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨Q,q,R,f,c,r⟩

theorem Names.cons (t : Names Q xs a) (e : rawStep P i=some Q) :
    Names P (i::xs) a := by
  obtain ⟨R,w,c,r⟩ := t
  exact ⟨R,by simp [walk,e,w],c,r⟩

theorem exists_name (r : HasRankRaw P a) (l : b<a) : ∃ xs, Names P xs b := by
  induction r with
  | zero => exact (not_lt_zero l).elim
  | del c _ ih =>
    obtain ⟨xs,h⟩ := ih l
    exact ⟨0::xs,h.cons (by simp [rawStep,c])⟩
  | @succ P a c r ih =>
    rcases (Order.lt_succ_iff.mp l).eq_or_lt with e|d
    · subst b
      exact ⟨[],P,rfl,c,r⟩
    obtain ⟨xs,h⟩ := ih d
    exact ⟨0::xs,h.cons (by simp [rawStep,c])⟩
  | lim f q c e _ ih =>
    obtain ⟨j,d⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨xs,h⟩ := ih j d
    exact ⟨j::xs,h.cons (by simpa [rawStep,c] using e j)⟩
  | trans c e _ ih =>
    obtain ⟨xs,h⟩ := ih l
    exact ⟨0::xs,h.cons (by simp [rawStep,c,e])⟩

theorem coverage (r : HasRankRaw P a) : (∃ xs, Names P xs b) ↔ b<a :=
  ⟨fun ⟨_,t⟩=>t.lt r,exists_name r⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.result
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.lt
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.unique
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.nil
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.tail
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Names.cons
#print axioms LogicUnity.CrossRepo.BOPath.Successor.exists_name
#print axioms LogicUnity.CrossRepo.BOPath.Successor.coverage
