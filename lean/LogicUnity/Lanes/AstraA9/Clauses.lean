import LogicUnity.Lanes.AstraA9.Frontier
import LogicUnity.CrossRepo.RawUnderExact
import LogicUnity.CrossRepo.RawPairEncoding
import LogicUnity.CrossRepo.RawShortRanked

namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}

def EntryClosure : Prop :=
  ∀ P x y k, Book P → P.length+1=k → Live P (.link x y) →
    Under Floor.F (P++[w4 x y k]) → Raw.case (P++[w4 x y k])=.M → Ranked P →
    Ranked (P++(span P y k).map (mapRow (single x y y k)))

/-- P is the strict prefix including the root. The pair is always M. -/
def PairClosure : Prop :=
  ∀ P H x y z i, Book P → P=H++[w5 x y z i] →
    Under Floor.F (P++[w4 z i (i+1)]) → Ranked P →
    Ranked (frame H x y z i++[w7 x y z i])

def RootClosure : Prop :=
  ∀ P x y z k, Book P → P.length+1=k → Live P (.level x y z) →
    Under Floor.F (P++[w5 x y z k]) → Raw.case (P++[w5 x y z k])=.M → Ranked P →
    Ranked (P++(span P y z).map (mapRow (single x y z k)))

def NodeClosure : Prop :=
  ∀ P x y z j k, Book P → P.length+1=k → Live P (.level x y z) → z<j →
    Live P (.aim j) → Under Floor.F (P++[w6 x y z j k]) →
    Raw.case (P++[w6 x y z j k])=.M → Ranked P →
    Ranked (P++(span P y z).map (mapRow (single x y j k)))

theorem small_split : SmallClosure ↔ EntryClosure ∧ PairClosure ∧ RootClosure ∧ NodeClosure := by
  constructor
  · intro s
    refine ⟨?_,?_,?_,?_⟩
    · intro P x y k b e l u c a
      exact (ranked_iff_child (under_floor _ u).valid c (M_entry b l e c).1).mp
        (s _ _ b (.entry e l) u c a)
    · rintro _ H x y z i b rfl u a
      obtain ⟨p,e,l⟩ := b.rootEnd
      have c := pair_case p l e
      exact (ranked_iff_child (under_floor _ u).valid c (M_pair p l e)).mp
        (s _ _ b (.pair (by simp only [List.length_append,List.length_singleton,e])
          ⟨_,_,_,rfl⟩) u c a)
    · intro P x y z k b e l u c a
      exact (ranked_iff_child (under_floor _ u).valid c (M_w5 b l e c).1).mp
        (s _ _ b (.root e l) u c a)
    · intro P x y z j k b e l d v u c a
      exact (ranked_iff_child (under_floor _ u).valid c (M_w6 b l d v e c).1).mp
        (s _ _ b (.node e l d v) u c a)
  rintro ⟨entry,pair,root,node⟩ P r b t u c a
  have pay {Q : Pat} := ranked_iff_child (Q:=Q) (under_floor _ u).valid c
  cases t with
  | entry e l => exact (pay (M_entry b l e c).1).mpr (entry _ _ _ _ b e l u c a)
  | pair _ t =>
    obtain ⟨H,x,y,rfl⟩ := t
    obtain ⟨p,e,l⟩ := b.rootEnd
    exact (pay (M_pair p l e)).mpr (pair _ _ _ _ _ _ b rfl u a)
  | root e l => exact (pay (M_w5 b l e c).1).mpr (root _ _ _ _ _ b e l u c a)
  | node e l d v =>
    exact (pay (M_w6 b l d v e c).1).mpr (node _ _ _ _ _ _ b e l d v u c a)

open RawPairWords RawPairEncoding

theorem short_book (p : Book P) (s : ∀ r∈P, r.1.length≤4) : Ranked P :=
  RawShortRanked.short_patterns_ranked _ p.valid s

theorem short_child (p : Book P) (s : ∀ r∈P, r.1.length≤4) (l : Line P r)
    (c : Raw.case (P++[r])=.M) (m : M (P++[r])=some Q) : Ranked Q :=
  (ranked_iff_child (p.snoc l).valid c m).mp
    (RawShortRanked.short_prefix_ranked _ (p.snoc l).valid (by rw [List.dropLast_concat]; exact s))

theorem encoded_entry (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (c : Raw.case (P++[w4 x y k])=.M) {w : Word} (enc : P=encode w) (ok : Allowed w) :
    Ranked (P++(span P y k).map (mapRow (single x y y k))) := by
  apply (ranked_iff_child (p.snoc (.entry e l)).valid c (M_entry p l e c).1).mp
  have a := l.edgeOrd p
  have d : y≤P.length := l.le
  have len : P.length=w.length+2 := by simp [enc,encode,rows_len,base]
  have eq : P++[w4 x y k]=encode (w++[.pair x y]) := by
    rw [enc,encode,encode,rows_append,←List.append_assoc,show 3+w.length=k by omega]
    rfl
  rw [eq]
  apply pair_patterns_ranked
  intro j fit
  by_cases h : j<w.length
  · rw [List.getElem_append_left h]
    exact ok j h
  rw [List.getElem_append_right (by omega)]
  simp only [List.length_append,List.length_singleton] at fit
  have : j=w.length := by omega
  subst j
  simp only [Nat.sub_self,List.getElem_cons_zero,AllowedL]
  omega

#print axioms small_split
#print axioms short_book
#print axioms short_child
#print axioms encoded_entry
end LogicUnity.Lanes.AstraA9
