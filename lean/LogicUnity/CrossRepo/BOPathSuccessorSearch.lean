import LogicUnity.CrossRepo.BOPathSuccessorComparison
import LogicUnity.CrossRepo.BOPathPrimitiveCodes

/-!
# Deciding which numbers name a successor call

A successful walk ending in a successor call has a ranked child
whenever the starting pattern is ranked. Only the comparison
of two such names uses stability.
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

open Primrec
open Notation (pathOf number path_number number_path)

def names (P : Pat) (n : ℕ) (a : O) := Names P (pathOf n) a

def lastTag (Q : Option Pat) := Primitive.tag (Raw.case (Q.getD []))

def live (P : Pat) (n : ℕ) := decide (lastTag (walk rawStep P (pathOf n))=2)

def earlierAt (P : Pat) (m n : ℕ) := earlier P (pathOf m) (pathOf n)

def matchAt (P : Pat) (m n : ℕ) := live P m && !earlierAt P m n && !earlierAt P n m

theorem tag_iff (Q : Option Pat) : lastTag Q=2 ↔ ∃ R, Q=some R ∧ Raw.case R=.successor := by
  cases Q with
  | none => exact iff_of_false (by decide) (by simp)
  | some q =>
    have tag : lastTag (some q)=2 ↔ Raw.case q=.successor := by
      change Primitive.tag (Raw.case q)=2 ↔ _
      cases Raw.case q <;> decide
    rw [tag]
    exact ⟨fun h=>⟨q,rfl,h⟩,fun ⟨_,e,r⟩=>(Option.some.inj e).symm ▸ r⟩

theorem live_of_ranked (h : Ranked P) : live P n=true ↔ ∃ a, names P n a := by
  rw [live,decide_eq_true_eq,tag_iff]
  constructor
  · rintro ⟨Q,w,c⟩
    obtain ⟨_,g⟩ := h
    obtain ⟨_,_,r⟩ := DotConeDescent.rank_below_walk g w
    have e : rawStep Q 0=some Q.dropLast := by simp [rawStep,c]
    obtain ⟨_,_,u⟩ := rank_below_call r ⟨_,e⟩
    exact ⟨_,Q,w,c,u⟩
  rintro ⟨_,Q,w,c,_⟩
  exact ⟨Q,w,c⟩

theorem Ready.live_iff (h : Ready P) : live P n=true ↔ ∃ a,names P n a :=
  live_of_ranked h.ranked

theorem Ready.lt (h : Ready P) (r : names P m a) (t : names P n b) :
    earlierAt P m n = true ↔ a < b := earlier_iff h r t

theorem Ready.match_iff (h : Ready P) (t : names P n a) :
    matchAt P m n = true ↔ names P m a := by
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

theorem named (r : HasRankRaw P a) : (∃ n, names P n b) ↔ b<a := by
  refine ⟨fun ⟨_,t⟩=>Names.lt t r,fun l=>?_⟩
  obtain ⟨xs,z⟩ := exists_name r l
  exact ⟨number xs,by rw [names,path_number];exact z⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.tag_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.live_of_ranked
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.live_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.lt
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.match_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.named
