import LogicUnity.CrossRepo.BOPathSuccessorCanonical

/-!
# Primitive recursion uniformly in the input pattern

The pattern can vary independently of both compared numbers.
None of the algorithms uses a proof of stability or a rank witness.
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

variable {X : Type} [Primcodable X] {p : X → Pat} {u v : X → ℕ}

theorem live_pr (s : Primrec p) (t : Primrec u) : Primrec fun x=>live (p x) (u x) :=
  (Primrec.eq.comp (Primitive.case_pr.comp
    (option_getD.comp (Primitive.walks.comp s (Primitive.paths.comp t)) (const []))) (const 2)).decide

theorem earlier_pr (s : Primrec p) (t : Primrec u) (r : Primrec v) :
    Primrec fun x=>earlierAt (p x) (u x) (v x) :=
  Primitive.earlier_pr s (Primitive.paths.comp t) (Primitive.paths.comp r)

theorem match_pr (s : Primrec p) (t : Primrec u) (r : Primrec v) :
    Primrec fun x=>matchAt (p x) (u x) (v x) :=
  Primrec.and.comp
    (Primrec.and.comp (live_pr s t) (Primrec.not.comp (earlier_pr s t r)))
    (Primrec.not.comp (earlier_pr s r t))

theorem canon_pr (s : Primrec p) (t : Primrec u) :
    Primrec fun x=>canon (p x) (u x) :=
  list_findIdx (list_range.comp (Primrec.succ.comp t))
    (match_pr (s.comp fst) snd (t.comp fst)).to₂

theorem good_pr (s : Primrec p) (t : Primrec u) :
    Primrec fun x=>good (p x) (u x) :=
  Primrec.and.comp (live_pr s t) (Primrec.eq.comp (canon_pr s t) t).decide

theorem uniform : Primrec₂ good ∧ Primrec₂ canon ∧
    Primrec (fun q : Pat × ℕ × ℕ=>earlierAt q.1 q.2.1 q.2.2) :=
  ⟨good_pr fst snd,canon_pr fst snd,earlier_pr fst (fst.comp snd) (snd.comp snd)⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.live_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.earlier_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.match_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.canon_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.good_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.uniform
