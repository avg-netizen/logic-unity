import LogicUnity.Lanes.AstraC4.SingletonAffineModel

/-! Actual mixed features for three central trits. The empty-tail
offset is tagged by its trit; the anchored tail term is pooled only
when both masks contain a difference. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

inductive RegularMiddleKey where
  | tagged (trit : Fin 3) (key : SingletonAffineKey)
  | shared (suffix left right : List Bool)
  deriving DecidableEq

def regularMiddleKey (c : Fin 3) : SingletonAffineKey → RegularMiddleKey
  | .offset l r => .tagged c (.offset l r)
  | .tail s l r => if 1 ≤ l.count true ∧ 1 ≤ r.count true then
      .shared s l r else .tagged c (.tail s l r)

def regularMiddleTerms (k j : ℕ) (e : PadPoint) : List (RegularMiddleKey × ℕ) :=
  (singletonJointAffineTerms k j [(2,1), (1,2)] e).map
    (fun t => (regularMiddleKey (e.trits.headD 0) t.1,t.2))

def regularMiddleWord (k : ℕ) (e : PadPoint) : List Sym :=
  singletonAffineWord k [tritSym (e.trits.headD 0)] e

end LogicUnity.Lanes.AstraC4
