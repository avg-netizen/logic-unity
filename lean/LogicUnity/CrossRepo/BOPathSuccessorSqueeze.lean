import LogicUnity.CrossRepo.BOPathSuccessorFibers

/-!
# Exact order type with finite fibers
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


variable {f : ℕ → O} {r : ℕ → ℕ → Prop}

theorem Padding.well (h : Padding a f) (e : Breaks r f) : IsWellOrder ℕ r :=
  (h.embedding e).some.isWellOrder

theorem Padding.section (h : Padding a f) (e : Breaks r f) :
    Nonempty (((· < ·) : Set.Iio a → _ → Prop) ↪r r) := by
  choose g t using (fun x : Set.Iio a=>h.onto x.1 x.2)
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · intro x y l
    exact Subtype.ext ((t x).symm.trans ((congrArg f l).trans (t y)))
  intro x y
  change r (g x) (g y) ↔ x.1<y.1
  rw [e,t,t]
  refine ⟨fun v=>v.resolve_right ?_,Or.inl⟩
  rintro ⟨q,l⟩
  exact l.ne (congrArg g (Subtype.ext q))

theorem Padding.exact (h : Padding a f) (e : Breaks r f) [IsWellOrder ℕ r] :
    Ordinal.type r=a := by
  let u := Ordinal.ToType.mk (o:=a) |>.toRelIsoLT
  exact le_antisymm
    (((h.embedding e).some.trans u.toRelEmbedding).ordinal_type_le.trans_eq (Ordinal.type_toType _))
    ((Ordinal.type_toType a).symm.trans_le
      (u.symm.toRelEmbedding.trans (h.section e).some).ordinal_type_le)

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Padding.well
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Padding.section
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Padding.exact
