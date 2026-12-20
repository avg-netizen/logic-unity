import LogicUnity.CrossRepo.JointPinsFullLimitObject

/-!
Functor laws for the bounded quotient

Reindexing changes only the real labels. It is a strict order embedding
and is independent of the chosen presentation.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}

theorem map_id (x : State X) : map (idEmb X) x = x := by
  exact Prod.ext (show x.1.map (Function.Embedding.refl X) = x.1 from Finset.map_refl) rfl

theorem map_comp (g : Y ↪o Z) (f : X ↪o Y) (x : State X) :
    map (compEmb g f) x = map g (map f x) := by
  rw [map,map,map,Finset.map_map]
  rfl

theorem adm_map (e : X ↪o Y) (w : Admissible z v₀) : Admissible z (map (widen e) v₀) := by
  refine ⟨(bounded_map z _ _).mpr w.1,?_⟩
  rw [active_map]
  intro a m
  obtain ⟨b,l,rfl⟩ := Finset.mem_map.mp m
  obtain ⟨x,rfl⟩ := w.2 _ l
  exact ⟨e x,rfl⟩

def actRaw (e : X ↪o Y) (x : RawName z X) : RawName z Y :=
  ⟨map (widen e) x.val,adm_map e x.property⟩

noncomputable def relabel (z : D.A) (e : X ↪o Y) : Obj z X ↪o Obj z Y :=
  OrderEmbedding.ofStrictMono (fun x => name (actRaw e (rep x))) (by
    intro x y l
    exact (name_lt _ _).mpr ((less_map z (widen e) _ _).mpr ((rep_lt _ _).mp l)))

theorem relabel_name (e : X ↪o Y) (x : RawName z X) :
    relabel z e (name x) = name (actRaw e x) :=
  (name_eq _ _).mpr ((twin_map z (widen e) _ _).mpr (rep_name x))

theorem relabel_id (x : Obj z X) : relabel z (idEmb X) x = x := by
  have h : actRaw (idEmb X) (rep x) = rep x :=
    Subtype.ext (show map (widen (idEmb X)) (rep x).val = (rep x).val from by rw [widen_id,map_id])
  exact (congrArg name h).trans (name_rep x)

theorem relabel_comp (g : Y ↪o Z) (f : X ↪o Y) (x : Obj z X) :
    relabel z (compEmb g f) x = relabel z g (relabel z f x) := by
  change name (actRaw _ (rep x)) = relabel z g (name (actRaw f (rep x)))
  rw [relabel_name]
  apply congrArg name
  apply Subtype.ext
  change map (widen (compEmb g f)) _ = map _ (map _ _)
  rw [widen_comp,map_comp]

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.map_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.map_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.adm_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relabel_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relabel_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relabel_comp
