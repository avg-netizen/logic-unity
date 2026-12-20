import LogicUnity.CrossRepo.JointPinsFullLimitAnchor

/-!
Realization inside an arbitrary predilator

Only strict increase and the omission equations are imposed. In every
realization the supports are forced by consecutive omissions.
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
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}

structure Faces (z : D.A) (E : Predilator) (g : ℕ → E.obj ℕ) : Prop where
  mono : StrictMono g
  eqn : ∀ i n, E.map (skipEmb i) (g n) = g (step z i n)

theorem own (z : D.A) : Faces z (pred z) (anchor z) :=
  ⟨anchor_mono z,anchor_step z⟩

theorem map_essential (E : Predilator) (x : E.obj X) (e d : X ↪o Y) :
    E.map e x = E.map d x ↔ ∀ a ∈ E.supp x, e a = d a := by
  refine ⟨fun h => ?_,fun h => E.map_eq_of_supp_eq h⟩
  have q := congrArg (fun y : E.obj Y => E.supp y) h
  change E.supp (E.map e x) = E.supp (E.map d x) at q
  rw [E.supp_natural,E.supp_natural] at q
  have c : (E.supp x).map e.toEmbedding = (E.supp x).map d.toEmbedding :=
    (Finset.map_eq_image _ _).trans (q.trans (Finset.map_eq_image _ _).symm)
  exact fun _ l => map_eq_at c l

theorem face_test (E : Predilator) (x : E.obj ℕ) (i : ℕ) :
    E.map (skipEmb i) x = E.map (skipEmb (i+1)) x ↔ i ∉ E.supp x := by
  rw [map_essential]
  exact ⟨fun h m => (skipAt_test i i).mp (h i m) rfl,
    fun h a m => (skipAt_test i a).mpr (fun l => h (l ▸ m))⟩

theorem Faces.support (h : Faces z E g) (n i : ℕ) :
    i ∈ E.supp (g n) ↔ Care z n i := by
  have q := face_test E (g n) i
  rw [h.eqn,h.eqn,h.mono.injective.eq_iff] at q
  exact ⟨fun l m => q.mp m l,fun l => by_contra fun m => l (q.mpr m)⟩

theorem Faces.base (h : Faces z E g) (i : ℕ) : E.supp (g (ax i)) = {i} := by
  ext j
  rw [h.support,Care,Limit.base,Limit.base,ne_eq,(kappa_strictMono D z).injective.eq_iff,
    skipAt_test,Finset.mem_singleton]
  simp [eq_comm]

theorem Faces.bound (h : Faces z E g) (l : n < ax k) : ∀ i ∈ E.supp (g n), i < k := by
  intro i m
  exact lt_of_not_ge fun u =>
    care_above z (l.trans_le ((kappa_strictMono D z).monotone u)) ((h.support _ _).mp m)

theorem anchor_support (z : D.A) (n i : ℕ) : i ∈ supp (anchor z n) ↔ Care z n i :=
  (own z).support n i

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.own
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.map_essential
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.face_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.anchor_support
