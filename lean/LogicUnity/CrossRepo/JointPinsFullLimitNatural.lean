import LogicUnity.CrossRepo.JointPinsFullLimitReadback

/-!
Naturality and exact supports of the induced order embedding

Reading a represented name commutes with every base embedding and
preserves the support point for point.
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
namespace Faces
variable (h : Faces z E g)
include h

omit h in
theorem place_commutes (e : X ↪o Y) :
    compEmb (augment (widen e)) (place X) = compEmb (place Y) e := rfl

theorem natural (e : X ↪o Y) (o : Obj z X) :
    h.pull (relabel z e o) = E.map e (h.pull o) := by
  apply (E.map (place Y)).injective
  change E.map _ (h.pull (name (actRaw e (rep o)))) = _
  rw [h.pull_name,←E.map_comp,←place_commutes,E.map_comp,h.pull_spec]
  exact h.render_map (widen e) _

theorem pull_supp (o : Obj z X) : E.supp (h.pull o) = supp o := by
  have eq := congrArg (fun v : E.obj (Room X ⊕ₗ ℕ) => E.supp v) (h.pull_spec o)
  change E.supp (E.map (place X) (h.pull o)) = E.supp (render g (rep o).val) at eq
  rw [E.supp_natural,h.support_rep] at eq
  apply Finset.map_injective (place X).toEmbedding
  exact (Finset.map_eq_image _ _).trans (eq.trans (Finset.map_eq_image _ _).symm)

theorem direct_spec (w : Bounded z x) :
    E.map (leftEmb X) (h.pull (direct w)) = render g x := by
  apply (E.map (augment (pinAt X))).injective
  rw [←E.map_comp,aug_left]
  exact (h.pull_name (directRaw w)).trans (h.render_map (pinAt X) x)

omit h in
theorem range_pos (a b : ℕ) (l : a < b) : pos (Finset.range b) a = a := by
  have w : (Finset.range b).filter (· < a) = Finset.range a := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun t => t.trans l)
  rw [pos,w,Finset.card_range]

theorem on_anchor (n : ℕ) : h.pull (anchor z n) = g n := by
  apply (E.map (leftEmb ℕ)).injective
  rw [anchor,h.direct_spec,render]
  apply E.map_eq_of_supp_eq
  intro i m
  have l := h.bound (enough z n) i m
  exact (congrArg (pad (Finset.range (n+1))) (range_pos _ _ l).symm).trans
    (pad_at (Finset.mem_range.mpr l))

end Faces

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.pull_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.direct_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Faces.on_anchor
