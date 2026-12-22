import LogicUnity.CrossRepo.JointPinsWellorderPieceExcess

/-!
# Every fixed bound and exception count gives a genuine dilator at a moving rank
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀

abbrev Part (d : O) (k : ℕ) (X : Type) [LinearOrder X] :=
  {a : obj X // (excess z L d a).card ≤ k}

theorem pass_iff (e : X ↪o Y) (a : obj X) :
    (excess z L d (rename₀ e a)).card ≤ k ↔ (excess z L d a).card ≤ k := by
  rw [excess_map,Finset.card_map]

noncomputable def pass (d : O) (k : ℕ) (e : X ↪o Y) :
    Part z L d k X ↪o Part z L d k Y :=
  OrderEmbedding.ofStrictMono (fun a => ⟨rename₀ e a.val,(pass_iff z L _ _).mpr a.prop⟩)
    (fun _ _ h => (rename₀ e).strictMono h)

theorem restrict_support (e : X ↪o Y) (a : Part z L d k Y)
    (h : ∀ c ∈ Limit.supp a.val, c ∈ Set.range e) :
    ∃ b, pass z L d k e b = a := by
  obtain ⟨b,u⟩ := Limit.supp_cond e a.val h
  exact ⟨⟨b,(pass_iff z L e b).mp (by rw [u]; exact a.prop)⟩,Subtype.ext u⟩

noncomputable def pred (d : O) (k : ℕ) : Predilator where
  «obj» X _ := Part z L d k X
  lin _ _ := inferInstance
  map {_ _} _ _ e := pass z L d k e
  map_id {_} _ x := Subtype.ext (Limit.relabel_id x.val)
  map_comp {_ _ _} _ _ _ g f x := Subtype.ext (Limit.relabel_comp g f x.val)
  supp {_} _ x := Limit.supp x.val
  supp_natural {_ _} _ _ f x := Limit.supp_natural f x.val
  supp_cond {_ _} _ _ f x h := restrict_support z L f x h

theorem well_ordered [WellFoundedLT X] (d : O) (k : ℕ) : WellFoundedLT (Part z L d k X) := by
  letI := Limit.wf_room (X:=X)
  have w := few_order z (fun _ : Room X => d) k
  let g : Part z L d k X → {a : Height z (Room X) // Few z (fun _ => d) k a} :=
    fun a => ⟨point z L a.val,(excess_iff z L d k _).mp a.prop⟩
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨a,l⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp w.wf).false
    ⟨g ∘ a,fun i => point_strict z L (show (a (i+1)).val < (a i).val from l i)⟩

noncomputable def dilator (d : O) (k : ℕ) : Dilator where
  toPredilator := pred z L d k
  preserves_wf {X} _ h := by
    letI : WellFoundedLT X := ⟨h⟩
    exact (well_ordered z L (X:=X) d k).wf

#print axioms pass_iff
#print axioms pass
#print axioms restrict_support
#print axioms pred
#print axioms well_ordered
#print axioms dilator

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
