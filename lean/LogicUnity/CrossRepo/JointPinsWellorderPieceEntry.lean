import LogicUnity.CrossRepo.JointPinsWellorderPieceRank

/-!
# Locating fragment ranks in the original critical order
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
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "Ω₀" => FirstUncountable
local notation "validAt" => @Limit.CountableTest LS gen₀
local notation "Num" => number z L
local notation "inc" => step z L

noncomputable def entry (k m : ℕ) (x : Ω₀) : obj Ω₀ := ((Num k m).symm x).val

theorem entry_strict (k m : ℕ) : StrictMono (entry z L k m) :=
  fun _ _ l => (Num k m).symm.strictMono l

theorem entry_number {m : ℕ} (a : Layer z L k m Ω₀) : entry z L k m (Num k m a) = a.val :=
  congrArg Subtype.val ((Num k m).symm_apply_apply a)

theorem entry_step (k m : ℕ) (x : Ω₀) :
    entry z L k (m+1) (inc k m x) = entry z L k m x := by
  obtain ⟨a,rfl⟩ := (Num k m).surjective x
  rw [step_number,entry_number,entry_number]
  rfl

theorem entry_range (k m : ℕ) (a : obj Ω₀) :
    a ∈ Set.range (entry z L k m) ↔ (excess z L (κ m) a).card ≤ k := by
  refine ⟨?_,fun t => ⟨_,entry_number z L (k:=k) (m:=m) ⟨a,t⟩⟩⟩
  rintro ⟨x,rfl⟩
  exact ((Num k m).symm x).prop

theorem entry_late (k : ℕ) (a : obj Ω₀) (m : ℕ) (l : (Limit.supp a).card ≤ m+k) :
    a ∈ Set.range (entry z L k m) := (entry_range z L _ _ _).mpr (complete z L a l)

theorem entry_high (k m : ℕ) (a : obj Ω₀) : ∃ x, a < entry z L k m x := by
  obtain ⟨c,t⟩ := omega_after (Limit.supp a)
  have h : κ 0 ≤ κ m ∨ 0 < k :=
    Or.inl ((kappa_strictMono A z).monotone (Nat.zero_le _))
  exact ⟨Num k m (axis z L h c),((Limit.normal a c).mpr t).trans_eq
    (entry_number z L (k:=k) (m:=m) (axis z L h c)).symm⟩

#print axioms entry
#print axioms entry_strict
#print axioms entry_number
#print axioms entry_step
#print axioms entry_range
#print axioms entry_late
#print axioms entry_high

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
