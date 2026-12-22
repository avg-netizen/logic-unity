import LogicUnity.CrossRepo.JointPinsWellorderPieceOmega

/-!
# Each normal fragment has exactly the first uncountable order type there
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

theorem omega_type [WellFoundedLT X] (f : Ω₀ → X) (t : StrictMono f)
    (s : ∀ x : X, Countable (Set.Iio x)) : Nonempty (X ≃o Ω₀) := by
  have l : typeLT Ω₀ ≤ typeLT X :=
    Ordinal.type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono f t).ltEmbedding⟩
  have h : typeLT X ≤ typeLT Ω₀ := by
    by_contra! v
    obtain ⟨g⟩ := Ordinal.type_lt_iff.mp v
    haveI := s g.top
    haveI := first_uncountable
    let p : Ω₀ → Set.Iio g.top := fun a => ⟨g a,g.lt_top a⟩
    have m : Function.Injective p := fun _ _ q => g.injective (congrArg Subtype.val q)
    exact not_countable m.countable
  obtain ⟨u⟩ := Ordinal.type_eq.mp (h.antisymm l)
  exact ⟨OrderIso.ofRelIsoLT u⟩

theorem full_type (w : validAt) : Nonempty (obj Ω₀ ≃o Ω₀) := by
  haveI := (full_omega L).mp w
  exact omega_type (pin) (Limit.axis_strict gen₀) (small_names L)

theorem small_layer (a : Part z L d k Ω₀) : Countable (Set.Iio a) := by
  haveI := small_names L a.val
  let p : Set.Iio a → Set.Iio a.val := fun b => ⟨b.val.val,b.prop⟩
  have m : Function.Injective p :=
    fun _ _ q => Subtype.ext (Subtype.ext (congrArg (fun b : Set.Iio a.val => b.val) q))
  exact m.countable

theorem part_type (v : κ 0 ≤ d ∨ 0 < k) : Nonempty (Part z L d k Ω₀ ≃o Ω₀) := by
  haveI := well_ordered z L (X:=Ω₀) d k
  exact omega_type (axis z L v) (axis_strict z L v) (small_layer z L)

noncomputable def number (k m : ℕ) : Layer z L k m Ω₀ ≃o Ω₀ :=
  Classical.choice (part_type z L (Or.inl ((kappa_strictMono A z).monotone (Nat.zero_le m))))

noncomputable def step (k m : ℕ) : Ω₀ ↪o Ω₀ :=
  ((number z L k m).symm.toOrderEmbedding.trans (up z L k (Nat.le_succ m) Ω₀)).trans
    (number z L k (m+1)).toOrderEmbedding

theorem step_number {m : ℕ} (a : Layer z L k m Ω₀) :
    step z L k m (number z L k m a) =
      number z L k (m+1) (up z L k (Nat.le_succ m) Ω₀ a) :=
  congrArg (fun b => number z L k (m+1) (up z L k (Nat.le_succ m) Ω₀ b))
    ((number z L k m).symm_apply_apply a)

#print axioms omega_type
#print axioms full_type
#print axioms small_layer
#print axioms part_type
#print axioms number
#print axioms step
#print axioms step_number

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
