import LogicUnity.CrossRepo.JointPinsWellorderPieceLevel
import LogicUnity.CrossRepo.JointPinsFullLimitNoExtra

/-!
# The part below the first threshold over the natural numbers is the original rank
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
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}

theorem extend_initial (t : a < κ n) (h : n ≤ m) :
    (NatOrd).put (Finset.range m) a = (NatOrd).put (Finset.range n) a := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have v := Stages.jump_put (heights z) (Finset.notMem_range_self (n:=m)) a
    change (NatOrd).put (insert m (Finset.range m)) ((A).act (D (pos (Finset.range m) m)) a) = _ at v
    have l : a < (A).crit (D m) := by
      rw [crit_uWord]
      exact t.trans_le ((kappa_strictMono A z).monotone h)
    rw [end_pos,(A).crit_fix _ _ l,← Finset.range_add_one] at v
    exact v.trans ih

noncomputable def embedNat (a : O) : Height z ℕ :=
  (NatOrd).put (Finset.range (orbit_cofinal z a).choose) a

theorem embed_at (t : a < κ n) : embedNat z a = (NatOrd).put (Finset.range n) a := by
  unfold embedNat
  rcases le_total n (orbit_cofinal z a).choose with l|l
  · exact extend_initial z t l
  exact (extend_initial z (orbit_cofinal z a).choose_spec l).symm

theorem embed_strict : StrictMono (embedNat z) := by
  intro a b l
  obtain ⟨n,h⟩ := orbit_cofinal z b
  rw [embed_at z h,embed_at z (l.trans h),put_lt]
  exact l

theorem embed_low (a : O) : embedNat z a < threshold z ℕ 0 := by
  obtain ⟨n,h⟩ := orbit_cofinal z a
  rw [embed_at z h,below_threshold,Finset.card_range]
  exact h

theorem embed_range (b : Height z ℕ) : b ∈ Set.range (embedNat z) ↔ b < threshold z ℕ 0 := by
  refine ⟨by rintro ⟨x,rfl⟩; exact embed_low z x,fun l => ?_⟩
  obtain ⟨F,a,rfl⟩ := (NatOrd).full b
  obtain ⟨n,t⟩ := F.exists_le
  have u : F ⊆ Finset.range (n+1) := fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (t _ h))
  rw [← (NatOrd).move u] at l ⊢
  rw [below_threshold,Finset.card_range] at l
  exact ⟨_,embed_at z l⟩

#print axioms extend_initial
#print axioms embedNat
#print axioms embed_at
#print axioms embed_strict
#print axioms embed_low
#print axioms embed_range

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
