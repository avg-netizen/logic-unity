import LogicUnity.CrossRepo.JointPinsWellorderPieceDivide

/-!
# Least support, uniqueness and pullbacks for the movers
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
variable {r r' a₀ y₀ : Space o} {j : ℕ}
local notation "Self₁" => Self ho
local notation "J" => fun i => Subtype.val (Subtype.val (D i))
local notation "M₀" => Direct.system z X
open CardinalGap.Ground.Segment.Rank
open scoped Classical
variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h
local notation "seq₀" => Direct.place z
local notation "mem₀" => Stage z ℕ
variable {F₀ : Finset ℕ}
variable {I : Type}
local notation "test₀" => membership.BoundedFormula Empty
local notation "pt" => Direct.point z
variable {W₀ : Type} [LinearOrder W₀]
local notation "Ω₀" => FirstUncountable
local notation "B" => movers z
local notation "mv" => motions («B»:=universeAlgebra ho) z
local notation "C" => universeComp ho
local notation "ap" => EmbeddingAlgebra.app (universeAlgebra ho)
local notation "ac" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "ev" => fun a : Self ho => Subtype.val (Subtype.val a)
variable {g v u' : Self ho}

noncomputable def sendMove (p : X ↪o Y) : Move z X → Move z Y := (mv).push p

theorem sendMove_put (p : X ↪o Y) (F : Finset X) (u : Self₁) :
    sendMove z p ((B X).put F u) = (B Y).put (F.map p.toEmbedding) u :=
  (mv).push_put p F u

theorem sendMove_inj (p : X ↪o Y) : Function.Injective (sendMove z p) :=
  (mv).push_inj p (rank_cancel z)

noncomputable def positions (x : Move z X) : Finset X := (motion_effective z).supp x

theorem positions_put (F : Finset X) (a : Self₁) :
    positions z ((B X).put F a) = footprint (mv) F a :=
  (motion_effective z).supp_put _ _

theorem positions_iff (F : Finset X) (a : Self₁) (i : X) :
    i ∈ positions z ((B X).put F a) ↔
      i ∈ F ∧ (ap) (D (pos F i)) a ≠ (ap) (D (pos F i+1)) a := by
  rw [positions_put,footprint,Finset.mem_filter]
  rfl

theorem positions_minimal (x : Move z X) : ∃! a, (B X).put (positions z x) a = x :=
  (motion_effective z).unique_label x

theorem positions_push (p : X ↪o Y) (x : Move z X) :
    positions z (sendMove z p x) = (positions z x).map p.toEmbedding :=
  (motion_effective z).supp_push _ _

theorem sendMove_range (p : X ↪o Y) (y : Move z Y) :
    y ∈ Set.range (sendMove z p) ↔ ∀ i ∈ positions z y, i ∈ Set.range p :=
  (motion_effective z).in_range _ _

theorem compare_moves (p q : X ↪o Y) (x : Move z X) :
    sendMove z p x = sendMove z q x ↔ ∀ i ∈ positions z x, p i = q i :=
  (motion_effective z).agree _ _ _

theorem motion_pullback (p : X ↪o Z) (q : Y ↪o Z) (l : W₀ ↪o X) (r : W₀ ↪o Y)
    (t : ∀ a, p (l a) = q (r a)) (d : ∀ i j, p i = q j → ∃ a, l a = i ∧ r a = j)
    {x : Move z X} {y : Move z Y} (e : sendMove z p x = sendMove z q y) :
    ∃! a, sendMove z l a = x ∧ sendMove z r a = y :=
  (motion_effective z).pullback p q l r t d e

theorem positions_divides (F : Finset X) (u : Self₁) (i : X) :
    i ∈ positions z ((B X).put F u) ↔ i ∈ F ∧ ¬ ∃ v, (ap) (D (pos F i)) v = u := by
  rw [positions_iff,← Products.Abstract.jj z (le_refl (pos F i)),ne_eq,divides_iff]
  refine and_congr_right fun _ => not_congr ⟨ExistsUnique.exists,?_⟩
  rintro ⟨v,b⟩
  exact ⟨v,b,fun w d => left_cancel _ (d.trans b.symm)⟩

theorem critical_sub (u : Move z X) : support z (critical z u) ⊆ positions z u := by
  obtain ⟨a,h,_⟩ := positions_minimal z u
  have t := support_sub z (positions z u) ((A).crit a)
  rwa [← critical_put,h] at t

#print axioms sendMove_put
#print axioms sendMove_inj
#print axioms positions_put
#print axioms positions_iff
#print axioms positions_minimal
#print axioms positions_push
#print axioms sendMove_range
#print axioms compare_moves
#print axioms motion_pullback
#print axioms positions_divides
#print axioms critical_sub

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
