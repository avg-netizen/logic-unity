import LogicUnity.CrossRepo.JointPinsWellorderPieceMember

/-!
# The original rank universe as a transitive elementary part of the natural-number iteration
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

theorem place_extend (l : ht a₀ < κ n) (t : n ≤ m) :
    seq₀ (Finset.range m) a₀ = seq₀ (Finset.range n) a₀ := by
  induction m,t using Nat.le_induction with
  | base => rfl
  | succ m t ih =>
    have u := Stages.jump_put (objects z) (Finset.notMem_range_self (n:=m)) a₀
    have f : (objects z).jump m a₀ = a₀ := by
      apply Strong.below_obj (a:=(D m).val) (D m).prop
      change objMem a₀ (V ((A).crit (D m)))
      rw [crit_uWord]
      exact ht_lt.mp (l.trans_le ((kappa_strictMono A z).monotone t))
    rw [end_pos,f,← Finset.range_add_one] at u
    exact u.trans ih

noncomputable def arrive (x : Space o) : mem₀ :=
  seq₀ (Finset.range (orbit_cofinal z (ht x)).choose) x

theorem arrive_at (t : ht a₀ < κ n) : arrive z a₀ = seq₀ (Finset.range n) a₀ := by
  unfold arrive
  rcases le_total n (orbit_cofinal z (ht a₀)).choose with l|l
  · exact place_extend z t l
  exact (place_extend z (orbit_cofinal z (ht a₀)).choose_spec l).symm

noncomputable def arrival : Space o ↪ₑ[membership] mem₀ := by
  refine ⟨arrive z,fun _ φ v => ?_⟩
  choose m w using fun i => orbit_cofinal z (ht (v i))
  obtain ⟨n,p⟩ := (Set.finite_range m).bddAbove
  have e : arrive z ∘ v = seq₀ (Finset.range n) ∘ v := by
    funext i
    exact arrive_at z ((w i).trans_le ((kappa_strictMono A z).monotone (p ⟨i,rfl⟩)))
  rw [e]
  exact (seq₀ (Finset.range n)).map_formula φ v

theorem arrive_injective : Function.Injective (arrive z) := (arrival z).injective

theorem height_arrive (a : Space o) : height z (arrive z a) = embedNat z (ht a) := by
  obtain ⟨n,t⟩ := orbit_cofinal z (ht a)
  rw [arrive_at z t,height_place,embed_at z t]

theorem arrive_level (a : O) : arrive z (V a) = Direct.point z (embedNat z a) := by
  obtain ⟨n,t⟩ := orbit_cofinal z a
  rw [arrive_at z (show ht (V a) < κ n by rw [ht_point]; exact t),embed_at z t,point_put]

theorem arrive_range (y : mem₀) :
    y ∈ Set.range (arrive z) ↔ height z y < threshold z ℕ 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [height_arrive]
    exact embed_low z _
  obtain ⟨F,a,rfl⟩ := place_full z y
  obtain ⟨n,t⟩ := Limit.covers_range 0 F
  rw [← place_move z t,height_place,below_threshold,Finset.card_range]
  exact fun l => ⟨_,arrive_at z l⟩

theorem arrival_transitive {x y : mem₀} (l : Mem x y) (t : y ∈ Set.range (arrive z)) :
    x ∈ Set.range (arrive z) :=
  (arrive_range z x).mpr ((ht_strict z l).trans ((arrive_range z y).mp t))

#print axioms place_extend
#print axioms arrive_at
#print axioms arrival
#print axioms arrive_injective
#print axioms height_arrive
#print axioms arrive_level
#print axioms arrive_range
#print axioms arrival_transitive

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
