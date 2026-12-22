import LogicUnity.CrossRepo.JointPinsWellorderPieceMorphism
import LogicUnity.CrossRepo.JointPinsWellorderDirectUnion

/-!
# Bounded graphs and their images without any assumption of well-foundedness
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

theorem unique_restriction {u : Move z X} {i : Height z X} {r : Stage z X}
    (h : Restriction z u i r) : cut z u i = r := by
  have l := cut_spec z u i
  generalize cut z u i = c at l ⊢
  obtain ⟨F,a,d,x,y,rfl,rfl,rfl,rfl⟩ := common (B X) (R) (M₀) (M₀) u i c r
  rw [← place_eq] at l h ⊢
  rw [← place_eq]
  have s := (represents_iff z F a d x).mp l.2
  have t := (represents_iff z F a d y).mp h.2
  exact congrArg (seq₀ F) (pair_ext ((map_pairs (seq₀ F) _).mpr l.1)
    ((map_pairs (seq₀ F) _).mpr h.1) (fun _ _ => (s _ _).trans (t _ _).symm))

theorem cut_put (F : Finset X) (u : Self₁) (d : O) :
    cut z ((B X).put F u) ((R).put F d) = seq₀ F (graphAt u.val d) :=
  unique_restriction z ⟨(map_pairs (seq₀ F) _).mp (graph_pairs u.val d),
    (represents_iff z F u d _).mpr (codes_graph u d)⟩

theorem cut_natural (p : X ↪o Y) (u : Move z X) (a : Height z X) :
    push z p (cut z u a) = cut z (sendMove z p u) ((heights z).push p a) := by
  obtain ⟨F,x,d,rfl,rfl⟩ := (B X).together (R) u a
  rw [cut_put,push_place,sendMove_put,Insertion.push_put,cut_put]

theorem cut_product (u v : Move z X) (a : Height z X) :
    cut z (application z u v) (onLevels z u a) = action z u (cut z v a) :=
  unique_restriction z (restrict_app z u v (cut_spec z _ _))

noncomputable def chart (u : Move z X) (n : ℕ) := cut z u (threshold z X n)

theorem chart_natural (p : X ↪o Y) (u : Move z X) (n : ℕ) :
    push z p (chart z u n) = chart z (sendMove z p u) n := by
  rw [chart,chart,cut_natural,threshold,Insertion.push_put,Finset.map_empty]
  rfl

theorem chart_agree (u v : Move z X) (n : ℕ) :
    chart z u n = chart z v n ↔
      ∀ x, height z x < threshold z X n → action z u x = action z v x := by
  constructor
  · intro h x t
    have m := (rank_lt_level z _ _).mp t
    have a : Edge (chart z u n) x (action z u x) := ((cut_spec z u _).2 x _).mpr ⟨m,rfl⟩
    rw [h] at a
    exact (((cut_spec z v _).2 x _).mp a).2.symm
  intro h
  obtain ⟨s,t⟩ := cut_spec z v (threshold z X n)
  apply unique_restriction z
  refine ⟨s,fun x y => ?_⟩
  rw [chart,t x y]
  exact and_congr_right fun l => by rw [h x ((rank_lt_level z _ _).mpr l)]

theorem chart_injective : Function.Injective (chart z (X:=X)) := by
  intro u v t
  apply action_injective z
  funext x
  obtain ⟨n,h⟩ := unbounded z (height z x)
  exact (chart_agree z u v n).mp (congrFun t _) x h

#print axioms unique_restriction
#print axioms cut_put
#print axioms cut_natural
#print axioms cut_product
#print axioms chart_natural
#print axioms chart_agree
#print axioms chart_injective

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
