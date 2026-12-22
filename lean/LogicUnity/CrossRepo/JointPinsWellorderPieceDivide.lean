import LogicUnity.CrossRepo.JointPinsWellorderPieceGraph
import LogicUnity.CrossRepo.JointPinsWellorderPieceMember

/-!
# Left division of moving embeddings by equalizing two applications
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

theorem codes_back {r : Space o} (t : ∀ x, (ev) g ((ev) u' x) = (ev) v ((ev) g x))
    (m : (ev) g r = graphAt v.val ((ac) g d)) : Codes d r u' := by
  intro x y
  rw [map_edge (asEmbedding ho g),map_mem (asEmbedding ho g)]
  change Edge ((ev) g r) ((ev) g x) ((ev) g y) ↔
    Mem ((ev) g x) ((ev) g (V d)) ∧ _
  have l : (ev) g (V d) = V ((ac) g d) := (point_index g.val d).symm
  rw [m,codes_graph,l]
  refine and_congr_right fun _ => ?_
  exact (congrArg (· = (ev) g y) (t x).symm).to_iff.trans (asEmbedding ho g).injective.eq_iff

theorem exact_lift (h : (ap) g v = (ap) ((ap) g g) v)
    (t : ∀ x, (ev) g ((ev) u' x) = (ev) v ((ev) g x)) : (ap) g u' = v := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨d,b⟩ := (H).exhaustive x
  obtain ⟨r,m⟩ := equal_graph h d
  have e := codes_application (codes_back (d:=d) t m) g
  have i : Mem x (V ((ac) g d)) := (H).increasing (Horizon.index_strict g.val).le_apply b
  have p := (e x _).mpr ⟨i,rfl⟩
  change Edge ((ev) g r) x _ at p
  rw [m] at p
  exact ((codes_graph v _ x _).mp p).2.symm

theorem left_cancel (g : Self₁) : Function.Injective ((ap) g) := by
  intro u v t
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply (asEmbedding ho g).injective
  exact ((represented g.val u.val).intertwine x).symm.trans
    ((congrArg (fun w : Self₁ => w.val.val (g.val.val x)) t).trans
      ((represented g.val v.val).intertwine x))

theorem divides_iff (g v : Self₁) :
    (ap) g v = (ap) ((ap) g g) v ↔ ∃! u, (ap) g u = v := by
  constructor
  · intro h
    obtain ⟨u,t⟩ := descend_function h
    have q := exact_lift (u':=u) h t
    exact ⟨u,q,fun b r => left_cancel g (r.trans q.symm)⟩
  rintro ⟨u,rfl,_⟩
  exact (A).ld g g u

theorem motion_effective : Effective mv where
  inj i := left_cancel (D i)
  pull i v h := by
    apply ExistsUnique.exists
    apply (divides_iff (D i) v).mp
    rw [Products.Abstract.jj z (le_refl i)]
    exact h

#print axioms codes_back
#print axioms exact_lift
#print axioms left_cancel
#print axioms divides_iff
#print axioms motion_effective

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
