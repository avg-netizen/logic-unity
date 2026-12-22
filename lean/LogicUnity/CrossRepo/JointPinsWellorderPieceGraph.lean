import LogicUnity.CrossRepo.JointPinsWellorderPieceObject
import LogicUnity.CrossRepo.JointPinsWellorderDirectRestriction

/-!
# Exact images of bounded graphs and descent through a diagonal application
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

theorem pair_value {p x y : Space o} (t : PairCode p x y) :
    p.val = ZFSet.pair x.val y.val := by
  apply (ordered_iff p x y).mpr
  simp only [two_iff]
  exact t

theorem pair_ext {r s : Space o} (a : PairsOnly r) (b : PairsOnly s)
    (t : ∀ x y, Edge r x y ↔ Edge s x y) : r = s := by
  have l : ∀ r s : Space o, PairsOnly r → (∀ x y, Edge r x y → Edge s x y) →
      ∀ p, objMem p r → objMem p s := by
    intro r s h e p m
    obtain ⟨x,y,q⟩ := h p m
    obtain ⟨p',q',m'⟩ := e x y ⟨p,q,m⟩
    have d : p = p' := Subtype.ext ((pair_value q).trans (pair_value q').symm)
    exact d.symm ▸ m'
  exact obj_ext fun p => ⟨l _ _ a (fun _ _ => (t _ _).mp) p,l _ _ b (fun _ _ => (t _ _).mpr) p⟩

theorem graph_image (g v : Self₁) (d : O) :
    (ev) g (graphAt v.val d) = graphAt ((ap) g v).val ((ac) g d) :=
  pair_ext ((map_pairs (asEmbedding ho g) _).mp (graph_pairs v.val d))
    (graph_pairs _ _) (fun x y => (codes_application (codes_graph v d) g x y).trans
      (codes_graph ((ap) g v) _ x y).symm)

theorem equal_image (h : (ap) g v = (ap) ((ap) g g) v) (a : Space o) :
    (ev) v ((ev) g a) ∈ Set.range ((ev) g) := by
  apply (same_read_iff g _).mp
  have m := (represented g.val v.val).intertwine ((ev) g a)
  change (ev) ((ap) g v) ((ev) g ((ev) g a)) = _ at m
  have k : (ev) ((ap) g g) ((ev) g a) = (ev) g ((ev) g a) := (represented g.val g.val).intertwine _
  rw [h,← k] at m
  exact m.symm.trans ((represented ((ap) g g).val v.val).intertwine _)

theorem equal_graph (h : (ap) g v = (ap) ((ap) g g) v) (d : O) :
    graphAt v.val ((ac) g d) ∈ Set.range ((ev) g) := by
  apply (same_read_iff g _).mp
  refine (graph_image g v _).trans (Eq.trans ?_ (graph_image ((ap) g g) v _).symm)
  rw [h,(A).act_app]

theorem equal_critical (h : (ap) g v = (ap) ((ap) g g) v) :
    V ((A).crit v) ∈ Set.range ((ev) g) := by
  apply (same_read_iff g _).mp
  have q := congrArg (A).crit h
  rw [(A).crit_app,(A).crit_app] at q
  exact (point_index g.val _).symm.trans
    ((congrArg (levels o) q).trans (point_index ((ap) g g).val _))

theorem descend_function (h : (ap) g v = (ap) ((ap) g g) v) :
    ∃ u : Self₁, ∀ x, (ev) g ((ev) u x) = (ev) v ((ev) g x) := by
  choose f t using (fun x => show ∃ y, (ev) g y = (ev) v ((ev) g x) from equal_image h x)
  let e : RankEmbedding o := {
    toFun := f
    map_formula' := by
      intro n φ x
      have k : asEmbedding ho g ∘ (f ∘ x) = asEmbedding ho v ∘ (asEmbedding ho g ∘ x) :=
        funext fun j => t (x j)
      apply ((asEmbedding ho g).map_formula φ (f ∘ x)).symm.trans
      rw [k]
      exact ((asEmbedding ho v).map_formula φ _).trans ((asEmbedding ho g).map_formula φ x) }
  have m : MovesObject e := by
    obtain ⟨x,b⟩ := equal_critical h
    refine ⟨x,fun q => ?_⟩
    have d := t x
    change f x = x at q
    rw [q,b] at d
    exact ((A).crit_lt v).ne ((H).point.injective
      (d.trans (point_index v.val _).symm))
  exact ⟨generator ho e m,t⟩

#print axioms descend_function
#print axioms pair_value
#print axioms pair_ext
#print axioms graph_image
#print axioms equal_image
#print axioms equal_graph
#print axioms equal_critical

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
