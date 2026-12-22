import LogicUnity.CrossRepo.JointPinsWellorderPieceSpectrum
import LogicUnity.CrossRepo.JointPinsWellorderPieceMemberMap

/-!
# External support is the pointwise limit of the supports of bounded graphs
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
local notation "sh" => Reindex.arrow z
local notation "imageAt" => Reindex.elementary z
local notation "gr" => fun (v : Self ho) (n : ℕ) => graphAt (Subtype.val v) (κ n)
local notation "K" => kappa (universeAlgebra ho)

theorem graph_agrees (v w : Self₁) {x : Space o} (h : graphAt v.val a = graphAt w.val b)
    (l : ht x < a) : (ev) v x = (ev) w x := by
  have m := (codes_graph v a x _).mpr ⟨ht_lt.mp l,rfl⟩
  rw [h] at m
  exact ((codes_graph w b _ _).mp m).2.symm

theorem image_agrees (u w v : Self₁) {x : Space o}
    (h : (ev) u (graphAt v.val d) = (ev) w (graphAt v.val d)) (l : ht x < d) :
    (ev) ((ap) u v) x = (ev) ((ap) w v) x :=
  graph_agrees _ _ ((graph_image u v d).symm.trans (h.trans (graph_image w v d)))
    (l.trans_le ((A).act_strictMono u).le_apply)

theorem equal_by_graphs (u w v : Self₁)
    (h : ∀ k, ∃ n ≥ k, (ev) u ((gr) v n) = (ev) w ((gr) v n)) :
    (ap) u v = (ap) w v := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨k,l⟩ := orbit_cofinal z (ht x)
  obtain ⟨n,m,t⟩ := h k
  exact image_agrees u w v (d:=κ n) t (l.trans_le ((kappa_strictMono A z).monotone m))

theorem graph_spectrum (v : Self₁) (i n : ℕ) :
    i ∈ anchors z ((gr) v n) → i ∈ spectrum z v ∨ i = n := by
  rw [anchor_test]
  intro h
  by_cases p : i = n
  · exact .inr p
  refine .inl fun t => h ?_
  have l : (ac) (D i) (κ n) = (ac) (D (i+1)) (κ n) := by
    rw [orbit_shift,orbit_shift]
    split_ifs <;> first |rfl|omega
  refine (graph_image (D i) v _).trans (Eq.trans ?_ (graph_image (D (i+1)) v _).symm)
  change (ap) (D i) v = (ap) (D (i+1)) v at t
  rw [t,l]

theorem graph_late (v : Self₁) (i : ℕ) :
    i ∈ spectrum z v ↔ ∃ k, ∀ n ≥ k, i ∈ anchors z ((gr) v n) := by
  constructor
  · intro h
    by_contra! t
    apply h
    apply equal_by_graphs z (D i) (D (i+1)) v
    intro k
    obtain ⟨n,l,d⟩ := t k
    rw [anchor_test,ne_eq,not_not] at d
    exact ⟨n,l,d⟩
  rintro ⟨k,h⟩
  obtain e|e := graph_spectrum z v i (k+i+1) (h _ (by omega))
  · exact e
  omega

theorem graph_limit (v : Self₁) (i : ℕ) :
    ∃ k, ∀ n ≥ k, i ∈ anchors z ((gr) v n) ↔ i ∈ spectrum z v := by
  by_cases h : i ∈ spectrum z v
  · obtain ⟨k,l⟩ := (graph_late z v i).mp h
    exact ⟨k,fun n m => iff_of_true (l _ m) h⟩
  refine ⟨i+1,fun n m => iff_of_false (fun e => ?_) h⟩
  exact (graph_spectrum z v i n e).elim h (by omega)

theorem graph_of_shift (h : StrictMono σ) (e : σ ≠ id) (v : Self₁) (n : ℕ) :
    (imageAt) h ((gr) v n) = (gr) ((ap) ((sh) h e) v) (σ n) := by
  have q := graph_image ((sh) h e) v (κ n)
  rw [Reindex.arrow_act] at q
  exact q

#print axioms graph_agrees
#print axioms image_agrees
#print axioms equal_by_graphs
#print axioms graph_spectrum
#print axioms graph_late
#print axioms graph_limit
#print axioms graph_of_shift

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
