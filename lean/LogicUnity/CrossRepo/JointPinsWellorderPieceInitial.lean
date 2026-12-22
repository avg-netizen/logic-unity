import LogicUnity.CrossRepo.JointPinsWellorderPieceHulls

/-!
# Which elementary intersections are transitive and which positions do they remember?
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

theorem anchors_before (a : Space o) (k : ℕ) :
    anchors z a ⊆ Finset.range k ↔ ht a < κ k := by
  constructor
  · intro h
    obtain ⟨p,g⟩ := (placed_iff z (Finset.range k) _).mpr h
    have v : height z (arrive z a) < threshold z ℕ 0 := (arrive_range z _).mp ⟨_,rfl⟩
    rw [← g,height_place,below_threshold,Finset.card_range] at v
    rw [← arrive_at z v] at g
    exact arrive_injective z g ▸ v
  intro h
  apply (placed_iff z _ _).mp
  exact ⟨_,(arrive_at z h).symm⟩

theorem hull_prefix (k : ℕ) :
    hull z (Set.Iio k) = {a : Space o | objMem a (V (κ k))} := by
  ext a
  change (∀ i ∈ anchors z a, i < k) ↔ Mem a (V (κ k))
  rw [← ht_lt,← anchors_before]
  exact ⟨fun h _ l => Finset.mem_range.mpr (h _ l),
    fun h _ l => Finset.mem_range.mp (h l)⟩

theorem orbit_anchors (k : ℕ) : anchors z (V (κ k)) = {k} := by
  ext i
  rw [anchor_test,Finset.mem_singleton]
  have t (j) : (J) j (V (κ k)) = V (κ (skipAt j k)) := by
    exact (jump_point z j (κ k)).symm.trans (congrArg (V) (orbit_shift z j k))
  rw [t,t,(levels o).injective.ne_iff,(kappa_strictMono A z).injective.ne_iff,
    ne_eq,skipAt_test]
  simp [eq_comm]

theorem orbit_in (S : Set ℕ) (k : ℕ) : V (κ k) ∈ hull z S ↔ k ∈ S := by
  simp [hull,orbit_anchors]

theorem hull_order (S T : Set ℕ) : hull z S ⊆ hull z T ↔ S ⊆ T := by
  refine ⟨fun h i t => (orbit_in z T i).mp (h ((orbit_in z S i).mpr t)),?_⟩
  exact fun h _ t i v => h (t i v)

def TransitivePart (S : Set (Space o)) := ∀ a ∈ S, ∀ b, objMem b a → b ∈ S

theorem hull_transitive (S : Set ℕ) :
    TransitivePart (hull z S) ↔ IsLowerSet S := by
  constructor
  · intro t i j l h
    rcases l.eq_or_lt with e|e
    · exact e ▸ h
    exact (orbit_in z S _).mp (t _ ((orbit_in z S _).mpr h) _
      (level_lt.mpr (kappa_strictMono A z e)))
  intro h a u b v i m
  by_contra q
  have s : anchors z a ⊆ Finset.range i := by
    intro j t
    exact Finset.mem_range.mpr (lt_of_not_ge (fun l => q (h l (u j t))))
  have l : ht b < ht a := ZFSet.rank_lt_of_mem v
  exact (lt_irrefl i) (Finset.mem_range.mp
    (((anchors_before z b i).mpr (l.trans ((anchors_before z a i).mp s))) m))

theorem equalizer_elementary (h : StrictMono σ) (q : StrictMono τ) :
    ElementarySet {a | Reindex.elementary z h a = Reindex.elementary z q a} := by
  have t : {a | Reindex.elementary z h a = Reindex.elementary z q a} =
      hull z {i | σ i = τ i} := Set.ext (object_agreement z h q)
  rw [t]
  exact hull_elementary z _

theorem fixed_elementary (h : StrictMono σ) :
    ElementarySet {a | Reindex.elementary z h a = a} := by
  have t : Reindex.elementary z strictMono_id = ElementaryEmbedding.refl membership (Space o) := by
    ext a : 1
    exact congrFun (Reindex.identity z) a
  have u := equalizer_elementary z h strictMono_id
  rw [t] at u
  exact u

#print axioms anchors_before
#print axioms hull_prefix
#print axioms orbit_anchors
#print axioms orbit_in
#print axioms hull_order
#print axioms hull_transitive
#print axioms equalizer_elementary
#print axioms fixed_elementary

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
