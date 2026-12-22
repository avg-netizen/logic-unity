import LogicUnity.CrossRepo.JointPinsWellorderPieceMemberRank

/-!
# All elementary reindexings have exact finite supports on the whole rank universe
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

theorem push_rank (p : X ↪o Y) (x : Stage z X) :
    height z (push z p x) = (heights z).push p (height z x) := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  rw [push_place,height_place,height_place,Insertion.push_put]

theorem arrive_skip (a : Space o) (i : ℕ) :
    push z (skipEmb i) (arrive z a) = arrive z ((J) i a) := by
  obtain ⟨m,l⟩ := orbit_cofinal z (ht a)
  let n := m+i
  have q : i ≤ n := Nat.le_add_left _ _
  have t : ht a < κ n := l.trans_le ((kappa_strictMono A z).monotone (Nat.le_add_right _ _))
  have s : ht ((J) i a) < κ (n+1) := by
    rw [show ht ((J) i a) = (U) i (ht a) from jump_ht z _ _]
    have g := (A).act_strictMono (D i) t
    rw [orbit_shift,if_neg q.not_gt] at g
    exact g
  have r : Limit.Ordered (id : ℕ → ℕ) n := fun _ _ l _ => l
  have h : (Finset.range n).map (skipEmb i).toEmbedding = prior (id ∘ skipAt i) n :=
    Finset.map_eq_image _ _
  have b : prior (id : ℕ → ℕ) (n+1) = Finset.range (n+1) := Finset.image_id
  rw [arrive_at z t,arrive_at z s,push_place,h]
  have u := Stages.jump_put (objects z) (r.omitted q) a
  rw [r.where_inserted q,← prior_early q,b] at u
  exact u.symm

theorem arrive_word (w : List ℕ) (a : Space o) :
    push z (routing w) (arrive z a) = arrive z (Reindex.onRank z w a) := by
  induction w with
  | nil => exact (objects z).push_id _
  | cons i w h =>
    change push z ((routing w).trans (skipEmb i)) _ = _
    rw [← Direct.push_comp,h,arrive_skip]
    rfl

theorem arrive_lift (h : StrictMono σ) (a : Space o) :
    push z ((embedBy) h) (arrive z a) = arrive z (Reindex.elementary z h a) := by
  obtain ⟨n,l⟩ := orbit_cofinal z (ht a)
  obtain ⟨w,t⟩ := Reindex.approximate h n
  have d (i) (v : i ∈ depends z (arrive z a)) : routing w i = σ i := by
    rw [arrive_at z l,depends_iff] at v
    exact t i (Finset.mem_range.mp v.1).le
  have e : Reindex.elementary z h a = Reindex.onRank z w a :=
    Reindex.extend_at z h (fun i v => t i v.le) (ht_lt.mp l)
  rw [← (compare_objects z _ _ _).mpr d,arrive_word,e]

noncomputable def anchors (a : Space o) : Finset ℕ := depends z (arrive z a)

theorem anchor_test (a : Space o) (i : ℕ) :
    i ∈ anchors z a ↔ (J) i a ≠ (J) (i+1) a := by
  obtain ⟨n,l⟩ := orbit_cofinal z (ht a)
  have t : ht a < κ (n+i+1) := l.trans_le ((kappa_strictMono A z).monotone (by omega))
  have v : i < n+i+1 := by omega
  rw [anchors,arrive_at z t,depends_iff,Faces.range_pos _ _ v,
    and_iff_right (Finset.mem_range.mpr v)]

theorem anchors_lift (h : StrictMono σ) (a : Space o) :
    anchors z (Reindex.elementary z h a) = (anchors z a).image σ := by
  rw [anchors,anchors,← arrive_lift,depends_push,Finset.map_eq_image]
  rfl

theorem anchors_rank (a : Space o) : sites z (ht a) ⊆ anchors z a := by
  rw [sites,← height_arrive]
  exact rank_depends z _

theorem anchors_level (i : O) : anchors z (V i) = sites z i := by
  rw [anchors,arrive_level,point_depends]
  rfl

theorem object_agreement (h : StrictMono σ) (q : StrictMono τ) (a : Space o) :
    Reindex.elementary z h a = Reindex.elementary z q a ↔ ∀ i ∈ anchors z a, σ i = τ i := by
  rw [← (arrive_injective z).eq_iff,← arrive_lift,← arrive_lift,compare_objects]
  rfl

theorem object_range (h : StrictMono σ) (a : Space o) :
    a ∈ Set.range (Reindex.elementary z h) ↔ ∀ i ∈ anchors z a, i ∈ Set.range σ := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (push_member z ((embedBy) h) _).mp ⟨_,arrive_lift z h x⟩
  intro t
  obtain ⟨x,l⟩ := (push_member z ((embedBy) h) (arrive z a)).mpr t
  have v : height z x < threshold z ℕ 0 := by
    apply (height_push z ((embedBy) h)).lt_iff_lt.mp
    rw [← push_rank,l,threshold,Insertion.push_put,Finset.map_empty]
    exact (arrive_range z _).mp ⟨_,rfl⟩
  obtain ⟨y,rfl⟩ := (arrive_range z x).mpr v
  rw [arrive_lift] at l
  exact ⟨_,arrive_injective z l⟩

#print axioms push_rank
#print axioms arrive_skip
#print axioms arrive_word
#print axioms arrive_lift
#print axioms anchor_test
#print axioms anchors_lift
#print axioms anchors_rank
#print axioms anchors_level
#print axioms object_agreement
#print axioms object_range

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
