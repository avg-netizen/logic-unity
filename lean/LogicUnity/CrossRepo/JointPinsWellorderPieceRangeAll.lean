import LogicUnity.CrossRepo.JointPinsWellorderPieceReindex

/-!
# The exact range and equality tests for all rank levels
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
variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h
local notation "lift₀" => fun {f : ℕ → ℕ} (h : StrictMono f) => liftIndex z h

theorem push_range (p : X ↪o Y) (y : Height z Y) :
    y ∈ Set.range ((heights z).push p) ↔ ∀ i ∈ support z y, i ∈ Set.range p := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [support_push]
    intro h
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
    exact ⟨j,e⟩
  intro h
  obtain ⟨⟨F,a⟩,g⟩ := Limit.in_image p (support z y,0) h
  refine ⟨(R).put F (label z y),?_⟩
  change (F.map p.toEmbedding,a) = (support z y,0) at g
  rw [Prod.mk.injEq] at g
  rw [Insertion.push_put,g.1,label_ok]

theorem push_eq (p q : X ↪o Y) (y : Height z X) :
    (heights z).push p y = (heights z).push q y ↔ ∀ i ∈ support z y, p i = q i := by
  constructor
  · intro h
    have e := congrArg (support z) h
    rw [support_push,support_push] at e
    exact fun _ m => Limit.map_eq_at e m
  intro h
  have e := congrArg ((heights z).push p) (label_ok z y)
  have f := congrArg ((heights z).push q) (label_ok z y)
  rw [Insertion.push_put,Limit.image_eq h] at e
  rw [Insertion.push_put] at f
  exact e.symm.trans f

theorem embed_word (w : List ℕ) (a : O) :
    (heights z).push (routing w) (embedNat z a) = embedNat z (routeAt w a) := by
  induction w with
  | nil => exact (heights z).push_id _
  | cons i w h =>
    change (heights z).push (compEmb (skipEmb i) (routing w)) _ = _
    rw [← Insertion.push_comp,h,embed_skip]
    rfl

theorem embed_lift (h : StrictMono σ) (a : O) :
    (heights z).push ((embedBy) h) (embedNat z a) = embedNat z (liftIndex z h a) := by
  obtain ⟨n,l⟩ := orbit_cofinal z a
  obtain ⟨w,t⟩ := Reindex.approximate h n
  have d (i) (v : i ∈ support z (embedNat z a)) : routing w i = σ i := by
    rw [embed_at z l] at v
    exact t i (Finset.mem_range.mp (support_sub z _ _ v)).le
  rw [← (push_eq z _ _ _).mpr d,embed_word,← lift_ground,
    lift_agree z (Reindex.strict w) h (fun i v => t i v.le) l]

noncomputable def sites (a : O) := support z (embedNat z a)

theorem site_test (a : O) (i : ℕ) : i ∈ sites z a ↔ demand z a i ≠ origin := by
  rw [sites,support,Set.Finite.mem_toFinset,Set.mem_setOf_eq,embed_demand]

theorem sites_lift (h : StrictMono σ) (a : O) :
    sites z (liftIndex z h a) = (sites z a).map ((embedBy) h).toEmbedding := by
  rw [sites,sites,← embed_lift,support_push]

theorem all_agreement (h : StrictMono σ) (q : StrictMono τ) (a : O) :
    liftIndex z h a = liftIndex z q a ↔ ∀ i ∈ sites z a, σ i = τ i := by
  rw [← (embed_strict z).injective.eq_iff,← embed_lift,← embed_lift,push_eq]
  rfl

theorem all_range (h : StrictMono σ) (a : O) :
    a ∈ Set.range (liftIndex z h) ↔ ∀ i ∈ sites z a, i ∈ Set.range σ := by
  constructor
  · rintro ⟨x,rfl⟩
    apply (push_range z ((embedBy) h) _).mp
    exact ⟨_,embed_lift z h x⟩
  intro t
  obtain ⟨x,l⟩ := (push_range z ((embedBy) h) (embedNat z a)).mpr t
  have v : x < threshold z ℕ 0 := by
    apply (height_push z ((embedBy) h)).lt_iff_lt.mp
    rw [l,threshold,Insertion.push_put,Finset.map_empty]
    exact embed_low z a
  obtain ⟨y,rfl⟩ := (embed_range z x).mpr v
  rw [embed_lift] at l
  exact ⟨_,(embed_strict z).injective l⟩

theorem all_demand (h : StrictMono σ) (a : O) :
    a ∈ Set.range (liftIndex z h) ↔ ∀ i, i ∉ Set.range σ → demand z a i = origin := by
  rw [all_range]
  simp only [site_test]
  exact ⟨fun g i l => by_contra fun e => l (g i e),
    fun g i l => by_contra fun e => l (g i e)⟩

#print axioms push_range
#print axioms push_eq
#print axioms embed_word
#print axioms embed_lift
#print axioms site_test
#print axioms sites_lift
#print axioms all_agreement
#print axioms all_range
#print axioms all_demand

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
