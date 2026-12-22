import LogicUnity.CrossRepo.JointPinsWellorderPieceFunctor

/-!
# The elementary copies on order-isomorphic sets and recovery of the original action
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
local notation "LX" => onRegion z (Set.univ : Set X)
local notation "LY" => onRegion z (Set.univ : Set Y)
local notation "LZ" => onRegion z (Set.univ : Set Z)
local notation "LN" => onRegion z (Set.univ : Set ℕ)
local notation "partOf" => onRegion z
variable {W₀ : Type} [LinearOrder W₀]

noncomputable def natIso : Space o ≃[membership] LN :=
  rangeIso (arrival z) (Set.ext fun x => (arrive_range z x).trans (sub_low z x).symm)

theorem natIso_apply (a : Space o) : (natIso z a).val = arrive z a := rfl

theorem natIso_reindex (h : StrictMono σ) (a : Space o) :
    mapLow z ((embedBy) h) (natIso z a) = natIso z (Reindex.elementary z h a) :=
  Subtype.ext (arrive_lift z h a)

theorem natIso_shift (i : ℕ) (a : Space o) :
    mapLow z (skipEmb i) (natIso z a) = natIso z ((J) i a) :=
  Subtype.ext (arrive_skip z a i)

theorem natIso_generator (a : Space o) :
    mapLow z (skipEmb 0) (natIso z a) = natIso z (z.val.val a) :=
  natIso_shift z 0 a

theorem natIso_marker (i : ℕ) :
    natIso z (V (κ i)) = markLow z i := by
  apply Subtype.ext
  rw [natIso_apply,arrive_level,embed_at z (kappa_lt_succ A z i)]
  have e := Faces.range_pos i (i+1) (Nat.lt_succ_self i)
  have t := marker_at z (Finset.mem_range.mpr (Nat.lt_succ_self i))
  rw [e] at t
  rw [t]
  rfl

noncomputable def copyIso (p : X ↪o Y) (S : Set Y) (h : Set.range p = S) :
    LX ≃[membership] partOf S :=
  restrictIso (push z p) ((region_push z p Set.univ).trans
    (by rw [Set.image_univ,h]; rfl))

theorem copyIso_apply (p : X ↪o Y) (S : Set Y) (h : Set.range p = S) (x : LX) :
    (copyIso z p S h x).val = push z p x.val := rfl

theorem copies_equiv (S : Set X) (T : Set Y) (e : S ≃o T) :
    Nonempty (partOf S ≃[membership] partOf T) := by
  let p : S ↪o X := OrderEmbedding.subtype _
  let q : S ↪o Y := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have l : Set.range p = S := Set.ext fun i =>
    ⟨by rintro ⟨a,rfl⟩; exact a.prop,fun t => ⟨⟨i,t⟩,rfl⟩⟩
  have r : Set.range q = T := by
    ext i
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).prop
    intro t
    exact ⟨e.symm ⟨i,t⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let f := (copyIso z p S l).symm.toElementaryEmbedding
  let g := (copyIso z q T r).toElementaryEmbedding
  exact ⟨surjIso (g.comp f) ((copyIso z q T r).surjective.comp
    (copyIso z p S l).symm.surjective)⟩

noncomputable def hullIso (S : Set ℕ) : onSites z S ≃[membership] partOf S :=
  restrictIso (arrival z) (arrive_hull z S)

theorem hulls_equiv (S T : Set ℕ) (e : S ≃o T) : Nonempty (onSites z S ≃[membership] onSites z T) := by
  obtain ⟨g⟩ := copies_equiv z S T e
  let u := (hullIso z T).symm
  exact ⟨surjIso (u.toElementaryEmbedding.comp
    (g.toElementaryEmbedding.comp (hullIso z S).toElementaryEmbedding))
    (u.surjective.comp (g.surjective.comp (hullIso z S).surjective))⟩

#print axioms natIso
#print axioms natIso_reindex
#print axioms natIso_shift
#print axioms natIso_generator
#print axioms natIso_marker
#print axioms copyIso
#print axioms copyIso_apply
#print axioms copies_equiv
#print axioms hullIso
#print axioms hulls_equiv

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
