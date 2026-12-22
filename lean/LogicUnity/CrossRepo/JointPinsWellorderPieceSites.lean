import LogicUnity.CrossRepo.JointPinsWellorderPieceRigidity

/-!
# Exact comparison of all the elementary intersections in the rank universe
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
local notation "Hw" => onSites z

theorem all_sites_safe (S : Set ℕ) : Safe z S :=
  into_safe z ((safe_below z).mpr (Direct.at_omega z)) (OrderEmbedding.subtype _)

noncomputable def siteChart (S : Set ℕ) :
    onRegion z (Set.univ : Set S) ≃[membership] Hw S := by
  let p : S ↪o ℕ := OrderEmbedding.subtype _
  have m : Set.range p = S := Set.ext fun i =>
    ⟨by rintro ⟨a,rfl⟩; exact a.prop,fun t => ⟨⟨i,t⟩,rfl⟩⟩
  let f := copyIso z p S m
  let g := (hullIso z S).symm
  exact surjIso (g.toElementaryEmbedding.comp f.toElementaryEmbedding)
    (g.surjective.comp f.surjective)

theorem elementary_between (S T : Set ℕ) :
    Nonempty (Hw S ↪ₑ[membership] Hw T) ↔ Nonempty (S ↪o T) := by
  rw [← comparison_iff z (X:=S) (all_sites_safe z T)]
  constructor
  · rintro ⟨f⟩
    exact ⟨(siteChart z T).symm.toElementaryEmbedding.comp
      (f.comp (siteChart z S).toElementaryEmbedding)⟩
  rintro ⟨f⟩
  exact ⟨(siteChart z T).toElementaryEmbedding.comp
    (f.comp (siteChart z S).symm.toElementaryEmbedding)⟩

theorem membership_between (S T : Set ℕ) :
    (∃ f : Hw S → Hw T, PreservesMem f) ↔ Nonempty (S ↪o T) := by
  constructor
  · rintro ⟨f,t⟩
    let e := (siteChart z S).toElementaryEmbedding
    let d := (siteChart z T).symm.toElementaryEmbedding
    exact reflect_order z (all_sites_safe z T) (d ∘ f ∘ e)
      (fun {_ _} l => (map_mem d _ _).mp (t ((map_mem e _ _).mp l)))
  intro t
  obtain ⟨f⟩ := (elementary_between z S T).mpr t
  exact ⟨f,fun {_ _} l => (map_mem f _ _).mp l⟩

theorem hulls_classified (S T : Set ℕ) :
    Nonempty (Hw S ≃[membership] Hw T) ↔ Nonempty (S ≃o T) := by
  refine ⟨?_,fun ⟨e⟩ => hulls_equiv z S T e⟩
  rintro ⟨f⟩
  obtain ⟨p⟩ := (elementary_between z S T).mp ⟨f.toElementaryEmbedding⟩
  obtain ⟨q⟩ := (elementary_between z T S).mp ⟨f.symm.toElementaryEmbedding⟩
  have m : typeLT S ≤ typeLT T := Ordinal.type_le_iff'.mpr ⟨p.ltEmbedding⟩
  have n : typeLT T ≤ typeLT S := Ordinal.type_le_iff'.mpr ⟨q.ltEmbedding⟩
  obtain ⟨r⟩ := Ordinal.type_eq.mp (m.antisymm n)
  exact ⟨OrderIso.ofRelIsoLT r⟩

theorem hull_wf (S : Set ℕ) : WellFounded (@Mem (Hw S) _) := by
  let e := (siteChart z S).symm.toElementaryEmbedding
  exact Subrelation.wf (fun {_ _} t => (map_mem e _ _).mp t)
    (InvImage.wf e (all_sites_safe z S))

theorem hull_unique {S T : Set ℕ} (u v : Hw S ≃[membership] Hw T) : u = v :=
  iso_rigid (hull_wf z S) ((extensional_iff (Hw T).subtype).mpr space_extensional) u v

theorem infinite_hull (S : Set ℕ) [Infinite S] :
    ∃! _ : Space o ≃[membership] Hw S, True := by
  let e := Nat.Subtype.orderIsoOfNat S
  let p : ℕ ↪o ℕ := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S))
  have t : Set.range (p : ℕ → ℕ) = S := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).prop
    intro l
    exact ⟨e.symm ⟨i,l⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have w : WellFounded (@Mem (Space o) _) :=
    Subrelation.wf (fun {_ _} h => ZFSet.rank_lt_of_mem h)
      (InvImage.wf (fun x : Space o => x.val.rank) wellFounded_lt)
  have v : Set.range (Reindex.elementary z p.strictMono) = hull z S := by
    rw [← hull_range,t]
  exact ⟨rangeIso (Reindex.elementary z p.strictMono) (S₂:=Hw S) v,trivial,
    fun f _ => iso_rigid w ((extensional_iff (Hw S).subtype).mpr space_extensional) f _⟩

theorem finite_hull (F : Finset ℕ) :
    ∃! _ : Hw (Set.Iio F.card) ≃[membership] Hw (F : Set ℕ), True := by
  have t : Set.Iio F.card ≃o (F : Set ℕ) :=
    Fin.orderIsoSubtype.symm.trans (F.orderIsoOfFin rfl)
  obtain ⟨u⟩ := hulls_equiv z _ _ t
  exact ⟨u,trivial,fun v _ => hull_unique z v u⟩

theorem site_count (F G : Finset ℕ) :
    Nonempty (Hw (F : Set ℕ) ↪ₑ[membership] Hw (G : Set ℕ)) ↔ F.card ≤ G.card := by
  rw [elementary_between]
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_le_of_injective e e.injective
  intro l
  let p := Fin.castLEOrderEmb l
  exact ⟨(F.orderIsoOfFin rfl).symm.toOrderEmbedding.trans
    (p.trans (G.orderIsoOfFin rfl).toOrderEmbedding)⟩

#print axioms finite_hull
#print axioms site_count
#print axioms all_sites_safe
#print axioms siteChart
#print axioms elementary_between
#print axioms membership_between
#print axioms hulls_classified
#print axioms hull_wf
#print axioms hull_unique
#print axioms infinite_hull

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
