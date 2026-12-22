import LogicUnity.CrossRepo.JointPinsWellorderPieceAlong

/-!
# Canonical decomposition of every mover over its infinite support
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
local notation "pick" => ℕ ↪o ℕ
local notation "oneₙ" => idEmb ℕ
variable {p₁ p₂ : ℕ ↪o ℕ}

/-- No omission can be factored out on the left. -/
def Reduced (v : Self₁) := spectrum z v = Set.univ

theorem reduced_iff (v : Self₁) :
    Reduced z v ↔ ∀ i, v ∉ Set.range ((ap) (D i)) := by
  simp only [← spectrum_iff,Reduced,Set.eq_univ_iff_forall]

theorem reduced_generator : Reduced z z := by
  change spectrum z (D 0) = _
  rw [spectrum_shift]
  exact Set.eq_univ_of_forall (fun i => Nat.zero_le i)

theorem full_along (p : pick) {v : Self₁} (h : Reduced z v) :
    spectrum z (along z p v) = Set.range p := by
  rw [along_support,h,Set.image_univ]

theorem enumerate_infinite (S : Set ℕ) (h : S.Infinite) :
    ∃ p : pick, Set.range (p : ℕ → ℕ) = S := by
  haveI : Infinite S := h.to_subtype
  let e := Nat.Subtype.orderIsoOfNat S
  let p : pick := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S))
  refine ⟨p,?_⟩
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (e j).prop
  exact fun t => ⟨e.symm ⟨i,t⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem all_spectra (S : Set ℕ) : (∃ v : Self₁, spectrum z v = S) ↔ S.Infinite := by
  constructor
  · rintro ⟨v,rfl⟩
    exact spectrum_infinite z v
  intro h
  obtain ⟨p,e⟩ := enumerate_infinite S h
  exact ⟨along z p z,(full_along z p (reduced_generator z)).trans e⟩

theorem factor_along (v : Self₁) :
    ∃ p : pick, ∃ w : Self₁, Reduced z w ∧ along z p w = v := by
  obtain ⟨p,e⟩ := enumerate_infinite _ (spectrum_infinite z v)
  obtain ⟨w,t⟩ := (along_range z p v).mpr e.ge
  refine ⟨p,w,?_,t⟩
  rw [← t,along_support] at e
  apply Set.eq_univ_of_forall
  intro i
  have a : p i ∈ p '' spectrum z w := by rw [← e]; exact ⟨i,rfl⟩
  obtain ⟨j,l,m⟩ := a
  exact p.injective m ▸ l

theorem factor_unique (p q : pick) {u v : Self₁} (s : Reduced z u) (t : Reduced z v)
    (e : along z p u = along z q v) : p = q ∧ u = v := by
  have r := congrArg (spectrum z) e
  rw [full_along z p s,full_along z q t] at r
  have h : p = q := by
    ext i
    exact congrFun ((p.strictMono.range_inj q.strictMono).mp r) i
  subst q
  exact ⟨rfl,along_inj z p e⟩

noncomputable def factors : ((ℕ ↪o ℕ) × {v : Self₁ // Reduced z v}) ≃ Self₁ :=
  Equiv.ofBijective (fun a => along z a.1 a.2.val) (by
    constructor
    · rintro ⟨p,u⟩ ⟨q,v⟩ t
      obtain ⟨l,r⟩ := factor_unique z p q u.prop v.prop t
      exact Prod.ext l (Subtype.ext r)
    intro a
    obtain ⟨p,v,h,t⟩ := factor_along z a
    exact ⟨(p,⟨v,h⟩),t⟩)

theorem factor_range (v : Self₁) :
    Set.range (((factors z).symm v).1 : ℕ → ℕ) = spectrum z v := by
  obtain ⟨⟨p,w⟩,rfl⟩ := (factors z).surjective v
  rw [Equiv.symm_apply_apply]
  exact (full_along z p w.prop).symm

theorem factor_natural (p : pick) (v : Self₁) :
    (factors z).symm (along z p v) =
      (((factors z).symm v).1.trans p,((factors z).symm v).2) := by
  obtain ⟨⟨q,w⟩,rfl⟩ := (factors z).surjective v
  rw [Equiv.symm_apply_apply]
  apply (factors z).injective
  rw [Equiv.apply_symm_apply]
  exact along_comp z q p w.val

#print axioms reduced_iff
#print axioms reduced_generator
#print axioms full_along
#print axioms enumerate_infinite
#print axioms all_spectra
#print axioms factor_along
#print axioms factor_unique
#print axioms factor_range
#print axioms factor_natural

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
