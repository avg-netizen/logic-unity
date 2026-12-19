import LogicUnity.CrossRepo.JointPinsProductAbstract

/-!
# Recognition in the index order and inside the original iterate

For every small packet one pair of nested sets works for all applications.
The square tests use just the original seeds. Their answers agree with
literal product equalities in any pointed embedding algebra.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
open PairSlots ImageMover
namespace Products
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}

variable {a b c : Name}

theorem indices : Complete P (family J R) :=
  seed_family inc J_base (fun n => (strict n).comp inc) index_laws diagonal

theorem on_iterate (v : Copy H f) : Complete (s) (family K v.action) :=
  seed_family (seed_strictMono M) (fun n => shift_seed M _ (skipAt_mono n))
    (fun n _ _ l => ((v.diagram n).order (v.tower.seeds _) (v.tower.seeds _)).mp
      (seed_strictMono M l)) v.global v.self

theorem on_hull (v : Copy H f) : Complete (v.point ∘ P) (family v.actJ v.actR) := by
  apply seed_family (v.point_strict.comp inc) _ (fun n =>
    (v.act_mono (strict n)).comp (v.point_strict.comp inc)) v.laws
    (fun n => v.act_law (diagonal n))
  intro n i
  exact (v.act_point (J_strict n) (P i)).trans (congrArg v.point (J_base n i))

theorem domain {B : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #B ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H A : Set I) (F : ℕ → I → I), B ⊆ H ∧ #A ≤ κ ∧ Tower H A F ∧
      Complete (s) (family K F) := by
  obtain ⟨H,h,g,f,v⟩ := copy l b m
  exact ⟨H,Set.range f,_,h,mk_range_le.trans g,v.tower,on_iterate v⟩

open LogicUnity.TrackA

theorem universal {X : Type v} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
    (z : B.A) (v : Copy H f) :
    B.app (Abstract.name z a) (Abstract.name z b) = Abstract.name z c ↔
      Probe (s) (family K v.action) a b c :=
  Abstract.transfer z (on_iterate v)

end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.on_iterate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.on_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.universal
