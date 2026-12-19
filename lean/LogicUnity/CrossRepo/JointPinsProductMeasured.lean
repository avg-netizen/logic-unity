import LogicUnity.CrossRepo.JointPinsProductCarrier

/-!
# Exact application and completion on arbitrarily prescribed small domains

The old shifts restrict literally. All named maps are movers for both
systems on a common cofinal suborder, including when the suborder is
countable. The unrestricted composition equations remain global.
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

structure Measured (A : Set I) (F : ℕ → I → I) : Prop extends Carrier A where
  seeds : ∀ n, s n ∈ A
  stable : ∀ a, Set.MapsTo (family K F a) A A
  global : Complete (s) (family K F)
  native : Realization (fun n => (⟨s n,seeds n⟩ : A))
    (fun a => (stable a).restrict (family K F a) A A)

theorem measured (v : Copy H f) : Measured (Set.range f) v.action := by
  let e := v.elementary.mono.orderIso f
  let g := family K v.action
  have u (a : Name) : Set.MapsTo (g a) (Set.range f) (Set.range f) := by
    cases a with
    | j n => exact v.shifts (skipAt_mono n)
    | r n => exact v.stable n
  let k (a : Name) := (u a).restrict (g a) (Set.range f) (Set.range f)
  let p (n : ℕ) : Set.range f := ⟨s n,v.tower.seeds n⟩
  have b (n : ℕ) : p n = e (v.point (P n)) := Subtype.ext (v.seed_at _).symm
  have w (a : Name) (x : H) : k a (e x) = e (family v.actJ v.actR a x) := by
    cases a with
    | j n => exact Subtype.ext (v.carryJ n x)
    | r n => exact Subtype.ext (v.carry n x)
  have h := on_iterate v
  have t := intrinsic v
  refine ⟨carrier v,v.tower.seeds,u,h,?_⟩
  change Realization p k
  refine Realization.of_two ⟨⟨fun _ _ l => h.inc l,?_⟩,?_⟩ ?_ ?_
  · exact fun a i j => Subtype.ext_iff.trans (h.read a i j)
  · exact fun a b c l x => Subtype.ext (h.squares a b c l x.val)
  · intro a
    rw [b]
    exact move_under e (t.rows a) (w a)
  exact fun a => elementary_under e (more v) (t.elem a) (w a)

theorem measured_domain {B : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #B ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H A : Set I) (F : ℕ → I → I), B ⊆ H ∧ H ⊆ A ∧ #A ≤ κ ∧ Tower H A F ∧ Measured A F := by
  obtain ⟨H,h,g,f,v⟩ := copy l b m
  exact ⟨H,Set.range f,_,h,v.cover,mk_range_le.trans g,v.tower,measured v⟩

theorem countable {B : Set I} (b : B.Countable) :
    ∃ (H A : Set I) (F : ℕ → I → I), B ⊆ H ∧ H ⊆ A ∧ A.Countable ∧ Tower H A F ∧
      Measured A F := by
  haveI := infinite_base M
  obtain ⟨H,A,F,h,a,g,t,v⟩ := measured_domain le_rfl (le_aleph0_iff_set_countable.mpr b)
    (aleph0_le_mk Ω)
  exact ⟨H,A,F,h,a,le_aleph0_iff_set_countable.mp g,t,v⟩

end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.measured
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.measured_domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.countable
