import LogicUnity.CrossRepo.JointPinsAllShiftMovers

/-!
# Small native suborders carrying the entire action of the slot maps

The number of slot maps does not affect the cardinal bound. Each of
their values at one point can be obtained using a finite word.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)

structure SeedHull (H : Set I) : Prop extends Native H where
  seeds : ∀ i, s i ∈ H
  maps : ∀ {p : ℕ → ℕ} (a : StrictMono p), Set.MapsTo (shift M p a) H H

noncomputable def seedOp (M : NormalMeasure Ω) (i : ULift.{u} (ℕ ⊕ List ℕ))
    (L _ _ : List (IterUlt M)) : List (IterUlt M) :=
  match i.down with
  | .inl n => [seed (M:=M) n]
  | .inr w => L.map fun x => shift M (Blocks.read x w) (Blocks.read x w).strictMono x

theorem seed_hull {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ) (b : #F ≤ κ) :
    ∃ H : Set I, F ⊆ H ∧ #H ≤ κ ∧ SeedHull H := by
  obtain ⟨H,e,m,v,w⟩ := native_hull (s 0) l (mk_le_aleph0.trans l) (seedOp M) b
  refine ⟨H,e,m,v,?_,?_⟩
  · intro n
    exact w ⟨.inl n⟩ [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self
  intro p a x hx
  have t := w ⟨.inr (Blocks.word x p)⟩ [x] [] [] (by simpa using hx) (by simp) (by simp)
  apply t
  simp [seedOp,Blocks.read_shift x a]

namespace SeedHull
variable (v : SeedHull H)

def point (i : ℕ) : H := ⟨s i,v.seeds i⟩

def act (a : StrictMono p) := (v.maps a).restrict (shift M p a) H H

theorem point_strict : StrictMono v.point := fun _ _ l => seed_strictMono M l

theorem act_point (a : StrictMono p) (i : ℕ) : v.act a (v.point i) = v.point (p i) :=
  Subtype.ext (shift_seed M _ a _)

theorem act_mono (a : StrictMono p) : StrictMono (v.act a) :=
  fun _ _ l => shift_strictMono M _ a l

theorem act_comp (a : StrictMono p) (b : StrictMono q) (x : H) :
    v.act (a.comp b) x = v.act a (v.act b x) :=
  Subtype.ext (shift_comp M _ _ a b x.val)

theorem act_congr (a : StrictMono p) (b : StrictMono q) (e : p = q) :
    v.act a = v.act b := by subst q; rfl

theorem faithful (a : StrictMono p) (b : StrictMono q) :
    v.act a = v.act b ↔ p = q := by
  refine ⟨fun h => ?_,v.act_congr a b⟩
  funext i
  exact v.point_strict.injective ((v.act_point a i).symm.trans
    ((congrFun h (v.point i)).trans (v.act_point b i)))

theorem elementary (a : StrictMono p) : Elementary (v.act a) :=
  v.toNative.elementary (fun φ x => sat_shift a φ x) (v.maps a)

theorem signed (a : StrictMono p) (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (v.act a ∘ x) (v.act a ∘ y) :=
  v.toNative.signs (shift_rows a) (v.maps a) n x y

theorem moverE (a : StrictMono p) {i : ℕ} (l : ∀ j < i, p j = j) (m : i < p i) :
    Mover (v.act a) (v.point i) :=
  v.toNative.mover (v.maps a) (shift_mover M a l m)

theorem moverI (a : StrictMono p) {i : ℕ} (l : ∀ j < i, p j = j) (m : i < p i) :
    MoverI (v.act a) (v.point i) :=
  (v.elementary a).mover (v.moverE a l m).fix (v.moverE a l m).moves

theorem cofinal (x : H) : ∃ n, x < v.point n := by
  suffices ∀ y : I, ∃ n, y < s n from this x.val
  intro y
  exact Quotient.inductionOn y fun z => ⟨_,arity_le_lt_seed M z.fn⟩

end SeedHull


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.seed_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.moverE
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.moverI
#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.cofinal
