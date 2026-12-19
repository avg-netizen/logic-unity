import LogicUnity.CrossRepo.JointPinsPairExterior

/-!
# The common composition laws on and off the copy

A composition square needs a comparison only at the input and the
two intermediate values. The same proof works for an invariant set
and its invariant complement.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M


universe w
structure LawsAt {X : Type v} (A B : ℕ → X → X) (x : X) : Prop where
  jj : ∀ {i n}, i ≤ n → A (n+1) (A i x) = A i (A n x)
  own : ∀ n, B n (A (n+1) x) = A (n+1) (A n x)
  early : ∀ {i n}, i ≤ n → B (n+1) (A i x) = A i (B n x)
  late : ∀ {i n}, n+2 ≤ i → B n (A i x) = A (i+1) (B n x)
  far : ∀ {i n}, i+2 ≤ n → B (n+1) (B i x) = B i (B n x)

theorem LawsAt.transfer {X : Type v} {Y : Type w} {A B : ℕ → X → X} {C D : ℕ → Y → Y}
    {x : X} (l : LawsAt A B x) (g : X → Y) (a : ∀ n y, C n (g y) = g (A n y))
    (b : ∀ n y, D n (g y) = g (B n y)) : LawsAt C D (g x) := by
  constructor
  · intro i n h; simp only [a,l.jj h]
  · intro n; simp only [a,b,l.own n]
  · intro i n h; simp only [a,b,l.early h]
  · intro i n h; simp only [a,b,l.late h]
  · intro i n h; simp only [b,l.far h]

theorem index_laws (x : ℕ) : LawsAt J R x :=
  ⟨fun h => JJ h x,fun n => square n x,fun h => translated h x,
    fun h => later h x,fun h => separated h x⟩

theorem outer_laws (x : I) : LawsAt K outer x :=
  ⟨fun h => omits _ _ h x,fun n => (outer_forced n x).trans (omits n n le_rfl x).symm,
    fun h => outer_early h x,fun h => outer_late h x,fun h => outer_far h x⟩

namespace Copy
variable (v : Copy H f)

noncomputable def actJ (n : ℕ) : H → H := v.toSeedHull.act (J_strict n)
noncomputable def actR (n : ℕ) : H → H := v.toSeedHull.act (strict n)

theorem act_law {p q r t : ℕ → ℕ}
    {a : StrictMono p} {b : StrictMono q} {c : StrictMono r} {d : StrictMono t}
    (e : ∀ i, p (q i) = r (t i)) (x : H) :
    v.toSeedHull.act a (v.toSeedHull.act b x) = v.toSeedHull.act c (v.toSeedHull.act d x) := by
  rw [←v.toSeedHull.act_comp,←v.toSeedHull.act_comp]
  exact congrFun (v.toSeedHull.act_congr _ _ (funext e)) x

theorem laws (x : H) : LawsAt v.actJ v.actR x :=
  ⟨fun h => v.act_law (JJ h) x,fun n => v.act_law (square n) x,
    fun h => v.act_law (translated h) x,fun h => v.act_law (later h) x,
    fun h => v.act_law (separated h) x⟩

theorem carryJ (n : ℕ) (x : H) : K n (f x) = f (v.actJ n x) :=
  (v.along (skipAt_mono n) x).symm

include v

theorem outer_iff (n : ℕ) (x : I) :
    outer n x ∈ Set.range f ↔ x ∈ Set.range f := by
  rcases outer_cases (x:=x) n with ⟨y,rfl⟩|h
  · rw [outer_forced]
    simp only [omitSlot,v.preimage]
  rw [outer_free h]
  exact v.preimage _ _

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.LawsAt.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.index_laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.carryJ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.outer_iff
