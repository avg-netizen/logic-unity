import LogicUnity.CrossRepo.JointPinsCardinalPairReserve

/-!
# Propagating from one band to the next

Starting at the second band, both shifts send each endpoint to the
next endpoint. The whole finite next band can therefore be filled,
with all reserves restored for a further step.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

variable {V : Moves ℕ} {p : ℕ → ℕ} {n i j k : ℕ}
variable {f g : ℕ → IterUlt M}
local notation "R" => actual M

/-- Orbit data independent of the measured order. -/
structure Orbit (V : Moves ℕ) (p : ℕ → ℕ) : Prop where
  inc : StrictMono p
  zero : p 0 = 0
  step : ∀ n, V.J (p n) = p (n+1)
  base : ∀ i < p 1, V.K i = i

def band (p : ℕ → ℕ) (n : ℕ) := Set.Icc (p n) (p (n+1))

structure Chart (M : NormalMeasure Ω) (V : Moves ℕ) (p : ℕ → ℕ)
    (n : ℕ) (f : ℕ → IterUlt M) : Prop where
  realizes : Realizes V (actual M) (band p n) f
  safe : Safe (actual M) (Multiple 1) (f '' band p n)
  low : f (p n) = seed (M:=M) n
  top : f (p (n+1)) = seed (M:=M) (n+1)

theorem Orbit.left (a : Orbit V p) (n : ℕ) : p n ∈ band p n :=
  ⟨le_rfl,(a.inc (Nat.lt_succ_self _)).le⟩

theorem Orbit.right (a : Orbit V p) (n : ℕ) : p (n+1) ∈ band p n :=
  ⟨(a.inc (Nat.lt_succ_self _)).le,le_rfl⟩

theorem Orbit.J (a : Orbit V p) (h : i ∈ band p n) : V.J i ∈ band p (n+1) :=
  ⟨(a.step n).symm.le.trans (V.jm.monotone h.1),
    (V.jm.monotone h.2).trans_eq (a.step _)⟩

theorem Orbit.shift (a : Orbit V p) (L : Laws V) (n : ℕ) :
    V.K (p (n+1)) = p (n+2) := by
  have d : V.Still (p (n+1)) := (a.step n) ▸ L.square _
  exact Eq.trans d (a.step _)

theorem Orbit.K (a : Orbit V p) (L : Laws V) (h : i ∈ band p (n+1)) :
    V.K i ∈ band p (n+2) :=
  ⟨(a.shift L n).symm.le.trans (V.km.monotone h.1),
    (V.km.monotone h.2).trans_eq (a.shift L _)⟩

theorem Chart.extend (L : Laws V) (a : Orbit V p) (h : Chart M V p (n+1) f) :
    ∃ g, Chart M V p (n+2) g ∧ Advances V (R) (band p (n+1)) f g := by
  have d : V.push (band p (n+1)) ⊆ band p (n+2) := by
    rintro _ (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
    · exact a.J m
    exact a.K L m
  have t : (band p (n+2)).Finite := Set.finite_Icc _ _
  obtain ⟨g,b,r,v⟩ := next_diagram L t d (.inl ⟨_,a.left _,a.step _⟩)
    (.inl ⟨_,a.right _,a.step _⟩) (fun _ q => q) h.realizes h.safe
  refine ⟨g,⟨r,v,?_,?_⟩,b⟩
  · rw [←a.step (n+1),b.left (a.left _),h.low]
    exact shift_seed M _ succ_strict _
  rw [←a.step (n+2),b.left (a.right _),h.top]
  exact shift_seed M _ succ_strict _

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Orbit.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Chart.extend
