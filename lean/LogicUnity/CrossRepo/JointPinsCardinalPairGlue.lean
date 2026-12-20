import LogicUnity.CrossRepo.JointPinsCardinalPairLaunch

/-!
# Gluing the bands to a global comparison embedding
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

theorem Orbit.locate (a : Orbit V p) (i : ℕ) : ∃ n, p n ≤ i ∧ i < p (n+1) := by
  induction i with
  | zero =>
    exact ⟨0,a.zero.le,a.zero.symm.trans_lt (a.inc (Nat.lt_succ_self _))⟩
  | succ i ih =>
    obtain ⟨n,h,q⟩ := ih
    rcases (Nat.succ_le_of_lt q).eq_or_lt with w|w
    · exact ⟨n+1,w.symm.le,w.trans_lt (a.inc (Nat.lt_succ_self _))⟩
    exact ⟨n,h.trans (Nat.le_succ _),w⟩

theorem Orbit.unique (a : Orbit V p) (l : p j ≤ i) (u : i < p (j+1))
    (m : p k ≤ i) (r : i < p (k+1)) : j = k :=
  Nat.le_antisymm (Nat.le_of_lt_succ (a.inc.lt_iff_lt.mp (l.trans_lt r)))
    (Nat.le_of_lt_succ (a.inc.lt_iff_lt.mp (m.trans_lt u)))

theorem Orbit.glue (a : Orbit V p) (g : ℕ → ℕ → I)
    (inc : ∀ n, StrictMonoOn (g n) (band p n))
    (lo : ∀ n, g n (p n) = s n) (hi : ∀ n, g n (p (n+1)) = s (n+1)) :
    ∃ e : ℕ → I, StrictMono e ∧ (∀ n, e (p n) = s n) ∧
      ∀ n, Set.EqOn e (g n) (band p n) := by
  choose h l u using a.locate
  let e (i : ℕ) := g (h i) i
  have v {i n} (q : p n ≤ i) (w : i < p (n+1)) : e i = g n i := by
    unfold e
    rw [a.unique (l i) (u i) q w]
  have b (n) : e (p n) = s n :=
    (v le_rfl (a.inc (Nat.lt_succ_self _))).trans (lo n)
  have d (n) : Set.EqOn e (g n) (band p n) := by
    intro i m
    rcases m.2.eq_or_lt with rfl|t
    · exact (b _).trans (hi _).symm
    exact v m.1 t
  refine ⟨e,strictMono_nat_of_lt_succ ?_,b,d⟩
  intro i
  obtain ⟨n,p₀,p₁⟩ := a.locate i
  have t : i ∈ band p n := ⟨p₀,p₁.le⟩
  have w : i+1 ∈ band p n := ⟨p₀.trans (Nat.le_succ _),p₁⟩
  rw [d n t,d n w]
  exact inc n t w (Nat.lt_succ_self _)

structure Address (M : NormalMeasure Ω) (V : Moves ℕ) (p : ℕ → ℕ)
    (e : ℕ → IterUlt M) : Prop where
  mono : StrictMono e
  orbit : ∀ n, e (p n) = seed (M:=M) n
  J : ∀ i, e (V.J i) = up M (e i)
  K : ∀ i, e (V.K i) = kShift M (e i)

variable (M) in
theorem address (L : Laws V) (a : Orbit V p) : ∃ e, Address M V p e := by
  obtain ⟨f,g,d,h,r⟩ := sequence M L a
  let t : ℕ → ℕ → I
    | 0 => f
    | n+1 => g n
  have q (n) : StrictMonoOn (t n) (band p n) := by
    cases n with
    | zero => exact d.mono
    | succ n => exact (h n).realizes.inc
  have lo (n) : t n (p n) = s n := by
    cases n with
    | zero => exact d.low
    | succ n => exact (h n).low
  have hi (n) : t n (p (n+1)) = s (n+1) := by
    cases n with
    | zero => exact d.top
    | succ n => exact (h n).top
  obtain ⟨e,m,b,v⟩ := a.glue t q lo hi
  refine ⟨e,m,b,?_,?_⟩
  · intro i
    obtain ⟨n,l,u⟩ := a.locate i
    have j : i ∈ band p n := ⟨l,u.le⟩
    rw [v _ (a.J j),v _ j]
    cases n with
    | zero => exact d.step _ j
    | succ n => exact (r n).left j
  intro i
  obtain ⟨n,l,u⟩ := a.locate i
  have j : i ∈ band p n := ⟨l,u.le⟩
  cases n with
  | zero =>
    rw [a.base i u,v _ j]
    exact (d.fix _ u).symm
  | succ n =>
    rw [v _ (a.K L j),v _ j]
    exact (r n).right j

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Orbit.glue
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.address
