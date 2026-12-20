import LogicUnity.CrossRepo.JointPinsCardinalStageBasis

/-!
# Simultaneous amalgamation and interpretations

A finite list of terms can be interpreted on one chart. Equality
and order in every other interpretation that respects reindexing
are then determined on that same chart.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}

theorem merge (b : Basis X) (a : Good X w) (d : Good X z) (i j : ℕ) :
    ∃ y, Good X y ∧ ∃ p q : ℕ → ℕ, StrictMono p ∧ StrictMono q ∧
      (∀ k < i, y (p k) = w k) ∧ ∀ k < j, y (q k) = z k := by
  obtain ⟨y,l,e⟩ := cover b (band w i ∪ band z j)
    fun _ h => (Finset.mem_union.mp h).elim (band_mem a _) (band_mem d _)
  obtain ⟨p,m,f⟩ := subindex (n:=i) a.1 l.1
    fun _ h => e _ (Finset.mem_union_left _ (band_at _ h))
  obtain ⟨q,n,g⟩ := subindex (n:=j) d.1 l.1
    fun _ h => e _ (Finset.mem_union_right _ (band_at _ h))
  exact ⟨y,l,p,q,m,n,f,g⟩

theorem recode (A : Atlas M H) (m : StrictMono y) (a : StrictMono p) (x : H)
    (e : ∀ i < span x, y (p i) = w i) : A.build (A.act a x) y = A.build x w :=
  (index A m a x).trans (finite _ _ e)

theorem together (b : Basis X) (F : Finset I) (h : ∀ x ∈ F, x ∈ hull A X) :
    ∃ w, Good X w ∧ ∀ x ∈ F, ∃ y : H, A.build y w = x := by
  classical
  choose f m a e using fun x : F => h x.val x.property
  let L (x : F) := band (f x) (span (a x))
  obtain ⟨w,k,g⟩ := cover b (Finset.univ.biUnion L) (by
    intro y l
    obtain ⟨x,_,q⟩ := Finset.mem_biUnion.mp l
    exact band_mem (m x) y q)
  refine ⟨w,k,fun x d => ?_⟩
  let z : F := ⟨x,d⟩
  obtain ⟨p,u,t⟩ := subindex (n:=span (a z)) (m z).1 k.1 (fun i l =>
    g _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ z,band_at _ l⟩))
  exact ⟨A.act u (a z),(recode A k.1 u _ t).trans (e z)⟩

variable {α : Type v} [LinearOrder α]

structure Read (A : Atlas M H) (X : Set I) (α : Type v) [LinearOrder α] where
  eval : (ℕ → I) → H → α
  mono : ∀ w, Good X w → StrictMono (eval w)
  recode : ∀ {w z}, Good X w → Good X z → ∀ {p : ℕ → ℕ} (a : StrictMono p) x,
    (∀ i < span x, z (p i) = w i) → eval z (A.act a x) = eval w x

namespace Read
variable (T : Read A X α)

theorem compare (b : Basis X) (u : Good X w) (l : Good X z) (x y : H) :
    A.build x w < A.build y z ↔ T.eval w x < T.eval z y := by
  obtain ⟨k,d,p,q,m,n,r,h⟩ := merge b u l (span x) (span y)
  rw [←Expansion.recode A d.1 m x r,←Expansion.recode A d.1 n y h,
    ←T.recode u d m x r,←T.recode l d n y h]
  exact (strict A d.1).lt_iff_lt.trans (T.mono _ d).lt_iff_lt.symm

theorem present (x : hull A X) :
    ∃ w, Good X w ∧ ∃ z : H, A.build z w = x.val := x.property

noncomputable def apply (x : hull A X) : α :=
  let e := present x
  T.eval e.choose e.choose_spec.2.choose

theorem along (b : Basis X) (u : Good X w) (x : H) :
    T.apply (point u x A) = T.eval w x := by
  let e := present (point u x A)
  have t : A.build e.choose_spec.2.choose e.choose = A.build x w := e.choose_spec.2.choose_spec
  exact le_antisymm (le_of_not_gt fun h => t.symm.not_lt ((T.compare b u e.choose_spec.1 _ _).mpr h))
    (le_of_not_gt fun h => t.not_lt ((T.compare b e.choose_spec.1 u _ _).mpr h))

theorem strict (b : Basis X) : StrictMono T.apply :=
  fun x y h => (T.compare b (present x).choose_spec.1 (present y).choose_spec.1 _ _).mp
    ((present x).choose_spec.2.choose_spec.trans_lt
      ((show x.val < y.val from h).trans_eq (present y).choose_spec.2.choose_spec.symm))

end Read
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.merge
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.recode
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.together
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Read.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Read.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Read.strict
