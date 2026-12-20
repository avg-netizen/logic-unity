import LogicUnity.CrossRepo.JointPinsFullCriticalLists

/-!
# Signed answers to every reflection test on marked rows

Use the elementary forward map on the later pins and pull back
through the elementary map on the earlier pins. The choice of
common image allows the tests to be arbitrarily large.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}
open SubtleReflection (Refl)
local notation "Ft" => SubtleOmega.Fact
local notation "Form" => ReflectionCompletion.ShapedFacts.Shape
variable {xs ys : List X} {c : X} {l : ℕ}

variable {z}

theorem aligned_copy {f h : X → X} (u : Elementary f) (v : Elementary h)
    {b c : X} (le : h c ≤ f b) (F : Finset X) (low : ∀ y ∈ F, y < c) :
    ∃ t : X → X, (∀ y ∈ F, ∀ w ∈ F, t y < t w ↔ y < w) ∧
      (∀ x y, f x = h y → y ∈ F → t y = x) ∧ (∀ y ∈ F, t y < b) ∧
      ∀ zs l, (∀ y ∈ zs, y ∈ F) → (Ft (zs.map t) l ↔ Ft zs l) := by
  classical
  obtain ⟨s,d,w⟩ := u.back_below b (F.image h) (by
    intro x m
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
    exact (v.mono (low _ hy)).trans_le le)
  have im {y} (e : y ∈ F) := Finset.mem_image_of_mem h e
  refine ⟨s ∘ h,fun _ e _ a => (d.lt _ (im e) _ (im a)).trans v.mono.lt_iff_lt,?_,
    fun _ e => w _ (im e),?_⟩
  · intro x y a e
    rw [Function.comp_apply,←a]
    exact d.pin x (a.symm ▸ im e)
  intro zs l sub
  rw [← List.map_map]
  refine (d.signed _ _ ?_).trans (v.facts _ _)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact im (sub x hx)

variable (L : Leveled) (d : Logical (B:=B) z) (a : Marked (B:=B) z xs)
    (b : xs.Pairwise (· < ·)) (fit : l < xs.length)
include L d a b fit

theorem reflect_signed (F : Finset X) (low : ∀ y ∈ F, y < c)
    (top : xs.getLast? = some c) :
    ∃ t : X → X, (∀ y ∈ F, ∀ w ∈ F, t y < t w ↔ y < w) ∧
      (∀ y ∈ F, y < xs[0]'(by omega) → t y = y) ∧
      (∀ i (u : i + l < xs.length), xs[i+l] ∈ F → t xs[i+l] = xs[i]'(by omega)) ∧
      (∀ y ∈ F, t y < xs[xs.length-1-l]'(by omega)) ∧
      ∀ zs m, (∀ y ∈ zs, y ∈ F) → (Ft (zs.map t) m ↔ Ft zs m) := by
  obtain ⟨p,h,e⟩ := sequence a b
  have v : StrictMono (fun i => p (i+l)) := fun _ _ s => h (Nat.add_lt_add_right s l)
  obtain ⟨f,k,r,w,m⟩ := sync z L (p 0) xs.length h v le_rfl (h.monotone (Nat.zero_le _))
  have q (i) (t : i + l < xs.length) : f (xs[i]'(by omega)) = k xs[i+l] := by
    rw [e i (by omega),e (i+l) t]
    exact m i (by omega)
  have ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have u : k c = f xs[xs.length-1-l] := by
    rw [List.getLast?_eq_some_getLast ne,Option.some.injEq,List.getLast_eq_getElem] at top
    rw [←top,q _ (by omega)]
    simp only [show xs.length-1-l+l = xs.length-1 by omega]
  obtain ⟨t,ord,inv,bd,sign⟩ := aligned_copy (r.logic d) (w.logic d) u.le F low
  refine ⟨t,ord,?_,fun i v => inv _ _ (q i v),bd,sign⟩
  intro y hy l
  rw [e] at l
  exact inv _ _ ((r.fixed l).trans (w.fixed l).symm) hy


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.aligned_copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.reflect_signed
