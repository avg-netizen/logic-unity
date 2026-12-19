import LogicUnity.CrossRepo.RealizePairAnswers

/-!
# Arbitrary finite requests and signed finite approximations to application
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {P : IterUlt U → Y} {J K R : Y → Y}

local notation "s" => seed (M:=U)
local notation "t" => atSeed P

omit [WellFoundedLT Ω] in
theorem between (U : NormalMeasure Ω) (n : ℕ) {y : IterUlt U} (hy : y < seed (M:=U) 2) :
    ∃ xs : List (IterUlt U), xs.length = n ∧ xs.Pairwise (· < ·) ∧
    ∀ x ∈ xs, y < x ∧ x < seed (M:=U) 2 := by
  induction n generalizing y with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,l⟩ := cofinal_shift_of_lt_seed U succ_strict hy
    have z := shift_strictMono U _ succ_strict hb
    rw [shift_seed] at z
    obtain ⟨xs,sz,ord,lim⟩ := ih z
    refine ⟨up U b :: xs,by simp [sz],List.pairwise_cons.mpr
      ⟨fun x hx => (lim x hx).1,ord⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨l,z⟩
    exact ⟨l.trans (lim x m).1,(lim x m).2⟩

namespace Extension
variable (h : Extension P J K R)
include h

theorem old_inputs (n : ℕ) :
    ∃ xs : List (IterUlt U), xs.length = n+1 ∧ ReqAt (pair P R) 2 (xs.map P) := by
  obtain ⟨xs,sz,ord,lim⟩ := between U (n+1) (seed_strictMono U (show 1 < 2 by decide))
  refine ⟨xs,sz,?_,List.pairwise_map.mpr (ord.imp fun z => h.incl.mono z),?_⟩
  · exact List.ne_nil_of_length_pos (by rw [List.length_map,sz];omega)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have l : t 1 < P x := h.incl.mono (lim x hx).1
  have b : P x < t 2 := h.incl.mono (lim x hx).2
  simp [pair,l,b,(h.axis (show 0 < 1 by decide)).trans l,b.trans h.gap.1,
    b.trans (h.axis (show 2 < 3 by decide))]

/-- This obstruction applies to every permitted answer. -/
theorem every_answer {us ys : List Y}
    (ans : Answer (BelowR Fact (t 3)) (pair P R) 2 us ys) :
    ∀ y ∈ ys, y ∉ Set.range P := by
  intro y hy
  have pl := ans.2.2.1 y hy
  exact h.fresh ((pl.1 (R (t 1)) (by simp [pair])).le) (pl.2 (t 3) (by simp [pair]))

/-- Every finite test against the old diagram has a solution in the old order.
This includes all old values of the application forced on the tested domain. -/
theorem finite (F : Finset (IterUlt U)) :
    ∃ r : Y → IterUlt U, Elementary.Copy P ((F.image P) ∪ F.image (R ∘ P)) r ∧
    (∀ x ∈ F, ∀ y ∈ F, r (R (P x)) < r (R (P y)) ↔ x < y) ∧
    (∀ x, kMap U x ∈ F → r (R (P (kMap U x))) = kMap U (up U x)) ∧
    (∀ xs m, (∀ x ∈ xs, x ∈ F) → (Fact (xs.map (r ∘ R ∘ P)) m ↔ Fact xs m)) ∧
    (s 1 ∈ F → ∀ x ∈ F, r (R (t 1)) < x ↔ s 3 ≤ x) := by
  let D := (F.image P) ∪ F.image (R ∘ P)
  obtain ⟨r,d⟩ := h.incl.back (s 0) D
  have old (x) (hx : x ∈ F) : P x ∈ D := Finset.mem_union_left _ (Finset.mem_image_of_mem P hx)
  have new (x) (hx : x ∈ F) : R (P x) ∈ D :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (R ∘ P) hx)
  refine ⟨r,d,fun x hx y hy => (d.lt _ (new x hx) _ (new y hy)).trans
    (h.rEl.mono.lt_iff_lt.trans h.incl.mono.lt_iff_lt),?_,?_,?_⟩
  · intro x hx
    have a := new _ hx
    rw [h.old_square] at a ⊢
    exact d.pin _ a
  · intro xs m sub
    have a := d.signed ((xs.map P).map R) m (by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact new x (sub x hx))
    have b := a.trans ((h.rEl.facts _ _).trans (h.incl.facts _ _))
    simp only [List.map_map] at b
    exact b
  · intro one x hx
    have w : r (R (t 1)) < r (P x) ↔ R (t 1) < P x := d.lt _ (new _ one) _ (old _ hx)
    rw [d.pin x (old _ hx)] at w
    exact w.trans ⟨fun l => le_of_not_gt fun b => (h.cut b).not_gt l,
      fun b => h.gap.2.trans_le (h.incl.mono.monotone b)⟩

end Extension

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.between
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.old_inputs
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.every_answer
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.finite
