import LogicUnity.CrossRepo.ImageCorePinBound

/-!
# Only the last point can cross, and completion uses two blocks

The bound for suitable facts depends on the bound on their heads.
It is independent of their stride and the number of insertions.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


omit [WellFoundedLT Ω] in
theorem low_of_at (m : zs.Pairwise (· < ·)) (v : j < zs.length)
    (w : i ≤ j) (r : zs[j] ≤ p) : zs[i]'(by omega) ≤ p := by
  rcases w.eq_or_lt with rfl|g
  · exact r
  exact (List.pairwise_iff_getElem.mp m i j _ _ g).le.trans r

theorem BlockBound.head (d : BlockBound a p q) (h : Fact zs l)
    (s : l+1 < zs.length) (lo : a ≤ zs[0]'(by omega)) (r : zs[0]'(by omega) ≤ p) :
    zs[l] ≤ q := by
  simpa using d (i:=0) h (by omega) lo r

def TwoBlocks (a p r : Ω) :=
  ∀ {zs : List Ω} {l : ℕ} (h : Fact zs l) (s : Suitable zs l),
    a ≤ zs[0]'(by have := s.1;omega) → zs[0]'(by have := s.1;omega) ≤ p →
      ∀ x ∈ zs.dropLast, x ≤ r

theorem two_blocks (u : BlockBound a p q) (v : BlockBound a q r) (qr : q ≤ r) :
    TwoBlocks a p r := by
  intro zs l h s lo b x d
  obtain ⟨n,g⟩ := s
  have mid := u.head h (by omega) lo b
  obtain ⟨i,t,e⟩ := List.mem_iff_getElem.mp d
  rw [List.length_dropLast] at t
  rw [List.getElem_dropLast] at e
  subst x
  rcases le_or_gt i l with z|z
  · exact (low_of_at (fact_shape h).1 _ z mid).trans qr
  have d : zs[i-l]'(by omega) ≤ q :=
    low_of_at (fact_shape h).1 _ (by omega) mid
  have y := v (i:=i-l) h (by omega) lo d
  simpa only [Nat.sub_add_cancel z.le] using y

include reg

theorem uniform_suitable (ca : (Set.Iio a).Countable) (t : p < posNext a) :
    ∃ r < posNext a, p ≤ r ∧ TwoBlocks a p r := by
  obtain ⟨q,d,w,h⟩ := next_block reg ca t
  obtain ⟨r,b,e,k⟩ := next_block reg ca d
  exact ⟨r,b,w.trans e,two_blocks h k e⟩

theorem below_pin (ca : (Set.Iio a).Countable) (h : Fact zs l)
    (t : i+l+1 < zs.length) (lo : a ≤ zs[0]'(by omega))
    (s : zs[i]'(by omega) < posNext a) : zs[i+l]'(by omega) < posNext a := by
  obtain ⟨q,b,_,d⟩ := next_block reg ca s
  exact (d h t lo le_rfl).trans_lt b

theorem below_at (ca : (Set.Iio a).Countable) (h : Fact zs l)
    (v : l+1 < zs.length) (lo : a ≤ zs[0]'(by omega)) (b : zs[0]'(by omega) < posNext a)
    (t : i+1 < zs.length) : zs[i]'(by omega) < posNext a := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i l with e|e
    · have d := fact_pivot_lt_posNext reg ca h (by omega) lo b
      exact (low_of_at (fact_shape h).1 _ e le_rfl).trans_lt d
    have k := (fact_shape h).2.1
    have m := below_pin reg ca h (i:=i-l) (by omega) lo (ih _ (by omega) (by omega))
    simpa only [Nat.sub_add_cancel e.le] using m

theorem below_all (ca : (Set.Iio a).Countable) (h : Fact zs l)
    (v : l+1 < zs.length) (lo : a ≤ zs[0]'(by omega)) (b : zs[0]'(by omega) < posNext a) :
    ∀ x ∈ zs.dropLast, x < posNext a := by
  intro x e
  obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp e
  rw [List.length_dropLast] at t
  rw [List.getElem_dropLast]
  exact below_at reg ca h v lo b (by omega)

theorem stage_interior (h : Fact zs l)
    (v : l+1 < zs.length) (b : zs[0]'(by omega) < P) :
    ∀ x ∈ zs.dropLast, x < P :=
  below_all reg (Iio_botI_countable reg) h v (botI_le reg _) b


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.low_of_at
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.BlockBound.head
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.two_blocks
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.uniform_suitable
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.below_pin
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.below_at
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.below_all
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.stage_interior
