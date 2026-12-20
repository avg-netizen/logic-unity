import LogicUnity.CrossRepo.JointPinsCardinalStageActual

/-!
# Every nontrivial missing cut has the full lower bound

A left inverse on a small test set gives a bound in the preimage
cut. Include the first strict upper bound in the test. This applies
to arbitrary increasing index maps fixing zero.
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

namespace First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M


def Small (F : Set I) := #F < δ

def Loose (K : Set I) := ∀ F : Set I, Small F → F ⊆ K →
  ∃ y ∈ K, ∀ x ∈ F, x < y

def Wide (x : I) := Loose (Set.Iio x)

theorem base_lt (M : NormalMeasure Ω) :
    #Ω < Order.cof (Set.Iio (seed (M:=M) 1)) :=
  (threshold_bounds M).1.trans_le (threshold_bounds M).2

theorem lower (M : NormalMeasure Ω) :
    ℵ₀ < Order.cof (Set.Iio (seed (M:=M) 1)) := (many M).trans (base_lt M)

theorem Small.sub (a : Small F) (b : G ⊆ F) : Small G :=
  (mk_le_mk_of_subset b).trans_lt a

theorem Small.image (a : Small F) (f : I → I) : Small (f '' F) :=
  mk_image_le.trans_lt a

theorem Small.range (f : α → I) (a : #α < δ) : Small (Set.range f) :=
  mk_range_le.trans_lt a

theorem Small.insert (a : Small F) (x : I) : Small (insert x F) := by
  have k : ℵ₀ ≤ max ℵ₀ (#F) := le_max_left _ _
  exact mk_insert_le.trans_lt ((add_le_of_le k (le_max_right _ _) (one_le_aleph0.trans k)).trans_lt
    (max_lt (lower M) a))

theorem Small.union (a : Small F) (b : Small G) : Small (F ∪ G) := by
  have k : ℵ₀ ≤ max ℵ₀ (max (#F) (#G)) := le_max_left _ _
  exact (mk_union_le _ _).trans_lt ((add_le_of_le k
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (max_lt (lower M) (max_lt a b)))

theorem Loose.inter (a : Loose K) (b : Wide x)
    (d : ∀ y ∈ K, ∀ z ≤ y, z ∈ K) : Loose (K ∩ Set.Iio x) := by
  intro F h t
  obtain ⟨y,l,e⟩ := a F h (t.trans Set.inter_subset_left)
  obtain ⟨z,m,f⟩ := b F h (t.trans Set.inter_subset_right)
  exact ⟨min y z,⟨d _ l _ (min_le_left _ _),(min_le_right y z).trans_lt (show z < x from m)⟩,
    fun _ g => lt_min (e _ g) (f _ g)⟩

theorem section_bound (a : Blocks p) (h : Small F)
    (u : ∀ z ∈ F, shift M _ a.mono z < x) :
    ∃ y, shift M _ a.mono y ≤ x ∧ ∀ z ∈ F, z < y := by
  classical
  let T := {z | x < shift M _ a.mono z}
  obtain ⟨i,k⟩ := RealizePair.seed_cofinal M x
  have t : T.Nonempty := ⟨s i,k.trans_le (shift_strictMono M _ a.mono).le_apply⟩
  let z := wellFounded_lt.min T t
  have m : x < shift M _ a.mono z := wellFounded_lt.min_mem T t
  let S := insert x (insert z F)
  obtain ⟨H,e,b,d⟩ := seed_hull (F:=S) (le_max_left ℵ₀ (#S)) (le_max_right _ _)
  obtain ⟨f,g,_⟩ := Families.Blocks.all_frames M
    (b.trans_lt (max_lt (lower M) ((h.insert z).insert x))) d
  have w := g p a.mono a.zero
  let v : H := ⟨x,e (Set.mem_insert _ _)⟩
  refine ⟨f p v,le_of_not_gt (fun q => ?_),fun y l => ?_⟩
  · let r : H := ⟨z,e (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    have j : f p v < z := (w.elementary.mono (show v < d.act a.mono r from m)).trans_eq
      (w.back r)
    exact wellFounded_lt.not_lt_min T q j
  let r : H := ⟨y,e (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ l))⟩
  exact (w.back r).symm.trans_lt (w.elementary.mono (show d.act a.mono r < v from u y l))

theorem cut (a : Blocks p) (e : x ∉ Set.range (shift M _ a.mono)) :
    Loose {y | shift M _ a.mono y < x} := by
  intro F h v
  obtain ⟨y,u,m⟩ := section_bound a h (fun _ l => v l)
  exact ⟨y,u.lt_of_ne (fun l => e ⟨y,l⟩),m⟩

end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.base_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.sub
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.insert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.union
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Loose.inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.section_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.cut
