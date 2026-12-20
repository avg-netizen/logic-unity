import LogicUnity.CrossRepo.JointPinsIntervalCompletion

/-!
# Exact dependencies below the new critical image

As soon as any intermediate coordinate occurs, both endpoints occur
in the output. All previous dependencies below the upper endpoint
are retained, including dependencies buried inside a pair.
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
namespace Intervals
open Slots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}

variable {x y z : Segment} {m : ℕ}

theorem middle_support (h : Slots.inside x (level i)) :
    deps (run x i) = Insert.insert x.lo (Insert.insert x.hi (deps i)) := by
  rw [middle h,deps_tag (middle_pair h).1 (middle_pair h).2,deps_base]
  ext j
  simp
  tauto

theorem low_support (h : level i < x.hi) :
    Insert.insert x.lo (Insert.insert x.hi (deps (run x i))) = Insert.insert x.lo (Insert.insert x.hi (deps i)) := by
  rcases lt_trichotomy (level i) x.lo with r|r|r
  · rw [Slots.early (x:=x) (lt_base.mpr r)]
  · have e := limits i
    rw [r] at e
    rcases cases_band e.1 e.2 with rfl|⟨a,b,p,l,rfl⟩
    · rw [moves,deps_base,deps_base]
      ext j
      simp;tauto
    rw [Slots.own p l,deps_tag p l,deps_tag p (l.trans (inc x.lt))]
    ext j
    simp;tauto
  rw [middle_support ⟨r,h⟩]
  ext j
  simp

namespace Native
variable (v : Copy H f)

theorem action_support (x : Segment) (a : H) :
    slots (full v x (iso v a)).val =
      (slots a.val).biUnion fun i => deps (run x i) := by
  rw [carry]
  change slots (f _) = _
  rw [v.support]
  change (slots (shift M _ (Slots.strict x) a.val)).biUnion _ = _
  rw [slots_shift]
  ext j
  simp [Finset.mem_biUnion]

theorem support (l : x.lo < i) (a : Set.range f) (e : s i ≤ a.val) (k : a.val < s x.hi) :
    slots (full v x a).val = Insert.insert x.lo (Insert.insert x.hi (slots a.val)) := by
  obtain ⟨b,rfl⟩ := (iso v).surjective a
  have old : slots (iso v b).val = (slots b.val).biUnion deps := v.support b
  have d : ∀ j ∈ slots b.val, level j < x.hi := by
    intro j w
    apply (RealizePair.slots_below _ _).mp k
    rw [old]
    exact Finset.mem_biUnion.mpr ⟨j,w,top j⟩
  obtain ⟨j,w,u⟩ : ∃ j ∈ slots b.val, i ≤ level j := by
    by_contra! t
    apply e.not_gt
    apply (RealizePair.slots_below _ _).mpr
    rw [old]
    intro m a
    obtain ⟨q,r,z⟩ := Finset.mem_biUnion.mp a
    exact (below_top q m z).trans_lt (t q r)
  rw [action_support,old]
  have sub : Insert.insert x.lo (Insert.insert x.hi (deps j)) ⊆ (slots b.val).biUnion (fun i => deps (run x i)) :=
    fun _ a => Finset.mem_biUnion.mpr ⟨j,w,by rwa [middle_support ⟨l.trans_le u,d j w⟩]⟩
  ext m
  have p (q : ℕ) (r : q ∈ slots b.val) := Finset.ext_iff.mp (low_support (x:=x) (d q r)) m
  simp only [Finset.mem_insert] at p
  by_cases v : m = x.lo ∨ m = x.hi
  · exact iff_of_true (sub (by simp;tauto)) (by simp;tauto)
  simp only [Finset.mem_biUnion,Finset.mem_insert]
  refine ⟨?_,?_⟩
  · rintro ⟨q,r,y⟩
    exact .inr (.inr ⟨q,r,by have := p q r;tauto⟩)
  rintro (g|g|⟨q,r,y⟩)
  · exact (v (.inl g)).elim
  · exact (v (.inr g)).elim
  exact ⟨q,r,by have := p q r;tauto⟩

end Native

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.middle_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.low_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.action_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.support
