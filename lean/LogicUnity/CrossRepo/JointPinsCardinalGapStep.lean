import LogicUnity.CrossRepo.JointPinsCardinalGapScale

/-!
# A common choice of gap inverses

The choice depends only on the preceding partial map, the position
of the gap and its width. It can therefore be shared across all
block layouts satisfying the relevant bounds.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

variable {i m : ℕ}

theorem gap_at (b : #F < cost M i) (m : ℕ) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ (stretch_mono i m)) ∧ DiagramOn F g := by
  induction m generalizing F with
  | zero =>
    refine ⟨id,fun z => ?_,⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
    exact ((RealizePair.slot_agree (stretch_mono i 0) strictMono_id z).mpr
      (fun j _ => by simp [stretch])).trans (shift_id M z)
  | succ m ih =>
    obtain ⟨f,t,d⟩ := retract b
    obtain ⟨g,u,w⟩ := ih (F:=f '' F) (mk_image_le.trans_lt b)
    refine ⟨g ∘ f,?_,d.comp w (Set.mapsTo_image _ _)⟩
    intro z
    have a : shift M _ (stretch_mono i (m+1)) z =
        omitSlot M (i+1) (shift M _ (stretch_mono i m) z) := by
      rw [omitSlot,←shift_comp]
      exact (RealizePair.slot_agree _ _ _).mpr fun j _ => congrFun (stretch_next i m) j
    rw [a,Function.comp_apply,t,u]

def Allowed (M : NormalMeasure Ω) (c : Cardinal.{u}) (p : ℕ → ℕ) :=
  StrictMono p ∧ p 0 = 0 ∧ ∀ i, p i + 1 < p (i+1) → c < cost M i

variable {c : Cardinal.{u}}

theorem Allowed.mono (h : Allowed M c p) {d : Cardinal.{u}} (e : d ≤ c) :
    Allowed M d p := ⟨h.1,h.2.1,fun i v => e.trans_lt (h.2.2 i v)⟩

theorem Allowed.step (h : Allowed M c p) (i : ℕ) : width p i = 0 ∨ c < cost M i := by
  by_cases k : p i + 1 < p (i+1)
  · exact .inr (h.2.2 i k)
  left
  unfold width
  omega

abbrev Choices (M : NormalMeasure Ω) :=
  (IterUlt M → IterUlt M) → ℕ → ℕ → IterUlt M → IterUlt M

def Valid (F : Set I) (G : Choices M) :=
  ∀ f i m, m = 0 ∨ #F < cost M i →
    Function.LeftInverse (G f i m) (shift M _ (stretch_mono i m)) ∧
      DiagramOn (f '' F) (G f i m)

theorem select (F : Set I) : ∃ G : Choices M, Valid F G := by
  have w (f : I → I) (i m : ℕ) : ∃ g : I → I, m = 0 ∨ #F < cost M i →
      Function.LeftInverse g (shift M _ (stretch_mono i m)) ∧ DiagramOn (f '' F) g := by
    by_cases h : #F < cost M i
    · obtain ⟨g,t,v⟩ := gap_at (F:=f '' F) (mk_image_le.trans_lt h) m
      exact ⟨g,fun _ => ⟨t,v⟩⟩
    refine ⟨id,fun k => ?_⟩
    obtain rfl := k.resolve_right h
    refine ⟨fun z => ?_,⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
    exact ((RealizePair.slot_agree (stretch_mono i 0) strictMono_id z).mpr
      (fun j _ => by simp [stretch])).trans (shift_id M z)
  choose G h using w
  exact ⟨G,h⟩

def walk (G : Choices M) (p : ℕ → ℕ) : ℕ → I → I
  | 0 => id
  | i+1 => G (walk G p i) i (width p i) ∘ walk G p i

theorem walk_agrees (G : Choices M) (e : ∀ j ≤ i, p j = q j) : walk G p i = walk G q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t : width p i = width q i := by
      simp only [width,e _ le_rfl,e i (Nat.le_succ i)]
    rw [walk,walk,t,ih (fun j l => e j (l.trans (Nat.le_succ _)))]

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.gap_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Allowed.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.select
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.walk_agrees
