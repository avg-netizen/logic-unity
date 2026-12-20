import LogicUnity.CrossRepo.JointPinsFullLimitMap

/-!
# Finite increasing lists with an infinite common tail

Padding to the right makes every insertion an equation of maps on
all the natural numbers. No bound is needed on the carried index.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z


def index (F : Finset X) (x : F) : Fin F.card := ⟨pos F x.val,pos_lt x.property⟩

theorem index_strict (F : Finset X) : StrictMono (index F) :=
  fun x _ l => pos_less x.property l

theorem index_bijective (F : Finset X) : Function.Bijective (index F) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨(index_strict F).injective,by simp⟩

noncomputable def listing (F : Finset X) : Fin F.card ≃o F :=
  OrderIso.symm {
    toEquiv := Equiv.ofBijective (index F) (index_bijective F)
    map_rel_iff' := (index_strict F).le_iff_le
  }

theorem at_index (F : Finset X) (x : F) : listing F (index F x) = x :=
  (listing F).apply_symm_apply x

noncomputable def pad (F : Finset X) (i : ℕ) : X ⊕ₗ ℕ :=
  if l : i < F.card then toLex (.inl (listing F ⟨i,l⟩).val) else toLex (.inr (i-F.card))

theorem pad_at (h : a ∈ F) : pad F (pos F a) = toLex (.inl a) := by
  rw [pad,dif_pos (pos_lt h)]
  exact congrArg (fun x : F => (toLex (.inl x.val) : X ⊕ₗ ℕ)) (at_index F ⟨a,h⟩)

theorem exists_pos (h : i < F.card) : ∃ a ∈ F, pos F a = i := by
  obtain ⟨a,t⟩ := (index_bijective F).surjective ⟨i,h⟩
  exact ⟨a,a.property,congrArg Fin.val t⟩

theorem pad_mono (F : Finset X) : StrictMono (pad F) := by
  intro i j l
  by_cases h : j < F.card
  · rw [pad,dif_pos (l.trans h),pad,dif_pos h,Sum.Lex.inl_lt_inl_iff]
    exact (listing F).strictMono (show (⟨i,l.trans h⟩ : Fin F.card) < ⟨j,h⟩ from l)
  rw [pad,pad,dif_neg h]
  split
  · exact Sum.Lex.inl_lt_inr _ _
  rw [Sum.Lex.inr_lt_inr_iff]
  omega

theorem new_pos (h : a ∉ F) (l : b ∈ F) :
    pos (insert a F) b = skipAt (pos F a) (pos F b) := by
  rcases lt_or_ge b a with u|u
  · rw [pos_left u.le,skipAt,if_pos (pos_less l u)]
  have m : a < b := u.lt_of_ne (fun e => h (e.symm ▸ l))
  rw [pos_right h m,skipAt,if_neg (pos_mono F u).not_gt]

theorem pad_insert (h : a ∉ F) (i : ℕ) :
    pad (insert a F) (skipAt (pos F a) i) = pad F i := by
  rcases lt_or_ge i F.card with l|l
  · obtain ⟨b,u,rfl⟩ := exists_pos l
    rw [←new_pos h u,pad_at (Finset.mem_insert_of_mem u),pad_at u]
  rw [skipAt,if_neg ((limit_pos F a).trans l).not_gt,pad,pad,
    dif_neg (show ¬i+1 < (insert a F).card by rw [Finset.card_insert_of_notMem h];omega),
    dif_neg l.not_gt,Finset.card_insert_of_notMem h,Nat.add_sub_add_right]

noncomputable def embed (F : Finset X) : ℕ ↪o X ⊕ₗ ℕ :=
  OrderEmbedding.ofStrictMono _ (pad_mono F)

theorem embed_insert (h : a ∉ F) :
    (OrderEmbedding.ofStrictMono _ (skipAt_mono (pos F a))).trans (embed (insert a F)) =
    embed F := DFunLike.ext _ _ (pad_insert h)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pad_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pad_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.new_pos
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pad_insert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.embed_insert
