import LogicUnity.CrossRepo.JointPinsFullLimitLayout

/-!
# Finite prefixes and their omission equations

The values before a distinguished coordinate form its parameter
set. On increasing prefixes, omitting an earlier coordinate removes
precisely one parameter at its given position.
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
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}
variable {t t' : ℕ → Ω} {k j : ℕ} {g : Ω → State Ω → Ω}


def prior (t : ℕ → Ω) (k : ℕ) := (Finset.range k).image t

theorem prior_iff : a ∈ prior t k ↔ ∃ j < k, t j = a := by
  simp only [prior,Finset.mem_image,Finset.mem_range]

theorem congr_prior (h : ∀ j < k, t j = t' j) : prior t k = prior t' k :=
  Finset.image_congr (fun j m => h j (Finset.mem_range.mp m))

theorem prior_late (l : k ≤ i) : prior (t ∘ skipAt i) k = prior t k :=
  congr_prior (fun j h => by rw [Function.comp_apply,skipAt,if_pos (h.trans_le l)])

theorem prior_early (l : i ≤ k) :
    prior t (k+1) = insert (t i) (prior (t ∘ skipAt i) k) := by
  ext a
  rw [prior_iff,Finset.mem_insert,prior_iff]
  constructor
  · rintro ⟨j,h,rfl⟩
    rcases lt_trichotomy j i with m|rfl|m
    · exact .inr ⟨j,by omega,by rw [Function.comp_apply,skipAt,if_pos m]⟩
    · exact .inl rfl
    exact .inr ⟨j-1,by omega,by
      rw [Function.comp_apply,skipAt,if_neg (by omega),Nat.sub_add_cancel (by omega)]⟩
  rintro (rfl|⟨j,m,rfl⟩)
  · exact ⟨i,by omega,rfl⟩
  exact ⟨skipAt i j,by unfold skipAt;split <;> omega,rfl⟩

def Ordered (t : ℕ → Ω) (k : ℕ) := ∀ i j, i < j → j ≤ k → t i < t j

namespace Ordered
variable (h : Ordered t k)
include h

theorem below (l : j ≤ k) : Below (t j) (prior t j) := by
  intro a m
  obtain ⟨i,u,rfl⟩ := prior_iff.mp m
  exact h i j u l

theorem card (l : i ≤ k) : (prior t i).card = i := by
  rw [prior,Finset.card_image_iff.mpr,Finset.card_range]
  intro a ma b mb e
  have u := Finset.mem_range.mp ma
  have v := Finset.mem_range.mp mb
  rcases lt_trichotomy a b with p|p|p
  · exact ((h a b p (v.le.trans l)).ne e).elim
  · exact p
  exact ((h b a p (u.le.trans l)).ne e.symm).elim

theorem omitted (l : i ≤ k) : t i ∉ prior (t ∘ skipAt i) k := by
  intro m
  obtain ⟨j,u,w⟩ := prior_iff.mp m
  rw [Function.comp_apply,skipAt] at w
  split at w
  · exact (h j i ‹_› l).ne w
  exact (h i (j+1) (by omega) u).ne w.symm

theorem where_inserted (l : i ≤ k) : pos (prior (t ∘ skipAt i) k) (t i) = i := by
  have eq : (prior (t ∘ skipAt i) k).filter (· < t i) = prior t i := by
    ext a
    rw [Finset.mem_filter,prior_iff,prior_iff]
    constructor
    · rintro ⟨⟨j,m,rfl⟩,w⟩
      rw [Function.comp_apply,skipAt] at w ⊢
      split_ifs at w ⊢ with q
      · exact ⟨j,q,rfl⟩
      exact ((h i (j+1) (by omega) m).asymm w).elim
    rintro ⟨j,m,rfl⟩
    exact ⟨⟨j,m.trans_le l,by rw [Function.comp_apply,skipAt,if_pos m]⟩,h j i m l⟩
  rw [pos,eq,h.card l]

theorem skip (v : Layout z g) (l : i ≤ k) (n : ℕ) :
    g (t (k+1)) (prior t (k+1),step z i n) =
      g ((t ∘ skipAt i) k) (prior (t ∘ skipAt i) k,n) := by
  have e := v.fresh_eq (a:=t (k+1)) (h.omitted l) n
  rw [h.where_inserted l,←prior_early l] at e
  rw [show (t ∘ skipAt i) k = t (k+1) by rw [Function.comp_apply,skipAt,if_neg l.not_gt]]
  exact e

end Ordered

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.prior_early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Ordered.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Ordered.card
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Ordered.omitted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Ordered.where_inserted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Ordered.skip
