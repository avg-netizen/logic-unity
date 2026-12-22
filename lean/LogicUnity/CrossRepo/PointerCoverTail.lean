import LogicUnity.CrossRepo.PointerCoverIndex
import LogicUnity.CrossRepo.BOPathPositionBounds

/-!
# Simultaneous monotonicity in a moving Veblen position, coefficient and tail index
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}

/-- The first index of a normal function above its moving threshold. -/
def offset (F : K → K) (p : K) := sInf {a | p < F a}

theorem offset_spec (g : Order.IsNormal F) (p : K) :
    IsLeast {a | p < F a} (offset F p) := by
  have v : {a | p < F a}.Nonempty := ⟨p+1,(lt_add_one _).trans_le g.strictMono.le_apply⟩
  exact ⟨csInf_mem v,fun _ h => csInf_le' h⟩

theorem offset_next (g : Order.IsNormal F) (p : K) :
    F (offset F p) = nextOf F p := by
  obtain ⟨⟨h,a,r⟩,k⟩ := next_spec g p
  exact le_antisymm ((g.monotone ((offset_spec g p).2 (h.trans_eq r.symm))).trans_eq r)
    (k ⟨(offset_spec g p).1,_,rfl⟩)

def sectionAfter (F : K → K) (p b : K) (x : K) :=
  level p F b (offset (level p F b) p + x)

theorem section_normal (v : Order.IsNormal F) (e : EpsilonRange F) (p b : K) :
    Order.IsNormal (sectionAfter F p b) :=
  (level_normal v e _ _).comp (isNormal_add_right _)

theorem section_tail (v : Order.IsNormal F) (e : EpsilonRange F) (p b : K) :
    Tail (level p F b) (sectionAfter F p b) p := by
  have n := level_normal v e p b
  intro y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨lt_of_lt_of_le (offset_spec n p).1 (n.monotone le_self_add),_,rfl⟩
  rintro ⟨h,i,rfl⟩
  exact ⟨i-offset (level p F b) p,congrArg (level p F b)
    (Ordinal.add_sub_cancel_of_le ((offset_spec n p).2 h))⟩

theorem reach_coeff (v : Order.IsNormal F) (e : EpsilonRange F)
    (h : x ∈ Set.range (level α F β)) : β ≤ x := by
  obtain ⟨i,rfl⟩ := h
  exact (le_diag α v (e.pos 0) β).trans ((level_normal v e _ _).monotone zero_le)

theorem thin (v : Order.IsNormal F) (e : EpsilonRange F) (p : α ≤ γ) (b : β ≤ δ)
    (q : 0 < δ) : Set.range (level γ F δ) ⊆ Set.range (level α F β) := by
  intro z h
  rcases p.eq_or_lt with rfl|l
  · exact range_sec_mono _ v (e.pos 0) b h
  have t := (sec_fix γ v (e.pos 0) q h).2 α l
  rw [sec_zero_coef] at t
  exact range_sec_mono _ v (e.pos 0) (b.trans (reach_coeff v e h)) ⟨0,t⟩

theorem section_mono (v : Order.IsNormal F) (e : EpsilonRange F) (p : α ≤ γ) (b : β ≤ δ)
    (q : 0 < δ) (k : x ≤ y) : sectionAfter F α β x ≤ sectionAfter F γ δ y := by
  have t : Set.range (sectionAfter F γ δ) ⊆ Set.range (sectionAfter F α β) := by
    intro z h
    obtain ⟨l,c⟩ := (section_tail v e γ δ z).mp h
    exact (section_tail v e α β z).mpr ⟨p.trans_lt l,thin v e p b q c⟩
  exact (compare_ranges (section_normal v e _ _) (section_normal v e _ _) t x).trans
    ((section_normal v e _ _).monotone k)

#print axioms offset_next
#print axioms section_tail
#print axioms thin
#print axioms section_mono

end
end LogicUnity.CrossRepo.PointerCover.Stack
