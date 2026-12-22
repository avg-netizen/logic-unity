import LogicUnity.CrossRepo.JointPinsWellorderPieceObject

/-!
# Least support for insertion systems with effective equalizers
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {i n k : ℕ} {w : List ℕ}

open Reindex (route)
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb finsetEmb)

open scoped Classical
open Bounds Windows
variable {P₀ : Type w} (s : Insertion P₀) {j : ℕ} {a₁ : P₀}
local notation "DX" => s.diagram X
local notation "DY" => s.diagram Y

structure Effective : Prop where
  inj : ∀ i, Function.Injective (s.jump i)
  pull : ∀ i a, s.jump i a = s.jump (i+1) a → a ∈ Set.range (s.jump i)

def Uses (a : P₀) (i : ℕ) : Prop := s.jump i a ≠ s.jump (i+1) a

noncomputable def footprint (F : Finset X) (a : P₀) : Finset X :=
  F.filter fun c => Uses s a (pos F c)

variable {s}
variable (h : Effective s)
include h

theorem Effective.uses_jump (a : P₀) (k i : ℕ) :
    Uses s (s.jump k a) (skipAt k i) ↔ Uses s a i := by
  unfold Uses
  rcases lt_or_ge i k with t|t
  · rw [skipAt,if_pos t,← s.diamond t.le,← s.diamond (Nat.succ_le_of_lt t)]
    exact (h.inj _).ne_iff
  rw [skipAt,if_neg t.not_gt,s.diamond t,s.diamond (Nat.le_succ_of_le t)]
  exact (h.inj _).ne_iff

theorem Effective.footprint_fresh (v : x ∉ F) (a : P₀) :
    footprint s (insert x F) (s.jump (pos F x) a) = footprint s F a := by
  ext c
  simp only [footprint,Finset.mem_filter]
  by_cases t : c = x
  · subst c
    rw [pos_left le_rfl]
    exact iff_of_false (fun l => l.2 (s.diamond le_rfl a).symm) (fun l => v l.1)
  rw [Finset.mem_insert,or_iff_right t]
  exact and_congr_right fun r => by rw [new_pos v r,h.uses_jump]

theorem Effective.footprint_word (l : Insertions F G w) (a : P₀) :
    footprint s G (traverse s w a) = footprint s F a := by
  induction l with
  | nil => rfl
  | next _ v ih => exact (h.footprint_fresh v _).trans ih

omit h in
theorem put_traverse (l : Insertions F G w) (a : P₀) :
    (DX).put G (traverse s w a) = (DX).put F a := by
  induction l with
  | nil => rfl
  | next _ v ih => exact (Stages.jump_put s v _).trans ih

theorem Effective.compatible : (DX).Unary (footprint s) := by
  intro F G l a
  obtain ⟨w,t⟩ := insertions_exist l
  have p := (DX).injective (s.cancel h.inj) G (((DX).move l a).trans (put_traverse (s:=s) t a).symm)
  rw [p,h.footprint_word t]

noncomputable def Effective.supp (y : (DX).Total) : Finset X := h.compatible.desc y

theorem Effective.supp_put (F : Finset X) (a : P₀) :
    h.supp ((DX).put F a) = footprint s F a := h.compatible.put F a

theorem Effective.omit_one (t : x ∈ F) (v : x ∉ footprint s F a₁) :
    ∃ a, (DX).put (F.erase x) a = (DX).put F a₁ := by
  have l : s.jump (pos F x) a₁ = s.jump (pos F x+1) a₁ :=
    by_contra fun e => v (Finset.mem_filter.mpr ⟨t,e⟩)
  obtain ⟨a,g⟩ := h.pull _ _ l
  have p : pos (F.erase x) x = pos F x := by
    rw [← pos_left (b:=x) le_rfl,Finset.insert_erase t]
  have r := Stages.jump_put s (Finset.notMem_erase x F) a
  rw [p,g,Finset.insert_erase t] at r
  exact ⟨a,r.symm⟩

theorem Effective.on_supp (y : (DX).Total) : ∃ a, (DX).put (h.supp y) a = y := by
  obtain ⟨F,a,rfl⟩ := (DX).full y
  induction F using Finset.strongInductionOn generalizing a with
  | _ F ih =>
    rw [h.supp_put]
    by_cases e : F ⊆ footprint s F a
    · rw [Finset.Subset.antisymm (show footprint s F a ⊆ F from Finset.filter_subset _ _) e]
      exact ⟨a,rfl⟩
    obtain ⟨x,l,k⟩ := Finset.not_subset.mp e
    obtain ⟨b,u⟩ := h.omit_one l k
    rw [← h.supp_put,← u]
    exact ih _ (Finset.erase_ssubset l) b

#print axioms Effective.uses_jump
#print axioms Effective.footprint_fresh
#print axioms Effective.footprint_word
#print axioms put_traverse
#print axioms Effective.compatible
#print axioms Effective.supp
#print axioms Effective.supp_put
#print axioms Effective.omit_one
#print axioms Effective.on_supp

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
