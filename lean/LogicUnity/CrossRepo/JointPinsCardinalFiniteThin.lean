import LogicUnity.CrossRepo.JointPinsCardinalFiniteOrder

/-!
# Well-founded comparisons for bounded prefixes

The proof strips off the greatest variable position after passing
to a subsequence on which it increases weakly. Reinserting that
position uses just the adjacent inequalities.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {X : Type v} [LinearOrder X] {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {F G T : Finset X} {a b : X} {x y t : State X} {i j n m k d : ℕ}

def Precedes (F T : Finset X) := ∀ x ∈ F, ∀ y ∈ T, x < y

variable [WellFoundedLT X]

theorem thin (v : Decreasing z n) (h : d ≤ n) (f : ℕ → Finset X) (i : ℕ → ℕ)
    (u : ∀ j, (f j).card = d) :
    ∃ j k, j < k ∧ ∀ T, Precedes (f j) T → Precedes (f k) T →
      Weak z (f j ∪ T,i j) (f k ∪ T,i k) := by
  induction d generalizing f i with
  | zero =>
    obtain ⟨j,k,l,p⟩ := wellQuasiOrdered_le i
    refine ⟨j,k,l,fun T _ _ => ?_⟩
    rw [Finset.card_eq_zero.mp (u j),Finset.card_eq_zero.mp (u k),Weak,fiber]
    exact p.not_gt
  | succ d ih =>
    have a (j) : (f j).Nonempty := Finset.card_pos.mp ((Nat.zero_lt_succ d).trans_eq (u j).symm)
    let b (j) := (f j).max' (a j)
    have w (j) : b j ∈ f j := Finset.max'_mem _ _
    let r (j) := (f j).erase (b j)
    have p (j) : (r j).card = d := by
      unfold r
      rw [Finset.card_erase_of_mem (w j),u]
      rfl
    have e (j) : insert (b j) (r j) = f j := Finset.insert_erase (w j)
    have q (j) : ∀ x ∈ r j, x < b j := by
      intro x hx
      obtain ⟨c,y⟩ := Finset.mem_erase.mp hx
      exact (Finset.le_max' _ x y).lt_of_ne c
    obtain ⟨g,inc⟩ := wellQuasiOrdered_le.exists_monotone_subseq b
    obtain ⟨j,k,t,m⟩ := ih (Nat.le_of_succ_le h) (r ∘ g) (i ∘ g) (fun _ => p _)
    refine ⟨g j,g k,g.strictMono t,fun T z₁ z₂ => ?_⟩
    have c := inc j k t.le
    have o : Precedes (r (g j)) (insert (b (g k)) T) := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hy with rfl|l
      · exact (q _ _ hx).trans_le c
      exact z₁ _ (Finset.mem_of_mem_erase hx) _ l
    have o' : Precedes (r (g k)) (insert (b (g k)) T) := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hy with rfl|l
      · exact q _ _ hx
      exact z₂ _ (Finset.mem_of_mem_erase hx) _ l
    have t₁ := m _ o o'
    simp only [Function.comp_apply,Finset.union_insert] at t₁
    have t₂ := replace v (show (r (g j)).card < n by rw [p]; exact h)
      (q _) (z₂ _ (w _)) c (i (g j))
    rw [e,Finset.insert_union] at t₂
    rw [←e (g k),Finset.insert_union]
    exact t₂.trans t₁

theorem bounded (v : Decreasing z n) (f : ℕ → Finset X) (i : ℕ → ℕ)
    (u : ∀ j, (f j).card ≤ n) (o : ∀ j, Precedes (f j) T) :
    ∃ j k, j < k ∧ Weak z (f j ∪ T,i j) (f k ∪ T,i k) := by
  let d (j) : Fin (n+1) := ⟨(f j).card,Nat.lt_succ_of_le (u j)⟩
  obtain ⟨g,b⟩ := (Finite.wellQuasiOrdered (@Eq (Fin (n+1)))).exists_monotone_subseq d
  have r (j : ℕ) : (f (g j)).card = (f (g 0)).card := congrArg Fin.val (b 0 j (Nat.zero_le _)).symm
  obtain ⟨j,k,h,m⟩ := thin v (u (g 0)) (f ∘ g) (i ∘ g) r
  exact ⟨_,_,g.strictMono h,m _ (o _) (o _)⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.thin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.bounded
