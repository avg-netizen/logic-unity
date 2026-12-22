import LogicUnity.CrossRepo.PointerCoverSharp

/-!
# Count only changes that reach a moving section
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
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)
variable {S : ℕ → Pat}

namespace Four

def grade : Four → ℕ
  | .atom _ => 0
  | .branch i a b c =>
    max (max (max a.grade b.grade)
      (if i=3 then if c.grade=0 then 0 else c.grade+1 else c.grade))
      (if i=2 then 1 else 0)

theorem unchanged (t : Four) (h : t.grade = 0) (F G : K → K) :
    t.val F = t.val G := by
  induction t generalizing F G with
  | atom => rfl
  | branch i a b c p q r =>
    rw [grade] at h
    have u : a.grade = 0 := by omega
    have v : b.grade = 0 := by omega
    have w : c.grade = 0 := by split_ifs at h <;> omega
    rw [val,val,p u F G,q v F G,r w _ (if i=3 then largeOn G else G)]
    fin_cases i
    · rfl
    · rfl
    · simp at h
    · rfl

theorem upper (g : Jumps T F) (t : Four) (h : t.grade ≤ n+1) :
    t.val F < ceilingAt (stage F n) := by
  induction t generalizing n T F with
  | atom i =>
    have j := support g n
    rw [val]
    split_ifs
    · exact zero_lt_one.trans (ceiling_high j)
    · exact ceiling_high j
    exact (ceiling_spec j).1.1
  | branch i a b c p q r =>
    rw [grade,max_le_iff,max_le_iff,max_le_iff] at h
    obtain ⟨⟨⟨l,m⟩,k⟩,_⟩ := h
    rw [val]
    by_cases e : i = 3
    · rw [if_pos e] at k
      rw [if_pos e,act,if_pos e]
      refine max_lt (max_lt (p g l) (q g m)) ?_
      split_ifs at k with f
      · rw [unchanged c f (largeOn F) F]
        exact r g (by omega)
      cases n with
      | zero => omega
      | succ n =>
        rw [show stage F (n+1) = stage (largeOn F) n from Function.iterate_succ_apply _ _ _]
        exact r g.large (Nat.le_of_succ_le_succ k)
    rw [if_neg e] at k
    rw [if_neg e]
    have j := support g n
    have u : F ≤ stage F n := stage_mono g (Nat.zero_le n)
    refine lt_of_le_of_lt (act_le g j u i le_rfl le_rfl le_rfl) ?_
    rw [act,if_neg e]
    exact act_bound j _ (p g l) (q g m) (r g k)

end Four

#print axioms Four.unchanged
#print axioms Four.upper

end
end LogicUnity.CrossRepo.PointerCover.Stack
