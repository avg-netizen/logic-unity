import LogicUnity.CrossRepo.PointerCoverTower

/-!
# A sharp finite ceiling for each bound on local base changes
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

def depth : Four → ℕ
  | .atom _ => 0
  | .branch i a b c => max (max a.depth b.depth) (if i=3 then c.depth+1 else c.depth)

theorem bound (g : Jumps T F) (t : Four) (h : t.depth ≤ n) :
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
    rw [depth,max_le_iff,max_le_iff] at h
    obtain ⟨⟨l,m⟩,k⟩ := h
    rw [val]
    by_cases e : i = 3
    · rw [if_pos e] at k
      rw [if_pos e,act,if_pos e]
      refine max_lt (max_lt (p g l) (q g m)) ?_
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

namespace Mixed

def depth (t : Mixed) := t.shape.depth

theorem bound (g : Jumps T F) (t : Mixed) (h : t.depth ≤ n) :
    t.rank F < ceilingAt (stage F n) := t.shape.bound g h

theorem below_height (g : Jumps T F) (t : Mixed) : t.rank F < height F :=
  (bound g t (le_refl _)).trans (under_height g _)

def simple (n : ℕ) : Mixed :=
  match n with
  | 0 => .seed
  | n+1 => .move (simple n) (simple n) 0 Fin.elim0 []

theorem simple_legal (n : ℕ) : (simple n).legal := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [simple,legal]
    exact ⟨ih,ih,fun i => Fin.elim0 i,by simp [lower,Allowed]⟩

theorem simple_rank (g : Jumps T F) (n : ℕ) :
    rank F (simple n) = Diagram.atRank F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simple,move_eq (exact g _ (simple_legal n)) (fun i => Fin.elim0 i),ih]
    rw [Diagram.atRank,Diagram.atRank,Diagram.spine_next,Diagram.rise_eq g (Diagram.spine_legal n)]
    rfl

theorem simple_depth (n : ℕ) : depth (simple n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simple]
    change max (max (depth (simple n)) (depth (simple n))) 0 = 0
    rw [ih]; rfl

end Mixed

#print axioms Four.bound
#print axioms Mixed.below_height
#print axioms Mixed.simple_rank
#print axioms Mixed.simple_depth

end
end LogicUnity.CrossRepo.PointerCover.Stack
