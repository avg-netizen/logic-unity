import LogicUnity.CrossRepo.PointerCoverDepth

/-!
# Exact raw rank suprema with and without a depth bound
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

namespace Mixed
def sample : ℕ → ℕ → Mixed
  | 0,k => simple k
  | n+1,k => .raise (sample n k)

theorem sample_legal (n k : ℕ) : (sample n k).legal := by
  induction n with
  | zero => exact simple_legal k
  | succ n ih => exact ih

theorem sample_depth (n k : ℕ) : depth (sample n k) = n := by
  induction n with
  | zero => exact simple_depth k
  | succ n ih =>
    rw [sample]
    change max (max 0 0) (depth (sample n k)+1) = _
    rw [ih]
    simp

theorem sample_rank (g : Jumps T F) (n k : ℕ) :
    rank F (sample n k) = Diagram.atRank (stage F n) k := by
  induction n generalizing T F with
  | zero => exact simple_rank g k
  | succ n ih =>
    rw [sample,rank_raise,ih g.large]
    rw [show stage F (n+1) = stage (largeOn F) n from Function.iterate_succ_apply _ _ _]

theorem cofinal_depth (g : Jumps T F) (n : ℕ) (x : K) :
    x < ceilingAt (stage F n) ↔ ∃ p : Mixed, p.legal ∧ p.depth ≤ n ∧
      Valid (p.tape T) ∧ ∃ r, HasRankRaw (p.tape T) r ∧ x < r := by
  constructor
  · rw [←Diagram.sup_eq (support g n),Ordinal.lt_iSup_iff]
    rintro ⟨k,h⟩
    obtain ⟨v,u⟩ := literal g _ (sample_legal n k)
    exact ⟨_,sample_legal n k,(sample_depth n k).le,v,_,u,h.trans_eq (sample_rank g n k).symm⟩
  rintro ⟨p,a,b,_,r,u,h⟩
  rw [hasRankRaw_unique u (literal g p a).2] at h
  exact h.trans (bound g p b)

theorem cofinal (g : Jumps T F) (x : K) :
    x < height F ↔ ∃ p : Mixed, p.legal ∧ Valid (p.tape T) ∧
      ∃ r, HasRankRaw (p.tape T) r ∧ x < r := by
  constructor
  · rw [height,Ordinal.lt_iSup_iff]
    rintro ⟨n,h⟩
    obtain ⟨p,a,_,v,u⟩ := (cofinal_depth g n x).mp h
    exact ⟨p,a,v,u⟩
  rintro ⟨p,a,_,r,u,h⟩
  rw [hasRankRaw_unique u (literal g p a).2] at h
  exact h.trans (below_height g p)

theorem strict_growth (g : Jumps T F) (n : ℕ) :
    ∃ p : Mixed, p.legal ∧ p.depth = n+1 ∧
      ∀ q : Mixed, q.legal → q.depth ≤ n → ¬ Cover p q := by
  obtain ⟨p,a,b,_,r,u,h⟩ := (cofinal_depth g (n+1) _).mp (ceiling_strict g (Nat.lt_succ_self n))
  rw [hasRankRaw_unique u (literal g p a).2] at h
  have l : ¬p.depth ≤ n := fun t => (bound g p t).not_ge h.le
  exact ⟨p,a,by omega,fun q _ k t => (bound g q k).not_ge (h.le.trans (t.mono g))⟩
end Mixed

#print axioms Mixed.sample_rank
#print axioms Mixed.cofinal_depth
#print axioms Mixed.cofinal
#print axioms Mixed.strict_growth

end
end LogicUnity.CrossRepo.PointerCover.Stack
