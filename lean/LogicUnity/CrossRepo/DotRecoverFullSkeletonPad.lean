import LogicUnity.CrossRepo.DotRecoverFullSkeleton
namespace LogicUnity.CrossRepo.DotRecoverFullSkeletonPad
open Function DotRecoverFullPriority DotRecoverFullSkeleton
variable {n m : ℕ} {β : Type*} [LinearOrder β]

def pad (N : ℕ) (z : β) (l : List β) : List β :=
  l++List.replicate (N-l.length) z

theorem pad_length {N : ℕ} (z : β) (l : List β) (H : l.length≤N) :
    (pad N z l).length=N := by simp [pad];omega

theorem pad_cons (N : ℕ) (z a : β) (l : List β) :
    pad (N+1) z (a::l)=a::pad N z l := by simp [pad,Nat.succ_sub_succ_eq_sub]

theorem pad_bound {B : β} {N : ℕ} {z : β} {l : List β}
    (Z : z<B) (L : ∀ d∈l,d<B) : ∀ d∈pad N z l,d<B := by
  intro d D
  rcases List.mem_append.mp D with M|M
  · exact L d M
  · have E := (List.mem_replicate.mp M).2
    rwa [E]

theorem lex_irrefl (l : List β) : ¬lexG l l := by
  induction l with
  | nil => simp [lexG]
  | cons a l IH => simpa [lexG] using IH

/-- Padding by a common final digit to a uniform finite radix
length does not change aligned comparisons: if one word is
shorter, a different earlier tag has already decided the sign. -/
theorem pad_aligned {w : Fin n→ℕ} {v : Fin m→ℕ}
    (tag : ℕ→β) (F : StrictMono tag) (a : Fin n→β) (b : Fin m→β)
    {l : List (Token n)} {r : List (Token m)} (A : Aligned w v l r)
    (z : β) (N : ℕ) (L : l.length≤N) (R : r.length≤N) :
    lexG (pad N z (evaluate tag a l)) (pad N z (evaluate tag b r)) ↔
      lexG (evaluate tag a l) (evaluate tag b r) := by
  induction A generalizing N with
  | nil => exact iff_of_false (lex_irrefl _) (lex_irrefl _)
  | @tagDiff t s l r D =>
    cases N with
    | zero => simp at L
    | succ N =>
      simp only [evaluate,List.map_cons,Sum.elim_inl,pad_cons,lexG,F.injective.eq_iff,D,
        false_and,or_false]
  | tagSame H IH =>
    cases N with
    | zero => simp at L
    | succ N =>
      simp only [evaluate,List.map_cons,Sum.elim_inl,pad_cons,lexG,lt_irrefl,false_or,true_and]
      exact IH N (by simpa using L) (by simpa using R)
  | field E H IH =>
    cases N with
    | zero => simp at L
    | succ N =>
      simp only [evaluate,List.map_cons,Sum.elim_inr,pad_cons,lexG]
      simp only [evaluate] at IH
      rw [IH N (by simpa using L) (by simpa using R)]

#print axioms pad_length
#print axioms pad_bound
#print axioms pad_aligned
end LogicUnity.CrossRepo.DotRecoverFullSkeletonPad
