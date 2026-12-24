import LogicUnity.CrossRepo.DotIClosureLinkedCrossing

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Least inductive negative proof system for the actual native
same-roof completion operator. No preselected depth or width. -/
inductive BadAt (c : Ω) : List Ω → ℕ → Prop
  | top {xs l} (n : xs.getLast? ≠ some c) : BadAt c xs l
  | basic {xs l} (n : ¬ Basic (BelowR Fact c) c xs l) : BadAt c xs l
  | request {xs l us} (s : Suitable xs l) (r : ReqAt xs l us)
      (n : ∀ ys, Answer (BelowR Fact c) xs l us ys →
        BadAt c (fList xs us ys l) (l+us.length)) : BadAt c xs l

theorem BadAt.sound {c : Ω} {xs : List Ω} {l : ℕ}
    (b : BadAt c xs l) (top : xs.getLast?=some c) : ¬Fact xs l := by
  induction b with
  | top n=>exact (n top).elim
  | basic n=>exact fun f=>n (fact_unfold top f).1
  | @request xs l us s r n ih=>
    intro f
    obtain ⟨ys,ans,h⟩ := (fact_unfold top f).2 s _ r
    have len := s.1
    have rm : xs.drop (2*l) ≠ [] := by
      intro z
      have k := congrArg List.length z
      simp at k
      omega
    have eq : (fList xs us ys l).getLast?=some c := by
      rw [fList,List.getLast?_append_of_ne_nil _ rm,List.getLast?_drop,if_neg (by omega),top]
    exact ih ys ans eq h

/-- Completeness is by native coinduction, not a bounded game approximation. -/
theorem BadAt.complete {c : Ω} {xs : List Ω} {l : ℕ} (n : ¬ Fact xs l) : BadAt c xs l := by
  by_contra h
  apply n
  let G : Set (List Ω × ℕ) := {q | ¬ BadAt c q.1 q.2}
  apply coinduct c G _ (xs,l) h
  rintro ⟨zs,m⟩ bad
  change ¬BadAt c zs m at bad
  refine ⟨Classical.byContradiction (fun e=>bad (.top e)),Classical.byContradiction (fun e=>bad (.basic e)),?_⟩
  intro s us r
  by_contra! e
  exact bad (.request s r (fun ys h => Classical.byContradiction (fun n => e ys h n)))

theorem bad_iff {c : Ω} {xs : List Ω} {l : ℕ} (top : xs.getLast?=some c) :
    BadAt c xs l ↔ ¬Fact xs l :=
  ⟨fun b=>b.sound top,BadAt.complete⟩

#print axioms BadAt.sound
#print axioms BadAt.complete
#print axioms bad_iff
end LogicUnity.CrossRepo.DotIClosureLinked
