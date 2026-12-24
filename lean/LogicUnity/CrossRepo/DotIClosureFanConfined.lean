import LogicUnity.CrossRepo.DotIClosureLinkedBasicCut

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c q a : Ω} {xs us ys : List Ω} {l n : ℕ}

/-- Every nonzero-depth wide state is internal to the cut. -/
theorem depth_zero_of_escape (cut : Cut q) (w : 3≤l) (s : Suitable xs l)
    (top : xs.getLast?=some c) (head : xs.head?=some a) (aq : a<q)
    (ex : ∃ x∈xs.dropLast,q≤x) : BadDepth c 0 xs l := by
  right
  intro basic
  have ne : xs≠[] := by intro e; simp [e] at top
  have de : xs.dropLast++[c]=xs := by
    rw [List.getLast?_eq_some_getLast ne] at top
    rw [←Option.some.inj top,List.dropLast_append_getLast ne]
  have hh : xs.dropLast.head?=some a := by
    have hne : xs.dropLast≠[] := by apply List.ne_nil_of_length_pos; simp [s.1];omega
    rw [←de,List.head?_append_of_ne_nil _ hne] at head
    exact head
  apply ex.elim
  intro x ⟨m,qx⟩
  exact qx.not_gt (basic_cut_wide cut w (by simp [s.1]) (by rwa [de]) hh aq x m)

theorem confined_of_not_depth_zero (cut : Cut q) (w : 3≤l) (s : Suitable xs l)
    (top : xs.getLast?=some c) (head : xs.head?=some a) (aq : a<q)
    (n : ¬BadDepth c 0 xs l) : ∀ x∈xs.dropLast,x<q := by
  intro x m
  exact lt_of_not_ge fun h=>n (depth_zero_of_escape cut w s top head aq ⟨x,m,h⟩)

/-- A literal final answer retains all the width, length, head, and roof
data needed to apply the cut result to a losing successor. -/
theorem final_params (w : 3≤l) (s : Suitable xs l) (top : xs.getLast?=some c)
    (head : xs.head?=some a) (ans : Answer (BelowR Fact c) xs l us ys) :
    3≤l+us.length ∧ Suitable (fList xs us ys l) (l+us.length) ∧
      (fList xs us ys l).getLast?=some c ∧ (fList xs us ys l).head?=some a ∧
      (∀ y∈ys,y∈(fList xs us ys l).dropLast) := by
  have ne : xs≠[] := by intro e; simp [e] at top
  have de : xs.dropLast++[c]=xs := by
    rw [List.getLast?_eq_some_getLast ne] at top
    rw [←Option.some.inj top,List.dropLast_append_getLast ne]
  have len : xs.dropLast.length=2*l := by simp [s.1]
  have he : xs.dropLast.head?=some a := by
    have hne : xs.dropLast≠[] := by apply List.ne_nil_of_length_pos; simp [s.1];omega
    rw [←de,List.head?_append_of_ne_nil _ hne] at head
    exact head
  have eq : fList xs us ys l=expand xs.dropLast us ys l++[c] := by
    rw [←final_eq len,de]
  rw [eq]
  have sz := expand_len len ans.1
  refine ⟨by omega,⟨by simp [sz],by omega⟩,by simp,?_,?_⟩
  · rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]
    exact expand_head (by omega) he
  · intro y m
    rw [List.dropLast_concat]
    exact List.mem_append_right _ m

/-- A localized genuine infinite-height fork: all answers lose finitely,
but arbitrarily high finite negative heights occur among wholly
cut-internal answer lists. Any path to the fork stays in suitable rows. -/
inductive ConfinedFan (q c a : Ω) : List Ω → ℕ → Prop
  | fork {xs : List Ω} {l : ℕ} {us : List Ω} (w : 3≤l) (s : Suitable xs l) (r : ReqAt xs l us)
      (parent : ∀ x∈xs.dropLast,x<q)
      (fin : ∀ ys,Answer (BelowR Fact c) xs l us ys →
        ∃ n,BadDepth c n (fList xs us ys l) (l+us.length))
      (unb : ∀ n,∃ ys,Answer (BelowR Fact c) xs l us ys ∧
        (∀ y∈ys,y<q) ∧ ¬BadDepth c n (fList xs us ys l) (l+us.length)) :
      ConfinedFan q c a xs l
  | later {xs : List Ω} {l : ℕ} {us ys : List Ω} (s : Suitable xs l) (r : ReqAt xs l us)
      (parent : ∀ x∈xs.dropLast,x<q)
      (ans : Answer (BelowR Fact c) xs l us ys) (inside : ∀ y∈ys,y<q)
      (next : ConfinedFan q c a (fList xs us ys l) (l+us.length)) :
      ConfinedFan q c a xs l

theorem BadAt.confined_fan (cut : Cut q) (aq : a<q) (b : BadAt c xs l)
    (no : ¬∃ n,BadDepth c n xs l) (w : 3≤l) (s : Suitable xs l)
    (top : xs.getLast?=some c) (head : xs.head?=some a) : ConfinedFan q c a xs l := by
  classical
  induction b with
  | top h=>exact (h top).elim
  | basic h=>exact (no ⟨0,Or.inr h⟩).elim
  | @request xs l us ss r k ih=>
    have parent := confined_of_not_depth_zero cut w s top head aq (fun b=>no ⟨0,b⟩)
    by_cases t : ∃ ys,Answer (BelowR Fact c) xs l us ys ∧
        ¬∃ n,BadDepth c n (fList xs us ys l) (l+us.length)
    · obtain ⟨ys,ans,n⟩:=t
      obtain ⟨w',s',top',head',mem⟩:=final_params w s top head ans
      have inside := confined_of_not_depth_zero cut w' s' top' head' aq (fun b=>n ⟨0,b⟩)
      exact .later s r parent ans (fun _ m=>inside _ (mem _ m)) (ih ys ans n w' s' top' head')
    push Not at t
    refine .fork w s r parent t ?_
    intro n
    have e : ∃ ys, Answer (BelowR Fact c) xs l us ys ∧
        ¬BadDepth c n (fList xs us ys l) (l+us.length) := by
      by_contra! e
      exact no ⟨n+1,Or.inr ⟨us,s,r,e⟩⟩
    obtain ⟨ys,ans,j⟩:=e
    obtain ⟨w',s',top',head',mem⟩:=final_params w s top head ans
    have inside := confined_of_not_depth_zero cut w' s' top' head' aq
      (fun b=>j (BadDepth.mono (Nat.zero_le n) b))
    exact ⟨ys,ans,fun _ m=>inside _ (mem _ m),j⟩

#print axioms depth_zero_of_escape
#print axioms final_params
#print axioms BadAt.confined_fan
end LogicUnity.CrossRepo.DotIClosureLinked
