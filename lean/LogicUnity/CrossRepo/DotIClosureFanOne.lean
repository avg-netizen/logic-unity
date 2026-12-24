import LogicUnity.CrossRepo.DotIClosureFanConfined

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c q p : Ω} {xs : List Ω} {l n : ℕ}

/-- Exact negative induction using a SINGLE new request coordinate.
All candidate replies are genuine native intermediate answers. -/
inductive BadOne (c : Ω) : List Ω → ℕ → Prop
  | basic {xs : List Ω} {l : ℕ}
      (n : ¬Basic (BelowR Fact c) c (xs++[c]) l) : BadOne c xs l
  | ask {xs : List Ω} {l : ℕ} {a : Ω}
      (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (n : ∀ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] →
        BadOne c (extendPair xs l a b) (l+1)) : BadOne c xs l

theorem BadOne.sound (b : BadOne c xs l) : ¬Fact (xs++[c]) l := by
  induction b with
  | basic n=>exact fun f=>n (fact_unfold (by simp) f).1
  | ask s r _ ih=>
    intro h
    obtain ⟨b,a,f⟩:=fact_steps c _ _ h s _ r
    exact ih b a f

theorem BadOne.complete (n : ¬Fact (xs++[c]) l) : BadOne c xs l := by
  by_contra h
  apply n
  let P : List Ω→ℕ→Prop := fun ys m=>¬BadOne c ys m
  have step : OneStep c P := by
    intro ys m h s a r
    unfold P at *
    by_contra! e
    exact h (.ask s r e)
  exact single_coinduct step (fun _ _ h=>Classical.byContradiction (fun e=>h (.basic e))) h

theorem bad_one_iff : BadOne c xs l ↔ ¬Fact (xs++[c]) l :=
  ⟨BadOne.sound,BadOne.complete⟩

def OneDepth (c : Ω) : ℕ→List Ω→ℕ→Prop
  | 0, xs, l => ¬Basic (BelowR Fact c) c (xs++[c]) l
  | n+1, xs, l => (¬Basic (BelowR Fact c) c (xs++[c]) l) ∨
      ∃ a,Suitable (xs++[c]) l ∧ ReqAt (xs++[c]) l [a] ∧
        ∀ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] →
          OneDepth c n (extendPair xs l a b) (l+1)

theorem OneDepth.step : OneDepth c n xs l → OneDepth c (n+1) xs l := by
  induction n generalizing xs l with
  | zero=>intro h;exact Or.inl h
  | succ n ih=>
    intro h
    rcases h with h|⟨a,s,r,k⟩
    · exact Or.inl h
    exact Or.inr ⟨a,s,r,fun b h=>ih (k b h)⟩

theorem OneDepth.mono {m : ℕ} (nm : n≤m) :
    OneDepth c n xs l → OneDepth c m xs l := by
  induction nm with
  | refl=>exact id
  | step _ ih=>exact fun h=>OneDepth.step (ih h)

theorem OneDepth.sound (h : OneDepth c n xs l) : BadOne c xs l := by
  induction n generalizing xs l with
  | zero=>exact .basic h
  | succ n ih=>
    rcases h with h|⟨a,s,r,k⟩
    · exact .basic h
    exact .ask s r (fun b h=>ih (k b h))

/-- All non-basic-negative wide states lie entirely below the cut. -/
theorem one_confined (cut : Cut q) (w : 3≤l) (len : xs.length=2*l)
    (head : xs.head?=some p) (pq : p<q) (no : ¬OneDepth c 0 xs l) :
    ∀ x∈xs,x<q :=
  basic_cut_wide cut w len (Classical.byContradiction no) head pq

/-- An unbounded fork now has exactly one freely ranging ordinal
answer coordinate, not a finite tuple of arbitrary width. -/
inductive OneFan (q c p : Ω) : List Ω→ℕ→Prop
  | fork {xs : List Ω} {l : ℕ} {a : Ω}
      (w : 3≤l) (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (inside : ∀ x∈xs,x<q)
      (fin : ∀ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] →
        ∃ n,OneDepth c n (extendPair xs l a b) (l+1))
      (unb : ∀ n,∃ b<q, Answer (BelowR Fact c) (xs++[c]) l [a] [b] ∧
        ¬OneDepth c n (extendPair xs l a b) (l+1)) : OneFan q c p xs l
  | later {xs : List Ω} {l : ℕ} {a b : Ω}
      (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (inside : ∀ x∈xs,x<q)
      (ans : Answer (BelowR Fact c) (xs++[c]) l [a] [b]) (bq : b<q)
      (next : OneFan q c p (extendPair xs l a b) (l+1)) :
      OneFan q c p xs l

/-- A pair extension preserves the row parameters and contains its
new answer coordinate among its proper labels. -/
theorem one_params (w : 3≤l) (len : xs.length=2*l) (head : xs.head?=some p)
    (a b : Ω) : 3≤l+1 ∧ (extendPair xs l a b).length=2*(l+1) ∧
      (extendPair xs l a b).head?=some p ∧ b∈extendPair xs l a b := by
  refine ⟨by omega,extendPair_len len,?_,?_⟩
  · exact (expand_head (by omega) head : (expand xs [a] [b] l).head?=some p)
  · change b∈expand xs [a] [b] l
    exact List.mem_append_right _ (by simp)

theorem BadOne.fan (cut : Cut q) (pq : p<q) (b : BadOne c xs l)
    (no : ¬∃ n,OneDepth c n xs l) (w : 3≤l) (len : xs.length=2*l)
    (head : xs.head?=some p) : OneFan q c p xs l := by
  classical
  induction b with
  | basic n=>exact (no ⟨0,n⟩).elim
  | @ask xs l a s r k ih=>
    have inside := one_confined cut w len head pq (fun b=>no ⟨0,b⟩)
    by_cases t : ∃ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] ∧
        ¬∃ n,OneDepth c n (extendPair xs l a b) (l+1)
    · obtain ⟨b,ans,j⟩:=t
      obtain ⟨w',len',head',m⟩:=one_params w len head a b
      have bq := one_confined cut w' len' head' pq (fun e=>j ⟨0,e⟩) b m
      exact .later s r inside ans bq (ih b ans j w' len' head')
    push Not at t
    refine .fork w s r inside t ?_
    intro n
    have e : ∃ b,Answer (BelowR Fact c) (xs++[c]) l [a] [b] ∧
        ¬OneDepth c n (extendPair xs l a b) (l+1) := by
      by_contra! e
      exact no ⟨n+1,Or.inr ⟨a,s,r,e⟩⟩
    obtain ⟨b,ans,j⟩:=e
    obtain ⟨w',len',head',m⟩:=one_params w len head a b
    have bq := one_confined cut w' len' head' pq
      (fun e=>j (OneDepth.mono (Nat.zero_le n) e)) b m
    exact ⟨b,bq,ans,j⟩

#print axioms bad_one_iff
#print axioms OneDepth.sound
#print axioms BadOne.fan
end LogicUnity.CrossRepo.DotIClosureLinked
