import LogicUnity.CrossRepo.DotIClosureLinkedBad

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Full finite-height negative derivations, not bounded-support tests. -/
def BadDepth (c : Ω) : ℕ → List Ω → ℕ → Prop
  | 0, xs, l => xs.getLast? ≠ some c ∨ ¬Basic (BelowR Fact c) c xs l
  | n+1, xs, l => (xs.getLast? ≠ some c ∨ ¬Basic (BelowR Fact c) c xs l) ∨ ∃ us, Suitable xs l ∧ ReqAt xs l us ∧
      ∀ ys,Answer (BelowR Fact c) xs l us ys → BadDepth c n (fList xs us ys l) (l+us.length)

theorem BadDepth.step {c : Ω} {n : ℕ} {xs : List Ω} {l : ℕ} :
    BadDepth c n xs l → BadDepth c (n+1) xs l := by
  induction n generalizing xs l with
  | zero=>intro h; exact Or.inl h
  | succ n ih=>
    intro h
    rcases h with b|⟨us,s,r,k⟩
    · exact Or.inl b
    exact Or.inr ⟨us,s,r,fun ys a=>ih (k ys a)⟩

theorem BadDepth.mono {c : Ω} {n m : ℕ} {xs : List Ω} {l : ℕ} (nm : n≤m) :
    BadDepth c n xs l → BadDepth c m xs l := by
  induction nm with
  | refl=>exact id
  | step _ ih=>exact fun h=>BadDepth.step (ih h)

theorem BadDepth.sound {c : Ω} {n : ℕ} {xs : List Ω} {l : ℕ}
    (h : BadDepth c n xs l) : BadAt c xs l := by
  induction n generalizing xs l with
  | zero=>exact h.elim BadAt.top BadAt.basic
  | succ n ih=>
    rcases h with b|⟨us,s,r,t⟩
    · exact b.elim BadAt.top BadAt.basic
    exact .request s r (fun ys h=>ih (t ys h))

/-- A real, infinitely branching losing request, reached along actual
valid completion answers. All valid answers at the terminal fork lose. -/
inductive BadFan (c : Ω) : List Ω → ℕ → Prop
  | fork {xs l us} (s : Suitable xs l) (r : ReqAt xs l us)
      (inf : Set.Infinite {ys | Answer (BelowR Fact c) xs l us ys})
      (n : ∀ ys,Answer (BelowR Fact c) xs l us ys→BadAt c (fList xs us ys l) (l+us.length)) :
      BadFan c xs l
  | later {xs l us ys} (s : Suitable xs l) (r : ReqAt xs l us)
      (a : Answer (BelowR Fact c) xs l us ys)
      (n : BadFan c (fList xs us ys l) (l+us.length)) : BadFan c xs l

/-- If a genuine losing row has no finite-height negative derivation,
then an actual reachable losing request has infinitely many distinct
legal intermediate-answer lists. This is not a fixed test budget. -/
theorem BadAt.depth_or_fan {c : Ω} {xs : List Ω} {l : ℕ}
    (b : BadAt c xs l) : (∃ n,BadDepth c n xs l) ∨ BadFan c xs l := by
  classical
  induction b with
  | top n=>exact Or.inl ⟨0,Or.inl n⟩
  | basic n=>exact Or.inl ⟨0,Or.inr n⟩
  | @request xs l us s r k ih=>
    by_cases e : Set.Infinite {ys | Answer (BelowR Fact c) xs l us ys}
    · exact Or.inr (.fork s r e k)
    by_cases t : ∃ ys,Answer (BelowR Fact c) xs l us ys ∧ BadFan c (fList xs us ys l) (l+us.length)
    · obtain ⟨ys,a,f⟩:=t
      exact Or.inr (.later s r a f)
    let A := {ys | Answer (BelowR Fact c) xs l us ys}
    have fs : A.Finite := Set.not_infinite.mp e
    have h (ys : A) : ∃ n,BadDepth c n (fList xs us ys.1 l) (l+us.length) :=
      (ih ys ys.property).resolve_right (fun w=>t ⟨ys,ys.property,w⟩)
    choose d hd using h
    letI : Fintype A := fs.fintype
    let N := Finset.univ.sup d
    refine Or.inl ⟨N+1,Or.inr ⟨us,s,r,?_⟩⟩
    intro ys a
    let z : A := ⟨ys,a⟩
    exact BadDepth.mono (Finset.le_sup (s:=Finset.univ) (f:=d) (Finset.mem_univ z)) (hd z)

/-- At the first genuinely infinite-height fork all actual replies
have finite negative height, but their least heights are unbounded.
Such a fork is reachable in finitely many valid completion steps. -/
inductive UnboundedFan (c : Ω) : List Ω → ℕ → Prop
  | fork {xs l us} (s : Suitable xs l) (r : ReqAt xs l us)
      (fin : ∀ ys,Answer (BelowR Fact c) xs l us ys →
        ∃ n,BadDepth c n (fList xs us ys l) (l+us.length))
      (unb : ∀ n,∃ ys,Answer (BelowR Fact c) xs l us ys ∧
        ¬BadDepth c n (fList xs us ys l) (l+us.length)) :
      UnboundedFan c xs l
  | later {xs l us ys} (s : Suitable xs l) (r : ReqAt xs l us)
      (a : Answer (BelowR Fact c) xs l us ys)
      (n : UnboundedFan c (fList xs us ys l) (l+us.length)) : UnboundedFan c xs l

theorem BadAt.unbounded_fan {c : Ω} {xs : List Ω} {l : ℕ}
    (b : BadAt c xs l) (no : ¬∃ n,BadDepth c n xs l) : UnboundedFan c xs l := by
  classical
  induction b with
  | top h=>exact (no ⟨0,Or.inl h⟩).elim
  | basic h=>exact (no ⟨0,Or.inr h⟩).elim
  | @request xs l us s r k ih=>
    by_cases t : ∃ ys,Answer (BelowR Fact c) xs l us ys ∧
        ¬∃ n,BadDepth c n (fList xs us ys l) (l+us.length)
    · obtain ⟨ys,a,w⟩:=t
      exact .later s r a (ih ys a w)
    push Not at t
    refine .fork s r t ?_
    intro n
    by_contra! w
    exact no ⟨n+1,Or.inr ⟨us,s,r,w⟩⟩

#print axioms BadAt.unbounded_fan
#print axioms BadDepth.mono
#print axioms BadDepth.sound
#print axioms BadAt.depth_or_fan
end LogicUnity.CrossRepo.DotIClosureLinked
