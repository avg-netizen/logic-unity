import LogicUnity.CrossRepo.ImageCoreCofinalLiftCapping

/-!
# The finite successor segments of a finite diagram

Each point has a unique selected base, the earliest label from which
it is finitely many successor steps away. Distinct segments are
separated by more than any finite number of steps.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

variable (reg : Reg Ω)

theorem run_plus (x : Ω) (n m : ℕ) :
    run reg (run reg x n) m = run reg x (n+m) := by
  rw [Nat.add_comm,run,run,run,Function.iterate_add_apply]

theorem segment_at (G : Finset Ω) (x : Ω) :
    ∃ a n, x ∈ G → a ∈ G ∧ run reg a n = x ∧ ∀ y ∈ G, y < a → crest reg y ≤ a := by
  by_cases j : x ∈ G
  · let A := {t | t ∈ G ∧ t ≤ x ∧ x < crest reg t}
    have v : A.Nonempty := ⟨x,j,le_rfl,lt_crest reg _⟩
    let a := wellFounded_lt.min A v
    have k : a ∈ A := wellFounded_lt.min_mem _ _
    obtain ⟨m,t⟩ := before_crest k.2.2
    obtain ⟨i,_,e⟩ := run_member k.2.1 t
    refine ⟨a,i,fun _ => ⟨k.1,e,?_⟩⟩
    intro y s l
    by_contra! w
    obtain ⟨n,h⟩ := before_crest w
    have p := (run_mono reg h i).trans_lt (by rw [run_plus];exact run_lt_crest reg y (n+i))
    exact l.not_ge (wellFounded_lt.min_le (s:=A)
      ⟨s,l.le.trans k.2.1,e.symm.trans_lt p⟩)
  exact ⟨x,0,fun i => (j i).elim⟩

structure Segments (G : Finset Ω) (n : ℕ) (b : Ω → Ω) (i : Ω → ℕ) : Prop where
  mem : ∀ x ∈ G, b x ∈ G
  bound : ∀ x ∈ G, i x ≤ n
  run_eq : ∀ x ∈ G, run reg (b x) (i x) = x
  earlier : ∀ x ∈ G, ∀ y ∈ G, y < b x → crest reg y ≤ b x

theorem segments (G : Finset Ω) : ∃ n b i, Segments reg G n b i := by
  choose b i p using segment_at reg G
  exact ⟨G.sup i,b,i,fun _ j => (p _ j).1,fun _ j => Finset.le_sup j,
    fun _ j => (p _ j).2.1,fun _ j => (p _ j).2.2⟩

variable {reg} {i : Ω → ℕ}

theorem Segments.base_le (v : Segments reg G n f i) (j : x ∈ G) : f x ≤ x :=
  (run_ge reg _ _).trans_eq (v.run_eq _ j)

theorem Segments.before (v : Segments reg G n f i)
    (j : x ∈ G) (k : y ∈ G) (l : f x < f y) (m : ℕ) : run reg x m < f y := by
  have r := v.earlier _ k _ (v.mem _ j) l
  have u := (run_lt_crest reg (f x) (i x + m)).trans_le r
  rwa [← run_plus,v.run_eq _ j] at u

theorem Segments.mono (v : Segments reg G n f i)
    (j : x ∈ G) (k : y ∈ G) (l : x ≤ y) : f x ≤ f y :=
  le_of_not_gt fun e => (v.before k j e 0).not_ge ((v.base_le j).trans l)

theorem Segments.same (v : Segments reg G n f i)
    (j : x ∈ G) (k : y ∈ G) (l : x ≤ y) (t : y < crest reg x) : f x = f y := by
  obtain ⟨m,w⟩ := before_crest t
  exact (v.mono j k l).eq_of_not_lt fun q => (v.before j k q m).not_ge ((v.base_le k).trans w)

theorem Segments.in_segment (v : Segments reg G n f i)
    (j : x ∈ G) (k : y ∈ G) (l : f x = f y) : y ≤ run reg x n := by
  have e := v.run_eq _ k
  rw [← l] at e
  exact e.symm.le.trans (((run_strict reg _).monotone (v.bound _ k)).trans
    (run_mono reg (v.base_le j) n))

theorem Segments.head (v : Segments reg G n f i) (j : x ∈ G)
    (t : ∀ y, ¬y ⋖ x) : f x = x := by
  refine (v.base_le j).eq_of_not_lt fun e => ?_
  obtain ⟨_,h⟩ := run_limit reg e (v.run_eq _ j).ge
  exact t _ h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.segments
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Segments.same
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Segments.in_segment

