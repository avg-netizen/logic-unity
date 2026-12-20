import LogicUnity.CrossRepo.ImageCoreCofinalLiftGeneratedLoss

/-!
# A pinned finite roof fixes the global width of its head

Suppose a triple has a finite gap above its pivot and its roof is
pinned by the same or a later head. The gap must attain the largest
width of the first head over *all* pivots. Thus repeated such triples
have a single common spacing. No sparsity assumption is needed.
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

variable {reg : Reg Ω}

theorem cap_of_pinned_gap (v : Fact [a,b,c] 1) (u : a ≤ x) (k : Pin x c)
    (e : c ≤ run reg b (n+1)) : Cap reg n a := by
  intro y w
  obtain ⟨r,ra,_,t,j⟩ := w.marker (F:=∅) (by simp)
  obtain ⟨i,lt,q⟩ := run_index (triple_shape v).2 e
  have pin : Width reg i a b := width_iff.mpr (q.symm ▸ v)
  have h := ((t.mono (Nat.le_of_lt_succ lt)).trans pin).row
  rw [q] at h
  exact (show Cap reg n r from j).no_pin h (ra.trans_le u) k

theorem Width.no_inner_pin (t : Width reg (n+1) a b) (u : a ≤ x)
    (l : b < c) (v : c ≤ run reg b (n+1)) : ¬Pin x c :=
  fun k => cap_of_pinned_gap (t.interval l (v.trans ((run_cov reg _ _).1.le))) u k v _ t

theorem Width.spacing (t : Width reg n a p) (j : Cap reg n a)
    (v : Fact [a,b,c] 1) (u : a ≤ x) (k : Pin x c) : run reg b (n+1) = c := by
  have e := j.bound v
  apply Eq.symm
  refine e.eq_of_not_lt ?_
  intro l
  cases n with
  | zero => exact (run_cov reg _ 0).2 (triple_shape v).2 l
  | succ n =>
    have h : c ≤ run reg b (n+1) := le_of_not_gt fun r => (run_cov reg _ _).2 r l
    exact cap_of_pinned_gap v u k h _ t

/-- The two alternatives apply simultaneously to all the head's
outgoing triples with a roof pinned from at or above that head. -/
theorem pinned_roofs (reg : Reg Ω) (a : Ω) :
    (∃ n, Cap reg n a ∧ ∀ b c x, Fact [a,b,c] 1 → a ≤ x → Pin x c →
      run reg b (n+1) = c) ∨
    ∀ b c x, Fact [a,b,c] 1 → a ≤ x → Pin x c → crest reg b ≤ c ∧ Wide reg a b := by
  by_cases v : ∀ b c x, Fact [a,b,c] 1 → a ≤ x → Pin x c → crest reg b ≤ c
  · exact .inr (fun b c x t u k => ⟨v b c x t u k,Wide.some reg t (v b c x t u k)⟩)
  push Not at v
  obtain ⟨b,c,x,h,u,k,l⟩ := v
  obtain ⟨n,e⟩ := before_crest l
  obtain ⟨i,_,w⟩ := run_index (triple_shape h).2 e
  have t : Width reg i a b := width_iff.mpr (w.symm ▸ h)
  have j := cap_of_pinned_gap h u k w.ge
  exact .inl ⟨i,j,fun _ _ _ => t.spacing j⟩

theorem cap_obstructs_wide (h : Fact [a,b,c] 1) (u : a ≤ x) (k : Pin x c)
    (w : Wide reg a y) : crest reg b ≤ c := by
  by_contra! v
  obtain ⟨n,e⟩ := before_crest v
  exact cap_of_pinned_gap h u k (e.trans (run_cov reg _ _).1.le) _ (w (n+1))

theorem Wide.pinned_wide (w : Wide reg a y)
    (h : Fact [a,b,c] 1) (u : a ≤ x) (k : Pin x c) : Wide reg a b :=
  Wide.some reg h (cap_obstructs_wide h u k w)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cap_of_pinned_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.no_inner_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pinned_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.pinned_wide

