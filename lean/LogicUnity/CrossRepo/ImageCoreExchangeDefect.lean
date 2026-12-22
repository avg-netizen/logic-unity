import LogicUnity.CrossRepo.ImageCoreExchangeInterval

/-!
# A finite positive obstruction with the moving part in a bounded interval

Below a cut, the right half can be extended only inside the cut.
No demands are imposed on the images of the points above the cut
apart from positivity, order and the bound on their images.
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
variable {U V W : List Ω} {s t o : Ω}


/-- The previous right pins and the continuation up to the cut
are the only prescribed images, in addition to the parameters. -/
def CarriesPins (p q d a : Ω) (V : List Ω) (f : Ω → Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < d) →
    ∃ g, PosCopy p F g ∧ (∀ z ∈ F, g z < d) ∧
      ∀ z ∈ F, z ∈ V ∨ (a ≤ z ∧ z < q) → g z = f z

theorem IntervalShift.open_game (s : IntervalShift a t b f)
    (r : CarriesPins p q d a V f) (h : a ∈ W)
    (ok : ∀ z ∈ W, z ∈ V ∨ (a ≤ z ∧ z < q)) :
    ¬Blocked p q d W (W.map f) := by
  suffices ∀ U T, Blocked p q d U T → a ∈ U →
      (∀ z ∈ U, z ∈ V ∨ (a ≤ z ∧ z < q)) → U.map f ≠ T from
    fun k => this _ _ k h ok rfl
  intro U T e
  induction e with
  | @test U T n =>
    intro _ low e
    apply n
    refine ⟨f,e,?_⟩
    intro F k
    obtain ⟨g,u,v,w⟩ := r _ k
    exact ⟨g,u,v,fun z j i => w z i (low z j)⟩
  | @more U T y m _ ih =>
    rintro ia low rfl
    have j := m.1 (f a) (List.mem_map_of_mem ia)
    rw [s.first] at j
    obtain ⟨x,k,rfl⟩ := s.onto y j.le
    have z : AboveList q U x :=
      ⟨fun _ i => s.strict.lt_iff_lt.mp (m.1 _ (List.mem_map_of_mem i)),
        s.strict.le_apply.trans_lt m.2⟩
    apply ih x z (List.mem_append_left _ ia) _ (by simp)
    intro u i
    rcases List.mem_append.mp i with l|l
    · exact low _ l
    rw [List.mem_singleton.mp l]
    exact Or.inr ⟨k,z.2⟩

theorem IntervalShift.obstacle (s : IntervalShift a t b f)
    (i : b ≤ q) (low : ∀ x ∈ V, x < a)
    (n : Blocked p q d (V ++ [a]) (V ++ [t])) :
    ∃ F : Finset Ω, (∀ z ∈ F, z < d) ∧ ∀ g, PosCopy p F g →
      (∀ z ∈ F, g z < d) → ∃ z ∈ F, (z ∈ V ∨ (a ≤ z ∧ z < q)) ∧ g z ≠ f z := by
  by_contra! r
  have u : CarriesPins p q d a V f := by
    intro F h
    obtain ⟨g,k,l,h⟩ := r F h
    exact ⟨g,k,l,h⟩
  have o := s.open_game u (W:=V ++ [a]) (by simp) (by
    intro z j
    rcases List.mem_append.mp j with e|e
    · exact Or.inl e
    rw [List.mem_singleton.mp e]
    exact Or.inr ⟨le_rfl,(s.start.trans s.stop).trans_le i⟩)
  have v : V.map f = V := (List.map_congr_left (g:=id)
    (fun _ k => s.fixed _ (.inl (low _ k)))).trans (List.map_id _)
  rw [List.map_append,List.map_singleton,s.first,v] at o
  exact o n

/-- One row witnesses the failure of the literal shift. -/
def LostOn (a b d : Ω) (f : Ω → Ω) (xs : List Ω) (n : ℕ) : Prop :=
  (∀ x ∈ xs, x < d) ∧ (∃ x ∈ xs, a ≤ x ∧ x < b ∧ x < f x) ∧
    Fact xs n ∧ ¬Fact (xs.map f) n

theorem IntervalShift.lost (s : IntervalShift a t b f)
    (i : b ≤ q) (j : q ≤ d) (k : p < a) (low : ∀ x ∈ V, x < a)
    (n : Blocked p q d (V ++ [a]) (V ++ [t])) :
    ∃ xs m, LostOn a b d f xs m := by
  obtain ⟨F,h,e⟩ := s.obstacle i low n
  have u : ¬PosCopy p F f := by
    intro v
    obtain ⟨_,_,_,bad⟩ := e f v (fun x hx => (s.strict (h _ hx)).trans_eq
      (s.fixed _ (.inr (i.trans j))))
    exact bad rfl
  have h₀ : ¬∀ ys l, (∀ z ∈ ys, z ∈ F) → Fact ys l → Fact (ys.map f) l :=
    fun t => u ⟨fun _ _ _ _ l => s.strict l,
      fun _ _ l => s.fixed _ (.inl (l.trans k)),t⟩
  push Not at h₀
  obtain ⟨ys,l,w,z,g⟩ := h₀
  refine ⟨ys,l,fun _ u => h _ (w _ u),?_,z,g⟩
  by_contra! o
  have eq : ys.map f = ys := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro x hj
    rcases lt_or_ge x a with x₁|x₁
    · exact s.fixed x (.inl x₁)
    rcases lt_or_ge x b with x₂|x₂
    · exact le_antisymm (o x hj x₁ x₂) s.strict.le_apply
    exact s.fixed x (.inr x₂)
  exact g (eq.symm ▸ z)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.IntervalShift.open_game
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.IntervalShift.obstacle
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.IntervalShift.lost
