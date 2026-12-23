import LogicUnity.CrossRepo.RoadCrossRootWqoGordRow
/-! Checks that the relations of `WqoGord*` are not trivial. Not a library module. -/
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot.WqoGord LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
abbrev T : Unit → Unit → Prop := fun _ _ => True
/-- Two children of the root do not go into a path; for `UMap` they do. -/
theorem apart_bites : (¬ ∃ f, BMap T (fun r => if r = 2 then 0 else 1) (fun _ => (0:ℕ)) (fun _ => ()) 4 (fun r => r) (fun _ => (0:ℕ)) (fun _ => ()) 4 f) ∧
    ∃ f, UMap (fun r => if r = 2 then 0 else 1) (fun _ => (0:ℕ)) 4 (fun r => r) (fun _ => (0:ℕ)) 4 f := by
  constructor
  · rintro ⟨f,M⟩
    have h2 := M.two; have h3 := M.mono 2 3 le_rfl (by omega) (by omega); have h4 := M.mono 3 4 (by omega) (by omega) le_rfl
    have P : ∀ i, 2 < i → Par (fun r => if r = 2 then 0 else 1) 2 i := fun i a => ⟨a,by simp [a.ne'],fun r b _ => by simp [b.ne']⟩
    have := M.apart (z:=2) (i:=3) (j:=4) (x:=f 3) le_rfl (by omega) le_rfl (by omega) (P 3 (by omega)) (P 4 (by omega)) (by omega) (.inl rfl) (.inr ⟨h4,fun r a _ => a⟩)
    omega
  · exact ⟨id,rfl,fun _ _ _ h _ => h,fun _ _ h => h,fun _ _ _ => le_rfl,fun z i a b P => ⟨P.1,fun r p _ => p⟩,fun _ _ _ _ _ _ _ _ => le_rfl⟩
/-- An edge with label 1 does not go into the path with labels 0, 1. -/
theorem gap_bites : ¬ ∃ f, BMap T (fun r => r) (fun _ => (1:ℕ)) (fun _ => ()) 3 (fun r => r) (fun r => if r = 3 then 0 else 1) (fun _ => ()) 4 f := by
  rintro ⟨f,M⟩
  have h2 := M.two; have h3 := M.mono 2 3 le_rfl (by omega) le_rfl; have h4 := M.le 3 (by omega) le_rfl
  obtain h|h : f 3 = 3 ∨ f 3 = 4 := by omega
  · have := M.num 3 le_rfl le_rfl; rw [h] at this; simp at this
  · have := M.gap 2 3 le_rfl le_rfl ⟨by omega,rfl,fun r a _ => a⟩ 3 (by omega) ⟨by omega,fun r a _ => a⟩; simp at this
/-- Other label orders that work without preparation. -/
example : WellFoundedLT (WithTop ℕ∞) := inferInstance
/-- The statement written out, from mathlib notions only. Row 2 is the root, `e` the depth, `l` the label of the edge to the parent; `a` is below or equal to `b` in tree `t`: `U t a b`. -/
theorem plain {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Λ) (n : ℕ → ℕ)
    (root : ∀ t i, 3 ≤ i → i ≤ n t → e t 2 < e t i) (one : ∀ t i, 2 ≤ i → i+1 ≤ n t → e t (i+1) ≤ e t i+1)
    (U : ℕ → ℕ → ℕ → Prop) (hU : ∀ t a b, U t a b ↔ a = b ∨ a < b ∧ ∀ r, a < r → r ≤ b → e t a < e t r) :
    ∃ (s t : ℕ) (f : ℕ → ℕ), s < t ∧ f 2 = 2 ∧ (∀ i j, 2 ≤ i → i < j → j ≤ n s → f i < f j) ∧ (∀ i, 2 ≤ i → i ≤ n s → f i ≤ n t) ∧
      (∀ z i, 2 ≤ z → i ≤ n s → z < i → U s z i → e s i = e s z+1 → f z < f i ∧ U t (f z) (f i) ∧ ∀ r, f z < r → U t r (f i) → l s i ≤ l t r) ∧
      ∀ i j x, 2 ≤ i → i ≤ n s → 2 ≤ j → j ≤ n s → 2 ≤ x → U t x (f i) → U t x (f j) → ∃ c, 2 ≤ c ∧ U s c i ∧ U s c j ∧ U t x (f c) := by
  obtain ⟨s,t,f,h,M⟩ := gap_rows' e l n fun t => ⟨root t,one t⟩
  refine ⟨s,t,f,h,M.two,M.mono,M.le,fun z i a b zi u ei => ?_,fun i j x a b a' b' x2 u u' => ?_⟩
  · have P : Par (e s) z i := ⟨zi,ei,((hU _ _ _).mp u).elim (fun h => by omega) fun h => h.2⟩
    have A := M.anc z i a b P
    refine ⟨A.1,(hU _ _ _).mpr (.inr A),fun r p w => ?_⟩
    rcases (hU _ _ _).mp w with rfl|w
    · exact M.num i (by omega) b
    · exact M.gap z i a b P r p w
  · obtain ⟨c,h1,h2,h3,h4⟩ := M.mt i j x a b a' b' x2 ((hU _ _ _).mp u) ((hU _ _ _).mp u')
    exact ⟨c,h1,(hU _ _ _).mpr h2,(hU _ _ _).mpr h3,(hU _ _ _).mpr h4⟩
#print axioms apart_bites
#print axioms gap_bites
#print axioms plain
