import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleSpine
import LogicUnity.CrossRepo.JointPinsClosureMoveToRigid

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalSubstitution
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open DotJointPinsReachLimitFlexiblePrefix
open JointPinsRoom JointPinsSlidingDichotomy JointPinsFiniteGapRigidity JointPinsOpusRestart
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b q : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- Composition with an actual shorter direct pin changes the
input of an arbitrary-width last proper slot. The entire earlier
row can contain moves; it need not be a fixed prefix. -/
theorem substitute_last_input_down_pin
    (e : E n x y) (s : i < n) (T : y i ⋖ y n) (A : x i ⋖ b)
    (P : DirectPin q (x i) b) (F : ∀ j < i, x j < q) :
    E n (Function.update x i q) y := by
  classical
  have Q := reach_le P.reach
  have Y (j) (J : j < i) : x j < q := F _ J
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left Q Y,e.shape.right,?_⟩,?_⟩
  · intro j J
    by_cases I : j = i
    · subst j; exact (Function.update_self ..).le.trans (Q.trans (e.shape.le _ s.le))
    exact (Function.update_of_ne I _ _).le.trans (e.shape.le _ J)
  intro S SL
  let G := insert (y i) S
  have LG (z) (m : z ∈ G) : z < y n := (Finset.mem_insert.mp m).elim
    (fun t => t.trans_lt T.lt) (SL _)
  obtain ⟨f,E⟩ := e.respond G LG
  have yG : y i ∈ G := Finset.mem_insert_self _ _
  have FP := E.pin _ s.le yG
  have Low (z) (m : z ∈ G) : f z < b := by
    have L : z ≤ y i := T.le_of_lt (LG _ m)
    have H := L.eq_or_lt.elim (fun z => (congrArg f z).le)
      (fun z => (E.mono _ m _ yG z).le)
    exact (H.trans_eq FP).trans_lt A.lt
  let H := G.image f
  obtain ⟨g,D⟩ := JointPins.E.respond P H (by
    intro j J
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp J
    exact Low _ m)
  have I {z} (m : z ∈ S) : z ∈ G := Finset.mem_insert_of_mem m
  have HI {z} (m : z ∈ G) : f z ∈ H := Finset.mem_image_of_mem _ m
  have A' : x i ∈ H := FP ▸ HI yG
  have YQ : g (x i) = q := D.pin 0 (by decide) A'
  have GQ {z} (m : z ∈ G) : g (f z) ≤ q :=
    ((T.le_of_lt (LG _ m)).eq_or_lt.elim (fun J => (congrArg (g ∘ f) J).le)
      (fun J => (D.mono _ (HI m) _ (HI yG) (E.mono _ m _ yG J)).le)).trans_eq
        ((congrArg g FP).trans YQ)
  refine ⟨g ∘ f,fun j m k K J => D.mono _ (HI (I m)) _ (HI (I K))
    (E.mono _ (I m) _ (I K) J),?_,?_,?_,?_⟩
  · intro z m L
    have X0 : Function.update x i q 0 ≤ x 0 := by
      by_cases H : 0 = i
      · subst i; rwa [Function.update_self]
      rw [Function.update_of_ne H]
    have Z : z < q := by
      by_cases H : 0 = i
      · subst i; rwa [Function.update_self] at L
      exact (L.trans_eq (Function.update_of_ne H _ _)).trans (F 0 (Nat.pos_of_ne_zero (Ne.symm H)))
    have E' := E.fix _ (I m) (L.trans_le X0)
    exact (congrArg g E').trans (D.fix _ (E' ▸ HI (I m)) Z)
  · intro j J m
    have J' : j < n := J.lt_of_ne (fun H => (SL _ m).ne (congrArg y H))
    rcases lt_trichotomy j i with L|rfl|L
    · have H := E.pin _ J (I m)
      exact (congrArg g H).trans ((D.fix _ (H ▸ HI (I m)) (F _ L)).trans
        (Function.update_of_ne L.ne _ _).symm)
    · rw [Function.update_self]
      exact (congrArg g (E.pin _ s.le (I m))).trans YQ
    · exact (T.2 (e.shape.right _ _ L J) (e.shape.right _ _ J' le_rfl)).elim
  · intro z m
    rw [Function.update_of_ne s.ne']
    exact (GQ (I m)).trans_lt (Q.trans_lt (e.shape.left _ _ s le_rfl))
  · intro j l r e On
    exact D.keep _ _ _ (E.keep _ _ _ e (fun k K => ⟨I (On _ K).1,I (On _ K).2⟩))
      (fun k K => ⟨HI (I (On _ K).1),HI (I (On _ K).2)⟩)

/-- A short direct pin can be composed with a bounded response on
the entire long row. Only the final proper input and the left
roof change. The capped-response premise is strong: see RoofBoundary. -/
theorem substitute_capped_last_input {r : Ω}
    (e : E n x y) (Last : i + 1 = n) (A : x i ⋖ b)
    (P : DirectPin q (x i) b) (F : ∀ j < i, x j < q)
    (R₀ : q < r) (R₁ : r ≤ y n)
    (C : ∀ (G : Finset Ω), (∀ z ∈ G, z < y n) →
      ∃ f, Response n x y E E G f ∧ ∀ z ∈ G, f z ≤ x i) :
    E n (Function.update (Function.update x i q) n r) y := by
  have s : i < n := by omega
  classical
  have Q := reach_le P.reach
  have Y (j) (J : j < i) : x j < q := F _ J
  have Sh := update_inc e.shape.left Q Y
  refine unfold_E.mpr ⟨⟨?_,e.shape.right,?_⟩,?_⟩
  · intro j k J K
    rw [Function.update_of_ne (J.trans_le K).ne]
    rcases K.eq_or_lt with rfl|K
    · rw [Function.update_self]
      rcases (show j ≤ i by omega).eq_or_lt with rfl|H
      · rwa [Function.update_self]
      rw [Function.update_of_ne H.ne]
      exact (F _ H).trans R₀
    rw [Function.update_of_ne K.ne]
    exact Sh _ _ J K.le
  · intro j J
    rcases J.eq_or_lt with rfl|J
    · rwa [Function.update_self]
    rw [Function.update_of_ne J.ne]
    by_cases I : j = i
    · subst j; rw [Function.update_self]; exact Q.trans (e.shape.le _ s.le)
    rw [Function.update_of_ne I]
    exact e.shape.le _ J.le
  intro S SL
  let G := insert (y i) S
  have LG (z) (m : z ∈ G) : z < y n := (Finset.mem_insert.mp m).elim
    (fun t => t.trans_lt (e.shape.right _ _ s le_rfl)) (SL _)
  obtain ⟨f,E,El⟩ := C G LG
  have yG : y i ∈ G := Finset.mem_insert_self _ _
  have FP := E.pin _ s.le yG
  have Low (z) (m : z ∈ G) : f z < b := (El _ m).trans_lt A.lt
  let H := G.image f
  obtain ⟨g,D⟩ := JointPins.E.respond P H (by
    intro j J
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp J
    exact Low _ m)
  have I {z} (m : z ∈ S) : z ∈ G := Finset.mem_insert_of_mem m
  have HI {z} (m : z ∈ G) : f z ∈ H := Finset.mem_image_of_mem _ m
  have A' : x i ∈ H := FP ▸ HI yG
  have YQ : g (x i) = q := D.pin 0 (by decide) A'
  have GQ {z} (m : z ∈ G) : g (f z) ≤ q :=
    ((El _ m).eq_or_lt.elim (fun J => (congrArg g J).le)
      (fun J => (D.mono _ (HI m) _ A' J).le)).trans_eq YQ
  refine ⟨g ∘ f,fun j m k K J => D.mono _ (HI (I m)) _ (HI (I K))
    (E.mono _ (I m) _ (I K) J),?_,?_,?_,?_⟩
  · intro z m L
    rw [Function.update_of_ne (Nat.zero_lt_of_lt s).ne] at L
    have X0 : Function.update x i q 0 ≤ x 0 := by
      by_cases H : 0 = i
      · subst i; rwa [Function.update_self]
      rw [Function.update_of_ne H]
    have Z : z < q := by
      by_cases H : 0 = i
      · subst i; rwa [Function.update_self] at L
      exact (L.trans_eq (Function.update_of_ne H _ _)).trans (F 0 (Nat.pos_of_ne_zero (Ne.symm H)))
    have E' := E.fix _ (I m) (L.trans_le X0)
    exact (congrArg g E').trans (D.fix _ (E' ▸ HI (I m)) Z)
  · intro j J m
    have J' : j < n := J.lt_of_ne (fun H => (SL _ m).ne (congrArg y H))
    rw [Function.update_of_ne J'.ne]
    rcases (show j ≤ i by omega).lt_or_eq with L|rfl
    · have H := E.pin _ J (I m)
      exact (congrArg g H).trans ((D.fix _ (H ▸ HI (I m)) (F _ L)).trans
        (Function.update_of_ne L.ne _ _).symm)
    · rw [Function.update_self]
      exact (congrArg g (E.pin _ s.le (I m))).trans YQ
  · intro z m
    rw [Function.update_self]
    exact (GQ (I m)).trans_lt R₀
  · intro j l r e On
    exact D.keep _ _ _ (E.keep _ _ _ e (fun k K => ⟨I (On _ K).1,I (On _ K).2⟩))
      (fun k K => ⟨HI (I (On _ K).1),HI (I (On _ K).2)⟩)


/-- A genuine incoming pin is enough to lower the sole final proper
use of the hinge under the displayed reach comparison. In this
adjacent setting that comparison forces the left roof to be b. -/
theorem substitute_last_input_in_reach {r : Ω}
    (e : E n x y) (Last : i + 1 = n) (A : x i ⋖ b)
    (P : DirectPin q (x i) b) (F : ∀ j < i, x j < q)
    (R : Reach b (x n)) (R₀ : q < r) (R₁ : r ≤ y n) :
    E n (Function.update (Function.update x i q) n r) y := by
  have s : i < n := by omega
  have N : 0 < n := by omega

  have Move : At n x x b (x n) := by
    classical
    let S := (Finset.range n).image x
    have Low (j) (J : j < n) : x j < b := by
      rcases (show j ≤ i by omega).eq_or_lt with rfl|J
      · exact A.lt
      exact (e.shape.left _ _ J s.le).trans A.lt
    have SL (p) (m : p ∈ S) : p < b := by
      obtain ⟨j,J,rfl⟩ := Finset.mem_image.mp m
      exact Low _ (Finset.mem_range.mp J)
    have Mb (j) (J : j < n) : x j ∈ S ∧ x j ∈ S :=
      ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr J),Finset.mem_image_of_mem _ (Finset.mem_range.mpr J)⟩
    have B : At n x x b b := by
      apply E.refl
      intro j l J L
      rcases L.eq_or_lt with rfl|L
      · rw [Function.update_self,Function.update_of_ne J.ne]
        exact Low _ J
      rw [Function.update_of_ne (J.trans L).ne,Function.update_of_ne L.ne]
      exact e.shape.left _ _ J L.le
    exact (interval_type R SL le_rfl (reach_le R) le_rfl n x x N Mb).mpr B
  have E' := Move.comp (At.source e)
  have W : E n (Function.update x n b) y := by
    simpa only [At,Function.update_eq_self] using E'
  have X : Function.update x n b i = x i := Function.update_of_ne s.ne _ _
  have P' : DirectPin q (Function.update x n b i) b := X.symm ▸ P
  have Result := substitute_capped_last_input W Last (X.symm ▸ A) P'
    (fun j J => by rw [Function.update_of_ne (J.trans s).ne]; exact F _ J) R₀ R₁
    (fun G L => (W.respond G L).elim (fun f T =>
      ⟨f,T,fun z m => by
        have B := T.bound _ m
        rw [Function.update_self] at B
        exact (A.le_of_lt B).trans_eq X.symm⟩))
  exact Result.congr (fun j J => by
    rcases J.eq_or_lt with rfl|J
    · simp only [Function.update_self]
    rw [Function.update_of_ne J.ne,Function.update_of_ne J.ne]
    by_cases E : j = i
    · simp [E]
    rw [Function.update_of_ne E,Function.update_of_ne E,Function.update_of_ne J.ne]) (fun _ _ => rfl)

/-- A genuine incoming pin is enough to lower the sole final proper
use of the hinge through the interval of a parameter age, including when the
adjacent setting that comparison forces the left roof to be b. -/
theorem substitute_last_input_in_age {r : Ω}
    (e : E n x y) (Last : i + 1 = n) (A : x i ⋖ b)
    (P : DirectPin q (x i) b) (F : ∀ j < i, x j < q)
    (R : Age (x i) b (x n)) (R₀ : q < r) (R₁ : r ≤ y n) :
    E n (Function.update (Function.update x i q) n r) y := by
  have s : i < n := by omega
  have N : 0 < n := by omega

  have Pref : Prefix n x (x i) := ⟨fun _ _ J L => e.shape.left _ _ J L.le,
    fun j J => by
      rcases (show j ≤ i by omega).eq_or_lt with rfl|J'
      · rfl
      exact (e.shape.left _ _ J' s.le).le⟩
  have Move := R.fixed N Pref
  have E' := Move.comp (At.source e)
  have W : E n (Function.update x n b) y := by
    simpa only [At,Function.update_eq_self] using E'
  have X : Function.update x n b i = x i := Function.update_of_ne s.ne _ _
  have P' : DirectPin q (Function.update x n b i) b := X.symm ▸ P
  have Result := substitute_capped_last_input W Last (X.symm ▸ A) P'
    (fun j J => by rw [Function.update_of_ne (J.trans s).ne]; exact F _ J) R₀ R₁
    (fun G L => (W.respond G L).elim (fun f T =>
      ⟨f,T,fun z m => by
        have B := T.bound _ m
        rw [Function.update_self] at B
        exact (A.le_of_lt B).trans_eq X.symm⟩))
  exact Result.congr (fun j J => by
    rcases J.eq_or_lt with rfl|J
    · simp only [Function.update_self]
    rw [Function.update_of_ne J.ne,Function.update_of_ne J.ne]
    by_cases E : j = i
    · simp [E]
    rw [Function.update_of_ne E,Function.update_of_ne E,Function.update_of_ne J.ne]) (fun _ _ => rfl)


/-- When the right output is adjacent to the right roof, all
responses are capped by the final input after requesting that
one output. No reach or age comparison of the two roofs is needed. -/
theorem substitute_last_input_at_right_step {r : Ω}
    (e : E n x y) (Last : i + 1 = n) (T : y i ⋖ y n)
    (A : x i ⋖ b) (P : DirectPin q (x i) b) (F : ∀ j < i, x j < q)
    (Q : q < r) (R : r ≤ y n) :
    E n (Function.update (Function.update x i q) n r) y := by
  classical
  apply substitute_capped_last_input e Last A P F Q R
  intro G Low
  let G' := insert (y i) G
  have S : G ⊆ G' := Finset.subset_insert _ _
  have yG : y i ∈ G' := Finset.mem_insert_self _ _
  obtain ⟨f,B⟩ := e.respond G' (by
    intro z m
    exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt T.lt) (Low _))
  have H := B.pin _ (show i ≤ n by omega) yG
  refine ⟨f,⟨fun _ m _ k => B.mono _ (S m) _ (S k),fun _ m => B.fix _ (S m),
    fun j L m => B.pin j L (S m),fun _ m => B.bound _ (S m),?_⟩,?_⟩
  · intro n x y E On
    exact B.keep _ _ _ E (fun j L => ⟨S (On _ L).1,S (On _ L).2⟩)
  · intro z m
    exact ((T.le_of_lt (Low _ m)).eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (B.mono _ (S m) _ yG E).le)).trans_eq H

#print axioms substitute_last_input_at_right_step
#print axioms substitute_last_input_in_age
#print axioms substitute_last_input_down_pin
#print axioms substitute_capped_last_input
#print axioms substitute_last_input_in_reach
end LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalSubstitution
