import LogicUnity.CrossRepo.RoadFoothillBound

/-!
# How much has to be tested for `S = K`

A foothill (lane E, 26 December 2026), on top of `RoadFoothillBound`; nothing on the systems E and I.

* `par_iff_small`: if copies are closed under medians, tuples with `2r+1` points decide whether the first stage is the stage
  with parameters; `r` bounds the arities. The number of relations plays no role.
* `par_iff_few`: if copies are closed under minimum and there are finitely many relations, a bounded number of parameters
  is enough, but the tuples may be of any size. That tuples of bounded size are not enough is shown in `RoadFoothillBlocks`.
* `bound_median`: closure under medians also bounds the number of steps from the first stage to the stage with parameters.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

variable {M : Type*} [LinearOrder M] {L : Sys M} {A B : Type}

/-- Copies are closed under pointwise minimum. -/
def MinClosed (L : Sys M) : Prop := ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)

/-- Copies are closed under pointwise medians. -/
def MedClosed (L : Sys M) : Prop := ∀ (A : Type) [Finite A] (z w v : A → M), Same L z w → Same L z v →
  Same L z fun a => med (w a) (v a) (z a)

theorem med_btw {a b c : M} (h : (a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a)) : med a b c = c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [med, h1, h2, h1.trans h2]
  · simp [med, h1, h2, h1.trans h2]

theorem med_mid {a b c : M} (h1 : c ≤ a) (h2 : a ≤ b) : med a b c = a := by
  simp [med, h1, h2, h1.trans h2]

theorem MedClosed.elim (hm : MedClosed L) {r : ℕ} {x x' x'' y y' y'' : Fin r → M} {v : Pic L (Fin r ⊕ Fin r)}
    (h : pic L (Sum.elim x y) = v) (h' : pic L (Sum.elim x' y') = v) (h'' : pic L (Sum.elim x'' y'') = v) :
    pic L (Sum.elim (fun j => med (x j) (x' j) (x'' j)) fun j => med (y j) (y' j) (y'' j)) = v := by
  have := same_pic.1 (hm _ _ _ _ (same_pic.2 (h''.trans h.symm)) (same_pic.2 (h''.trans h'.symm)))
  rw [h''] at this
  rw [this]
  congr 1
  funext a; rcases a with a | a <;> rfl

/-- The picture of `x` below and `y` above is put together from the pictures of `r`-tuples. -/
theorem glue {r : ℕ} (hr : ∀ i, L.ar i ≤ r) [Nonempty A] [Nonempty B] {x : A → M} {y y' : B → M} (h1 : ∀ a b, x a < y b)
    (h2 : ∀ a b, x a < y' b) (h3 : Same L y y')
    (h : ∀ (α : Fin r → A) (β : Fin r → B), pic L (Sum.elim (x ∘ α) (y ∘ β)) = pic L (Sum.elim (x ∘ α) (y' ∘ β))) :
    Same L (Sum.elim x y) (Sum.elim x y') := by
  refine ⟨?_, fun i v => ?_⟩
  · rintro (a | a) (b | b)
    · exact Iff.rfl
    · exact iff_of_true (h1 a b) (h2 a b)
    · exact iff_of_false (h1 b a).not_gt (h2 b a).not_gt
    · exact h3.1 a b
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let α : Fin r → A := fun j => if hj : (j : ℕ) < L.ar i then (v ⟨j, hj⟩).elim id fun _ => a₀ else a₀
    let β : Fin r → B := fun j => if hj : (j : ℕ) < L.ar i then (v ⟨j, hj⟩).elim (fun _ => b₀) id else b₀
    let v' : Fin (L.ar i) → Fin r ⊕ Fin r := fun j => (v j).elim (fun _ => .inl (Fin.castLE (hr i) j)) fun _ => .inr (Fin.castLE (hr i) j)
    have e : ∀ q : B → M, Sum.elim x q ∘ v = Sum.elim (x ∘ α) (q ∘ β) ∘ v' := fun q => by
      funext j
      rcases hv : v j with a | b <;> simp [v', α, β, hv]
    rw [e, e]
    exact (same_pic.2 (h α β)).2 i v'

theorem below_max {S : M} (lim : ∀ s < S, ∃ s' < S, s < s') (ne : ∃ s, s < S) [Finite A] (f : A → M) (hf : ∀ a, f a < S) :
    ∃ t < S, ∀ a, f a < t := by
  obtain ⟨s, hs⟩ := ne
  obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option A => o.elim s f
  obtain ⟨t, h1, h2⟩ := lim (o.elim s f) (by rcases o with _ | a; exacts [hs, hf a])
  exact ⟨t, h1, fun a => (ho (some a)).trans_lt h2⟩

/-! ### Medians: tuples of bounded size decide -/

theorem FirstStage.far {S t : M} (hS : FirstStage L S) (ht : t < S) [Finite A] (z : A → M) :
    ∃ w, Same L z w ∧ (∀ a, w a < S) ∧ ∀ a, S ≤ z a → t ≤ w a := by
  obtain ⟨B, _, p, pS, hp⟩ := hS.reach ht
  obtain ⟨w, h1, h2⟩ := hS.1 (B ⊕ A) (Sum.elim p z)
  obtain ⟨b, hb⟩ := hp (w ∘ Sum.inl) (h1.comp Sum.inl)
  exact ⟨w ∘ Sum.inr, h1.comp Sum.inr, fun a => h2 _, fun a ha =>
    hb.trans ((h1.1 (.inl b) (.inr a)).1 ((pS b).trans_le ha)).le⟩

/-- **A test of bounded size.** If copies are closed under medians, the first stage is the stage with parameters iff tuples
with `2r+1` points have copies that fix their points below it, where `r` bounds the arities. -/
theorem par_iff_small (hm : MedClosed L) {r : ℕ} (hr : ∀ i, L.ar i ≤ r) {S : M} (hS : FirstStage L S) :
    Par L S ↔ ∀ z : Fin (r + 1 + r) → M, ∃ w, Same L z w ∧ (∀ a, w a < S) ∧ ∀ a, z a < S → w a = z a := by
  refine ⟨fun h z => h _ z, fun H => ?_⟩
  have small : ∀ (x : Fin r → M) (s : M) (y : Fin r → M), (∀ j, x j < S) → s < S → (∀ j, S ≤ y j) →
      ∃ y' : Fin r → M, (∀ j, s < y' j ∧ y' j < S) ∧ pic L (Sum.elim x y') = pic L (Sum.elim x y) := by
    intro x s y hx hs hy
    let e : Fin (r + 1 + r) ≃ (Fin r ⊕ Unit) ⊕ Fin r := Fintype.equivOfCardEq (by simp)
    obtain ⟨w, w1, w2, w3⟩ := H (Sum.elim (Sum.elim x fun _ => s) y ∘ e)
    have fx : ∀ a, Sum.elim (Sum.elim x fun _ => s) y a < S → w (e.symm a) = Sum.elim (Sum.elim x fun _ => s) y a := fun a ha => by
      have := w3 (e.symm a) (by simpa using ha); simpa using this
    have w1' := w1.comp e.symm
    rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at w1'
    refine ⟨fun j => w (e.symm (.inr j)), fun j => ⟨?_, w2 _⟩, ?_⟩
    · have := (w1'.1 (.inl (.inr ())) (.inr j)).1 (hs.trans_le (hy j))
      rwa [Function.comp_apply, fx (.inl (.inr ())) hs] at this
    · have k := same_pic.1 (w1'.comp (Sum.map Sum.inl id : Fin r ⊕ Fin r → _))
      have e1 : Sum.elim (Sum.elim x fun _ : Unit => s) y ∘ (Sum.map Sum.inl id : Fin r ⊕ Fin r → _) = Sum.elim x y := by
        funext a; rcases a with a | a <;> rfl
      have e2 : (w ∘ e.symm) ∘ (Sum.map Sum.inl id : Fin r ⊕ Fin r → _) = Sum.elim x fun j => w (e.symm (.inr j)) := by
        funext a; rcases a with a | a
        · exact fx (.inl (.inl a)) (hx a)
        · rfl
      rw [e1, e2] at k; exact k.symm
  refine par_of_split fun A B _ _ x y hx hy => ?_
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨y, fun b => hB.elim b, .refl _⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · obtain ⟨w, w1, w2⟩ := hS.1 (A ⊕ B) (Sum.elim x y)
    refine ⟨fun b => w (.inr b), fun b => w2 _, ?_⟩
    have : Sum.elim x (fun b => w (.inr b)) = w := by
      funext a; rcases a with a | a
      · exact hA.elim a
      · rfl
    rwa [this]
  have lim : ∀ s < S, ∃ s' < S, s < s' := fun s hs => hS.limit hs
  have ne : ∃ s, s < S := ⟨x hA.some, hx _⟩
  choose Y Y1 Y2 using fun (α : Fin r → A) (β : Fin r → B) => small (x ∘ α) (x hA.some) (y ∘ β) (fun _ => hx _) (hx _) fun _ => hy _
  obtain ⟨t, tS, ht⟩ := below_max lim ne (Sum.elim x fun p : ((Fin r → A) × (Fin r → B)) × Fin r => Y p.1.1 p.1.2 p.2)
    (by rintro (a | p); exacts [hx a, (Y1 _ _ _).2])
  obtain ⟨w, w1, w2, w3⟩ := hS.far tS (Sum.elim x y)
  refine ⟨fun b => w (.inr b), fun b => w2 _, glue hr (fun a b => (hx a).trans_le (hy b))
    (fun a b => (ht (.inl a)).trans_le (w3 (.inr b) (hy b))) (w1.comp Sum.inr) fun α β => ?_⟩
  obtain ⟨s, sS, hs⟩ := below_max lim ne (fun j => w (.inr (β j))) fun j => w2 _
  obtain ⟨y', y1, y2⟩ := small (x ∘ α) s (y ∘ β) (fun _ => hx _) sS fun _ => hy _
  have k := same_pic.1 (w1.comp (Sum.map α β))
  have e1 : Sum.elim x y ∘ Sum.map α β = Sum.elim (x ∘ α) (y ∘ β) := by funext a; rcases a with a | a <;> rfl
  have e2 : w ∘ Sum.map α β = Sum.elim (fun j => w (.inl (α j))) fun j => w (.inr (β j)) := by
    funext a; rcases a with a | a <;> rfl
  rw [e1, e2] at k
  have m := hm.elim (Y2 α β) y2 k.symm
  have e3 : (fun j => med ((x ∘ α) j) ((x ∘ α) j) (w (.inl (α j)))) = x ∘ α := funext fun j => med_two _ _
  have e4 : (fun j => med (Y α β j) (y' j) (w (.inr (β j)))) = (fun b => w (.inr b)) ∘ β := funext fun j =>
    med_btw (.inl ⟨((ht (.inr ((α, β), j))).trans_le (w3 (.inr (β j)) (hy _))).le, ((hs j).trans (y1 j).1).le⟩)
  rw [e3, e4] at m
  exact m.symm

/-! ### Minimum: a bounded number of parameters decides -/

/-- Each tuple has a copy below `σ` that fixes any `N` of its points below `σ`. -/
def Few (L : Sys M) (N : ℕ) (σ : M) : Prop := ∀ (Q A : Type) [Fintype Q] [Finite A], Fintype.card Q ≤ N → ∀ (q : Q → A) (z : A → M),
  (∀ i, z (q i) < σ) → ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ ∀ i, w (q i) = z (q i)

theorem Few.down {N : ℕ} {σ : M} (h : Few L N σ) {Q : Type} [Fintype Q] (hQ : Fintype.card Q ≤ N) [Finite B] (x : Q → M)
    (hx : ∀ i, x i < σ) (y : B → M) : ∃ y' : B → M, (∀ b, y' b < σ) ∧ Same L (Sum.elim x y) (Sum.elim x y') := by
  obtain ⟨w, h1, h2, h3⟩ := h Q (Q ⊕ B) hQ Sum.inl (Sum.elim x y) hx
  refine ⟨fun j => w (.inr j), fun j => h2 _, ?_⟩
  have : Sum.elim x (fun j => w (.inr j)) = w := by
    funext a; rcases a with a | a
    · exact (h3 a).symm
    · rfl
  rwa [this]

/-- Far points show only pictures that are shown again and again. -/
theorem far_ev [Finite L.I] {σ : M} (lim : ∀ s < σ, ∃ s' < σ, s < s') (ne : ∃ s, s < σ) {r : ℕ} (x : Fin r → M) :
    ∃ t < σ, ∀ y : Fin r → M, (∀ j, t ≤ y j) → pic L (Sum.elim x y) ∈ Far L x σ := by
  have : ∀ v : Pic L (Fin r ⊕ Fin r), ∃ t < σ, v ∉ Far L x σ →
      ∀ y : Fin r → M, (∀ j, t ≤ y j) → pic L (Sum.elim x y) ≠ v := fun v => by
    by_cases hv : v ∈ Far L x σ
    · obtain ⟨s, hs⟩ := ne; exact ⟨s, hs, fun h => absurd hv h⟩
    · have hv' := hv
      simp only [Far, Set.mem_setOf_eq, not_forall, not_exists, not_and] at hv'
      obtain ⟨t, h1, h2⟩ := hv'; exact ⟨t, h1, fun _ => h2⟩
  choose f fS hf using this
  obtain ⟨t, tS, ht⟩ := below_max lim ne f fS
  refine ⟨t, tS, fun y hy => ?_⟩
  by_contra c
  exact hf _ c y (fun j => (ht _).le.trans (hy j)) rfl

/-- **A bounded number of parameters is enough** if copies are closed under minimum. The bound depends only on the relations
and their arities; `σ` may be any point. -/
theorem par_iff_few (I : Type) [Finite I] (ar : I → ℕ) : ∃ N, ∀ (M : Type*) [LinearOrder M] (rel : ∀ i, (Fin (ar i) → M) → Prop),
    MinClosed (⟨I, ar, rel⟩ : Sys M) → ∀ σ : M, Par (⟨I, ar, rel⟩ : Sys M) σ ↔ Few (⟨I, ar, rel⟩ : Sys M) N σ := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, ar i ≤ r := by
    have := Fintype.ofFinite I
    exact ⟨Finset.univ.sup ar, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  let C := Set (((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → Prop) × (∀ i, (Fin (ar i) → (Fin r ⊕ Fin r)) → Prop))
  have : Finite C := inferInstance
  have := Fintype.ofFinite C
  refine ⟨Fintype.card C * r + 1 + (r + r), fun M _ rel hm σ => ⟨fun h Q A _ _ _ q z hz => ?_, fun H => ?_⟩⟩
  · obtain ⟨w, h1, h2, h3⟩ := h A z; exact ⟨w, h1, h2, fun i => h3 _ (hz i)⟩
  set L : Sys M := ⟨I, ar, rel⟩ with hL
  haveI : Finite L.I := ‹Finite I›
  refine par_of_split fun A B _ _ x y hx hy => ?_
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨y, fun b => hB.elim b, .refl _⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · obtain ⟨y', h1, h2⟩ := H.down (Q := Empty) (by simp) (fun i => i.elim) (fun i => i.elim) y
    have k := h2.comp (Sum.map (fun a => hA.elim a) id : A ⊕ B → Empty ⊕ B)
    have e : ∀ q : B → M, Sum.elim (fun i : Empty => i.elim) q ∘ (Sum.map (fun a => hA.elim a) id : A ⊕ B → Empty ⊕ B) = Sum.elim x q := by
      intro q; funext s; rcases s with s | s
      · exact hA.elim s
      · rfl
    rw [e, e] at k
    exact ⟨y', h1, k⟩
  have lim : ∀ s < σ, ∃ s' < σ, s < s' := fun s hs => by
    obtain ⟨y', h1, h2⟩ := H.down (Q := Unit) (by simp; omega) (fun _ => s) (fun _ => hs) fun _ : Unit => y hB.some
    exact ⟨y' (), h1 _, (h2.1 (.inl ()) (.inr ())).1 (hs.trans_le (hy _))⟩
  have ne : ∃ s, s < σ := ⟨x hA.some, hx _⟩
  -- two tuples that show the same pictures again and again see all far points in the same way
  have half : ∀ (u u' y : Fin r → M), (∀ j, u j < σ) → pic L (Sum.elim u y) ∈ Far L u' σ →
      pic L (Sum.elim (u ⊓ u') y) = pic L (Sum.elim u y) := by
    intro u u' y hu hv
    obtain ⟨w, w1, w2⟩ := H.down (Q := Fin r ⊕ Fin r) (by simp) (Sum.elim u (u ⊓ u'))
      (by rintro (j | j); exacts [hu j, inf_le_left.trans_lt (hu j)]) y
    have q1 := same_pic.1 (w2.comp (Sum.map Sum.inl id : Fin r ⊕ Fin r → _))
    have q2 := same_pic.1 (w2.comp (Sum.map Sum.inr id : Fin r ⊕ Fin r → _))
    have e1 : ∀ q : Fin r → M, Sum.elim (Sum.elim u (u ⊓ u')) q ∘ (Sum.map Sum.inl id : Fin r ⊕ Fin r → _) = Sum.elim u q := by
      intro q; funext a; rcases a with a | a <;> rfl
    have e2 : ∀ q : Fin r → M, Sum.elim (Sum.elim u (u ⊓ u')) q ∘ (Sum.map Sum.inr id : Fin r ⊕ Fin r → _) = Sum.elim (u ⊓ u') q := by
      intro q; funext a; rcases a with a | a <;> rfl
    rw [e1, e1] at q1
    rw [e2, e2] at q2
    obtain ⟨s, s1, s2⟩ := below_max lim ne w w1
    obtain ⟨y', y1, y2⟩ := hv s s1
    have k := hm _ _ _ (same_pic.2 (q1.symm.trans y2.symm))
    rw [inf_elim _ _ _ _ fun j => (s2 j).le.trans (y1 j)] at k
    exact q2.trans ((same_pic.1 k).symm.trans q1.symm)
  choose f fS hf using fun α : Fin r → A => far_ev (L := L) lim ne (x ∘ α)
  obtain ⟨t, tS, ht⟩ := below_max lim ne (Sum.elim x f) (by rintro (a | α); exacts [hx a, fS α])
  have agree : ∀ α α' : Fin r → A, Far L (x ∘ α) σ = Far L (x ∘ α') σ → ∀ y : Fin r → M, (∀ j, t < y j) →
      pic L (Sum.elim (x ∘ α) y) = pic L (Sum.elim (x ∘ α') y) := by
    intro α α' e y hy
    have m1 := hf α y fun j => ((ht (.inr α)).trans (hy j)).le
    have m2 := hf α' y fun j => ((ht (.inr α')).trans (hy j)).le
    rw [e] at m1
    rw [← e] at m2
    have k := half (x ∘ α') (x ∘ α) y (fun j => hx _) m2
    rw [inf_comm] at k
    exact (half (x ∘ α) (x ∘ α') y (fun j => hx _) m1).symm.trans k
  obtain ⟨F, hF⟩ : ∃ F : (Fin r → A) → C, ∀ α, F α = Far L (x ∘ α) σ := ⟨fun α => Far L (x ∘ α) σ, fun _ => rfl⟩
  have : ∀ v : C, ∃ ρ : Fin r → A, (∃ α, F α = v) → F ρ = v := fun v => by
    by_cases h : ∃ α, F α = v
    · obtain ⟨α, hα⟩ := h; exact ⟨α, fun _ => hα⟩
    · exact ⟨fun _ => hA.some, fun h' => absurd h' h⟩
  choose ρ hρ using this
  obtain ⟨y', h1, h2⟩ := H.down (Q := Option (C × Fin r)) (by simp) (fun o => o.elim t fun p => x (ρ p.1 p.2))
    (by rintro (_ | p); exacts [tS, hx _]) y
  have ty : ∀ b, t < y b := fun b => tS.trans_le (hy b)
  have ty' : ∀ b, t < y' b := fun b => (h2.1 (.inl none) (.inr b)).1 (ty b)
  refine ⟨y', h1, glue hr (fun a b => (ht (.inl a)).trans (ty b)) (fun a b => (ht (.inl a)).trans (ty' b)) (h2.comp Sum.inr) fun α β => ?_⟩
  have e : Far L (x ∘ α) σ = Far L (x ∘ ρ (F α)) σ := by rw [← hF, ← hF]; exact (hρ _ ⟨α, rfl⟩).symm
  rw [agree _ _ e (y ∘ β) fun j => ty _, agree _ _ e (y' ∘ β) fun j => ty' _]
  have k := same_pic.1 (h2.comp (Sum.map (fun j => some (F α, j)) β : Fin r ⊕ Fin r → _))
  have e1 : ∀ q : B → M, Sum.elim (fun o : Option (C × Fin r) => o.elim t fun p => x (ρ p.1 p.2)) q ∘
      (Sum.map (fun j => some (F α, j)) β : Fin r ⊕ Fin r → _) = Sum.elim (x ∘ ρ (F α)) (q ∘ β) := by
    intro q; funext a; rcases a with a | a <;> rfl
  rw [e1, e1] at k
  exact k

/-! ### Medians: a bound for the number of steps -/

theorem core_median [Finite L.I] (hm : MedClosed L) {T : ℕ → M} (up : Monotone T) (hT : ∀ n, Next L (T n) (T (n + 1))) {r : ℕ}
    {X : ℕ → Fin r → M} (hX : ∀ n j, X n j < T (n + 1)) {a c d : ℕ} (ac : a < c) (cd : c < d) (lta : T a < T (a + 1))
    (ltc : T c < T (c + 1)) (ltd : T d < T (d + 1)) (Wac : Far L (X a) (T (a + 1)) = Far L (X c) (T (c + 1)))
    (Wdc : Far L (X d) (T (d + 1)) = Far L (X c) (T (c + 1)))
    (btw : ∀ j, (X a j ≤ X c j ∧ X c j ≤ X d j) ∨ (X d j ≤ X c j ∧ X c j ≤ X a j))
    (hd : ∀ j, X d j < T c ∨ T (c + 1) ≤ X d j) : Rep L r (T c) (T (c + 1)) (X c) := by
  have ac' : T (a + 1) ≤ T c := up ac
  have Xa : ∀ j, X a j < T c := fun j => (hX a j).trans_le ac'
  -- `X c` sees below `T (c+1)` what it sees again and again
  have low : ∀ v ∈ Far L (X c) (T (c + 1)), ∃ y : Fin r → M, (∀ j, y j < T (c + 1)) ∧ pic L (Sum.elim (X c) y) = v := by
    intro v hv
    obtain ⟨t0, t0S, ht0⟩ := (hT c).above (X c) (hX c)
    obtain ⟨y, -, hy⟩ := (Wac ▸ hv : v ∈ Far L (X a) (T (a + 1))) _ lta
    obtain ⟨y', y1, y2⟩ := (hT c).down (X a) Xa y
    obtain ⟨z, -, hz⟩ := (Wdc ▸ hv : v ∈ Far L (X d) (T (d + 1))) _ ltd
    obtain ⟨w, w1, w2, w3, w4⟩ := (hT c).move t0S (Sum.elim (X d) z)
    obtain ⟨s, s1, s2⟩ := (hT c).above (Sum.elim y' fun j => w (.inr j)) (by rintro (j | j); exacts [y1 j, w2 _])
    obtain ⟨yb, b1, b2⟩ := hv s s1
    have ew : Sum.elim (fun j => w (.inl j)) (fun j => w (.inr j)) = w := by funext i; rcases i with i | i <;> rfl
    have m := hm.elim ((same_pic.1 y2).symm.trans hy) (by rw [ew]; exact (same_pic.1 w1).symm.trans hz) b2
    refine ⟨fun j => med (y' j) (w (.inr j)) (yb j), fun j => med_lt (y1 j) (w2 (.inr j)), ?_⟩
    rw [← m]
    congr 2
    funext j
    refine (med_btw ?_).symm
    rcases hd j with h | h
    · rw [w3 (.inl j) h]; exact btw j
    · refine .inl ⟨?_, ((ht0 j).trans (w4 (.inl j) h)).le⟩
      rcases btw j with b | b
      · exact b.1
      · exact absurd (h.trans b.1) (hX c j).not_ge
  have : ∀ v, ∃ y : Fin r → M, (∀ j, y j < T (c + 1)) ∧ (v ∈ Far L (X c) (T (c + 1)) → pic L (Sum.elim (X c) y) = v) := fun v => by
    by_cases hv : v ∈ Far L (X c) (T (c + 1))
    · obtain ⟨y, h1, h2⟩ := low v hv; exact ⟨y, h1, fun _ => h2⟩
    · exact ⟨X c, hX c, fun h => absurd h hv⟩
  choose Y Y1 Y2 using this
  obtain ⟨t, tS, ht⟩ := (hT c).above (Sum.elim (fun _ : Unit => T c) fun p : Pic L (Fin r ⊕ Fin r) × Fin r => Y p.1 p.2)
    (by rintro (i | p); exacts [ltc, Y1 _ _])
  refine ⟨X a, Xa, t, tS, fun y hy => ?_⟩
  obtain ⟨w, w1, w2⟩ := (hT (c + 1)).down (Sum.elim (Sum.elim (X a) (X c)) fun _ : Unit => t)
    (by rintro ((j | j) | j); exacts [(Xa j).trans ltc, hX c j, tS]) y
  have q1 := same_pic.1 (w2.comp (Sum.map (Sum.inl ∘ Sum.inl) id : Fin r ⊕ Fin r → _))
  have q2 := same_pic.1 (w2.comp (Sum.map (Sum.inl ∘ Sum.inr) id : Fin r ⊕ Fin r → _))
  have e1 : ∀ q : Fin r → M, Sum.elim (Sum.elim (Sum.elim (X a) (X c)) fun _ : Unit => t) q ∘
      (Sum.map (Sum.inl ∘ Sum.inl) id : Fin r ⊕ Fin r → _) = Sum.elim (X a) q := by
    intro q; funext a; rcases a with a | a <;> rfl
  have e2 : ∀ q : Fin r → M, Sum.elim (Sum.elim (Sum.elim (X a) (X c)) fun _ : Unit => t) q ∘
      (Sum.map (Sum.inl ∘ Sum.inr) id : Fin r ⊕ Fin r → _) = Sum.elim (X c) q := by
    intro q; funext a; rcases a with a | a <;> rfl
  rw [e1, e1] at q1
  rw [e2, e2] at q2
  have tw : ∀ j, t ≤ w j := fun j => (w2.le (.inl (.inr ())) (.inr j)).1 (hy j)
  have mem : pic L (Sum.elim (X a) w) ∈ Far L (X c) (T (c + 1)) := Wac ▸ fun s hs =>
    ⟨w, fun j => hs.le.trans (ac'.trans ((ht (.inl ())).le.trans (tw j))), rfl⟩
  obtain ⟨s, s1, s2⟩ := (hT d).above w fun j => (w1 j).trans_le (up (by omega))
  obtain ⟨yb, b1, b2⟩ := (Wdc ▸ mem : _ ∈ Far L (X d) (T (d + 1))) s s1
  have m := hm.elim (rfl : pic L (Sum.elim (X a) w) = _) b2 (Y2 _ mem)
  rw [show (fun j => med (X a j) (X d j) (X c j)) = X c from funext fun j => med_btw (btw j),
    show (fun j => med (w j) (yb j) (Y (pic L (Sum.elim (X a) w)) j)) = w from
      funext fun j => med_mid ((ht (.inr (_, j))).le.trans (tw j)) ((s2 j).le.trans (b1 j))] at m
  rw [q1, q2, m]

/-- **Medians bound the number of steps**, by a number that depends only on the relations and their arities. -/
theorem bound_median (I : Type) [Finite I] (ar : I → ℕ) : ∃ N, ∀ (M : Type*) [LinearOrder M] (rel : ∀ i, (Fin (ar i) → M) → Prop),
    MedClosed (⟨I, ar, rel⟩ : Sys M) → ∀ T : ℕ → M, (∀ x, T 0 ≤ x) → (∀ n, Next (⟨I, ar, rel⟩ : Sys M) (T n) (T (n + 1))) →
      ∃ n ≤ N, Par (⟨I, ar, rel⟩ : Sys M) (T (n + 1)) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, ar i ≤ r := by
    have := Fintype.ofFinite I
    exact ⟨Finset.univ.sup ar, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  let C := Set (((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → Prop) × (∀ i, (Fin (ar i) → (Fin r ⊕ Fin r)) → Prop))
  have : Finite C := inferInstance
  have := Fintype.ofFinite C
  obtain ⟨K', hK'⟩ := homogeneous r 4
  obtain ⟨K, hK⟩ := homogeneous r K'
  refine ⟨Fintype.card C * K, fun M _ rel hm T h0 hT => ?_⟩
  set L : Sys M := ⟨I, ar, rel⟩ with hL
  haveI : Finite L.I := ‹Finite I›
  have up := ladder_mono h0 hT
  by_contra hc
  push Not at hc
  have : ∀ n, ∃ x : Fin r → M, (∀ j, x j < T (n + 1)) ∧ (n ≤ Fintype.card C * K → ¬ Rep L r (T n) (T (n + 1)) x) := fun n => by
    by_cases hn : n ≤ Fintype.card C * K
    · by_contra c
      push Not at c
      exact hc n hn (par_of_rep hr (hT n) fun x hx => (c x hx).2)
    · by_cases e : ∃ x : Fin r → M, ∀ j, x j < T (n + 1)
      · obtain ⟨x, hx⟩ := e; exact ⟨x, hx, fun h => absurd h hn⟩
      · exfalso
        refine hc 0 (Nat.zero_le _) (par_of_rep hr (hT 0) fun x hx => absurd ⟨x, fun j => (hx j).trans_le (up (by omega))⟩ e)
  choose X hX hR using this
  obtain ⟨F, hF⟩ : ∃ F : ℕ → C, ∀ n, F n = Far L (X n) (T (n + 1)) := ⟨fun n => Far L (X n) (T (n + 1)), fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : C, K ≤ ((Finset.range (Fintype.card C * K + 1)).filter fun n => F n = v).card := by
    by_contra c
    push Not at c
    have h1 := Finset.card_le_mul_card_image (f := F) (Finset.range (Fintype.card C * K + 1)) K fun v _ => (c v).le
    have h2 := Nat.mul_le_mul_left K (Finset.card_le_univ ((Finset.range (Fintype.card C * K + 1)).image F))
    rw [Finset.card_range] at h1
    rw [Nat.mul_comm K (Fintype.card C)] at h2
    omega
  obtain ⟨A', hA', A4', hom'⟩ := hK (fun j m n => X n j < T m) _ hv
  obtain ⟨A, hA, A4, hom⟩ := hK' (fun j m n => X m j ≤ X n j) _ A4'
  let e := A.orderEmbOfCardLe A4
  have eA : ∀ i, e i ∈ A := A.orderEmbOfCardLe_mem A4
  have eF := fun i => Finset.mem_filter.1 (hA' (hA (eA i)))
  have eW : ∀ i, Far L (X (e i)) (T (e i + 1)) = v := fun i => (hF _).symm.trans (eF i).2
  have eN : ∀ i, e i ≤ Fintype.card C * K := fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (eF i).1)
  have lt : ∀ {i j : Fin 4}, i < j → e i < e j := fun h => e.strictMono h
  have l01 := lt (show (0 : Fin 4) < 1 by decide)
  have l12 := lt (show (1 : Fin 4) < 2 by decide)
  have l23 := lt (show (2 : Fin 4) < 3 by decide)
  have ltT : ∀ i, T (e i) < T (e i + 1) := fun i => (up (Nat.le_succ _)).lt_of_ne fun h => hc (e i) (eN i) (by
    have := (hT (e i)).1; rw [h] at this; exact this)
  refine hR (e 1) (eN 1) (core_median hm up hT hX l01 (l12.trans l23) (ltT _) (ltT _) (ltT _) ((eW 0).trans (eW 1).symm)
    ((eW 3).trans (eW 1).symm) (fun j => ?_) fun j => ?_)
  · rcases hom j with h | h
    · exact .inl ⟨h _ (eA 0) _ (eA 1) l01, h _ (eA 1) _ (eA 3) (l12.trans l23)⟩
    · exact .inr ⟨(not_le.1 (h _ (eA 1) _ (eA 3) (l12.trans l23))).le, (not_le.1 (h _ (eA 0) _ (eA 1) l01)).le⟩
  · rcases hom' j with h | h
    · exact .inl (h _ (hA (eA 1)) _ (hA (eA 3)) (l12.trans l23))
    · exact .inr ((up l12).trans (not_lt.1 (h _ (hA (eA 2)) _ (hA (eA 3)) l23)))

end LogicUnity.CrossRepo.RoadFoothillStage
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_iff_small
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_iff_few
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.bound_median
