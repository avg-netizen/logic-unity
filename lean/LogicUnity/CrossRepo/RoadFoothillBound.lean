import LogicUnity.CrossRepo.RoadFoothillLadder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finitely many relations and closure under minimum: a bound for the number of steps

A foothill (lane E, 26 December 2026), on top of `RoadFoothillLadder`; nothing on the systems E and I.

The ladder of a system: `T 0` is the least point, `T (n+1)` the least point below which every tuple has a copy that fixes
its points below `T n` (so `T 1` is the first stage). `bound`: for given finitely many relations with given arities there is
one number `N` such that, in every linear order with such relations in which the pointwise minimum of two copies of a tuple
is a copy, some `T (n+1)` with `n ≤ N` is the stage with parameters. `ladder_ends`: it is then the least such stage.

Without closure under minimum there is no finite number of steps already for one colour and one binary relation
(`Tower.main`). The number `N` comes from Ramsey's theorem for pairs and is not meant to be good.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

variable {M : Type*} [LinearOrder M] {L : Sys M} {A B : Type}

/-- The picture of a tuple, as one object. -/
def Pic (L : Sys M) (A : Type) := (A → A → Prop) × (∀ i, (Fin (L.ar i) → A) → Prop)

def pic (L : Sys M) (z : A → M) : Pic L A := (fun a b => z a < z b, fun i v => L.rel i (z ∘ v))

theorem same_pic {z w : A → M} : Same L z w ↔ pic L z = pic L w := by
  constructor
  · intro h
    exact Prod.ext (funext fun a => funext fun b => propext (h.1 a b)) (funext fun i => funext fun v => propext (h.2 i v))
  · intro h
    exact ⟨fun a b => iff_of_eq (congrFun (congrFun (congrArg Prod.fst h) a) b),
      fun i v => iff_of_eq (congrFun (congrFun (congrArg Prod.snd h) i) v)⟩

instance [Finite A] [Finite L.I] : Finite (Pic L A) := by unfold Pic; infer_instance

/-- A tuple of points that are parameters or lie at or above the stage has a copy that fixes the first and moves the others
above any given `t`. -/
theorem Next.move {τ σ t : M} (h : Next L τ σ) (ht : t < σ) [Finite A] (z : A → M) :
    ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ (∀ a, z a < τ → w a = z a) ∧ ∀ a, σ ≤ z a → t < w a := by
  obtain ⟨B, _, p, pS, hp⟩ := h.reach ht
  obtain ⟨w, h1, h2, h3⟩ := h.1 (B ⊕ A) (Sum.elim p z)
  obtain ⟨b, hb⟩ := hp (w ∘ Sum.inl) (h1.comp Sum.inl) fun b hb => h3 (.inl b) hb
  exact ⟨w ∘ Sum.inr, h1.comp Sum.inr, fun a => h2 _, fun a ha => h3 (.inr a) ha,
    fun a ha => hb.trans_lt ((h1.1 (.inl b) (.inr a)).1 ((pS b).trans_le ha))⟩

/-- `x` is represented by parameters: a tuple `u` below `τ` sees far points below and above `σ` as `x` does. -/
def Rep (L : Sys M) (r : ℕ) (τ σ : M) (x : Fin r → M) : Prop :=
  ∃ u : Fin r → M, (∀ j, u j < τ) ∧ ∃ t < σ, ∀ y : Fin r → M, (∀ j, t ≤ y j) → pic L (Sum.elim u y) = pic L (Sum.elim x y)

/-- If all tuples below `σ` are represented, `σ` is the stage with parameters. -/
theorem par_of_rep {r : ℕ} (hr : ∀ i, L.ar i ≤ r) {τ σ : M} (h : Next L τ σ)
    (H : ∀ x : Fin r → M, (∀ j, x j < σ) → Rep L r τ σ x) : Par L σ := by
  have key : ∀ (A B : Type) [Finite A] [Finite B] [Nonempty A] [Nonempty B] (x : A → M) (y : B → M), (∀ a, x a < σ) →
      (∀ b, σ ≤ y b) → ∃ y' : B → M, (∀ b, y' b < σ) ∧ Same L (Sum.elim x y) (Sum.elim x y') := by
    intro A B _ _ _ _ x y hx hy
    choose u hu t tS ht using fun α : Fin r → A => H (x ∘ α) fun j => hx _
    obtain ⟨T, TS, hT⟩ := h.above (Sum.elim x t) (by rintro (a | α); exacts [hx a, tS α])
    obtain ⟨w, h1, h2, h3, h4⟩ := h.move TS (Sum.elim (fun p : (Fin r → A) × Fin r => u p.1 p.2) y)
    have xT : ∀ a, x a < T := fun a => hT (.inl a)
    have Ty : ∀ b, T < y b := fun b => TS.trans_le (hy b)
    have Ty' : ∀ b, T < w (.inr b) := fun b => h4 (.inr b) (hy b)
    refine ⟨fun b => w (.inr b), fun b => h2 _, ⟨?_, fun i v => ?_⟩⟩
    · rintro (a | a) (b | b)
      · exact Iff.rfl
      · exact iff_of_true ((xT a).trans (Ty b)) ((xT a).trans (Ty' b))
      · exact iff_of_false (not_lt.2 ((xT b).trans (Ty a)).le) (not_lt.2 ((xT b).trans (Ty' a)).le)
      · exact h1.1 (.inr a) (.inr b)
    · -- split the places of `v` into those below and those above
      obtain ⟨a₀⟩ := ‹Nonempty A›
      obtain ⟨b₀⟩ := ‹Nonempty B›
      let α : Fin r → A := fun j => if hj : (j : ℕ) < L.ar i then (v ⟨j, hj⟩).elim id fun _ => a₀ else a₀
      let β : Fin r → B := fun j => if hj : (j : ℕ) < L.ar i then (v ⟨j, hj⟩).elim (fun _ => b₀) id else b₀
      let v' : Fin (L.ar i) → Fin r ⊕ Fin r := fun j => (v j).elim (fun _ => .inl (Fin.castLE (hr i) j)) fun _ => .inr (Fin.castLE (hr i) j)
      have e : ∀ q : B → M, Sum.elim x q ∘ v = Sum.elim (x ∘ α) (q ∘ β) ∘ v' := fun q => by
        funext j
        rcases hv : v j with a | b <;> simp [v', α, β, hv]
      have c : ∀ q : B → M, (∀ b, T < q b) → (L.rel i (Sum.elim (u α) (q ∘ β) ∘ v') ↔ L.rel i (Sum.elim (x ∘ α) (q ∘ β) ∘ v')) :=
        fun q hq => (same_pic.2 (ht α (q ∘ β) fun j => ((hT (.inr α)).trans (hq _)).le)).2 i v'
      rw [e, e, ← c y Ty, ← c _ Ty']
      have k := h1.comp (Sum.map (fun j => (α, j)) β : Fin r ⊕ Fin r → _)
      have e1 : Sum.elim (fun p : (Fin r → A) × Fin r => u p.1 p.2) y ∘ Sum.map (fun j => (α, j)) β = Sum.elim (u α) (y ∘ β) := by
        funext s; rcases s with s | s <;> rfl
      have e2 : w ∘ Sum.map (fun j => (α, j)) β = Sum.elim (u α) ((fun b => w (.inr b)) ∘ β) := by
        funext s; rcases s with s | s
        · exact h3 (.inl (α, s)) (hu α s)
        · rfl
      rw [e1, e2] at k
      exact k.2 i v'
  refine par_of_split fun A B _ _ x y hx hy => ?_
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨y, fun b => hB.elim b, .refl _⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · obtain ⟨t, tS, -⟩ := h.above (fun a : A => x a) hx
    obtain ⟨y', h1, h2⟩ := key Unit B (fun _ => t) y (fun _ => tS) hy
    have k := h2.comp (Sum.map (fun a => hA.elim a) id : A ⊕ B → Unit ⊕ B)
    have e : ∀ q : B → M, Sum.elim (fun _ : Unit => t) q ∘ (Sum.map (fun a => hA.elim a) id : A ⊕ B → Unit ⊕ B) = Sum.elim x q := by
      intro q; funext s; rcases s with s | s
      · exact hA.elim s
      · rfl
    rw [e, e] at k
    exact ⟨y', h1, k⟩
  · exact key A B x y hx hy

/-! ### Ramsey for pairs, as far as needed -/

theorem two_colours (s t : ℕ) : ∃ N, ∀ (P : ℕ → ℕ → Prop) (H : Finset ℕ), N ≤ H.card →
    (∃ A ⊆ H, s ≤ A.card ∧ ∀ m ∈ A, ∀ n ∈ A, m < n → P m n) ∨ ∃ A ⊆ H, t ≤ A.card ∧ ∀ m ∈ A, ∀ n ∈ A, m < n → ¬ P m n := by
  classical
  induction s generalizing t with
  | zero => exact ⟨0, fun P H _ => .inl ⟨∅, by simp, by simp, by simp⟩⟩
  | succ s ihs =>
    induction t with
    | zero => exact ⟨0, fun P H _ => .inr ⟨∅, by simp, by simp, by simp⟩⟩
    | succ t iht =>
      obtain ⟨N₁, h₁⟩ := ihs (t + 1)
      obtain ⟨N₂, h₂⟩ := iht
      refine ⟨N₁ + N₂ + 1, fun P H hH => ?_⟩
      have hne : H.Nonempty := Finset.card_pos.1 (by omega)
      set m := H.min' hne with hm
      have mH : m ∈ H := H.min'_mem hne
      have lt : ∀ n ∈ H.erase m, m < n := fun n hn =>
        lt_of_le_of_ne (H.min'_le n (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn).symm
      have c : ((H.erase m).filter (P m)).card + ((H.erase m).filter fun n => ¬ P m n).card = (H.erase m).card := by
        convert Finset.card_filter_add_card_filter_not (s := H.erase m) (fun n => P m n)
      rw [Finset.card_erase_of_mem mH] at c
      have sub : ∀ (Q : ℕ → Prop) [DecidablePred Q], (H.erase m).filter Q ⊆ H := fun Q _ =>
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have ins : ∀ (Q : ℕ → ℕ → Prop) (A : Finset ℕ), (∀ a ∈ A, a ∈ H.erase m ∧ Q m a) → (∀ a ∈ A, ∀ b ∈ A, a < b → Q a b) →
          insert m A ⊆ H ∧ (insert m A).card = A.card + 1 ∧ ∀ a ∈ insert m A, ∀ b ∈ insert m A, a < b → Q a b := by
        intro Q A hA hQ
        have hA' : ∀ a ∈ A, m < a ∧ Q m a := fun a ha => ⟨lt a (hA a ha).1, (hA a ha).2⟩
        refine ⟨Finset.insert_subset mH fun a ha => Finset.mem_of_mem_erase (hA a ha).1, Finset.card_insert_of_notMem fun h => (hA' m h).1.false, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd hab (lt_irrefl _)
        · exact (hA' b hb).2
        · exact absurd hab (hA' a ha).1.not_gt
        · exact hQ a ha b hb hab
      rcases (by omega : N₁ ≤ ((H.erase m).filter (P m)).card ∨ N₂ ≤ ((H.erase m).filter fun n => ¬ P m n).card) with h | h
      · rcases h₁ P _ h with ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩
        · obtain ⟨k1, k2, k3⟩ := ins P A (fun a ha => Finset.mem_filter.1 (h1 ha)) h3
          exact .inl ⟨_, k1, by omega, k3⟩
        · exact .inr ⟨A, h1.trans (sub _), h2, h3⟩
      · rcases h₂ P _ h with ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩
        · exact .inl ⟨A, h1.trans (sub _), h2, h3⟩
        · obtain ⟨k1, k2, k3⟩ := ins (fun a b => ¬ P a b) A (fun a ha => Finset.mem_filter.1 (h1 ha)) h3
          exact .inr ⟨_, k1, by omega, k3⟩

theorem homogeneous (r K : ℕ) : ∃ N, ∀ (P : Fin r → ℕ → ℕ → Prop) (H : Finset ℕ), N ≤ H.card →
    ∃ A ⊆ H, K ≤ A.card ∧ ∀ j, (∀ m ∈ A, ∀ n ∈ A, m < n → P j m n) ∨ ∀ m ∈ A, ∀ n ∈ A, m < n → ¬ P j m n := by
  induction r generalizing K with
  | zero => exact ⟨K, fun P H h => ⟨H, subset_rfl, h, fun j => j.elim0⟩⟩
  | succ r ih =>
    obtain ⟨N₂, h₂⟩ := two_colours K K
    obtain ⟨N₁, h₁⟩ := ih N₂
    refine ⟨N₁, fun P H hH => ?_⟩
    obtain ⟨A, a1, a2, a3⟩ := h₁ (fun j => P j.succ) H hH
    have a4 : ∀ B ⊆ A, ∀ j : Fin r, (∀ m ∈ B, ∀ n ∈ B, m < n → P j.succ m n) ∨ ∀ m ∈ B, ∀ n ∈ B, m < n → ¬ P j.succ m n :=
      fun B hB j => (a3 j).imp (fun h m hm n hn => h m (hB hm) n (hB hn)) fun h m hm n hn => h m (hB hm) n (hB hn)
    rcases h₂ (P 0) A a2 with ⟨B, b1, b2, b3⟩ | ⟨B, b1, b2, b3⟩
    · exact ⟨B, b1.trans a1, b2, Fin.cases (.inl b3) (a4 B b1)⟩
    · exact ⟨B, b1.trans a1, b2, Fin.cases (.inr b3) (a4 B b1)⟩

/-! ### The bound -/

/-- The pictures which `x` shows with points beyond every `s < t`. -/
def Far (L : Sys M) {r : ℕ} (x : Fin r → M) (t : M) : Set (Pic L (Fin r ⊕ Fin r)) :=
  {v | ∀ s < t, ∃ y : Fin r → M, (∀ j, s ≤ y j) ∧ pic L (Sum.elim x y) = v}

/-- Going down with `y` while a tuple below `τ` and a bound `s < τ` stay. -/
theorem Next.down {τ σ : M} (h : Next L τ σ) {r : ℕ} {C : Type} [Finite C] (x : C → M) (hx : ∀ j, x j < τ) (y : Fin r → M) :
    ∃ w : Fin r → M, (∀ j, w j < σ) ∧ Same L (Sum.elim x y) (Sum.elim x w) := by
  obtain ⟨w, h1, h2, h3⟩ := h.1 (C ⊕ Fin r) (Sum.elim x y)
  refine ⟨fun j => w (.inr j), fun j => h2 _, ?_⟩
  have : Sum.elim x (fun j => w (.inr j)) = w := by
    funext a; rcases a with a | a
    · exact (h3 (.inl a) (hx a)).symm
    · rfl
  rwa [this]

theorem inf_elim {r : ℕ} (x x' y y' : Fin r → M) (h : ∀ j, y j ≤ y' j) :
    (Sum.elim x y ⊓ Sum.elim x' y') = Sum.elim (x ⊓ x') y := by
  funext a; rcases a with a | a
  · rfl
  · exact inf_eq_left.2 (h a)

/-- Pictures that both tuples show far out are shown by the minimum. -/
theorem far_inf (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)) {r : ℕ} {τ σ ρ ρ₀ : M}
    (h : Next L τ σ) (h' : Next L ρ₀ ρ) (hσ : σ ≤ ρ) {x x' : Fin r → M} (hx : ∀ j, x j < τ) {v : Pic L (Fin r ⊕ Fin r)}
    (hv : v ∈ Far L x τ) (hv' : v ∈ Far L x' ρ) : v ∈ Far L (x ⊓ x') τ := by
  intro s hs
  obtain ⟨y, h1, h2⟩ := hv s hs
  obtain ⟨w, w1, w2⟩ := h.down (Sum.elim x fun _ : Unit => s) (by rintro (j | j); exacts [hx j, hs]) y
  have w3 := same_pic.1 (w2.comp (Sum.map Sum.inl id : Fin r ⊕ Fin r → _))
  have e : ∀ q : Fin r → M, Sum.elim (Sum.elim x fun _ : Unit => s) q ∘ (Sum.map Sum.inl id : Fin r ⊕ Fin r → _) = Sum.elim x q := by
    intro q; funext a; rcases a with a | a <;> rfl
  rw [e, e, h2] at w3
  obtain ⟨s', s1, s2⟩ := h'.above w fun j => (w1 j).trans_le hσ
  obtain ⟨y', y1, y2⟩ := hv' s' s1
  have k := hm _ _ _ (same_pic.2 (w3.symm.trans y2.symm))
  rw [inf_elim _ _ _ _ fun j => (s2 j).le.trans (y1 j)] at k
  exact ⟨w, fun j => not_lt.1 fun c => ((h1 j).not_gt) ((w2.1 (.inr j) (.inl (.inr ()))).2 c), (same_pic.1 k).symm.trans w3.symm⟩

/-- Four steps with the same far pictures, in which each place is either always a parameter or always high, are impossible. -/
theorem core [Finite L.I] (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)) {T : ℕ → M} (up : Monotone T)
    (hT : ∀ n, Next L (T n) (T (n + 1))) {r : ℕ} {X : ℕ → Fin r → M} (hX : ∀ n j, X n j < T (n + 1)) {a b c d : ℕ}
    (ab : a < b) (bc : b < c) (cd : c < d) (ltd : T d < T (d + 1)) (Wac : Far L (X a) (T (a + 1)) = Far L (X d) (T (d + 1)))
    (Wcd : Far L (X c) (T (c + 1)) = Far L (X d) (T (d + 1)))
    (hj : ∀ j, (X c j < T a ∧ X d j < T a) ∨ (T b ≤ X c j ∧ T b ≤ X d j)) : Rep L r (T d) (T (d + 1)) (X d) := by
  let Y := X c ⊓ X d
  let Z := X a ⊓ Y
  have Yc : ∀ j, Y j < T (c + 1) := fun j => inf_le_left.trans_lt (hX c j)
  have Za : ∀ j, Z j < T (a + 1) := fun j => inf_le_left.trans_lt (hX a j)
  have cd2 : T (c + 1 + 1) ≤ T (d + 1) := up (by omega)
  -- far pictures of the two minima
  have FY : Far L (X d) (T (d + 1)) ⊆ Far L Y (T (c + 1)) := fun v hv =>
    far_inf hm (hT (c + 1)) (hT d) cd2 (hX c) (Wcd ▸ hv) hv
  have FZ : Far L (X d) (T (d + 1)) ⊆ Far L Z (T (a + 1)) := fun v hv =>
    far_inf hm (hT (a + 1)) (hT c) (up (by omega)) (hX a) (Wac ▸ hv) (FY hv)
  obtain ⟨t, tS, tT, ht⟩ : ∃ t < T (d + 1), T d ≤ t ∧
      ∀ y : Fin r → M, (∀ j, t ≤ y j) → pic L (Sum.elim (X d) y) ∈ Far L (X d) (T (d + 1)) := by
    have : ∀ v : Pic L (Fin r ⊕ Fin r), ∃ t < T (d + 1), v ∉ Far L (X d) (T (d + 1)) →
        ∀ y : Fin r → M, (∀ j, t ≤ y j) → pic L (Sum.elim (X d) y) ≠ v := fun v => by
      by_cases hv : v ∈ Far L (X d) (T (d + 1))
      · exact ⟨_, ltd, fun h => absurd hv h⟩
      · have hv' := hv
        simp only [Far, Set.mem_setOf_eq, not_forall, not_exists, not_and] at hv'
        obtain ⟨t, h1, h2⟩ := hv'; exact ⟨t, h1, fun _ => h2⟩
    choose f fS hf using this
    obtain ⟨t, tS, ht⟩ := (hT d).above (fun o : Option (Pic L (Fin r ⊕ Fin r)) => o.elim (T d) f)
      (by rintro (_ | v); exacts [ltd, fS v])
    refine ⟨t, tS, (ht none).le, fun y hy => ?_⟩
    by_contra c
    exact hf _ c y (fun j => (ht (some _)).le.trans (hy j)) rfl
  refine ⟨Y, fun j => (Yc j).trans_le (up cd), t, tS, fun y hy => ?_⟩
  have yS : ∀ j, T (c + 1) ≤ y j := fun j => (up cd).trans (tT.trans (hy j))
  have m2 := ht y hy
  have m1 : pic L (Sum.elim Y y) ∈ Far L (X d) (T (d + 1)) := by
    have p : pic L (Sum.elim (X c) y) ∈ Far L (X d) (T (d + 1)) := Wcd ▸ fun s hs => ⟨y, fun j => hs.le.trans (yS j), rfl⟩
    obtain ⟨w, w1, w2⟩ := (hT (c + 1)).down (Sum.elim (X c) Y) (by rintro (j | j); exacts [hX c j, Yc j]) y
    have q1 := same_pic.1 (w2.comp (Sum.map Sum.inl id : Fin r ⊕ Fin r → _))
    have q2 := same_pic.1 (w2.comp (Sum.map Sum.inr id : Fin r ⊕ Fin r → _))
    have e1 : ∀ q : Fin r → M, Sum.elim (Sum.elim (X c) Y) q ∘ (Sum.map Sum.inl id : Fin r ⊕ Fin r → _) = Sum.elim (X c) q := by
      intro q; funext a; rcases a with a | a <;> rfl
    have e2 : ∀ q : Fin r → M, Sum.elim (Sum.elim (X c) Y) q ∘ (Sum.map Sum.inr id : Fin r ⊕ Fin r → _) = Sum.elim Y q := by
      intro q; funext a; rcases a with a | a <;> rfl
    rw [e1, e1] at q1
    rw [e2, e2] at q2
    obtain ⟨s, s1, s2⟩ := (hT d).above w fun j => (w1 j).trans_le cd2
    obtain ⟨y', y1, y2⟩ := p s s1
    have k := hm _ _ _ (same_pic.2 (q1.symm.trans y2.symm))
    rw [inf_elim _ _ _ _ fun j => (s2 j).le.trans (y1 j)] at k
    have : pic L (Sum.elim Y y) = pic L (Sum.elim (X c) y) := q2.trans ((same_pic.1 k).symm.trans q1.symm)
    rw [this]; exact p
  -- go down below `T (a+1)`
  obtain ⟨s, sS, hs⟩ := (hT a).above Z Za
  obtain ⟨w, h1, h2, h3, h4⟩ := (hT a).move sS (Sum.elim (Sum.elim Y (X d)) y)
  have ab' : T (a + 1) ≤ T b := up ab
  have low : ∀ j i, (Sum.elim (Sum.elim Y (X d)) y i < T a → Z j ≤ Sum.elim (Sum.elim Y (X d)) y i) →
      (Sum.elim (Sum.elim Y (X d)) y i < T a ∨ T b ≤ Sum.elim (Sum.elim Y (X d)) y i) → Z j ≤ w i := by
    intro j i g1 g2
    rcases g2 with g | g
    · rw [h3 i g]; exact g1 g
    · exact ((hs j).trans (h4 i (ab'.trans g))).le
  have see : ∀ x' : Fin r → M, Z ≤ x' → pic L (Sum.elim x' fun j => w (.inr j)) ∈ Far L (X d) (T (d + 1)) →
      pic L (Sum.elim Z fun j => w (.inr j)) = pic L (Sum.elim x' fun j => w (.inr j)) := by
    intro x' hx' hv
    obtain ⟨s', sS', hs'⟩ := (hT a).above (fun j => w (.inr j)) fun j => h2 _
    obtain ⟨y₁, hy₁, e⟩ := FZ hv s' sS'
    have k := hm _ _ _ (same_pic.2 e.symm)
    rw [inf_elim _ _ _ _ fun j => (hs' j).le.trans (hy₁ j), inf_eq_right.2 hx'] at k
    exact (same_pic.1 k).symm
  have k1 := same_pic.1 (h1.comp (Sum.map Sum.inl id : Fin r ⊕ Fin r → _))
  have k2 := same_pic.1 (h1.comp (Sum.map Sum.inr id : Fin r ⊕ Fin r → _))
  have e1 : ∀ q : (Fin r ⊕ Fin r) ⊕ Fin r → M, q ∘ (Sum.map Sum.inl id) = Sum.elim (fun j => q (.inl (.inl j))) fun j => q (.inr j) := by
    intro q; funext a; rcases a with a | a <;> rfl
  have e2 : ∀ q : (Fin r ⊕ Fin r) ⊕ Fin r → M, q ∘ (Sum.map Sum.inr id) = Sum.elim (fun j => q (.inl (.inr j))) fun j => q (.inr j) := by
    intro q; funext a; rcases a with a | a <;> rfl
  rw [e1, e1] at k1
  rw [e2, e2] at k2
  simp only [Sum.elim_inl, Sum.elim_inr] at k1 k2
  rw [show (Sum.elim (fun j => Y j) fun j => y j) = Sum.elim Y y from rfl] at k1
  rw [show (Sum.elim (fun j => X d j) fun j => y j) = Sum.elim (X d) y from rfl] at k2
  have z1 := see _ (fun j => low j (.inl (.inl j)) (fun _ => inf_le_right)
    ((hj j).imp (fun h => inf_le_left.trans_lt h.1) fun h => le_inf h.1 h.2)) (k1 ▸ m1)
  have z2 := see _ (fun j => low j (.inl (.inr j)) (fun _ => inf_le_right.trans inf_le_right)
    ((hj j).imp (fun h => h.2) fun h => h.2)) (k2 ▸ m2)
  rw [k1, k2, ← z1, ← z2]

theorem ladder_mono {T : ℕ → M} (h0 : ∀ x, T 0 ≤ x) (hT : ∀ n, Next L (T n) (T (n + 1))) : Monotone T :=
  monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact h0 _
    | succ n ih => exact (hT n).2 _ ((hT (n + 1)).1.anti ih)

/-- **A bound for the number of steps** that depends only on the relations and their arities, for systems in which the
minimum of two copies is a copy. No well-foundedness is used. -/
theorem bound (I : Type) [Finite I] (ar : I → ℕ) : ∃ N, ∀ (M : Type*) [LinearOrder M] (rel : ∀ i, (Fin (ar i) → M) → Prop),
    (∀ (A : Type) [Finite A] (z w : A → M), Same (⟨I, ar, rel⟩ : Sys M) z w → Same (⟨I, ar, rel⟩ : Sys M) z (z ⊓ w)) →
    ∀ T : ℕ → M, (∀ x, T 0 ≤ x) → (∀ n, Next (⟨I, ar, rel⟩ : Sys M) (T n) (T (n + 1))) →
      ∃ n ≤ N, Par (⟨I, ar, rel⟩ : Sys M) (T (n + 1)) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, ar i ≤ r := by
    have := Fintype.ofFinite I
    exact ⟨Finset.univ.sup ar, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  let C := Set (((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → Prop) × (∀ i, (Fin (ar i) → (Fin r ⊕ Fin r)) → Prop))
  have : Finite C := inferInstance
  have := Fintype.ofFinite C
  obtain ⟨K, hK⟩ := homogeneous r 4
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
  obtain ⟨A, hA, A4, hom⟩ := hK (fun j m n => X n j < T m) _ hv
  let e := A.orderEmbOfCardLe A4
  have eA : ∀ i, e i ∈ A := A.orderEmbOfCardLe_mem A4
  have eW : ∀ i, Far L (X (e i)) (T (e i + 1)) = v := fun i => (hF _).symm.trans (Finset.mem_filter.1 (hA (eA i))).2
  have eN : ∀ i, e i ≤ Fintype.card C * K := fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 (hA (eA i))).1)
  have lt : ∀ {i j : Fin 4}, i < j → e i < e j := fun h => e.strictMono h
  have l01 := lt (show (0 : Fin 4) < 1 by decide)
  have l12 := lt (show (1 : Fin 4) < 2 by decide)
  have l23 := lt (show (2 : Fin 4) < 3 by decide)
  refine hR (e 3) (eN 3) (core hm up hT hX l01 l12 l23 ?_ ((eW 0).trans (eW 3).symm) ((eW 2).trans (eW 3).symm) fun j => ?_)
  · refine (up (Nat.le_succ _)).lt_of_ne fun h => hc (e 3) (eN 3) ?_
    have := (hT (e 3)).1; rw [h] at this; exact this
  · rcases hom j with h | h
    · exact .inl ⟨h _ (eA 0) _ (eA 2) (l01.trans l12), h _ (eA 0) _ (eA 3) (l01.trans (l12.trans l23))⟩
    · exact .inr ⟨not_lt.1 (h _ (eA 1) _ (eA 2) l12), not_lt.1 (h _ (eA 1) _ (eA 3) (l12.trans l23))⟩

/-- The ladder of a system with finitely many relations that is closed under minimum ends, and it ends at the least stage
with parameters. -/
theorem ladder_ends [Finite L.I] (hm : ∀ (A : Type) [Finite A] (z w : A → M), Same L z w → Same L z (z ⊓ w)) (T : ℕ → M)
    (h0 : ∀ x, T 0 ≤ x) (hT : ∀ n, Next L (T n) (T (n + 1))) : ∃ n, Par L (T (n + 1)) ∧ ∀ ρ, Par L ρ → T (n + 1) ≤ ρ := by
  obtain ⟨N, h⟩ := bound L.I L.ar
  obtain ⟨n, -, hn⟩ := h M L.rel hm T h0 hT
  refine ⟨n, hn, fun ρ hρ => ?_⟩
  have : ∀ m, T m ≤ ρ := fun m => by
    induction m with
    | zero => exact h0 _
    | succ m ih => exact (hT m).2 _ (Step.anti (τ := ρ) hρ ih)
  exact this _

end LogicUnity.CrossRepo.RoadFoothillStage
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.bound
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.ladder_ends
