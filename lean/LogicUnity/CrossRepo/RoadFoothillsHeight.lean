import LogicUnity.CrossRepo.RoadFoothillsMinimal

/-!
# Copying only sets with short chains

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

The base is any relation `P`. `ResP P R`: `R` is the relation `≤₁` over it. `ResH H P R'`: `R'` is defined in the same way, but
only those finite sets are copied that have no `R'`-chain with `H + 1` points above the cut. The chains are those of `R'` itself,
and points below the cut are not counted.

* `transH`: `R'` is transitive.
* `agree`: `R` and `R'` are the same below `κ`, if `R` or `R'` has no chain with `H + 1` points below `κ`.
* `chain_below`: let `κ` be a point that resembles everything, and let there be such points beyond every point. For every `H` there
  is an `R'`-chain with `H + 1` points below `κ`. So below `κ` short copying differs from full copying, over every base.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsHeight
open RoadFoothillBase.Jump RoadFoothillsMinimal

variable {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R R' : M → M → Prop} {H : ℕ}

/-- The points `z a` contain a chain with `H + 1` points from `α` on. -/
def Long (H : ℕ) (R : M → M → Prop) (α : M) {A : Type*} (z : A → M) : Prop :=
  ∃ c : Fin (H + 1) → A, (∀ i, α ≤ z (c i)) ∧ ∀ i j, i < j → z (c i) < z (c j) ∧ R (z (c i)) (z (c j))

def ResH (H : ℕ) (P : M → M → M → Prop) (R : M → M → Prop) : Prop := ∀ α β, R α β ↔ α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M),
  ¬ Long H R α z → (∀ a, z a < β) → ∃ w, Cp P R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

theorem leH (h : ResH H P R) {α β : M} (k : R α β) : α ≤ β := ((h α β).1 k).1

theorem reflH (h : ResH H P R) (α : M) : R α α :=
  (h α α).2 ⟨le_rfl, fun _ _ z _ hz => ⟨z, ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, hz, fun _ _ => rfl⟩⟩

theorem midH (h : ResH H P R) {α β γ : M} (k : R α β) (h1 : α ≤ γ) (h2 : γ ≤ β) : R α γ :=
  (h α γ).2 ⟨h1, fun A _ z c hz => ((h α β).1 k).2 A z c fun a => (hz a).trans_le h2⟩

/-- Transitivity survives: a copy is exact on the whole set, so no two chains are joined. -/
theorem transH (h : ResH H P R) {α β γ : M} (h1 : R α β) (h2 : R β γ) : R α γ := by
  have ab := leH h h1
  refine (h α γ).2 ⟨ab.trans (leH h h2), fun A _ z hc hz => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := ((h β γ).1 h2).2 A z (fun ⟨c, c1, c2⟩ => hc ⟨c, fun i => ab.trans (c1 i), c2⟩) hz
  obtain ⟨u, u1, u2, u3⟩ := ((h α β).1 h1).2 A w (fun ⟨c, c1, c2⟩ => hc ⟨c, fun i => not_lt.1 fun l => by
    have := w3 _ (l.trans_le ab); rw [← this] at l; exact absurd (c1 i) (not_le.2 l),
    fun i j hij => ⟨(w1.1 _ _).2 (c2 i j hij).1, (w1.2.2 _ _).2 (c2 i j hij).2⟩⟩) w2
  refine ⟨u, ⟨fun a b => (w1.1 a b).trans (u1.1 a b), fun a b d => (w1.2.1 a b d).trans (u1.2.1 a b d),
    fun a b => (w1.2.2 a b).trans (u1.2.2 a b)⟩, u2, fun a ha => ?_⟩
  have e := w3 a (ha.trans_le ab)
  rw [u3 a (by rw [e]; exact ha), e]

/-- There is such a relation over every base. -/
theorem exists_resH [WellFoundedLT M] (H : ℕ) (P : M → M → M → Prop) : ∃ R, ResH H P R := by
  classical
  let F : ∀ β : M, (∀ γ, γ < β → M → Prop) → M → Prop := fun β ih α => α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M),
    ¬ Long H (fun x y => ∃ h : y < β, ih y h x) α z → (∀ a, z a < β) →
    ∃ w, Cp P (fun x y => ∃ h : y < β, ih y h x) z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a
  let G : M → M → Prop := (wellFounded_lt (α := M)).fix F
  have hG : ∀ β, G β = F β fun γ _ => G γ := fun β => WellFounded.fix_eq _ _ _
  refine ⟨fun α β => G β α, fun α β => ?_⟩
  show G β α ↔ _
  rw [hG]
  refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => ?_
  have key : ∀ {x y : M}, y < β → ((∃ h : y < β, G y x) ↔ G y x) := fun hy => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩
  constructor
  · intro H1 hc hz
    obtain ⟨w, w1, w2, w3⟩ := H1 (fun ⟨c, c1, c2⟩ => hc ⟨c, c1, fun i j hij => ⟨(c2 i j hij).1, (key (hz _)).1 (c2 i j hij).2⟩⟩) hz
    exact ⟨w, ⟨w1.1, w1.2.1, fun a b => (key (hz b)).symm.trans ((w1.2.2 a b).trans (key ((w2 b).trans_le l)))⟩, w2, w3⟩
  · intro H1 hc hz
    obtain ⟨w, w1, w2, w3⟩ := H1 (fun ⟨c, c1, c2⟩ => hc ⟨c, c1, fun i j hij => ⟨(c2 i j hij).1, (key (hz _)).2 (c2 i j hij).2⟩⟩) hz
    exact ⟨w, ⟨w1.1, w1.2.1, fun a b => (key (hz b)).trans ((w1.2.2 a b).trans (key ((w2 b).trans_le l)).symm)⟩, w2, w3⟩

/-- A chain with `n` points below `κ`. -/
def ChainBelow (R : M → M → Prop) (n : ℕ) (κ : M) : Prop := ∃ c : Fin n → M, (∀ i, c i < κ) ∧ ∀ i j, i < j → c i < c j ∧ R (c i) (c j)

/-- **Where all chains are short, short copying is full copying.** -/
theorem agree [WellFoundedLT M] (h : ResP P R) (h' : ResH H P R') {κ : M} (hκ : ¬ ChainBelow R (H + 1) κ ∨ ¬ ChainBelow R' (H + 1) κ) :
    ∀ β ≤ κ, ∀ α, R α β ↔ R' α β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    intro hβ α
    rw [h α β, h' α β]
    refine and_congr_right fun l => ?_
    have cp : ∀ {A : Type} {z w : A → M}, (∀ a, z a < β) → (∀ a, w a < α) → (Cp P R z w ↔ Cp P R' z w) := fun hz hw =>
      and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => by
        rw [ih _ (hz b) ((hz b).le.trans hβ), ih _ ((hw b).trans_le l) (((hw b).le.trans l).trans hβ)]
    have short : ∀ {A : Type} (z : A → M), (∀ a, z a < β) → ¬ Long H R' α z := fun z hz ⟨c, c1, c2⟩ => by
      rcases hκ with hκ | hκ
      · exact hκ ⟨fun i => z (c i), fun i => (hz _).trans_le hβ, fun i j hij => ⟨(c2 i j hij).1,
          (ih _ (hz _) ((hz _).le.trans hβ) _).2 (c2 i j hij).2⟩⟩
      · exact hκ ⟨fun i => z (c i), fun i => (hz _).trans_le hβ, c2⟩
    constructor
    · intro H1 A _ z _ hz
      obtain ⟨w, w1, w2, w3⟩ := H1 A z hz
      exact ⟨w, (cp hz w2).1 w1, w2, w3⟩
    · intro H1 A _ z hz
      obtain ⟨w, w1, w2, w3⟩ := H1 A z (short z hz) hz
      exact ⟨w, (cp hz w2).2 w1, w2, w3⟩

/-- Below a point that resembles everything, full copying has chains of every length. -/
theorem chains_full (h : ResP P R) (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R μ β) {κ : M} (hκ : ∀ β, κ ≤ β → R κ β) (n : ℕ) :
    ChainBelow R n κ := by
  choose b b1 b2 using big
  let c : ℕ → M := fun i => b^[i + 1] κ
  have cs : ∀ i, c (i + 1) = b (c i) := fun i => Function.iterate_succ_apply' _ _ _
  have cm : StrictMono c := strictMono_nat_of_lt_succ fun i => by rw [cs]; exact b1 _
  have cu : ∀ i β, c i ≤ β → R (c i) β := fun i => by
    cases i with
    | zero => exact b2 κ
    | succ i => rw [cs]; exact b2 _
  have c0 : κ < c 0 := b1 κ
  obtain ⟨w, w1, w2, -⟩ := ((h _ _).1 (hκ (c n) (c0.le.trans (cm.monotone (Nat.zero_le n))))).2 (Fin n) (fun i => c i) fun i => cm i.2
  exact ⟨w, w2, fun i j hij => ⟨(w1.1 i j).1 (cm hij), (w1.2.2 i j).1 (cu _ _ (cm hij).le)⟩⟩

/-- **Over every base:** below a point that resembles everything for full copying there is a chain with `H + 1` points for
copying with chains up to `H`. -/
theorem chain_below [WellFoundedLT M] (h : ResP P R) (h' : ResH H P R') (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R μ β) {κ : M}
    (hκ : ∀ β, κ ≤ β → R κ β) : ChainBelow R' (H + 1) κ := by
  by_contra hn
  obtain ⟨c, c1, c2⟩ := chains_full h big hκ (H + 1)
  exact hn ⟨c, c1, fun i j hij => ⟨(c2 i j hij).1, (agree h h' (.inr hn) _ (c1 j).le _).1 (c2 i j hij).2⟩⟩

/-- So no bound is enough, if the first point of a chain with `H + 1` points resembles everything for `R'`. -/
theorem smaller [WellFoundedLT M] (h : ResP P R) (h' : ResH H P R') (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R μ β) {κ : M}
    (hκ : ∀ β, κ ≤ β → R κ β)
    (first : ∀ c : Fin (H + 1) → M, (∀ i j, i < j → c i < c j ∧ R' (c i) (c j)) → ∀ β, c 0 ≤ β → R' (c 0) β) :
    ∃ α < κ, ∀ β, α ≤ β → R' α β := by
  obtain ⟨c, c1, c2⟩ := chain_below h h' big hκ
  exact ⟨c 0, c1 0, first c c2⟩

end LogicUnity.CrossRepo.RoadFoothillsHeight
